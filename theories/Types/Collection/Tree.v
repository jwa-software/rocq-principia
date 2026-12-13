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
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Iterable.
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

(* The eliminator that [match ... per] takes, written out. A node has two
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
Fixpoint size {A : \Universe} (t : Binary A) : \Nat0.Fast :=
  match t with
  | Leaf       => Nat0.Fast.Zero
  | Node l _ r => \increment (size l \add size r)
  end.

#[export]
Instance Tree_Binary_sized
  : \forall {A : \Universe}, Sized (Binary A) :=
  \fun (A : \Universe) . ({| Sized.cardinality := @size A |}).

(* The height of a leaf is zero, so a tree of one element has height one. *)
(* Tree.Binary.height *)
(* [\forall {A : \Universe}, Binary A -> \Nat0.Fast] *)
Fixpoint height {A : \Universe} (t : Binary A) : \Nat0.Fast :=
  match t with
  | Leaf       => Nat0.Fast.Zero
  | Node l _ r => \increment (\max (height l) (height r))
  end.

Module convert. (* Tree.Binary.convert *)

Module into. (* Tree.Binary.convert.into *)

(* The elements in order: those of the left subtree, then the node's own,
 * then those of the right subtree.
 *)
(* Tree.Binary.convert.into.list *)
(* [\forall {A : \Universe}, Binary A -> \List[A]] *)
Fixpoint list {A : \Universe} (t : Binary A) : \List[A] :=
  match t with
  | Leaf       => []
  | Node l a r => list l ++ a :: list r
  end.

End into. (* Tree.Binary.convert.into *)

End convert. (* Tree.Binary.convert *)

(* [map] applies [f] to every element and keeps the shape. *)
(* Tree.Binary.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> Binary A -> Binary B] *)
Fixpoint map {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A)
  : Binary B :=
  match t with
  | Leaf       => Leaf
  | Node l a r => Node (map f l) (f a) (map f r)
  end.

(* [mirror] exchanges the two subtrees of every node. *)
(* Tree.Binary.mirror *)
(* [\forall {A : \Universe}, Binary A -> Binary A] *)
Fixpoint mirror {A : \Universe} (t : Binary A) : Binary A :=
  match t with
  | Leaf       => Leaf
  | Node l a r => Node (mirror r) a (mirror l)
  end.

(* Membership, defined by recursion into [\Prop]: a leaf has no member, and
 * a member of a node is one of the left subtree, the element itself, or
 * one of the right subtree, in the order [convert.into.list] gives.
 *)
(* Tree.Binary.Contains *)
(* [\forall {A : \Universe}, A -> Binary A -> \Prop] *)
Fixpoint Contains {A : \Universe} (a : A) (t : Binary A) : \Prop :=
  match t with
  | Leaf       => \Falsum
  | Node l b r => Contains a l \Disjunction a = b \Disjunction Contains a r
  end.

(* [All P] holds when every element satisfies [P], [Any P] when some
 * element does. Both recurse into [\Prop] as [Contains] does: a leaf gives
 * the neutral proposition, a node a conjunction or a disjunction.
 *)

(* Tree.Binary.All *)
(* [\forall {A : \Universe}, (A -> \Prop) -> Binary A -> \Prop] *)
Fixpoint All {A : \Universe} (P : A -> \Prop) (t : Binary A) : \Prop :=
  match t with
  | Leaf       => \Verum
  | Node l a r => All P l \Conjunction P a \Conjunction All P r
  end.

(* Tree.Binary.Any *)
(* [\forall {A : \Universe}, (A -> \Prop) -> Binary A -> \Prop] *)
Fixpoint Any {A : \Universe} (P : A -> \Prop) (t : Binary A) : \Prop :=
  match t with
  | Leaf       => \Falsum
  | Node l a r => Any P l \Disjunction P a \Disjunction Any P r
  end.

(* The test that every element passes [p], answered as a [Bool]. *)
(* Tree.Binary.all *)
(* [\forall {A : \Universe}, (A -> \Bool) -> Binary A -> \Bool] *)
Fixpoint all {A : \Universe} (p : A -> \Bool) (t : Binary A) : \Bool :=
  match t with
  | Leaf       => true
  | Node l a r => (all p l) \and ((p a) \and (all p r))
  end.

(* The same shape, and [tester] passes the two elements at each node.
 * [tester] is bound outside the [fix], so the recursion carries the two
 * trees only.
 *)
(* Tree.Binary.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Binary A -> Binary A -> \Bool] *)
Definition equal_to := \fun {A : \Universe} (tester : A -> A -> \Bool) .
  fix go (t : Binary A) (u : Binary A) : \Bool :=
    match t, u with
    | Leaf,         Leaf         => true
    | Node l1 a1 r1, Node l2 a2 r2 => (go l1 l2 \and (tester a1 a2 \and go r1 r2))
    | _,            _            => false
    end.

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
                    (absorber : A -> S -> S) .
  fix go (t : Binary A) (s : S) : S :=
    match t with
    | Leaf       => Hasher.absorb false s
    | Node l a r => go r (absorber a (go l (Hasher.absorb true s)))
    end.

End hash. (* Tree.Binary.hash *)

Module test. (* Tree.Binary.test *)

(* Whether [a] is an element of [t], each element tested by [Comparable], in
 * the order of [Contains].
 *)
(* Tree.Binary.test.member *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> Binary A -> \Bool] *)
Fixpoint member {A : \Universe} {C : Comparable A} (a : A) (t : Binary A) : \Bool :=
  match t with
  | Leaf       => false
  | Node l b r => (member a l \or ((a == b) \or member a r))
  end.

End test. (* Tree.Binary.test *)

(* A tree walks as the list of its elements in order. *)
#[export]
Instance Tree_Binary_iterable
  : \forall {A : \Universe}, Iterable (Binary A) A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (t : Binary A) . convert.into.list t
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law1. (* Tree.Binary.Law *)

Module height. (* Tree.Binary.Law.height *)

(* A path from the root passes one element at each level, so no tree is
 * taller than it has elements.
 *)
(* Tree.Binary.Law.height.bound *)
Theorem bound
  : \forall {A : \Universe} (t : Binary A), height t <= \cardinality t.
Proof.
  intros A t.
  unfold (\cardinality _), Tree_Binary_sized in |- *.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl.
    ipso (Closure.Reflexive.Law.reflexivity Nat0.Fast.Zero).
  - simpl.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &IHl, &IHr |- *.
    let hl := Nat0.Fast.convert.into.nat0 (height &l) in &IHl |- *.
    let hr := Nat0.Fast.convert.into.nat0 (height &r) in &IHr |- *.
    let sl := Nat0.Fast.convert.into.nat0 (size &l) in &IHl |- *.
    let sr := Nat0.Fast.convert.into.nat0 (size &r) in &IHr |- *.
    lemma leftward : (&hl <= &sl \add &sr)%n0.
    {
      lemma summand : (&sl <= &sl \add &sr)%n0.
      {
        leibniz (Nat0.Law.addition.commutativity &sl &sr) in |- *.
        ipso (Nat0.Law.addition.right.order.extensivity &sr &sl).
      }
      let proof facto := Closure.Reflexive.Law.transitivity &hl &sl (&sl \add &sr) &IHl &summand.
      ipso facto.
    }
    lemma rightward : (&hr <= &sl \add &sr)%n0.
    {
      let proof summand := Nat0.Law.addition.right.order.extensivity &sl &sr.
      let proof facto := Closure.Reflexive.Law.transitivity &hr &sr (&sl \add &sr) &IHr &summand.
      ipso facto.
    }
    let proof together
      := Ordered.Law.maximum.universality (&sl \add &sr) &hl &hr &leftward &rightward.
    leibniz
      -> (Nat0.Law.incrementation.specification (\max &hl &hr)),
      -> (Nat0.Law.incrementation.specification (&sl \add &sr))
      in |- *.
    let proof facto
      := Nat0.Law.addition.order.monotonicity Nat.One (\max &hl &hr) (&sl \add &sr) &together.
    ipso facto.
Qed.

End height. (* Tree.Binary.Law.height *)

Module mapping1. (* Tree.Binary.Law.mapping *)

(* Tree.Binary.Law.mapping.identity *)
Theorem identity
  : \forall (A : \Universe) (t : Binary A), map (\fun (a : A) . a) t = t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mapping.composition *)
Theorem composition
  : \forall (A : \Universe) (B : \Universe) (C : \Universe) (f : A -> B) (g : B -> C)
      (t : Binary A),
      map g (map f t) = map (\fun (a : A) . g (f a)) t.
Proof.
  intros A B C f g t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mapping.extensionality *)
Theorem extensionality
  : \forall (A : \Universe) (B : \Universe) (f : A -> B) (g : A -> B) (t : Binary A),
      (\forall (a : A), f a = g a) -> map f t = map g t.
Proof.
  intros A B f g t h.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> (&h &a),
    -> &IHr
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

Module mapping2. (* Tree.Binary.Law.mapping *)

Module preservation. (* Tree.Binary.Law.mapping.preservation *)

(* Tree.Binary.Law.mapping.preservation.size *)
Theorem size
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A),
      \cardinality (f \map t) = \cardinality t.
Proof.
  intros A B f t.
  unfold (\cardinality _), Tree_Binary_sized, (_ \map _), Tree_Binary_functor in |- *.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mapping.preservation.height *)
Theorem height
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A),
      height (f \map t) = height t.
Proof.
  intros A B f t.
  unfold (_ \map _), Tree_Binary_functor in |- *.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  quod idem est.
Qed.

(* One direction only: where [f] sends two elements to one, [f a] is a
 * member of [f \map t] through either of them.
 *)
(* Tree.Binary.Law.mapping.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (t : Binary A),
      Contains a t -> Contains (f a) (f \map t).
Proof.
  intros A B f a t.
  unfold (_ \map _), Tree_Binary_functor in |- *.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl.
    ut supra.
  - simpl.
    intro h.
    match &h with | m | h' end.
    + modus ponens &IHl, &m |- m'.
      disj &m', _.
    + match &h' with | e | m end.
      * lemma facto : &f &a = &f &b.
        {
          leibniz &e in |- *.
          quod idem est.
        }
        ipso (_ \disj (&facto \disj _)).
      * modus ponens &IHr, &m |- m'.
        ipso (_ \disj (_ \disj &m')).
Qed.

End preservation. (* Tree.Binary.Law.mapping.preservation *)

End mapping2. (* Tree.Binary.Law.mapping *)

Module mapping := mapping1 <+ mapping2. (* Tree.Binary.Law.mapping *)

Module mirroring. (* Tree.Binary.Law.mirroring *)

(* Tree.Binary.Law.mirroring.involution *)
Theorem involution
  : \forall {A : \Universe} (t : Binary A), mirror (mirror t) = t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  quod idem est.
Qed.

Module preservation. (* Tree.Binary.Law.mirroring.preservation *)

(* Tree.Binary.Law.mirroring.preservation.size *)
Theorem size
  : \forall {A : \Universe} (t : Binary A), \cardinality (mirror t) = \cardinality t.
Proof.
  intros A t.
  unfold (\cardinality _), Tree_Binary_sized in |- *.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  leibniz (Nat0.Fast.Law.addition.commutativity (size &r) (size &l)) in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mirroring.preservation.height *)
Theorem height
  : \forall {A : \Universe} (t : Binary A), height (mirror t) = height t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  leibniz (Ordered.Law.maximum.commutativity (height &r) (height &l)) in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.mirroring.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (t : Binary A),
      Contains a (mirror t) \Biconditional Contains a t.
Proof.
  intros A a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl.
    divide et impera; intro h; ipso &h.
  - simpl.
    divide et impera.
    + intro h.
      match &h with | m | h' end.
      * modus aequans &IHr, &m |- m'.
        ipso (_ \disj (_ \disj &m')).
      * match &h' with | e | m end.
        -- ipso (_ \disj (&e \disj _)).
        --
          modus aequans &IHl, &m |- m'.
          disj &m', _.
    + intro h.
      match &h with | m | h' end.
      * modus aequans &IHl, &m |- m'.
        ipso (_ \disj (_ \disj &m')).
      * match &h' with | e | m end.
        -- ipso (_ \disj (&e \disj _)).
        --
          modus aequans &IHr, &m |- m'.
          disj &m', _.
Qed.

End preservation. (* Tree.Binary.Law.mirroring.preservation *)

End mirroring. (* Tree.Binary.Law.mirroring *)

Module conversion. (* Tree.Binary.Law.conversion *)

(* [convert.into.list] carries the tree's operations to [List]'s, and the
 * laws below say so one operation at a time: along them a statement about a
 * tree moves to the list of its elements, and a [List] law comes back.
 *)

(* Tree.Binary.Law.conversion.size *)
Theorem size
  : \forall {A : \Universe} (t : Binary A), \cardinality (convert.into.list t) = \cardinality t.
Proof.
  intros A t.
  apply \delta-reduction (\cardinality _), List.List_sized, Tree_Binary_sized to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  let proof c
    := List.Law.length.additivity.over.concatenation
        (convert.into.list &l) (&a :: convert.into.list &r).
  apply \delta-reduction (\cardinality _), List.List_sized to &c.
  apply \beta-reduction to &c.
  apply \iota-reduction to &c.
  let proof u := List.Law.length.case.recurrence &a (convert.into.list &r).
  apply \delta-reduction (\cardinality _), List.List_sized to &u.
  apply \beta-reduction to &u.
  apply \iota-reduction to &u.
  leibniz
    -> &c,
    -> &u
    in |- *.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  let sl := Nat0.Fast.convert.into.nat0 (size &l) in |- *.
  let sr := Nat0.Fast.convert.into.nat0 (size &r) in |- *.
  leibniz
    -> (Nat0.Law.incrementation.specification &sr),
    -> (Nat0.Law.incrementation.specification (&sl \add &sr)),
    -> (Nat0.Law.addition.left.commutativity &sl Nat.One &sr)
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.conversion.mapping *)
Theorem mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (t : Binary A),
      convert.into.list (f \map t) = f \map (convert.into.list t).
Proof.
  intros A B f t.
  unfold (_ \map _), Tree_Binary_functor, List.List_functor in |- *.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  leibniz
    -> (List.Law.mapping.distributivity.over.concatenation &f (convert.into.list &l)
          (&a :: convert.into.list &r)),
    -> (List.Law.mapping.case.recurrence &f &a (convert.into.list &r))
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.conversion.mirroring *)
Theorem mirroring
  : \forall {A : \Universe} (t : Binary A),
      convert.into.list (mirror t) = List.reverse (convert.into.list t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
    try? [quod idem est].
  simpl.
  leibniz
    -> &IHl,
    -> &IHr
    in |- *.
  leibniz (List.Law.reversal.antidistributivity.over.concatenation (convert.into.list &l)
    (&a :: convert.into.list &r))
    in |- *.
  leibniz
    -> (List.Law.reversal.case.recurrence &a (convert.into.list &r)),
    -> (List.Law.concatenation.associativity
      (List.reverse (convert.into.list &r)) (&a :: []) (List.reverse (convert.into.list &l)))
    in |- *.
  quod idem est.
Qed.

(* Tree.Binary.Law.conversion.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (t : Binary A),
      Contains a t \Biconditional List.Contains a (convert.into.list t).
Proof.
  intros A a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl.
    divide et impera; intro h; ipso &h.
  - simpl.
    let proof split
      : List.Contains &a (convert.into.list &l ++ &b :: convert.into.list &r)
        \Biconditional List.Contains &a (convert.into.list &l) \Disjunction &a = &b
          \Disjunction List.Contains &a (convert.into.list &r)
      := List.Law.membership.distributivity.over.concatenation &a (convert.into.list &l)
        (&b :: convert.into.list &r).
    divide et impera.
    + intro h.
      lemma facto
        : List.Contains &a (convert.into.list &l) \Disjunction &a = &b
          \Disjunction List.Contains &a (convert.into.list &r).
      {
        match &h with | m | h' end.
        - modus aequans &IHl, &m |- m'.
          disj &m', _.
        - match &h' with | e | m end.
          + ipso (_ \disj (&e \disj _)).
          + modus aequans &IHr, &m |- m'.
            ipso (_ \disj (_ \disj &m')).
      }
      ipso (modus aequans &split, &facto).
    + intro h.
      modus aequans &split, &h |- d.
      match &d with | m | d' end.
      * modus aequans &IHl, &m |- m'.
        disj &m', _.
      * match &d' with | e | m end.
        -- ipso (_ \disj (&e \disj _)).
        --
          modus aequans &IHr, &m |- m'.
          ipso (_ \disj (_ \disj &m')).
Qed.

(* Tree.Binary.Law.conversion.all *)
Theorem all
  : \forall {A : \Universe} (P : A -> \Prop) (t : Binary A),
      All P t \Biconditional List.All P (convert.into.list t).
Proof.
  intros A P t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl.
    divide et impera; intro h; ipso &h.
  - simpl.
    let proof split
      : List.All &P (convert.into.list &l ++ &a :: convert.into.list &r)
        \Biconditional List.All &P (convert.into.list &l) \Conjunction &P &a
          \Conjunction List.All &P (convert.into.list &r)
      := List.Law.quantification.all.distributivity.over.concatenation
        &P (convert.into.list &l) (&a :: convert.into.list &r).
    divide et impera.
    + intro h.
      match &h with | hl h' end.
      match &h' with | pa hr end.
      modus aequans &IHl, &hl |- hl'.
      modus aequans &IHr, &hr |- hr'.
      ipso (modus aequans &split, (&hl' \conj (&pa \conj &hr'))).
    + intro h.
      modus aequans &split, &h |- c.
      match &c with | hl c' end.
      match &c' with | pa hr end.
      modus aequans &IHl, &hl |- hl'.
      modus aequans &IHr, &hr |- hr'.
      ipso (&hl' \conj (&pa \conj &hr')).
Qed.

(* Tree.Binary.Law.conversion.any *)
Theorem any
  : \forall {A : \Universe} (P : A -> \Prop) (t : Binary A),
      Any P t \Biconditional List.Any P (convert.into.list t).
Proof.
  intros A P t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl.
    divide et impera; intro h; ipso &h.
  - simpl.
    let proof split
      : List.Any &P (convert.into.list &l ++ &a :: convert.into.list &r)
        \Biconditional List.Any &P (convert.into.list &l) \Disjunction &P &a
          \Disjunction List.Any &P (convert.into.list &r)
      := List.Law.quantification.any.distributivity.over.concatenation
        &P (convert.into.list &l) (&a :: convert.into.list &r).
    divide et impera.
    + intro h.
      lemma facto
        : List.Any &P (convert.into.list &l) \Disjunction &P &a
          \Disjunction List.Any &P (convert.into.list &r).
      {
        match &h with | m | h' end.
        - modus aequans &IHl, &m |- m'.
          disj &m', _.
        - match &h' with | pa | m end.
          + ipso (_ \disj (&pa \disj _)).
          + modus aequans &IHr, &m |- m'.
            ipso (_ \disj (_ \disj &m')).
      }
      ipso (modus aequans &split, &facto).
    + intro h.
      modus aequans &split, &h |- d.
      match &d with | m | d' end.
      * modus aequans &IHl, &m |- m'.
        disj &m', _.
      * match &d' with | pa | m end.
        -- ipso (_ \disj (&pa \disj _)).
        --
          modus aequans &IHr, &m |- m'.
          ipso (_ \disj (_ \disj &m')).
Qed.

End conversion. (* Tree.Binary.Law.conversion *)

Module quantification. (* Tree.Binary.Law.quantification *)

(* Each quantifier, stated through membership. Both laws come back from
 * [List]'s along [conversion], so neither is an induction of its own.
 *)

Module all. (* Tree.Binary.Law.quantification.all *)

(* Tree.Binary.Law.quantification.all.specification *)
Theorem specification
  : \forall {A : \Universe} (P : A -> \Prop) (t : Binary A),
      All P t \Biconditional (\forall (a : A), Contains a t -> P a).
Proof.
  intros A P t.
  let proof listed := conversion.all &P &t.
  let proof each := List.Law.quantification.all.specification &P (convert.into.list &t).
  divide et impera.
  - intros h a m.
    modus aequans &listed, &h |- h'.
    modus aequans &each, &h' |- every.
    modus aequans (conversion.membership &a &t), &m |- m'.
    ipso (&every &a &m').
  - intro h.
    lemma every : \forall (a : &A), List.Contains a (convert.into.list &t) -> &P a.
    {
      intros a m'.
      modus aequans (conversion.membership &a &t), &m' |- m.
      ipso (&h &a &m).
    }
    modus aequans &each, &every |- h'.
    ipso (modus aequans &listed, &h').
Qed.

(* Tree.Binary.Law.quantification.all.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} {P : A -> \Prop} {Q : A -> \Prop} {t : Binary A},
      (\forall (a : A), P a -> Q a) -> All P t -> All Q t.
Proof.
  intros A P Q t weaker h.
  modus aequans (quantification.all.specification &P &t), &h |- each.
  lemma every : \forall (a : &A), Contains a &t -> &Q a.
  {
    intros a m.
    ipso (&weaker &a (&each &a &m)).
  }
  ipso (modus aequans (quantification.all.specification &Q &t), &every).
Qed.

(* Tree.Binary.Law.quantification.all.reflection *)
Theorem reflection
  : \forall {A : \Universe} (p : A -> \Bool) (t : Binary A),
      Assert (all p t) \Biconditional All (\fun (a : A) . Assert (p a)) t.
Proof.
  intros A p t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl.
    ipso (Biconditional.Law.reflexivity _).
  - let proof c1 := Assert.Law.conjunction (all &p &l) ((&p &a) \and (all &p &r)).
    let proof c2 := Assert.Law.conjunction (&p &a) (all &p &r).
    divide et impera.
    + intro h.
      modus aequans &c1, &h |- h1.
      match &h1 with | hl h' end.
      modus aequans &c2, &h' |- h2.
      match &h2 with | ha hr end.
      let proof facto
        := (modus aequans &IHl, &hl) \conj (&ha \conj (modus aequans &IHr, &hr)).
      ipso facto.
    + intro h.
      match &h with | hl h' end.
      match &h' with | ha hr end.
      modus aequans &IHl, &hl |- al.
      modus aequans &IHr, &hr |- ar.
      modus aequans &c2, (&ha \conj &ar) |- h2.
      ipso (modus aequans &c1, (&al \conj &h2)).
Qed.

End all. (* Tree.Binary.Law.quantification.all *)

Module any. (* Tree.Binary.Law.quantification.any *)

(* Tree.Binary.Law.quantification.any.specification *)
Theorem specification
  : \forall {A : \Universe} (P : A -> \Prop) (t : Binary A),
      Any P t \Biconditional (\forsome (a : A), Contains a t \Conjunction P a).
Proof.
  intros A P t.
  let proof listed := conversion.any &P &t.
  let proof one := List.Law.quantification.any.specification &P (convert.into.list &t).
  divide et impera.
  - intro h.
    modus aequans &listed, &h |- h'.
    modus aequans &one, &h' |- found.
    match &found with | a both end.
    match &both with | m' pa end.
    modus aequans (conversion.membership &a &t), &m' |- m.
    exists &a.
    conj &m, &pa.
  - intro h.
    match &h with | a both end.
    match &both with | m pa end.
    modus aequans (conversion.membership &a &t), &m |- m'.
    lemma found : \forsome (b : &A), List.Contains b (convert.into.list &t) \Conjunction &P b.
    {
      exists &a.
      conj &m', &pa.
    }
    modus aequans &one, &found |- h'.
    ipso (modus aequans &listed, &h').
Qed.

End any. (* Tree.Binary.Law.quantification.any *)

End quantification. (* Tree.Binary.Law.quantification *)

Module membership. (* Tree.Binary.Law.membership *)

(* Tree.Binary.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (t : Binary A),
      Assert (test.member a t) \Biconditional Contains a t.
Proof.
  intros A C a t.
  lemma head : \forall (b : &A), Assert (&a == b) \Biconditional &a = b.
  {
    intro b.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.specification _)
        (Setoid.Decidable.reflection &a b).
    ipso facto.
  }
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl.
    divide et impera; intro h; ex &h quodlibet.
  - unfold test.member, Contains in |- *.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
          (Disjunction.Law.congruence &IHl
            (Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
              (Disjunction.Law.congruence (&head &b) &IHr))).
    ipso facto.
Qed.

End membership. (* Tree.Binary.Law.membership *)

Module equality. (* Tree.Binary.Law.equality *)

(* Tree.Binary.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (t : Binary A) (u : Binary A),
      equal_to (==) t u = true \Biconditional t = u.
Proof.
  intros A C t u.
  divide et impera.
  - extro &u.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
    + intros u e.
      match &u with | | l2 a2 r2 end; try? [quod est absurdum].
      quod idem est.
    + intros u e.
      match &u with | | l2 a2 r2 end; try? [quod est absurdum].
      simpl &e.
      modus aequans (Bool.Law.and.truth.specification _ _), &e |- s1.
      match &s1 with | el rest end.
      modus aequans (Bool.Law.and.truth.specification _ _), &rest |- s2.
      match &s2 with | ea er end.
      let proof ra
        : (&a == &a2) = true \Biconditional &a = &a2
        := Setoid.Decidable.reflection &a &a2.
      leibniz
        -> (&IHl &l2 &el),
        -> (modus aequans &ra, &ea),
        -> (&IHr &r2 &er)
        in |- *.
      quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction;
      try? [quod idem est].
    let proof ra
      : (&a == &a) = true \Biconditional &a = &a
      := Setoid.Decidable.reflection &a &a.
    let proof ta := modus aequans &ra, (Identity.reflexivity &a).
    let proof right_part := &ta \conj &IHr.
    modus aequans
      (Bool.Law.and.truth.specification
        (&a == &a) (equal_to (==) &r &r)),
      &right_part |- right_test.
    let proof both_parts := &IHl \conj &right_test.
    modus aequans
      (Bool.Law.and.truth.specification
        (equal_to (==) &l &l)
        ((&a == &a) \and (equal_to (==) &r &r))),
      &both_parts |- whole.
    ipso &whole.
Qed.

End equality. (* Tree.Binary.Law.equality *)

Module iteration. (* Tree.Binary.Law.iteration *)

(* Tree.Binary.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (t : Binary A),
      List.convert.from.iterator (Iterable.seed t) = convert.into.list t.
Proof.
  intros A t.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &t)).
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
Instance Tree_Binary_container
  : \forall {A : \Universe}, Container (Tree.Binary A) A :=
  \fun (A : \Universe) . ({| Container.Contains := @Tree.Binary.Contains A |}).
