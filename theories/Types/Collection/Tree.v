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
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Local Unset Elimination Schemes.

Module Tree. (* Tree *)

Module Binary. (* Tree.Binary *)

(* A binary tree is a leaf, which holds nothing, or a node: one element
 * between a left and a right subtree.
 *)
(* Tree.Binary.T *)
Inductive T (A : Type) : Type :=
  | Leaf : T A
  | Node : T A -> A -> T A -> T A.

Arguments Leaf {A}.
Arguments Node {A} l a r.

Abbreviation Binary := T.

Local Open Scope principia_nat0_fast_scope.
Local Open Scope principia_list_scope.

(* The eliminator that [match ... per] takes, written out. A node has two
 * subtrees, so its step takes two hypotheses, each stated right after the
 * subtree it is about.
 *)
(* Tree.Binary.induction *)
Definition induction
  : forall (A : Type) (P : Binary A -> Prop),
      P Leaf ->
      (forall (l : Binary A), P l ->
        forall (a : A) (r : Binary A), P r -> P (Node l a r)) ->
      (forall (t : Binary A), P t)
  := fun (A : Type) (P : Binary A -> Prop) (base : P Leaf)
      (step : forall (l : Binary A), P l ->
        forall (a : A) (r : Binary A), P r -> P (Node l a r)) .
      fix go (t : Binary A) : P t :=
        match t with
        | Leaf       => base
        | Node l a r => step l (go l) a r (go r)
        end.

(* [size] counts the elements, so a leaf counts for nothing. *)
(* Tree.Binary.size *)
(* [forall {A : Type}, Binary A -> Nat0.Fast] *)
Fixpoint size {A : Type} (t : Binary A) : Nat0.Fast :=
  match t with
  | Leaf       => Nat0.Fast.Zero
  | Node l _ r => ++ (size l + size r)
  end.

(* The height of a leaf is zero, so a tree of one element has height one. *)
(* Tree.Binary.height *)
(* [forall {A : Type}, Binary A -> Nat0.Fast] *)
Fixpoint height {A : Type} (t : Binary A) : Nat0.Fast :=
  match t with
  | Leaf       => Nat0.Fast.Zero
  | Node l _ r => ++ (Nat0.Fast.max (height l) (height r))
  end.

Module convert. (* Tree.Binary.convert *)

Module into. (* Tree.Binary.convert.into *)

(* The elements in order: those of the left subtree, then the node's own,
 * then those of the right subtree.
 *)
(* Tree.Binary.convert.into.list *)
(* [forall {A : Type}, Binary A -> List A] *)
Fixpoint list {A : Type} (t : Binary A) : List A :=
  match t with
  | Leaf       => []
  | Node l a r => list l ++ a :: list r
  end.

End into. (* Tree.Binary.convert.into *)

End convert. (* Tree.Binary.convert *)

(* [map] applies [f] to every element and keeps the shape. *)
(* Tree.Binary.map *)
(* [forall {A : Type} {B : Type}, (A -> B) -> Binary A -> Binary B] *)
Fixpoint map {A : Type} {B : Type} (f : A -> B) (t : Binary A)
  : Binary B :=
  match t with
  | Leaf       => Leaf
  | Node l a r => Node (map f l) (f a) (map f r)
  end.

(* [mirror] exchanges the two subtrees of every node. *)
(* Tree.Binary.mirror *)
(* [forall {A : Type}, Binary A -> Binary A] *)
Fixpoint mirror {A : Type} (t : Binary A) : Binary A :=
  match t with
  | Leaf       => Leaf
  | Node l a r => Node (mirror r) a (mirror l)
  end.

(* Membership, defined by recursion into [Prop]: a leaf has no member, and
 * a member of a node is one of the left subtree, the element itself, or
 * one of the right subtree, in the order [convert.into.list] gives.
 *)
(* Tree.Binary.Contains *)
(* [forall {A : Type}, A -> Binary A -> Prop] *)
Fixpoint Contains {A : Type} (a : A) (t : Binary A) : Prop :=
  match t with
  | Leaf       => Falsum
  | Node l b r => Contains a l \/ a = b \/ Contains a r
  end.

(* [All P] holds when every element satisfies [P], [Any P] when some
 * element does. Both recurse into [Prop] as [Contains] does: a leaf gives
 * the neutral proposition, a node a conjunction or a disjunction.
 *)

(* Tree.Binary.All *)
(* [forall {A : Type}, (A -> Prop) -> Binary A -> Prop] *)
Fixpoint All {A : Type} (P : A -> Prop) (t : Binary A) : Prop :=
  match t with
  | Leaf       => Verum
  | Node l a r => All P l /\ P a /\ All P r
  end.

(* Tree.Binary.Any *)
(* [forall {A : Type}, (A -> Prop) -> Binary A -> Prop] *)
Fixpoint Any {A : Type} (P : A -> Prop) (t : Binary A) : Prop :=
  match t with
  | Leaf       => Falsum
  | Node l a r => Any P l \/ P a \/ Any P r
  end.

(* The test that every element passes [p], answered as a [Bool]. *)
(* Tree.Binary.all *)
(* [forall {A : Type}, (A -> Bool) -> Binary A -> Bool] *)
Fixpoint all {A : Type} (p : A -> Bool) (t : Binary A) : Bool :=
  match t with
  | Leaf       => true
  | Node l a r => Bool.and (all p l) (Bool.and (p a) (all p r))
  end.

(* The same shape, and [tester] passes the two elements at each node.
 * [tester] is bound outside the [fix], so the recursion carries the two
 * trees only.
 *)
(* Tree.Binary.equal_to *)
(* [forall {A : Type}, (A -> A -> Bool) -> Binary A -> Binary A -> Bool] *)
Definition equal_to := fun {A : Type} (tester : A -> A -> Bool) .
  fix go (t : Binary A) (u : Binary A) : Bool :=
    match t, u with
    | Leaf,         Leaf         => true
    | Node l1 a1 r1, Node l2 a2 r2 => (go l1 l2 && (tester a1 a2 && go r1 r2))%bool
    | _,            _            => false
    end.

Module test. (* Tree.Binary.test *)

(* Whether [a] is an element of [t], each element tested by [Comparable], in
 * the order of [Contains].
 *)
(* Tree.Binary.test.member *)
(* [forall {A : Type} {C : Comparable A}, A -> Binary A -> Bool] *)
Fixpoint member {A : Type} {C : Comparable A} (a : A) (t : Binary A) : Bool :=
  match t with
  | Leaf       => false
  | Node l b r => (member a l || (Comparable.equal_to a b || member a r))%bool
  end.

End test. (* Tree.Binary.test *)

Module height. (* Tree.Binary.height *)

(* A path from the root passes one element at each level, so no tree is
 * taller than it has elements.
 *)
(* Tree.Binary.height.bound *)
Theorem bound
  : forall {A : Type} (t : Binary A), height t <= size t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    ipso (Closure.Reflexive.reflexivity Nat0.Fast.Zero).
  - simpl in |- *.
    mutatis mutandis in &IHl, &IHr |- *.
    let hl := Nat0.Fast.convert.into.nat0 (height &l) in &IHl |- *.
    let hr := Nat0.Fast.convert.into.nat0 (height &r) in &IHr |- *.
    let sl := Nat0.Fast.convert.into.nat0 (size &l) in &IHl |- *.
    let sr := Nat0.Fast.convert.into.nat0 (size &r) in &IHr |- *.
    lemma leftward : (&hl <= &sl + &sr)%n0.
    {
      lemma summand : (&sl <= &sl + &sr)%n0.
      {
        leibniz (Nat0.addition.commutativity &sl &sr) in |- *.
        ipso (Nat0.addition.right.order.extensivity &sr &sl).
      }
      ipso (Closure.Reflexive.transitivity &hl &sl (&sl + &sr)%n0 &IHl &summand).
    }
    lemma rightward : (&hr <= &sl + &sr)%n0.
    {
      let proof summand := Nat0.addition.right.order.extensivity &sl &sr.
      ipso (Closure.Reflexive.transitivity &hr &sr (&sl + &sr)%n0 &IHr &summand).
    }
    let proof together :=
      Ordered.maximum.universality (&sl + &sr)%n0 &hl &hr &leftward &rightward.
    leibniz (Nat0.incrementation.specification (Nat0.max &hl &hr)),
            (Nat0.incrementation.specification (&sl + &sr)%n0) in |- *.
    ipso (Nat0.addition.order.monotonicity Nat.One (Nat0.max &hl &hr) (&sl + &sr)%n0 &together).
Qed.

End height. (* Tree.Binary.height *)

Module mapping. (* Tree.Binary.mapping *)

(* Tree.Binary.mapping.identity *)
Theorem identity
  : forall (A : Type) (t : Binary A), map (fun (a : A) . a) t = t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

(* Tree.Binary.mapping.composition *)
Theorem composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C)
      (t : Binary A),
      map g (map f t) = map (fun (a : A) . g (f a)) t.
Proof.
  intros A B C f g t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

Module preservation. (* Tree.Binary.mapping.preservation *)

(* Tree.Binary.mapping.preservation.size *)
Theorem size
  : forall {A : Type} {B : Type} (f : A -> B) (t : Binary A),
      size (map f t) = size t.
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

(* Tree.Binary.mapping.preservation.height *)
Theorem height
  : forall {A : Type} {B : Type} (f : A -> B) (t : Binary A),
      height (map f t) = height t.
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

(* One direction only: where [f] sends two elements to one, [f a] is a
 * member of [map f t] through either of them.
 *)
(* Tree.Binary.mapping.preservation.membership *)
Theorem membership
  : forall {A : Type} {B : Type} (f : A -> B) (a : A) (t : Binary A),
      Contains a t -> Contains (f a) (map f t).
Proof.
  intros A B f a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    intro h.
    ipso &h.
  - simpl in |- *.
    intro h.
    match &h with | m | h' end.
    + modus ponens &IHl, &m |- m'.
      ipso (disjoin &m', _).
    + match &h' with | e | m end.
      * lemma facto : &f &a = &f &b.
        {
          leibniz &e in |- *.
          quod idem est.
        }
        ipso (disjoin _, (disjoin &facto, _)).
      * modus ponens &IHr, &m |- m'.
        ipso (disjoin _, (disjoin _, &m')).
Qed.

End preservation. (* Tree.Binary.mapping.preservation *)

End mapping. (* Tree.Binary.mapping *)

Module mirroring. (* Tree.Binary.mirroring *)

(* Tree.Binary.mirroring.involution *)
Theorem involution
  : forall {A : Type} (t : Binary A), mirror (mirror t) = t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

Module preservation. (* Tree.Binary.mirroring.preservation *)

(* Tree.Binary.mirroring.preservation.size *)
Theorem size
  : forall {A : Type} (t : Binary A), size (mirror t) = size t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (Nat0.Fast.addition.commutativity (size &r) (size &l)) in |- *.
    quod idem est.
Qed.

(* Tree.Binary.mirroring.preservation.height *)
Theorem height
  : forall {A : Type} (t : Binary A), height (mirror t) = height t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (Ordered.maximum.commutativity (height &r) (height &l)) in |- *.
    quod idem est.
Qed.

(* Tree.Binary.mirroring.preservation.membership *)
Theorem membership
  : forall {A : Type} (a : A) (t : Binary A),
      Contains a (mirror t) <-> Contains a t.
Proof.
  intros A a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | m | h' end.
      * modus aequans &IHr, &m |- m'.
        ipso (disjoin _, (disjoin _, &m')).
      * match &h' with | e | m end.
        -- ipso (disjoin _, (disjoin &e, _)).
        -- modus aequans &IHl, &m |- m'.
          ipso (disjoin &m', _).
    + intro h.
      match &h with | m | h' end.
      * modus aequans &IHl, &m |- m'.
        ipso (disjoin _, (disjoin _, &m')).
      * match &h' with | e | m end.
        -- ipso (disjoin _, (disjoin &e, _)).
        -- modus aequans &IHr, &m |- m'.
          ipso (disjoin &m', _).
Qed.

End preservation. (* Tree.Binary.mirroring.preservation *)

End mirroring. (* Tree.Binary.mirroring *)

Module conversion. (* Tree.Binary.conversion *)

(* [convert.into.list] carries the tree's operations to [List]'s, and the
 * laws below say so one operation at a time: along them a statement about a
 * tree moves to the list of its elements, and a [List] law comes back.
 *)

(* Tree.Binary.conversion.size *)
Theorem size
  : forall {A : Type} (t : Binary A), List.length (convert.into.list t) = size t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz (List.length.additivity.over.concatenation (convert.into.list &l) (&a :: convert.into.list &r))
      in |- *.
    simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    mutatis mutandis in |- *.
    let sl := Nat0.Fast.convert.into.nat0 (size &l) in |- *.
    let sr := Nat0.Fast.convert.into.nat0 (size &r) in |- *.
    leibniz (Nat0.incrementation.specification &sr),
            (Nat0.incrementation.specification (&sl + &sr)%n0),
            (Nat0.addition.left.commutativity &sl Nat.One &sr) in |- *.
    quod idem est.
Qed.

(* Tree.Binary.conversion.mapping *)
Theorem mapping
  : forall {A : Type} {B : Type} (f : A -> B) (t : Binary A),
      convert.into.list (map f t) = List.map f (convert.into.list t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (List.mapping.distributivity.over.concatenation &f (convert.into.list &l) (&a :: convert.into.list &r))
      in |- *.
    quod idem est.
Qed.

(* Tree.Binary.conversion.mirroring *)
Theorem mirroring
  : forall {A : Type} (t : Binary A),
      convert.into.list (mirror t) = List.reverse (convert.into.list t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (List.reversal.antidistributivity.over.concatenation (convert.into.list &l) (&a :: convert.into.list &r))
      in |- *.
    simpl in |- *.
    simpl List.append in |- *.
    leibniz
      (List.concatenation.associativity
        (List.reverse (convert.into.list &r)) (&a :: []) (List.reverse (convert.into.list &l)))
      in |- *.
    quod idem est.
Qed.

(* Tree.Binary.conversion.membership *)
Theorem membership
  : forall {A : Type} (a : A) (t : Binary A),
      Contains a t <-> List.Contains a (convert.into.list t).
Proof.
  intros A a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - simpl in |- *.
    let proof split
      : List.Contains &a (convert.into.list &l ++ &b :: convert.into.list &r)
        <-> List.Contains &a (convert.into.list &l) \/ &a = &b \/ List.Contains &a (convert.into.list &r)
      := List.membership.distributivity.over.concatenation &a (convert.into.list &l) (&b :: convert.into.list &r).
    divide et impera.
    + intro h.
      lemma facto
        : List.Contains &a (convert.into.list &l) \/ &a = &b \/ List.Contains &a (convert.into.list &r).
      {
        match &h with | m | h' end.
        - modus aequans &IHl, &m |- m'.
          ipso (disjoin &m', _).
        - match &h' with | e | m end.
          + ipso (disjoin _, (disjoin &e, _)).
          + modus aequans &IHr, &m |- m'.
            ipso (disjoin _, (disjoin _, &m')).
      }
      ipso (modus aequans &split, &facto).
    + intro h.
      modus aequans &split, &h |- d.
      match &d with | m | d' end.
      * modus aequans &IHl, &m |- m'.
        ipso (disjoin &m', _).
      * match &d' with | e | m end.
        -- ipso (disjoin _, (disjoin &e, _)).
        -- modus aequans &IHr, &m |- m'.
          ipso (disjoin _, (disjoin _, &m')).
Qed.

(* Tree.Binary.conversion.all *)
Theorem all
  : forall {A : Type} (P : A -> Prop) (t : Binary A),
      All P t <-> List.All P (convert.into.list t).
Proof.
  intros A P t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - simpl in |- *.
    let proof split
      : List.All &P (convert.into.list &l ++ &a :: convert.into.list &r)
        <-> List.All &P (convert.into.list &l) /\ &P &a /\ List.All &P (convert.into.list &r)
      := List.quantification.all.distributivity.over.concatenation
        &P (convert.into.list &l) (&a :: convert.into.list &r).
    divide et impera.
    + intro h.
      match &h with | hl h' end.
      match &h' with | pa hr end.
      modus aequans &IHl, &hl |- hl'.
      modus aequans &IHr, &hr |- hr'.
      ipso (modus aequans &split, (conjoin &hl', (conjoin &pa, &hr'))).
    + intro h.
      modus aequans &split, &h |- c.
      match &c with | hl c' end.
      match &c' with | pa hr end.
      modus aequans &IHl, &hl |- hl'.
      modus aequans &IHr, &hr |- hr'.
      ipso (conjoin &hl', (conjoin &pa, &hr')).
Qed.

(* Tree.Binary.conversion.any *)
Theorem any
  : forall {A : Type} (P : A -> Prop) (t : Binary A),
      Any P t <-> List.Any P (convert.into.list t).
Proof.
  intros A P t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - simpl in |- *.
    let proof split
      : List.Any &P (convert.into.list &l ++ &a :: convert.into.list &r)
        <-> List.Any &P (convert.into.list &l) \/ &P &a \/ List.Any &P (convert.into.list &r)
      := List.quantification.any.distributivity.over.concatenation
        &P (convert.into.list &l) (&a :: convert.into.list &r).
    divide et impera.
    + intro h.
      lemma facto
        : List.Any &P (convert.into.list &l) \/ &P &a \/ List.Any &P (convert.into.list &r).
      {
        match &h with | m | h' end.
        - modus aequans &IHl, &m |- m'.
          ipso (disjoin &m', _).
        - match &h' with | pa | m end.
          + ipso (disjoin _, (disjoin &pa, _)).
          + modus aequans &IHr, &m |- m'.
            ipso (disjoin _, (disjoin _, &m')).
      }
      ipso (modus aequans &split, &facto).
    + intro h.
      modus aequans &split, &h |- d.
      match &d with | m | d' end.
      * modus aequans &IHl, &m |- m'.
        ipso (disjoin &m', _).
      * match &d' with | pa | m end.
        -- ipso (disjoin _, (disjoin &pa, _)).
        -- modus aequans &IHr, &m |- m'.
          ipso (disjoin _, (disjoin _, &m')).
Qed.

End conversion. (* Tree.Binary.conversion *)

Module quantification. (* Tree.Binary.quantification *)

(* Each quantifier, stated through membership. Both laws come back from
 * [List]'s along [conversion], so neither is an induction of its own.
 *)

Module all. (* Tree.Binary.quantification.all *)

(* Tree.Binary.quantification.all.specification *)
Theorem specification
  : forall {A : Type} (P : A -> Prop) (t : Binary A),
      All P t <-> (forall (a : A), Contains a t -> P a).
Proof.
  intros A P t.
  let proof listed := conversion.all &P &t.
  let proof each := List.quantification.all.specification &P (convert.into.list &t).
  divide et impera.
  - intros h a m.
    modus aequans &listed, &h |- h'.
    modus aequans &each, &h' |- every.
    modus aequans (conversion.membership &a &t), &m |- m'.
    ipso (&every &a &m').
  - intro h.
    lemma every : forall (a : &A), List.Contains a (convert.into.list &t) -> &P a.
    {
      intros a m'.
      modus aequans (conversion.membership &a &t), &m' |- m.
      ipso (&h &a &m).
    }
    modus aequans &each, &every |- h'.
    ipso (modus aequans &listed, &h').
Qed.

(* Tree.Binary.quantification.all.monotonicity *)
Theorem monotonicity
  : forall {A : Type} {P : A -> Prop} {Q : A -> Prop} {t : Binary A},
      (forall (a : A), P a -> Q a) -> All P t -> All Q t.
Proof.
  intros A P Q t weaker h.
  modus aequans (quantification.all.specification &P &t), &h |- each.
  lemma every : forall (a : &A), Contains a &t -> &Q a.
  {
    intros a m.
    ipso (&weaker &a (&each &a &m)).
  }
  ipso (modus aequans (quantification.all.specification &Q &t), &every).
Qed.

(* Tree.Binary.quantification.all.reflection *)
Theorem reflection
  : forall {A : Type} (p : A -> Bool) (t : Binary A),
      Assert (all p t) <-> All (fun (a : A) . Assert (p a)) t.
Proof.
  intros A p t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    ipso (Biconditional.reflexivity _).
  - let proof c1 := Assert.conjunction (all &p &l) (Bool.and (&p &a) (all &p &r)).
    let proof c2 := Assert.conjunction (&p &a) (all &p &r).
    divide et impera.
    + intro h.
      modus aequans &c1, &h |- h1.
      match &h1 with | hl h' end.
      modus aequans &c2, &h' |- h2.
      match &h2 with | ha hr end.
      ipso (conjoin (modus aequans &IHl, &hl), (conjoin &ha, (modus aequans &IHr, &hr))).
    + intro h.
      match &h with | hl h' end.
      match &h' with | ha hr end.
      modus aequans &IHl, &hl |- al.
      modus aequans &IHr, &hr |- ar.
      modus aequans &c2, (conjoin &ha, &ar) |- h2.
      ipso (modus aequans &c1, (conjoin &al, &h2)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Binary.quantification.all.reflection) :: known ().

End all. (* Tree.Binary.quantification.all *)

Module any. (* Tree.Binary.quantification.any *)

(* Tree.Binary.quantification.any.specification *)
Theorem specification
  : forall {A : Type} (P : A -> Prop) (t : Binary A),
      Any P t <-> (forsome (a : A), Contains a t /\ P a).
Proof.
  intros A P t.
  let proof listed := conversion.any &P &t.
  let proof one := List.quantification.any.specification &P (convert.into.list &t).
  divide et impera.
  - intro h.
    modus aequans &listed, &h |- h'.
    modus aequans &one, &h' |- found.
    match &found with | a both end.
    match &both with | m' pa end.
    modus aequans (conversion.membership &a &t), &m' |- m.
    exists &a.
    ipso (conjoin &m, &pa).
  - intro h.
    match &h with | a both end.
    match &both with | m pa end.
    modus aequans (conversion.membership &a &t), &m |- m'.
    lemma found : forsome (b : &A), List.Contains b (convert.into.list &t) /\ &P b.
    {
      exists &a.
      ipso (conjoin &m', &pa).
    }
    modus aequans &one, &found |- h'.
    ipso (modus aequans &listed, &h').
Qed.

End any. (* Tree.Binary.quantification.any *)

End quantification. (* Tree.Binary.quantification *)

Module membership. (* Tree.Binary.membership *)

(* Tree.Binary.membership.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (a : A) (t : Binary A),
      Assert (test.member a t) <-> Contains a t.
Proof.
  intros A C a t.
  lemma head : forall (b : &A), Assert (Comparable.equal_to &a b) <-> &a = b.
  {
    intro b.
    ipso (Biconditional.transitivity (Assert.specification _) (Comparable.reflection &a b)).
  }
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ex &h quodlibet.
    + intro h.
      ex &h quodlibet.
  - simpl test.member, Contains in |- *.
    ipso
      (Biconditional.transitivity (Assert.disjunction _ _)
        (Disjunction.congruence &IHl
          (Biconditional.transitivity (Assert.disjunction _ _)
            (Disjunction.congruence (&head &b) &IHr)))).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Binary.membership.reflection) :: known ().

End membership. (* Tree.Binary.membership *)

Module equality. (* Tree.Binary.equality *)

(* Tree.Binary.equality.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (t : Binary A) (u : Binary A),
      equal_to Comparable.equal_to t u = true <-> t = u.
Proof.
  intros A C t u.
  divide et impera.
  - extro &u.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
    + intros u e.
      match &u with | | l2 a2 r2 end.
      * quod idem est.
      * ex &e quodlibet.
    + intros u e.
      match &u with | | l2 a2 r2 end.
      * ex &e quodlibet.
      * simpl in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s1.
        match &s1 with | el rest end.
        modus aequans (Bool.conjunction.truth.specification _ _), &rest |- s2.
        match &s2 with | ea er end.
        let proof ra : Comparable.equal_to &a &a2 = true <-> &a = &a2 := Comparable.reflection &a &a2.
        leibniz (&IHl &l2 &el), (modus aequans &ra, &ea), (&IHr &r2 &er) in |- *.
        quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
    + quod idem est.
    + let proof ra : Comparable.equal_to &a &a = true <-> &a = &a := Comparable.reflection &a &a.
      let proof ta := modus aequans &ra, (Identity.reflexivity &a).
      let proof right_part := conjoin &ta, &IHr.
      modus aequans
        (Bool.conjunction.truth.specification
          (Comparable.equal_to &a &a) (equal_to Comparable.equal_to &r &r)),
        &right_part |- right_test.
      let proof both_parts := conjoin &IHl, &right_test.
      modus aequans
        (Bool.conjunction.truth.specification
          (equal_to Comparable.equal_to &l &l)
          (Bool.and (Comparable.equal_to &a &a) (equal_to Comparable.equal_to &r &r))),
        &both_parts |- whole.
      ipso &whole.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Binary.equality.reflection) :: known ().

End equality. (* Tree.Binary.equality *)

(* A tree walks as the list of its elements in order. *)
Instance Tree_Binary_iterable
  : forall {A : Type}, Iterable (Binary A) A :=
  fun (A : Type) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (t : Binary A) . convert.into.list t
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . List.pop l ; Iterator.wf := List.wf |} |}).

Module iteration. (* Tree.Binary.iteration *)

(* Tree.Binary.iteration.specification *)
Theorem specification
  : forall {A : Type} (t : Binary A),
      List.convert.from.iterator (Iterable.seed t) = convert.into.list t.
Proof.
  intros A t.
  ipso (List.conversion.iterator.identity (convert.into.list &t)).
Qed.

End iteration. (* Tree.Binary.iteration *)

(* A tree tells its values apart when its elements do. *)
Instance Binary_comparable
  : forall {A : Type} {C : Comparable A}, Comparable (Binary A) :=
  fun (A : Type) (C : Comparable A) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := equality.reflection |}).

End Binary. (* Tree.Binary *)

Abbreviation Binary := Binary.T.

(* A search tree is a [Tree.Binary] whose elements stand in order: at every
 * node the left subtree holds what is below the node's element, and the
 * right subtree what is above it. The module adds no type: it holds that
 * rule as a proposition, and the operations that rely on it.
 *)
Module Bst. (* Tree.Bst *)

(* A node speaks of its whole subtrees, through [Tree.Binary.All], and not
 * of its two children alone: a child below its parent may still have a
 * descendant above it.
 *)
(* Tree.Bst.Ordered *)
(* [forall {A : Type}, (A -> A -> Prop) -> Tree.Binary A -> Prop] *)
Fixpoint Ordered {A : Type} (lt : A -> A -> Prop) (t : Tree.Binary A) : Prop :=
  match t with
  | Tree.Binary.Leaf       => Verum
  | Tree.Binary.Node l a r =>
      Tree.Binary.All (fun (b : A) . lt b a) l
      /\ Tree.Binary.All (fun (b : A) . lt a b) r
      /\ Ordered lt l
      /\ Ordered lt r
  end.

Module test. (* Tree.Bst.test *)

(* The test that a tree is ordered by [compare], answered as a [Bool]: at every
 * node each element of the left subtree compares [Less] with the node's, and
 * the node's compares [Less] with each element of the right subtree.
 *)
(* Tree.Bst.test.ordered *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Tree.Binary A -> Bool] *)
Fixpoint ordered {A : Type} (compare : A -> A -> Comparison) (t : Tree.Binary A) : Bool :=
  match t with
  | Tree.Binary.Leaf       => true
  | Tree.Binary.Node l a r =>
      Bool.and
        (Tree.Binary.all
          (fun (b : A) .
            match compare b a with
            | Comparison.Less    => true
            | Comparison.Equal   => false
            | Comparison.Greater => false
            end)
          l)
        (Bool.and
          (Tree.Binary.all
            (fun (b : A) .
              match compare a b with
              | Comparison.Less    => true
              | Comparison.Equal   => false
              | Comparison.Greater => false
              end)
            r)
          (Bool.and (ordered compare l) (ordered compare r)))
  end.

(* [compare a b] picks one subtree at each node, so the search follows one path
 * and never reads the other subtree. Its answer is the tree's membership
 * only where the tree is [Ordered].
 *)
(* Tree.Bst.test.member *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Tree.Binary A -> Bool] *)
Fixpoint member {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Tree.Binary A) : Bool :=
  match t with
  | Tree.Binary.Leaf       => false
  | Tree.Binary.Node l b r =>
      match compare a b with
      | Comparison.Less    => member compare a l
      | Comparison.Equal   => true
      | Comparison.Greater => member compare a r
      end
  end.

End test. (* Tree.Bst.test *)

(* [insert] walks the path [test.member] walks and puts [a] at the leaf it
 * ends on. An element the tree already holds is not added again, so the
 * tree holds each element once.
 *)
(* Tree.Bst.insert *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Tree.Binary A -> Tree.Binary A] *)
Fixpoint insert {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Tree.Binary A)
  : Tree.Binary A :=
  match t with
  | Tree.Binary.Leaf       => Tree.Binary.Node Tree.Binary.Leaf a Tree.Binary.Leaf
  | Tree.Binary.Node l b r =>
      match compare a b with
      | Comparison.Less    => Tree.Binary.Node (insert compare a l) b r
      | Comparison.Equal   => Tree.Binary.Node l b r
      | Comparison.Greater => Tree.Binary.Node l b (insert compare a r)
      end
  end.

Local Open Scope principia_product_scope.

Module pop. (* Tree.Bst.pop *)

(* The smallest element of an ordered tree is its leftmost one.
 * [pop.minimum] answers with it and with the tree that is left, and with
 * [None] on a leaf.
 *)
(* Tree.Bst.pop.minimum *)
(* [forall {A : Type}, Tree.Binary A -> Option (A * Tree.Binary A)] *)
Fixpoint minimum {A : Type} (t : Tree.Binary A) : Option (A * Tree.Binary A) :=
  match t with
  | Tree.Binary.Leaf       => None
  | Tree.Binary.Node l a r =>
      match minimum l with
      | None         => Some (a, r)
      | Some (m, l') => Some (m, Tree.Binary.Node l' a r)
      end
  end.

End pop. (* Tree.Bst.pop *)

(* One tree out of two, for an [l] that lies wholly below [r]: the smallest
 * element of [r] becomes the root, the one element that may stand between
 * the two.
 *)
(* Tree.Bst.join *)
(* [forall {A : Type}, Tree.Binary A -> Tree.Binary A -> Tree.Binary A] *)
Definition join := fun {A : Type} (l : Tree.Binary A) (r : Tree.Binary A) .
  match pop.minimum r with
  | None         => l
  | Some (m, r') => Tree.Binary.Node l m r'
  end.

(* [remove] walks the path [test.member] walks. Where it finds [a], the node
 * goes and its two subtrees are joined.
 *)
(* Tree.Bst.remove *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Tree.Binary A -> Tree.Binary A] *)
Fixpoint remove {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Tree.Binary A)
  : Tree.Binary A :=
  match t with
  | Tree.Binary.Leaf       => Tree.Binary.Leaf
  | Tree.Binary.Node l b r =>
      match compare a b with
      | Comparison.Less    => Tree.Binary.Node (remove compare a l) b r
      | Comparison.Equal   => join l r
      | Comparison.Greater => Tree.Binary.Node l b (remove compare a r)
      end
  end.

Module order. (* Tree.Bst.order *)

(* Tree.Bst.order.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (t : Tree.Binary A), Assert (test.ordered compare t) <-> Ordered lt t.
Proof.
  intros A compare lt C t.
  (* The test at each node answers [true] exactly for [Less], which is [lt]. *)
  lemma equal
    : forall (x : &A) (y : &A),
        Assert
          (match &compare x y with
            | Comparison.Less    => true
            | Comparison.Equal   => false
            | Comparison.Greater => false
            end)
        <-> &lt x y.
  {
    intros x y.
    match (&compare &x &y) with | | | end |- c.
    - simpl in |- *.
      divide et impera.
      + intro v.
        ipso (modus aequans (Ordered.comparison.strict.specification &x &y), &c).
      + intro h.
        ipso I.
    - simpl in |- *.
      divide et impera.
      + intro f.
        ex &f quodlibet.
      + intro h.
        modus aequans (Ordered.comparison.equality.specification &x &y), &c |- e.
        leibniz &e in &h.
        ex (Ordered.order.strict.irreflexivity &y &h) quodlibet.
    - simpl in |- *.
      divide et impera.
      + intro f.
        ex &f quodlibet.
      + intro h.
        modus aequans
          (Ordered.comparison.strict.transposition.specification &x &y), &c |- yx.
        ex (Order.Partial.Strict.asymmetry &x &y &h &yx) quodlibet.
  }
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    ipso (Biconditional.reflexivity _).
  - simpl in |- *.
    divide et impera.
    + intro h.
      modus aequans (Assert.conjunction _ _), &h |- h1.
      match &h1 with | hb h2 end.
      modus aequans (Assert.conjunction _ _), &h2 |- h3.
      match &h3 with | ha h4 end.
      modus aequans (Assert.conjunction _ _), &h4 |- h5.
      match &h5 with | ol or end.
      modus aequans (Tree.Binary.quantification.all.reflection _ &l), &hb |- bl.
      modus aequans (Tree.Binary.quantification.all.reflection _ &r), &ha |- ar.
      ipso
        (conjoin
          (Tree.Binary.quantification.all.monotonicity
            (fun (x : &A) . Biconditional.forward.elimination (&equal x &a)) &bl),
          (conjoin
            (Tree.Binary.quantification.all.monotonicity
              (fun (x : &A) . Biconditional.forward.elimination (&equal &a x)) &ar),
            (conjoin (modus aequans &IHl, &ol), (modus aequans &IHr, &or)))).
    + intro h.
      match &h with | bl h2 end.
      match &h2 with | ar h3 end.
      match &h3 with | ol or end.
      let proof bl'
        := Tree.Binary.quantification.all.monotonicity
            (fun (x : &A) . Biconditional.backward.elimination (&equal x &a)) &bl.
      let proof ar'
        := Tree.Binary.quantification.all.monotonicity
            (fun (x : &A) . Biconditional.backward.elimination (&equal &a x)) &ar.
      modus aequans (Tree.Binary.quantification.all.reflection _ &l), &bl' |- hb.
      modus aequans (Tree.Binary.quantification.all.reflection _ &r), &ar' |- ha.
      modus aequans &IHl, &ol |- il.
      modus aequans &IHr, &or |- ir.
      modus aequans (Assert.conjunction _ _), (conjoin &il, &ir) |- h5.
      modus aequans (Assert.conjunction _ _), (conjoin &ha, &h5) |- h4.
      ipso (modus aequans (Assert.conjunction _ _), (conjoin &hb, &h4)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Bst.order.reflection) :: known ().

(* An ordered tree lists its elements in increasing order. *)
(* Tree.Bst.order.sortedness *)
Theorem sortedness
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (t : Tree.Binary A),
        Ordered lt t -> List.Sorted (Ordered.less_than compare) (Tree.Binary.convert.into.list t).
Proof.
  intros A compare lt C t.
  lemma transitive
    : forall (a : &A) (b : &A) (c : &A),
        Ordered.less_than &compare a b = true -> Ordered.less_than &compare b c = true ->
        Ordered.less_than &compare a c = true.
  {
    intros a b c ab bc.
    modus aequans (Ordered.order.strict.reflection &a &b), &ab |- ab'.
    modus aequans (Ordered.order.strict.reflection &b &c), &bc |- bc'.
    ipso
      (modus aequans
        (Ordered.order.strict.reflection &a &c), (Ordered.transitivity &a &b &c &ab' &bc')).
  }
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    ipso I.
  - intro o.
    let proof o0 := simpl &o.
    match &o0 with | al rest end.
    match &rest with | ar rest' end.
    match &rest' with | ol or end.
    modus aequans (Tree.Binary.conversion.all _ _), &al |- al'.
    modus aequans (Tree.Binary.conversion.all _ _), &ar |- ar'.
    lemma below
      : List.All
          (fun (x : &A) . Ordered.less_than &compare x &a = true) (Tree.Binary.convert.into.list &l).
    {
      ipso
        (List.quantification.all.monotonicity
          (fun (x : &A) (h : &lt x &a) . modus aequans (Ordered.order.strict.reflection x &a), h)
          &al').
    }
    lemma above
      : List.All
          (fun (x : &A) . Ordered.less_than &compare &a x = true) (Tree.Binary.convert.into.list &r).
    {
      ipso
        (List.quantification.all.monotonicity
          (fun (x : &A) (h : &lt &a x) . modus aequans (Ordered.order.strict.reflection &a x), h)
          &ar').
    }
    simpl in |- *.
    ipso
      (List.sortedness.concatenation
        (Ordered.less_than &compare) &transitive (Tree.Binary.convert.into.list &l) &a
        (Tree.Binary.convert.into.list &r) (&IHl &ol) (&IHr &or) &below &above).
Qed.

End order. (* Tree.Bst.order *)

Module search. (* Tree.Bst.search *)

(* Tree.Bst.search.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Tree.Binary A),
        Ordered lt t -> (test.member compare a t = true <-> Tree.Binary.Contains a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro f.
      ex &f quodlibet.
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    modus ponens &IHl, &lower |- left.
    modus ponens &IHr, &upper |- right.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    (* [a] is below [b]: it is in the left subtree or nowhere. *)
    + modus aequans (Ordered.comparison.strict.specification &a &b), &c |- ab.
      divide et impera.
      * intro e.
        modus aequans &left, &e |- m.
        ipso (disjoin &m, _).
      * intro h.
        match &h with | m | h' end.
        -- ipso (modus aequans &left, &m).
        -- match &h' with | e | m end.
          ++ leibniz &e in &ab.
              ex (Ordered.order.strict.irreflexivity &b &ab) quodlibet.
          ++ modus aequans
                (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt &b x) &r),
                &above
                |- each.
              let proof ba : &lt &b &a := &each &a &m.
              ex (Order.Partial.Strict.asymmetry &a &b &ab &ba) quodlibet.
    (* [a] is [b]: it is found at this node. *)
    + modus aequans (Ordered.comparison.equality.specification &a &b), &c |- e.
      divide et impera.
      * intro h.
        ipso (disjoin _, (disjoin &e, _)).
      * intro h.
        quod idem est.
    (* [a] is above [b]: it is in the right subtree or nowhere. *)
    + modus aequans
        (Ordered.comparison.strict.transposition.specification &a &b), &c |- ba.
      divide et impera.
      * intro e.
        modus aequans &right, &e |- m.
        ipso (disjoin _, (disjoin _, &m)).
      * intro h.
        match &h with | m | h' end.
        -- modus aequans
            (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt x &b) &l),
            &below
            |- each.
          let proof ab : &lt &a &b := &each &a &m.
          ex (Order.Partial.Strict.asymmetry &a &b &ab &ba) quodlibet.
        -- match &h' with | e | m end.
          ++ leibniz &e in &ba.
              ex (Ordered.order.strict.irreflexivity &b &ba) quodlibet.
          ++ ipso (modus aequans &right, &m).
Qed.

End search. (* Tree.Bst.search *)

Module insertion. (* Tree.Bst.insertion *)

(* A predicate holds of every element after [insert] exactly when it holds
 * of the new element and of every element before.
 *)
(* Tree.Bst.insertion.all *)
Theorem all
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (P : A -> Prop) (a : A) (t : Tree.Binary A),
        Tree.Binary.All P (insert compare a t) <-> P a /\ Tree.Binary.All P t.
Proof.
  intros A compare lt C P a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | v h' end.
      match &h' with | pa v' end.
      ipso (conjoin &pa, I).
    + intro h.
      match &h with | pa v end.
      ipso (conjoin I, (conjoin &pa, I)).
  - simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | inserted rest end.
        modus aequans &IHl, &inserted |- both.
        match &both with | pa pl end.
        ipso (conjoin &pa, (conjoin &pl, &rest)).
      * intro h.
        match &h with | pa h' end.
        match &h' with | pl rest end.
        modus aequans &IHl, (conjoin &pa, &pl) |- inserted.
        ipso (conjoin &inserted, &rest).
    (* [a] is [b], already in the tree: [P a] is [P b]. *)
    + modus aequans (Ordered.comparison.equality.specification &a &b), &c |- e.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | pl h' end.
        match &h' with | pb pr end.
        lemma pa : &P &a.
        {
          leibniz &e in |- *.
          ipso &pb.
        }
        ipso (conjoin &pa, (conjoin &pl, (conjoin &pb, &pr))).
      * intro h.
        match &h with | pa rest end.
        ipso &rest.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | pl h' end.
        match &h' with | pb inserted end.
        modus aequans &IHr, &inserted |- both.
        match &both with | pa pr end.
        ipso (conjoin &pa, (conjoin &pl, (conjoin &pb, &pr))).
      * intro h.
        match &h with | pa h1 end.
        match &h1 with | pl h2 end.
        match &h2 with | pb pr end.
        modus aequans &IHr, (conjoin &pa, &pr) |- inserted.
        ipso (conjoin &pl, (conjoin &pb, &inserted)).
Qed.

(* This law asks for no ordered tree: [insert] adds [a] and loses nothing
 * on any tree.
 *)
(* Tree.Bst.insertion.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (b : A) (t : Tree.Binary A),
        Tree.Binary.Contains b (insert compare a t) <-> b = a \/ Tree.Binary.Contains b t.
Proof.
  intros A compare lt C a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) end per Tree.Binary.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | f | h' end.
      * ex &f quodlibet.
      * match &h' with | e | f end.
        -- ipso (disjoin &e, _).
        -- ex &f quodlibet.
    + intro h.
      match &h with | e | f end.
      * ipso (disjoin _, (disjoin &e, _)).
      * ex &f quodlibet.
  - simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | rest end.
        -- modus aequans &IHl, &m |- found.
          match &found with | e | m' end.
          ++ ipso (disjoin &e, _).
          ++ ipso (disjoin _, (disjoin &m', _)).
        -- ipso (disjoin _, (disjoin _, &rest)).
      * intro h.
        match &h with | e | h' end.
        -- modus aequans &IHl, (disjoin &e, _) |- m.
          ipso (disjoin &m, _).
        -- match &h' with | m | rest end.
          ++ modus aequans &IHl, (disjoin _, &m) |- m'.
              ipso (disjoin &m', _).
          ++ ipso (disjoin _, &rest).
    (* [a] is [c], already in the tree: [b = a] is [b = c]. *)
    + modus aequans (Ordered.comparison.equality.specification &a &c), &k |- ac.
      simpl in |- *.
      divide et impera.
      * intro h.
        ipso (disjoin _, &h).
      * intro h.
        match &h with | e | present end.
        -- trans &e, &ac |- bc.
          ipso (disjoin _, (disjoin &bc, _)).
        -- ipso &present.
    + simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        -- ipso (disjoin _, (disjoin &m, _)).
        -- match &h' with | e | m end.
          ++ ipso (disjoin _, (disjoin _, (disjoin &e, _))).
          ++ modus aequans &IHr, &m |- found.
              match &found with | e | m' end.
              ** ipso (disjoin &e, _).
              ** ipso (disjoin _, (disjoin _, (disjoin _, &m'))).
      * intro h.
        match &h with | e | h1 end.
        -- modus aequans &IHr, (disjoin &e, _) |- m.
          ipso (disjoin _, (disjoin _, &m)).
        -- match &h1 with | m | h2 end.
          ++ ipso (disjoin &m, _).
          ++ match &h2 with | e | m end.
              ** ipso (disjoin _, (disjoin &e, _)).
              ** modus aequans &IHr, (disjoin _, &m) |- m'.
                ipso (disjoin _, (disjoin _, &m')).
Qed.

(* Tree.Bst.insertion.preservation *)
Theorem preservation
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Tree.Binary A), Ordered lt t -> Ordered lt (insert compare a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    ipso (conjoin I, (conjoin I, (conjoin I, I))).
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    (* [a] goes into the left subtree, and is below [b] as all of it is. *)
    + modus aequans (Ordered.comparison.strict.specification &a &b), &c |- ab.
      simpl in |- *.
      let proof spec
        : Tree.Binary.All (fun (x : &A) . &lt x &b) (insert &compare &a &l)
          <-> &lt &a &b /\ Tree.Binary.All (fun (x : &A) . &lt x &b) &l
        := insertion.all &C (fun (x : &A) . &lt x &b) &a &l.
      modus aequans &spec, (conjoin &ab, &below) |- inserted.
      modus ponens &IHl, &lower |- kept.
      ipso (conjoin &inserted, (conjoin &above, (conjoin &kept, &upper))).
    + simpl in |- *.
      ipso (conjoin &below, (conjoin &above, (conjoin &lower, &upper))).
    (* [a] goes into the right subtree, and is above [b] as all of it is. *)
    + modus aequans
        (Ordered.comparison.strict.transposition.specification &a &b), &c |- ba.
      simpl in |- *.
      let proof spec
        : Tree.Binary.All (fun (x : &A) . &lt &b x) (insert &compare &a &r)
          <-> &lt &b &a /\ Tree.Binary.All (fun (x : &A) . &lt &b x) &r
        := insertion.all &C (fun (x : &A) . &lt &b x) &a &r.
      modus aequans &spec, (conjoin &ba, &above) |- inserted.
      modus ponens &IHr, &upper |- kept.
      ipso (conjoin &below, (conjoin &inserted, (conjoin &lower, &kept))).
Qed.

End insertion. (* Tree.Bst.insertion *)

Module popping. (* Tree.Bst.popping *)

Module minimum. (* Tree.Bst.popping.minimum *)

Module absence. (* Tree.Bst.popping.minimum.absence *)

(* Tree.Bst.popping.minimum.absence.specification *)
Theorem specification
  : forall {A : Type} (t : Tree.Binary A), pop.minimum t = None <-> t = Tree.Binary.Leaf.
Proof.
  intros A t.
  divide et impera.
  - match &t with | Leaf | Node l a r end.
    + intro e.
      quod idem est.
    + simpl in |- *.
      match (pop.minimum &l) with | None | Some p end |- found.
      * intro e.
        ex &e quodlibet.
      * match &p with | m l' end.
        intro e.
        ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End absence. (* Tree.Bst.popping.minimum.absence *)

(* This law asks for no ordered tree: on any tree, the element taken out
 * and the tree that is left hold what the tree held.
 *)
(* Tree.Bst.popping.minimum.membership *)
Theorem membership
  : forall {A : Type} (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
      pop.minimum t = Some (m, rest) ->
      forall (b : A), Tree.Binary.Contains b t <-> b = m \/ Tree.Binary.Contains b rest.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - intros m rest e b.
    ex &e quodlibet.
  - intros m rest.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intros e b.
      modus aequans (popping.minimum.absence.specification &l), &found |- empty.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | am rr end.
      leibniz &empty in |- *.
      leibniz <- &am, <- &rr in |- *.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | f | h' end.
        -- ex &f quodlibet.
        -- ipso &h'.
      * intro h.
        ipso (disjoin _, &h).
    + match &p with | m' l' end.
      intros e b.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | mm nr end.
      leibniz <- &mm, <- &nr in |- *.
      simpl in |- *.
      let proof spec := &IHl &m' &l' (refl (Some (&m', &l'))) &b.
      divide et impera.
      * intro h.
        match &h with | inside | others end.
        -- modus aequans &spec, &inside |- d.
          match &d with | least | kept end.
          ++ ipso (disjoin &least, _).
          ++ ipso (disjoin _, (disjoin &kept, _)).
        -- ipso (disjoin _, (disjoin _, &others)).
      * intro h.
        match &h with | least | h' end.
        -- modus aequans &spec, (disjoin &least, _) |- inside.
          ipso (disjoin &inside, _).
        -- match &h' with | kept | others end.
          ++ modus aequans &spec, (disjoin _, &kept) |- inside.
              ipso (disjoin &inside, _).
          ++ ipso (disjoin _, &others).
Qed.

(* Transitivity is the one property of [lt] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Bst.popping.minimum.minimality *)
Theorem minimality
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
        Ordered lt t -> pop.minimum t = Some (m, rest) ->
        Tree.Binary.All (fun (b : A) . lt m b) rest.
Proof.
  intros A lt transitive t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - intros m rest o e.
    ex &e quodlibet.
  - intros m rest o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | am rr end.
      leibniz <- &am, <- &rr in |- *.
      ipso &above.
    (* The element taken out is in the left subtree, so it is below [a],
     * and through [a] below all of the right subtree.
     *)
    + match &p with | m' l' end.
      intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | mm nr end.
      leibniz <- &mm, <- &nr in |- *.
      simpl in |- *.
      let proof smaller := &IHl &m' &l' &lower (refl (Some (&m', &l'))).
      lemma inside : Tree.Binary.Contains &m' &l.
      {
        modus aequans
          (popping.minimum.membership &l &m' &l' &found &m'), (disjoin (refl &m'), _)
          |- member.
        ipso &member.
      }
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (b : &A) . &lt b &a) &l), &below
        |- each.
      let proof ma : &lt &m' &a := &each &m' &inside.
      lemma beyond : Tree.Binary.All (fun (b : &A) . &lt &m' b) &r.
      {
        ipso
          (Tree.Binary.quantification.all.monotonicity
            (fun (b : &A) (ab : &lt &a b) . &transitive &m' &a b &ma ab) &above).
      }
      ipso (conjoin &smaller, (conjoin &ma, &beyond)).
Qed.

(* Tree.Bst.popping.minimum.preservation *)
Theorem preservation
  : forall {A : Type} {lt : A -> A -> Prop} (t : Tree.Binary A) (m : A) (rest : Tree.Binary A),
      Ordered lt t -> pop.minimum t = Some (m, rest) -> Ordered lt rest.
Proof.
  intros A lt t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction.
  - intros m rest o e.
    ex &e quodlibet.
  - intros m rest o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | am rr end.
      leibniz <- &rr in |- *.
      ipso &upper.
    (* What is left of the left subtree was in it, so it is still below [a]. *)
    + match &p with | m' l' end.
      intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | mm nr end.
      leibniz <- &nr in |- *.
      simpl in |- *.
      let proof kept := &IHl &m' &l' &lower (refl (Some (&m', &l'))).
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (b : &A) . &lt b &a) &l), &below
        |- each.
      lemma every : forall (x : &A), Tree.Binary.Contains x &l' -> &lt x &a.
      {
        intros x member.
        modus aequans (popping.minimum.membership &l &m' &l' &found &x), (disjoin _, &member) |- inside.
        ipso (&each &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (b : &A) . &lt b &a) &l'
          <-> (forall (x : &A), Tree.Binary.Contains x &l' -> &lt x &a)
        := Tree.Binary.quantification.all.specification (fun (b : &A) . &lt b &a) &l'.
      modus aequans &after, &every |- smaller.
      ipso (conjoin &smaller, (conjoin &above, (conjoin &kept, &upper))).
Qed.

End minimum. (* Tree.Bst.popping.minimum *)

End popping. (* Tree.Bst.popping *)

Module joining. (* Tree.Bst.joining *)

(* Tree.Bst.joining.membership *)
Theorem membership
  : forall {A : Type} (l : Tree.Binary A) (r : Tree.Binary A) (b : A),
      Tree.Binary.Contains b (join l r) <-> Tree.Binary.Contains b l \/ Tree.Binary.Contains b r.
Proof.
  intros A l r b.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - modus aequans (popping.minimum.absence.specification &r), &found |- empty.
    leibniz &empty in |- *.
    simpl in |- *.
    divide et impera.
    + intro h.
      ipso (disjoin &h, _).
    + intro h.
      match &h with | m | f end.
      * ipso &m.
      * ex &f quodlibet.
  - match &p with | m r' end.
    simpl in |- *.
    let proof spec := popping.minimum.membership &r &m &r' &found &b.
    divide et impera.
    + intro h.
      match &h with | inside | rest end.
      * ipso (disjoin &inside, _).
      * ipso (disjoin _, (modus aequans &spec, &rest)).
    + intro h.
      match &h with | inside | beyond end.
      * ipso (disjoin &inside, _).
      * modus aequans &spec, &beyond |- rest.
        ipso (disjoin _, &rest).
Qed.

(* [b] stands between the two trees: every element of [l] is below it, and
 * every element of [r] above it.
 *)
(* Tree.Bst.joining.preservation *)
Theorem preservation
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (b : A) (l : Tree.Binary A) (r : Tree.Binary A),
        Tree.Binary.All (fun (x : A) . lt x b) l ->
        Tree.Binary.All (fun (x : A) . lt b x) r ->
        Ordered lt l -> Ordered lt r -> Ordered lt (join l r).
Proof.
  intros A lt transitive b l r below above lower upper.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - ipso &lower.
  - match &p with | m r' end.
    simpl in |- *.
    lemma inside : Tree.Binary.Contains &m &r.
    {
      modus aequans
        (popping.minimum.membership &r &m &r' &found &m), (disjoin (refl &m), _)
        |- member.
      ipso &member.
    }
    modus aequans
      (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt &b x) &r), &above
      |- each.
    let proof bm : &lt &b &m := &each &m &inside.
    lemma smaller : Tree.Binary.All (fun (x : &A) . &lt x &m) &l.
    {
      ipso
        (Tree.Binary.quantification.all.monotonicity
          (fun (x : &A) (xb : &lt x &b) . &transitive x &b &m xb &bm) &below).
    }
    let proof larger := popping.minimum.minimality &transitive &r &m &r' &upper &found.
    let proof kept := popping.minimum.preservation &r &m &r' &upper &found.
    ipso (conjoin &smaller, (conjoin &larger, (conjoin &lower, &kept))).
Qed.

End joining. (* Tree.Bst.joining *)

Module removal. (* Tree.Bst.removal *)

(* Tree.Bst.removal.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (b : A) (t : Tree.Binary A),
        Ordered lt t ->
        (Tree.Binary.Contains b (remove compare a t) <-> Tree.Binary.Contains b t /\ ~ (b = a)).
Proof.
  intros A compare lt C a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro f.
      ex &f quodlibet.
    + intro h.
      match &h with | f differs end.
      ex &f quodlibet.
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    modus ponens &IHl, &lower |- left.
    modus ponens &IHr, &upper |- right.
    modus aequans
      (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt x &c) &l), &below
      |- under.
    modus aequans
      (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt &c x) &r), &above
      |- over.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    (* [a] is below [c]: it is removed from the left subtree. *)
    + modus aequans (Ordered.comparison.strict.specification &a &c), &k |- ac.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        -- modus aequans &left, &m |- both.
          match &both with | inside differs end.
          ipso (conjoin (disjoin &inside, _), &differs).
        -- match &h' with | e | m end.
          ++ lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                leibniz <- &ba in &ac.
                leibniz &e in &ac.
                ex (Ordered.order.strict.irreflexivity &c &ac) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &e, _)), &differs).
          ++ lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                let proof cb : &lt &c &b := &over &b &m.
                leibniz &ba in &cb.
                ex (Order.Partial.Strict.asymmetry &a &c &ac &cb) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin _, &m)), &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        -- modus aequans &left, (conjoin &m, &differs) |- kept.
          ipso (disjoin &kept, _).
        -- ipso (disjoin _, &rest).
    (* [a] is [c]: the node goes, and its two subtrees are joined. *)
    + modus aequans (Ordered.comparison.equality.specification &a &c), &k |- ac.
      let proof joined := joining.membership &l &r &b.
      divide et impera.
      * intro h.
        modus aequans &joined, &h |- either.
        match &either with | m | m end.
        -- lemma differs : ~ (&b = &a).
          {
            simpl (~ _) in |- *.
            intro ba.
            let proof bc : &lt &b &c := &under &b &m.
            leibniz &ba in &bc.
            leibniz &ac in &bc.
            ex (Ordered.order.strict.irreflexivity &c &bc) quodlibet.
          }
          ipso (conjoin (disjoin &m, _), &differs).
        -- lemma differs : ~ (&b = &a).
          {
            simpl (~ _) in |- *.
            intro ba.
            let proof cb : &lt &c &b := &over &b &m.
            leibniz &ba in &cb.
            leibniz &ac in &cb.
            ex (Ordered.order.strict.irreflexivity &c &cb) quodlibet.
          }
          ipso (conjoin (disjoin _, (disjoin _, &m)), &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        -- ipso (modus aequans &joined, (disjoin &m, _)).
        -- match &rest with | e | m end.
          ++ trans &e, (symm &ac) |- ba.
              ex (&differs &ba) quodlibet.
          ++ ipso (modus aequans &joined, (disjoin _, &m)).
    (* [a] is above [c]: it is removed from the right subtree. *)
    + modus aequans
        (Ordered.comparison.strict.transposition.specification &a &c), &k |- ca.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | m | h' end.
        -- lemma differs : ~ (&b = &a).
          {
            simpl (~ _) in |- *.
            intro ba.
            let proof bc : &lt &b &c := &under &b &m.
            leibniz &ba in &bc.
            ex (Order.Partial.Strict.asymmetry &a &c &bc &ca) quodlibet.
          }
          ipso (conjoin (disjoin &m, _), &differs).
        -- match &h' with | e | m end.
          ++ lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                leibniz <- &ba in &ca.
                leibniz &e in &ca.
                ex (Ordered.order.strict.irreflexivity &c &ca) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &e, _)), &differs).
          ++ modus aequans &right, &m |- both.
              match &both with | inside differs end.
              ipso (conjoin (disjoin _, (disjoin _, &inside)), &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        -- ipso (disjoin &m, _).
        -- match &rest with | e | m end.
          ++ ipso (disjoin _, (disjoin &e, _)).
          ++ modus aequans &right, (conjoin &m, &differs) |- kept.
              ipso (disjoin _, (disjoin _, &kept)).
Qed.

(* Tree.Bst.removal.preservation *)
Theorem preservation
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Tree.Binary A), Ordered lt t -> Ordered lt (remove compare a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) end per Tree.Binary.induction.
  - intro o.
    simpl in |- *.
    ipso I.
  - intro o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    (* What is left of the left subtree was in it, so it is still below [c]. *)
    + simpl in |- *.
      modus ponens &IHl, &lower |- kept.
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt x &c) &l), &below
        |- under.
      lemma every : forall (x : &A), Tree.Binary.Contains x (remove &compare &a &l) -> &lt x &c.
      {
        intros x member.
        modus aequans (removal.membership &C &a &x &l &lower), &member |- both.
        match &both with | inside differs end.
        ipso (&under &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (x : &A) . &lt x &c) (remove &compare &a &l)
          <-> (forall (x : &A), Tree.Binary.Contains x (remove &compare &a &l) -> &lt x &c)
        := Tree.Binary.quantification.all.specification
          (fun (x : &A) . &lt x &c) (remove &compare &a &l).
      modus aequans &after, &every |- smaller.
      ipso (conjoin &smaller, (conjoin &above, (conjoin &kept, &upper))).
    + ipso
        (joining.preservation
          (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
          &c &l &r &below &above &lower &upper).
    (* What is left of the right subtree was in it, so it is still above [c]. *)
    + simpl in |- *.
      modus ponens &IHr, &upper |- kept.
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt &c x) &r), &above
        |- over.
      lemma every : forall (x : &A), Tree.Binary.Contains x (remove &compare &a &r) -> &lt &c x.
      {
        intros x member.
        modus aequans (removal.membership &C &a &x &r &upper), &member |- both.
        match &both with | inside differs end.
        ipso (&over &x &inside).
      }
      let proof after
        : Tree.Binary.All (fun (x : &A) . &lt &c x) (remove &compare &a &r)
          <-> (forall (x : &A), Tree.Binary.Contains x (remove &compare &a &r) -> &lt &c x)
        := Tree.Binary.quantification.all.specification
          (fun (x : &A) . &lt &c x) (remove &compare &a &r).
      modus aequans &after, &every |- larger.
      ipso (conjoin &below, (conjoin &larger, (conjoin &lower, &kept))).
Qed.

End removal. (* Tree.Bst.removal *)

End Bst. (* Tree.Bst *)

(* An AVL tree is a binary tree that stores at each node the height of the
 * subtree there, and keeps the heights of every node's two subtrees within
 * one of each other, so that a path from the root is short.
 *)
Module Avl. (* Tree.Avl *)

(* A node holds its left subtree, its element, its right subtree, and last
 * the height of the subtree it roots.
 *)
(* Tree.Avl.T *)
Inductive T (A : Type) : Type :=
  | Leaf : T A
  | Node : T A -> A -> T A -> Nat0.Fast -> T A.

Arguments Leaf {A}.
Arguments Node {A} l a r h.

Abbreviation Avl := T.

Local Open Scope principia_nat0_fast_scope.

(* The eliminator that [match ... per] takes, written out. Each hypothesis
 * stands right after the subtree it is about.
 *)
(* Tree.Avl.induction *)
Definition induction
  : forall (A : Type) (P : Avl A -> Prop),
      P Leaf ->
      (forall (l : Avl A), P l ->
        forall (a : A) (r : Avl A), P r -> forall (h : Nat0.Fast), P (Node l a r h)) ->
      (forall (t : Avl A), P t)
  := fun (A : Type) (P : Avl A -> Prop) (base : P Leaf)
      (step : forall (l : Avl A), P l ->
        forall (a : A) (r : Avl A), P r -> forall (h : Nat0.Fast), P (Node l a r h)) .
      fix go (t : Avl A) : P t :=
        match t with
        | Leaf         => base
        | Node l a r h => step l (go l) a r (go r) h
        end.

(* The stored height, read in one step; a leaf has height zero. *)
(* Tree.Avl.height *)
(* [forall {A : Type}, Avl A -> Nat0.Fast] *)
Definition height := fun {A : Type} (t : Avl A) .
  match t with
  | Tree.Avl.Leaf         => Nat0.Fast.Zero
  | Tree.Avl.Node _ _ _ h => h
  end.

(* A node over [l] and [r] whose stored height is one above the higher of
 * the two.
 *)
(* Tree.Avl.node *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition node := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  Tree.Avl.Node l a r (++ (Nat0.Fast.max (height l) (height r))).

Module convert. (* Tree.Avl.convert *)

Module into. (* Tree.Avl.convert.into *)

(* The same tree without its heights. *)
(* Tree.Avl.convert.into.tree *)
(* [forall {A : Type}, Avl A -> Tree.Binary A] *)
Fixpoint tree {A : Type} (t : Avl A) : Tree.Binary A :=
  match t with
  | Tree.Avl.Leaf         => Tree.Binary.Leaf
  | Tree.Avl.Node l a r _ => Tree.Binary.Node (tree l) a (tree r)
  end.

End into. (* Tree.Avl.convert.into *)

End convert. (* Tree.Avl.convert *)

(* [a] is an element of [t], read on the tree without its heights. *)
(* Tree.Avl.Contains *)
(* [forall {A : Type}, A -> Avl A -> Prop] *)
Definition Contains := fun {A : Type} (a : A) (t : Avl A) .
  Tree.Binary.Contains a (convert.into.tree t).

(* Every stored height is right: at each node, one above the higher of the
 * heights its two subtrees store. A tree built by hand may store any number,
 * so this is a proposition about a tree, not a property of the type; with
 * it, the stored height is the height of [convert.into.tree], by
 * [measurement.specification].
 *)
(* Tree.Avl.Measured *)
(* [forall {A : Type}, Avl A -> Prop] *)
Fixpoint Measured {A : Type} (t : Avl A) : Prop :=
  match t with
  | Tree.Avl.Leaf         => Verum
  | Tree.Avl.Node l _ r h => h = ++ (Nat0.Fast.max (height l) (height r)) /\ Measured l /\ Measured r
  end.

(* At each node the heights of the two subtrees are equal or one apart. Each
 * case is an equation, so that a proof meets no inequality.
 *)
(* Tree.Avl.Balanced *)
(* [forall {A : Type}, Avl A -> Prop] *)
Fixpoint Balanced {A : Type} (t : Avl A) : Prop :=
  match t with
  | Tree.Avl.Leaf         => Verum
  | Tree.Avl.Node l _ r _ =>
      (height l = height r \/ height l = ++ (height r) \/ height r = ++ (height l))
      /\ Balanced l
      /\ Balanced r
  end.

(* The order of a search tree, read on the tree without its heights: at
 * every node the left subtree holds what is below the node's element, and
 * the right subtree what is above it.
 *)
(* Tree.Avl.Ordered *)
(* [forall {A : Type}, (A -> A -> Prop) -> Avl A -> Prop] *)
Definition Ordered := fun {A : Type} (lt : A -> A -> Prop) (t : Avl A) .
  Tree.Bst.Ordered lt (convert.into.tree t).

Module test. (* Tree.Avl.test *)

(* The test that a tree is [Measured], answered as a [Bool]. *)
(* Tree.Avl.test.measured *)
(* [forall {A : Type}, Avl A -> Bool] *)
Fixpoint measured {A : Type} (t : Avl A) : Bool :=
  match t with
  | Tree.Avl.Leaf         => true
  | Tree.Avl.Node l _ r h =>
      Bool.and
        (Nat0.Fast.equal_to h (++ (Nat0.Fast.max (height l) (height r))))
        (Bool.and (measured l) (measured r))
  end.

(* The test that a tree is [Balanced], answered as a [Bool]. *)
(* Tree.Avl.test.balanced *)
(* [forall {A : Type}, Avl A -> Bool] *)
Fixpoint balanced {A : Type} (t : Avl A) : Bool :=
  match t with
  | Tree.Avl.Leaf         => true
  | Tree.Avl.Node l _ r _ =>
      Bool.and
        (Bool.or
          (Nat0.Fast.equal_to (height l) (height r))
          (Bool.or (Nat0.Fast.equal_to (height l) (++ (height r))) (Nat0.Fast.equal_to (height r) (++ (height l)))))
        (Bool.and (balanced l) (balanced r))
  end.

(* The test that a tree is ordered by [compare], read on the tree without its
 * heights.
 *)
(* Tree.Avl.test.ordered *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Avl A -> Bool] *)
Definition ordered := fun {A : Type} (compare : A -> A -> Comparison) (t : Avl A) .
  Tree.Bst.test.ordered compare (convert.into.tree t).

(* The three tests at once: a tree that passes is one that [insert] and
 * [remove] keep in shape.
 *)
(* Tree.Avl.test.valid *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Avl A -> Bool] *)
Definition valid := fun {A : Type} (compare : A -> A -> Comparison) (t : Avl A) .
  Bool.and (test.measured t) (Bool.and (test.balanced t) (test.ordered compare t)).

(* [compare a b] picks one subtree at each node, so the search follows one path
 * from the root down. Its answer is the tree's membership only where the
 * tree is [Ordered].
 *)
(* Tree.Avl.test.member *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Avl A -> Bool] *)
Fixpoint member {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A) : Bool :=
  match t with
  | Tree.Avl.Leaf         => false
  | Tree.Avl.Node l b r _ =>
      match compare a b with
      | Comparison.Less    => member compare a l
      | Comparison.Equal   => true
      | Comparison.Greater => member compare a r
      end
  end.

End test. (* Tree.Avl.test *)

(* The same shape and the same stored heights, and [tester] passes the two
 * elements at each node. [tester] is bound outside the [fix], so the
 * recursion carries the two trees only.
 *)
(* Tree.Avl.equal_to *)
(* [forall {A : Type}, (A -> A -> Bool) -> Avl A -> Avl A -> Bool] *)
Definition equal_to := fun {A : Type} (tester : A -> A -> Bool) .
  fix go (t : Avl A) (u : Avl A) : Bool :=
    match t, u with
    | Leaf,             Leaf             => true
    | Node l1 a1 r1 h1, Node l2 a2 r2 h2 =>
        (go l1 l2 && (tester a1 a2 && (go r1 r2 && Nat0.Fast.equal_to h1 h2)))%bool
    | _,                _                => false
    end.

Module rotate. (* Tree.Avl.rotate *)

(* A node whose left subtree stands two above its right one, rebuilt one
 * level lower on the left. Where the left subtree's own right subtree is the
 * higher, its root comes up to the top: a double rotation. Otherwise the
 * left subtree's root does: a single one.
 *)
(* Tree.Avl.rotate.right *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition right := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  match l with
  | Tree.Avl.Leaf           => node l a r
  | Tree.Avl.Node ll b lr _ =>
      match Nat0.Fast.equal_to (height lr) (++ (height ll)) with
      | true  =>
          match lr with
          | Tree.Avl.Leaf             => node l a r
          | Tree.Avl.Node lrl c lrr _ => node (node ll b lrl) c (node lrr a r)
          end
      | false => node ll b (node lr a r)
      end
  end.

(* The mirror of [rotate.right], for a right subtree two above the left. *)
(* Tree.Avl.rotate.left *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition left := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  match r with
  | Tree.Avl.Leaf           => node l a r
  | Tree.Avl.Node rl b rr _ =>
      match Nat0.Fast.equal_to (height rl) (++ (height rr)) with
      | true  =>
          match rl with
          | Tree.Avl.Leaf             => node l a r
          | Tree.Avl.Node rll c rlr _ => node (node l a rll) c (node rlr b rr)
          end
      | false => node (node l a rl) b rr
      end
  end.

End rotate. (* Tree.Avl.rotate *)

(* A node over [l] and [r] whose heights may be two apart: the higher side is
 * rotated down, and otherwise the node is built as it stands.
 *)
(* Tree.Avl.balance *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition balance := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  match Nat0.Fast.equal_to (height l) (++ (++ (height r))) with
  | true  => rotate.right l a r
  | false =>
      match Nat0.Fast.equal_to (height r) (++ (++ (height l))) with
      | true  => rotate.left l a r
      | false => node l a r
      end
  end.

(* [insert] walks the path that the comparison picks, puts [a] at the leaf
 * it ends on, and rebalances each node on the way back up. An element the
 * tree already holds is not added again.
 *)
(* Tree.Avl.insert *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Avl A -> Avl A] *)
Fixpoint insert {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A) : Avl A :=
  match t with
  | Tree.Avl.Leaf         => node Tree.Avl.Leaf a Tree.Avl.Leaf
  | Tree.Avl.Node l b r h =>
      match compare a b with
      | Comparison.Less    => balance (insert compare a l) b r
      | Comparison.Equal   => Tree.Avl.Node l b r h
      | Comparison.Greater => balance l b (insert compare a r)
      end
  end.

Module pop. (* Tree.Avl.pop *)

(* The first element in order, the leftmost one, paired with the tree that
 * is left, each node on the way back up rebalanced; [None] on a leaf. On an
 * [Ordered] tree the first element is the smallest, by
 * [popping.minimum.minimality].
 *)
(* Tree.Avl.pop.minimum *)
(* [forall {A : Type}, Avl A -> Option (Product A (Avl A))] *)
Fixpoint minimum {A : Type} (t : Avl A) : Option (Product A (Avl A)) :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l a r _ =>
      match minimum l with
      | None                             => Some (Product.introduction a r)
      | Some (Product.introduction m l') => Some (Product.introduction m (balance l' a r))
      end
  end.

End pop. (* Tree.Avl.pop *)

(* One tree out of two, for an [l] that lies wholly below [r]: the smallest
 * element of [r] becomes the root, the one element that may stand between
 * the two.
 *)
(* Tree.Avl.join *)
(* [forall {A : Type}, Avl A -> Avl A -> Avl A] *)
Definition join := fun {A : Type} (l : Avl A) (r : Avl A) .
  match pop.minimum r with
  | None                             => l
  | Some (Product.introduction m r') => balance l m r'
  end.

(* [remove] walks the path that the comparison picks. Where it finds [a],
 * the node goes and its two subtrees are joined; each node on the way back
 * up is rebalanced.
 *)
(* Tree.Avl.remove *)
(* [forall {A : Type}, (A -> A -> Comparison) -> A -> Avl A -> Avl A] *)
Fixpoint remove {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A) : Avl A :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l b r _ =>
      match compare a b with
      | Comparison.Less    => balance (remove compare a l) b r
      | Comparison.Equal   => join l r
      | Comparison.Greater => balance l b (remove compare a r)
      end
  end.

(* [map] applies [f] to every element and keeps the shape and the stored
 * heights.
 *)
(* Tree.Avl.map *)
(* [forall {A : Type} {B : Type}, (A -> B) -> Avl A -> Avl B] *)
Fixpoint map {A : Type} {B : Type} (f : A -> B) (t : Avl A) : Avl B :=
  match t with
  | Tree.Avl.Leaf         => Tree.Avl.Leaf
  | Tree.Avl.Node l a r h => Tree.Avl.Node (map f l) (f a) (map f r) h
  end.

(* The first element in order, the leftmost one; [None] on a leaf. *)
(* Tree.Avl.minimum *)
(* [forall {A : Type}, Avl A -> Option A] *)
Fixpoint minimum {A : Type} (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l a _ _ =>
      match minimum l with
      | None   => Some a
      | Some m => Some m
      end
  end.

(* The last element in order, the rightmost one; [None] on a leaf. *)
(* Tree.Avl.maximum *)
(* [forall {A : Type}, Avl A -> Option A] *)
Fixpoint maximum {A : Type} (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node _ a r _ =>
      match maximum r with
      | None   => Some a
      | Some m => Some m
      end
  end.

(* The element whose key is the greatest at or below [k], found on the one
 * path that [compare k] picks; [None] where every key is above [k].
 *)
(* Tree.Avl.floor *)
(* [forall {A : Type} {K : Type}, (K -> K -> Comparison) -> (A -> K) -> K -> Avl A -> Option A] *)
Fixpoint floor {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
  (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match compare k (key b) with
      | Comparison.Less    => floor compare key k l
      | Comparison.Equal   => Some b
      | Comparison.Greater =>
          match floor compare key k r with
          | None   => Some b
          | Some c => Some c
          end
      end
  end.

(* The element whose key is the least at or above [k], found on the one
 * path that [compare k] picks; [None] where every key is below [k].
 *)
(* Tree.Avl.ceiling *)
(* [forall {A : Type} {K : Type}, (K -> K -> Comparison) -> (A -> K) -> K -> Avl A -> Option A] *)
Fixpoint ceiling {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
  (t : Avl A) : Option A :=
  match t with
  | Tree.Avl.Leaf         => None
  | Tree.Avl.Node l b r _ =>
      match compare k (key b) with
      | Comparison.Less    =>
          match ceiling compare key k l with
          | None   => Some b
          | Some c => Some c
          end
      | Comparison.Equal   => Some b
      | Comparison.Greater => ceiling compare key k r
      end
  end.

Module link. (* Tree.Avl.link *)

(* [l], then [a], then [r], for an [l] more than one level above [r]: the
 * walk goes down the right side of [l] to a subtree no more than one level
 * above [r], puts the node over it there, and rebalances each node on the
 * way back up.
 *)
(* Tree.Avl.link.right *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Fixpoint right {A : Type} (l : Avl A) (a : A) (r : Avl A) : Avl A :=
  match Nat0.Fast.compare (++ (height r)) (height l) with
  | Comparison.Less    =>
      match l with
      | Tree.Avl.Leaf           => node l a r
      | Tree.Avl.Node ll b lr _ => Tree.Avl.balance ll b (right lr a r)
      end
  | Comparison.Equal   => node l a r
  | Comparison.Greater => node l a r
  end.

(* The mirror of [link.right], for an [r] more than one level above [l]. *)
(* Tree.Avl.link.left *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Fixpoint left {A : Type} (l : Avl A) (a : A) (r : Avl A) : Avl A :=
  match Nat0.Fast.compare (++ (height l)) (height r) with
  | Comparison.Less    =>
      match r with
      | Tree.Avl.Leaf           => node l a r
      | Tree.Avl.Node rl b rr _ => Tree.Avl.balance (left l a rl) b rr
      end
  | Comparison.Equal   => node l a r
  | Comparison.Greater => node l a r
  end.

End link. (* Tree.Avl.link *)

(* One tree of the elements of [l], then [a], then those of [r], whatever
 * the heights of [l] and [r]: the walk goes down the higher of the two
 * only, so it takes as many steps as the heights differ.
 *)
(* Tree.Avl.link *)
(* [forall {A : Type}, Avl A -> A -> Avl A -> Avl A] *)
Definition link := fun {A : Type} (l : Avl A) (a : A) (r : Avl A) .
  match Nat0.Fast.compare (height l) (height r) with
  | Comparison.Less    => link.left l a r
  | Comparison.Equal   => link.right l a r
  | Comparison.Greater => link.right l a r
  end.

(* The elements whose key is below [k], the element whose key is [k] if
 * there is one, and the elements whose key is above [k]. The walk follows
 * the one path that [compare k] picks and joins the pieces with [link] on
 * the way back up.
 *)
(* Tree.Avl.split *)
(* [forall {A : Type} {K : Type},
 *   (K -> K -> Comparison) -> (A -> K) -> K -> Avl A
 *   -> Product (Avl A) (Product (Option A) (Avl A))]
 *)
Fixpoint split {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
  (t : Avl A) : Product (Avl A) (Product (Option A) (Avl A)) :=
  match t with
  | Tree.Avl.Leaf         =>
      Product.introduction Tree.Avl.Leaf (Product.introduction None Tree.Avl.Leaf)
  | Tree.Avl.Node l b r _ =>
      match compare k (key b) with
      | Comparison.Less    =>
          match split compare key k l with
          | Product.introduction below (Product.introduction middle above) =>
              Product.introduction below (Product.introduction middle (link above b r))
          end
      | Comparison.Equal   => Product.introduction l (Product.introduction (Some b) r)
      | Comparison.Greater =>
          match split compare key k r with
          | Product.introduction below (Product.introduction middle above) =>
              Product.introduction (link l b below) (Product.introduction middle above)
          end
      end
  end.

Module construction. (* Tree.Avl.construction *)

(* Tree.Avl.construction.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (node l a r).
Proof.
  intros A l a r ml mr.
  simpl node in |- *.
  simpl in |- *.
  ipso (conjoin (refl _), (conjoin &ml, &mr)).
Qed.

End construction. (* Tree.Avl.construction *)

Module measurement. (* Tree.Avl.measurement *)

(* Tree.Avl.measurement.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A), Measured t -> height t = Tree.Binary.height (convert.into.tree t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intro m.
    quod idem est.
  - intro m.
    let proof m0 := simpl &m.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    modus ponens &IHl, &ml |- el.
    modus ponens &IHr, &mr |- er.
    simpl in |- *.
    leibniz &e, &el, &er in |- *.
    quod idem est.
Qed.

(* Tree.Avl.measurement.reflection *)
Theorem reflection
  : forall {A : Type} (t : Avl A), Assert (test.measured t) <-> Measured t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - simpl in |- *.
    ipso (Biconditional.reflexivity _).
  - simpl in |- *.
    let proof q
      := Biconditional.transitivity
          (Assert.specification (Nat0.Fast.equal_to &h (++ (Nat0.Fast.max (height &l) (height &r)))))
          (Ordered.comparison.equality.reflection
            &h (++ (Nat0.Fast.max (height &l) (height &r)))).
    divide et impera.
    + intro w.
      modus aequans (Assert.conjunction _ _), &w |- w1.
      match &w1 with | he w2 end.
      modus aequans (Assert.conjunction _ _), &w2 |- w3.
      match &w3 with | ml mr end.
      ipso
        (conjoin (modus aequans &q, &he),
          (conjoin (modus aequans &IHl, &ml), (modus aequans &IHr, &mr))).
    + intro w.
      match &w with | e w2 end.
      match &w2 with | ml mr end.
      modus aequans &q, &e |- he.
      modus aequans &IHl, &ml |- il.
      modus aequans &IHr, &mr |- ir.
      modus aequans (Assert.conjunction _ _), (conjoin &il, &ir) |- w3.
      ipso (modus aequans (Assert.conjunction _ _), (conjoin &he, &w3)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.measurement.reflection) :: known ().

End measurement. (* Tree.Avl.measurement *)

(* The laws of the rule [Balanced], under a noun of their own: [balance]
 * and [balancing] are the operation and its laws.
 *)
Module equilibrium. (* Tree.Avl.equilibrium *)

(* Tree.Avl.equilibrium.reflection *)
Theorem reflection
  : forall {A : Type} (t : Avl A), Assert (test.balanced t) <-> Balanced t.
Proof.
  intros A t.
  lemma equation
    : forall (m : Nat0.Fast) (n : Nat0.Fast), Assert (Nat0.Fast.equal_to m n) <-> m = n.
  {
    intros m n.
    ipso
      (Biconditional.transitivity
        (Assert.specification (Nat0.Fast.equal_to &m &n))
        (Ordered.comparison.equality.reflection &m &n)).
  }
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - simpl in |- *.
    ipso (Biconditional.reflexivity _).
  - simpl in |- *.
    lemma rel
      : Assert
          (Bool.or
            (Nat0.Fast.equal_to (height &l) (height &r))
            (Bool.or
              (Nat0.Fast.equal_to (height &l) (++ (height &r)))
              (Nat0.Fast.equal_to (height &r) (++ (height &l)))))
        <-> height &l = height &r
          \/ height &l = ++ (height &r)
          \/ height &r = ++ (height &l).
    {
      let proof d1
        := Assert.disjunction
            (Nat0.Fast.equal_to (height &l) (height &r))
            (Bool.or
              (Nat0.Fast.equal_to (height &l) (++ (height &r)))
              (Nat0.Fast.equal_to (height &r) (++ (height &l)))).
      let proof d2
        := Assert.disjunction
            (Nat0.Fast.equal_to (height &l) (++ (height &r)))
            (Nat0.Fast.equal_to (height &r) (++ (height &l))).
      divide et impera.
      - intro w.
        modus aequans &d1, &w |- w1.
        match &w1 with | e | w2 end.
        + ipso (disjoin (modus aequans (&equation _ _), &e), _).
        + modus aequans &d2, &w2 |- w3.
          match &w3 with | e | e end.
          * ipso (disjoin _, (disjoin (modus aequans (&equation _ _), &e), _)).
          * ipso (disjoin _, (disjoin _, (modus aequans (&equation _ _), &e))).
      - intro w.
        match &w with | e | w2 end.
        + modus aequans (&equation (height &l) (height &r)), &e |- t.
          modus aequans &d1, (disjoin &t, _) |- done.
          ipso &done.
        + match &w2 with | e | e end.
          * modus aequans (&equation (height &l) (++ (height &r))), &e |- t.
            modus aequans &d2, (disjoin &t, _) |- t'.
            modus aequans &d1, (disjoin _, &t') |- done.
            ipso &done.
          * modus aequans (&equation (height &r) (++ (height &l))), &e |- t.
            modus aequans &d2, (disjoin _, &t) |- t'.
            modus aequans &d1, (disjoin _, &t') |- done.
            ipso &done.
    }
    divide et impera.
    + intro w.
      modus aequans (Assert.conjunction _ _), &w |- w1.
      match &w1 with | hr w2 end.
      modus aequans (Assert.conjunction _ _), &w2 |- w3.
      match &w3 with | bl br end.
      ipso
        (conjoin (modus aequans &rel, &hr),
          (conjoin (modus aequans &IHl, &bl), (modus aequans &IHr, &br))).
    + intro w.
      match &w with | e w2 end.
      match &w2 with | bl br end.
      modus aequans &rel, &e |- hr.
      modus aequans &IHl, &bl |- il.
      modus aequans &IHr, &br |- ir.
      modus aequans (Assert.conjunction _ _), (conjoin &il, &ir) |- w3.
      ipso (modus aequans (Assert.conjunction _ _), (conjoin &hr, &w3)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.equilibrium.reflection) :: known ().

End equilibrium. (* Tree.Avl.equilibrium *)

Module order. (* Tree.Avl.order *)

(* Tree.Avl.order.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (t : Avl A), Assert (test.ordered compare t) <-> Ordered lt t.
Proof.
  intros A compare lt C t.
  ipso (Tree.Bst.order.reflection &C (convert.into.tree &t)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.order.reflection) :: known ().

End order. (* Tree.Avl.order *)

Module validity. (* Tree.Avl.validity *)

(* Tree.Avl.validity.reflection *)
Theorem reflection
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (t : Avl A),
        Assert (test.valid compare t) <-> Measured t /\ Balanced t /\ Ordered lt t.
Proof.
  intros A compare lt C t.
  let proof qm := measurement.reflection &t.
  let proof qb := equilibrium.reflection &t.
  let proof qo := order.reflection &C &t.
  simpl test.valid in |- *.
  divide et impera.
  - intro w.
    modus aequans (Assert.conjunction _ _), &w |- w1.
    match &w1 with | m w2 end.
    modus aequans (Assert.conjunction _ _), &w2 |- w3.
    match &w3 with | b o end.
    ipso
      (conjoin (modus aequans &qm, &m),
        (conjoin (modus aequans &qb, &b), (modus aequans &qo, &o))).
  - intro w.
    match &w with | m w2 end.
    match &w2 with | b o end.
    modus aequans &qm, &m |- am.
    modus aequans &qb, &b |- ab.
    modus aequans &qo, &o |- ao.
    modus aequans (Assert.conjunction _ _), (conjoin &ab, &ao) |- w3.
    ipso (modus aequans (Assert.conjunction _ _), (conjoin &am, &w3)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.validity.reflection) :: known ().

End validity. (* Tree.Avl.validity *)

Module search. (* Tree.Avl.search *)

(* Tree.Avl.search.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Avl A),
        Ordered lt t -> (test.member compare a t = true <-> Tree.Binary.Contains a (convert.into.tree t)).
Proof.
  intros A compare lt C a t.
  lemma same : test.member &compare &a &t = Tree.Bst.test.member &compare &a (convert.into.tree &t).
  {
    match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
    - quod idem est.
    - simpl in |- *.
      match (&compare &a &b) with | | | end |- c.
      + ipso &IHl.
      + quod idem est.
      + ipso &IHr.
  }
  intro o.
  leibniz &same in |- *.
  ipso (Tree.Bst.search.specification &C &a (convert.into.tree &t) &o).
Qed.

End search. (* Tree.Avl.search *)

(* Laws of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* Tree.Avl.incrementation_injectivity *)
Local Lemma incrementation_injectivity
  : forall (m : Nat0.Fast) (n : Nat0.Fast), ++ m = ++ n -> m = n.
Proof.
  intros m n e.
  mutatis mutandis in &e |- *.
  ipso (Nat0.incrementation.injectivity &e).
Qed.

(* Tree.Avl.incrementation_order_extensivity *)
Local Lemma incrementation_order_extensivity : forall (n : Nat0.Fast), n < ++ n.
Proof.
  intros n.
  mutatis mutandis in |- *.
  ipso (Nat0.incrementation.order.extensivity _).
Qed.

(* Tree.Avl.incrementation_order_positivity *)
Local Lemma incrementation_order_positivity : forall (n : Nat0.Fast), 0 < ++ n.
Proof.
  intros n.
  mutatis mutandis in |- *.
  ipso (Nat0.incrementation.order.positivity _).
Qed.

(* Tree.Avl.order_strict_distinction *)
Local Lemma order_strict_distinction : forall (m : Nat0.Fast) (n : Nat0.Fast), m < n -> ~ (m = n).
Proof.
  intros m n lt.
  mutatis mutandis in &lt |- *.
  ipso (Nat0.order.strict.distinction &lt).
Qed.

Module rotation. (* Tree.Avl.rotation *)

Module right. (* Tree.Avl.rotation.right *)

(* A rotation keeps the elements in their order from left to right, so the
 * two lists [Tree.Binary.convert.into.list] reads are the same;
 * [membership] and [size] both go through them.
 *)
(* Tree.Avl.rotation.right.sequence *)
Lemma sequence
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.convert.into.list (convert.into.tree (rotate.right l a r))
      = Tree.Binary.convert.into.list (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  simpl rotate.right in |- *.
  match &l with | Leaf | Node ll c lr hl end.
  - quod idem est.
  - match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
    + match &lr with | Leaf | Node lrl d lrr hlr end.
      * quod idem est.
      * simpl node in |- *.
        simpl in |- *.
        leibniz
          (List.concatenation.associativity
            (Tree.Binary.convert.into.list (convert.into.tree &ll))
            (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &lrl)))
            (List.Cons &d
              (List.concat
                (Tree.Binary.convert.into.list (convert.into.tree &lrr))
                (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &r))))))
          in |- *.
        leibniz
          (List.concatenation.associativity
            (Tree.Binary.convert.into.list (convert.into.tree &ll))
            (List.Cons &c
              (List.concat
                (Tree.Binary.convert.into.list (convert.into.tree &lrl))
                (List.Cons &d (Tree.Binary.convert.into.list (convert.into.tree &lrr)))))
            (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &r))))
          in |- *.
        simpl in |- *.
        leibniz
          (List.concatenation.associativity
            (Tree.Binary.convert.into.list (convert.into.tree &lrl))
            (List.Cons &d (Tree.Binary.convert.into.list (convert.into.tree &lrr)))
            (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &r))))
          in |- *.
        quod idem est.
    + simpl node in |- *.
      simpl in |- *.
      leibniz
        (List.concatenation.associativity
          (Tree.Binary.convert.into.list (convert.into.tree &ll))
          (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &lr)))
          (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &r))))
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.rotation.right.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Contains b (convert.into.tree (rotate.right l a r))
      <-> Tree.Binary.Contains b (convert.into.tree (node l a r)).
Proof.
  intros A l a r b.
  let proof here := Tree.Binary.conversion.membership &b (convert.into.tree (rotate.right &l &a &r)).
  let proof there := Tree.Binary.conversion.membership &b (convert.into.tree (node &l &a &r)).
  leibniz (rotation.right.sequence &l &a &r) in &here.
  ipso (Biconditional.transitivity &here (Biconditional.symmetry &there)).
Qed.

(* Tree.Avl.rotation.right.size *)
Theorem size
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.size (convert.into.tree (rotate.right l a r)) = Tree.Binary.size (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  leibniz
    <- (Tree.Binary.conversion.size (convert.into.tree (rotate.right &l &a &r))),
    <- (Tree.Binary.conversion.size (convert.into.tree (node &l &a &r)))
    in |- *.
  leibniz (rotation.right.sequence &l &a &r) in |- *.
  quod idem est.
Qed.

(* A subtree that moves to a new parent is below or above it by
 * transitivity, through the element it was compared with before.
 *)
(* Tree.Avl.rotation.right.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (rotate.right l a r).
Proof.
  intros A lt tr l a r o.
  simpl Ordered, node in &o.
  simpl Ordered, rotate.right in |- *.
  let proof o0 := simpl &o.
  match &o0 with | below o1 end.
  match &o1 with | above o2 end.
  match &o2 with | ordl ordr end.
  match &l with | Leaf | Node ll c lr hl end.
  - ipso &o.
  - simpl in &below.
    match &below with | bll b1 end.
    match &b1 with | ca blr end.
    simpl in &ordl.
    match &ordl with | cll c1 end.
    match &c1 with | clr c2 end.
    match &c2 with | oll olr end.
    match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
    + match &lr with | Leaf | Node lrl d lrr hlr end.
      * ipso &o.
      * simpl in &blr.
        match &blr with | blrl b2 end.
        match &b2 with | da blrr end.
        simpl in &clr.
        match &clr with | clrl c3 end.
        match &c3 with | cd clrr end.
        simpl in &olr.
        match &olr with | dlrl d1 end.
        match &d1 with | dlrr d2 end.
        match &d2 with | olrl olrr end.
        let proof dll
          := Tree.Binary.quantification.all.monotonicity
              (fun (x : &A) (h : &lt x &c) . &tr x &c &d h &cd) &cll.
        let proof dr
          := Tree.Binary.quantification.all.monotonicity
              (fun (x : &A) (h : &lt &a x) . &tr &d &a x &da h) &above.
        simpl node in |- *.
        simpl in |- *.
        ipso
          (conjoin (conjoin &dll, (conjoin &cd, &dlrl)),
            (conjoin (conjoin &dlrr, (conjoin &da, &dr)),
              (conjoin (conjoin &cll, (conjoin &clrl, (conjoin &oll, &olrl))),
                (conjoin &blrr, (conjoin &above, (conjoin &olrr, &ordr)))))).
    + let proof cr
        := Tree.Binary.quantification.all.monotonicity
            (fun (x : &A) (h : &lt &a x) . &tr &c &a x &ca h) &above.
      simpl node in |- *.
      simpl in |- *.
      ipso
        (conjoin &cll,
          (conjoin (conjoin &clr, (conjoin &ca, &cr)),
            (conjoin &oll, (conjoin &blr, (conjoin &above, (conjoin &olr, &ordr)))))).
Qed.

(* Tree.Avl.rotation.right.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (rotate.right l a r).
Proof.
  intros A l a r ml mr.
  simpl rotate.right in |- *.
  match &l with | Leaf | Node ll b lr hl end.
  - ipso (construction.measurement _ _ _ &ml &mr).
  - let proof ml0 := simpl &ml.
    match &ml0 with | _ ml' end.
    match &ml' with | mll mlr end.
    match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
    + match &lr with | Leaf | Node lrl c lrr hlr end.
      * ipso (construction.measurement _ _ _ &ml &mr).
      * let proof mlr0 := simpl &mlr.
        match &mlr0 with | _ mlr' end.
        match &mlr' with | mlrl mlrr end.
        ipso
          (construction.measurement _ _ _
            (construction.measurement _ _ _ &mll &mlrl)
            (construction.measurement _ _ _ &mlrr &mr)).
    + ipso (construction.measurement _ _ _ &mll (construction.measurement _ _ _ &mlr &mr)).
Qed.

(* Each case of [Balanced l] fixes the heights of [l]'s subtrees in terms of
 * [height r]; every height of the result is then rewritten into one number,
 * and each balance condition closes as an equation of that number.
 *)
(* Tree.Avl.rotation.right.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Balanced l -> Balanced r ->
      height l = ++ (++ (height r)) -> Balanced (rotate.right l a r).
Proof.
  intros A l a r ml bl br h.
  match &l with | Leaf | Node ll b lr hl end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) &h) quodlibet.
  - let proof ml0 := simpl &ml.
    match &ml0 with | hm ml' end.
    match &ml' with | mll mlr end.
    let proof bl0 := simpl &bl.
    match &bl0 with | rel bl' end.
    match &bl' with | bll blr end.
    simpl in &h.
    leibniz &hm in &h.
    let proof mx := incrementation_injectivity _ _ &h.
    simpl rotate.right in |- *.
    match &rel with | e | rel' end.
    (* The subtrees of [l] are equally high: a single rotation. *)
    + leibniz <- &e in &mx.
      leibniz (Ordered.maximum.idempotence (height &ll)) in &mx.
      match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
      * modus aequans
          (Ordered.comparison.equality.reflection (height &lr) (++ (height &ll))), &t
          |- e'.
        leibniz <- &e in &e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e') quodlibet.
      * simpl node in |- *.
        simpl in |- *.
        leibniz <- &e in |- *.
        leibniz &mx in |- *.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &r)) (height &r)),
            (disjoin _, (incrementation_order_extensivity (height &r))))
          in |- *.
        ipso
          (conjoin (disjoin _, (disjoin _, (refl _))),
            (conjoin &bll,
              (conjoin (disjoin _, (disjoin (refl _), _)), (conjoin &blr, &br)))).
    + match &rel' with | e | e end.
      (* The left subtree of [l] is the higher: a single rotation. *)
      * leibniz &e in &mx.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &lr)) (height &lr)),
            (disjoin _, (incrementation_order_extensivity (height &lr))))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
        -- modus aequans
            (Ordered.comparison.equality.reflection (height &lr) (++ (height &ll))), &t
            |- e'.
          leibniz &e in &e'.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _))
              &e')
            quodlibet.
        -- simpl node in |- *.
          simpl in |- *.
          leibniz &e in |- *.
          leibniz &mx2 in |- *.
          leibniz (Ordered.maximum.idempotence (height &r)) in |- *.
          ipso
            (conjoin (disjoin (refl _), _),
              (conjoin &bll,
                (conjoin (disjoin (refl _), _), (conjoin &blr, &br)))).
      (* The right subtree of [l] is the higher: a double rotation. *)
      * leibniz &e in &mx.
        leibniz (Ordered.maximum.commutativity (height &ll) (++ (height &ll))) in &mx.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &ll)) (height &ll)),
            (disjoin _, (incrementation_order_extensivity (height &ll))))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
        -- match &lr with | Leaf | Node lrl c lrr hlr end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) &e) quodlibet.
          ++ let proof mlr0 := simpl &mlr.
              match &mlr0 with | hm2 mlr' end.
              match &mlr' with | mlrl mlrr end.
              let proof blr0 := simpl &blr.
              match &blr0 with | rel2 blr' end.
              match &blr' with | blrl blrr end.
              simpl in &e.
              leibniz &hm2 in &e.
              let proof mx3 := incrementation_injectivity _ _ &e.
              simpl node in |- *.
              simpl in |- *.
              match &rel2 with | e3 | rel3 end.
              ** leibniz <- &e3 in &mx3.
                leibniz (Ordered.maximum.idempotence (height &lrl)) in &mx3.
                leibniz <- &e3 in |- *.
                leibniz &mx3 in |- *.
                leibniz &mx2 in |- *.
                leibniz (Ordered.maximum.idempotence (height &r)) in |- *.
                ipso
                  (conjoin (disjoin (refl _), _),
                    (conjoin
                      (conjoin (disjoin (refl _), _), (conjoin &bll, &blrl)),
                      (conjoin (disjoin (refl _), _), (conjoin &blrr, &br)))).
              ** match &rel3 with | e3 | e3 end.
                --- leibniz &e3 in &mx3.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &lrr)) (height &lrr)),
                        (disjoin _, (incrementation_order_extensivity (height &lrr))))
                      in &mx3.
                    trans (symm &mx2), (symm &mx3) |- hr.
                    leibniz &e3 in |- *.
                    leibniz (symm &mx3) in |- *.
                    leibniz &hr in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (height &lrr))) in |- *.
                    leibniz
                      (Ordered.maximum.commutativity (height &lrr) (++ (height &lrr)))
                      in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &lrr)) (height &lrr)),
                        (disjoin _, (incrementation_order_extensivity (height &lrr))))
                      in |- *.
                    ipso
                      (conjoin (disjoin (refl _), _),
                        (conjoin
                          (conjoin (disjoin (refl _), _), (conjoin &bll, &blrl)),
                          (conjoin (disjoin _, (disjoin _, (refl _))),
                            (conjoin &blrr, &br)))).
                --- leibniz &e3 in &mx3.
                    leibniz
                      (Ordered.maximum.commutativity (height &lrl) (++ (height &lrl)))
                      in &mx3.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &lrl)) (height &lrl)),
                        (disjoin _, (incrementation_order_extensivity (height &lrl))))
                      in &mx3.
                    trans (symm &mx2), (symm &mx3) |- hr.
                    leibniz &e3 in |- *.
                    leibniz (symm &mx3) in |- *.
                    leibniz &hr in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &lrl)) (height &lrl)),
                        (disjoin _, (incrementation_order_extensivity (height &lrl))))
                      in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (height &lrl))) in |- *.
                    ipso
                      (conjoin (disjoin (refl _), _),
                        (conjoin
                          (conjoin (disjoin _, (disjoin (refl _), _)),
                            (conjoin &bll, &blrl)),
                          (conjoin (disjoin (refl _), _), (conjoin &blrr, &br)))).
        -- modus aequans
            (Ordered.comparison.equality.reflection (height &lr) (++ (height &ll))), &e
            |- t'.
          leibniz &t' in &t.
          ex &t quodlibet.
Qed.

(* The result is as high as [l], or one higher when the two subtrees of [l]
 * were equally high.
 *)
(* Tree.Avl.rotation.right.growth *)
Theorem growth
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Balanced l -> height l = ++ (++ (height r)) ->
      height (rotate.right l a r) = height l \/ height (rotate.right l a r) = ++ (height l).
Proof.
  intros A l a r ml bl h.
  match &l with | Leaf | Node ll b lr hl end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) &h) quodlibet.
  - let proof ml0 := simpl &ml.
    match &ml0 with | hm ml' end.
    match &ml' with | mll mlr end.
    let proof bl0 := simpl &bl.
    match &bl0 with | rel bl' end.
    match &bl' with | bll blr end.
    simpl in &h.
    leibniz &hm in &h.
    let proof mx := incrementation_injectivity _ _ &h.
    simpl rotate.right in |- *.
    match &rel with | e | rel' end.
    + leibniz <- &e in &mx.
      leibniz (Ordered.maximum.idempotence (height &ll)) in &mx.
      match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
      * modus aequans
          (Ordered.comparison.equality.reflection (height &lr) (++ (height &ll))), &t
          |- e'.
        leibniz <- &e in &e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e') quodlibet.
      * simpl node in |- *.
        leibniz &hm in |- *.
        simpl in |- *.
        leibniz <- &e in |- *.
        leibniz &mx in |- *.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &r)) (height &r)),
            (disjoin _, (incrementation_order_extensivity (height &r))))
          in |- *.
        leibniz (Ordered.maximum.idempotence (++ (height &r))) in |- *.
        leibniz (Ordered.maximum.commutativity (++ (height &r)) (++ (++ (height &r)))) in |- *.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (++ (height &r))) (++ (height &r))),
            (disjoin _, (incrementation_order_extensivity (++ (height &r)))))
          in |- *.
        ipso (disjoin _, (refl _)).
    + match &rel' with | e | e end.
      * leibniz &e in &mx.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &lr)) (height &lr)),
            (disjoin _, (incrementation_order_extensivity (height &lr))))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
        -- modus aequans
            (Ordered.comparison.equality.reflection (height &lr) (++ (height &ll))), &t
            |- e'.
          leibniz &e in &e'.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _))
              &e')
            quodlibet.
        -- simpl node in |- *.
          leibniz &hm in |- *.
          simpl in |- *.
          leibniz &e in |- *.
          leibniz &mx2 in |- *.
          leibniz (Ordered.maximum.idempotence (height &r)) in |- *.
          leibniz (Ordered.maximum.idempotence (++ (height &r))) in |- *.
          leibniz
            (modus aequans
              (Ordered.maximum.specification (++ (height &r)) (height &r)),
              (disjoin _, (incrementation_order_extensivity (height &r))))
            in |- *.
          ipso (disjoin (refl _), _).
      * leibniz &e in &mx.
        leibniz (Ordered.maximum.commutativity (height &ll) (++ (height &ll))) in &mx.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &ll)) (height &ll)),
            (disjoin _, (incrementation_order_extensivity (height &ll))))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end |- t.
        -- match &lr with | Leaf | Node lrl c lrr hlr end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) &e) quodlibet.
          ++ let proof mlr0 := simpl &mlr.
              match &mlr0 with | hm2 mlr' end.
              let proof blr0 := simpl &blr.
              match &blr0 with | rel2 blr' end.
              simpl in &e.
              simpl node in |- *.
              leibniz &hm in |- *.
              simpl in |- *.
              leibniz &e in |- *.
              leibniz (Ordered.maximum.commutativity (height &ll) (++ (height &ll))) in |- *.
              leibniz
                (modus aequans
                  (Ordered.maximum.specification (++ (height &ll)) (height &ll)),
                  (disjoin _, (incrementation_order_extensivity (height &ll))))
                in |- *.
              leibniz &hm2 in &e.
              let proof mx3 := incrementation_injectivity _ _ &e.
              match &rel2 with | e3 | rel3 end.
              ** leibniz <- &e3 in &mx3.
                leibniz (Ordered.maximum.idempotence (height &lrl)) in &mx3.
                leibniz <- &e3 in |- *.
                leibniz &mx3 in |- *.
                leibniz &mx2 in |- *.
                leibniz (Ordered.maximum.idempotence (height &r)) in |- *.
                leibniz (Ordered.maximum.idempotence (++ (height &r))) in |- *.
                ipso (disjoin (refl _), _).
              ** match &rel3 with | e3 | e3 end.
                --- leibniz &e3 in &mx3.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &lrr)) (height &lrr)),
                        (disjoin _, (incrementation_order_extensivity (height &lrr))))
                      in &mx3.
                    trans (symm &mx2), (symm &mx3) |- hr.
                    leibniz &e3 in |- *.
                    leibniz (symm &mx3) in |- *.
                    leibniz &hr in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (height &lrr))) in |- *.
                    leibniz
                      (Ordered.maximum.commutativity (height &lrr) (++ (height &lrr)))
                      in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &lrr)) (height &lrr)),
                        (disjoin _, (incrementation_order_extensivity (height &lrr))))
                      in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (++ (height &lrr)))) in |- *.
                    ipso (disjoin (refl _), _).
                --- leibniz &e3 in &mx3.
                    leibniz
                      (Ordered.maximum.commutativity (height &lrl) (++ (height &lrl)))
                      in &mx3.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &lrl)) (height &lrl)),
                        (disjoin _, (incrementation_order_extensivity (height &lrl))))
                      in &mx3.
                    trans (symm &mx2), (symm &mx3) |- hr.
                    leibniz &e3 in |- *.
                    leibniz (symm &mx3) in |- *.
                    leibniz &hr in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &lrl)) (height &lrl)),
                        (disjoin _, (incrementation_order_extensivity (height &lrl))))
                      in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (height &lrl))) in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (++ (height &lrl)))) in |- *.
                    ipso (disjoin (refl _), _).
        -- modus aequans
            (Ordered.comparison.equality.reflection (height &lr) (++ (height &ll))), &e
            |- t'.
          leibniz &t' in &t.
          ex &t quodlibet.
Qed.

End right. (* Tree.Avl.rotation.right *)

Module left. (* Tree.Avl.rotation.left *)

(* Tree.Avl.rotation.left.sequence *)
Lemma sequence
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.convert.into.list (convert.into.tree (rotate.left l a r))
      = Tree.Binary.convert.into.list (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  simpl rotate.left in |- *.
  match &r with | Leaf | Node rl c rr hr end.
  - quod idem est.
  - match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
    + match &rl with | Leaf | Node rll d rlr hrl end.
      * quod idem est.
      * simpl node in |- *.
        simpl in |- *.
        leibniz
          (List.concatenation.associativity
            (Tree.Binary.convert.into.list (convert.into.tree &l))
            (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &rll)))
            (List.Cons &d
              (List.concat
                (Tree.Binary.convert.into.list (convert.into.tree &rlr))
                (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &rr))))))
          in |- *.
        leibniz
          (List.concatenation.associativity
            (Tree.Binary.convert.into.list (convert.into.tree &rll))
            (List.Cons &d (Tree.Binary.convert.into.list (convert.into.tree &rlr)))
            (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &rr))))
          in |- *.
        quod idem est.
    + simpl node in |- *.
      simpl in |- *.
      leibniz
        (List.concatenation.associativity
          (Tree.Binary.convert.into.list (convert.into.tree &l))
          (List.Cons &a (Tree.Binary.convert.into.list (convert.into.tree &rl)))
          (List.Cons &c (Tree.Binary.convert.into.list (convert.into.tree &rr))))
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.rotation.left.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Contains b (convert.into.tree (rotate.left l a r))
      <-> Tree.Binary.Contains b (convert.into.tree (node l a r)).
Proof.
  intros A l a r b.
  let proof here := Tree.Binary.conversion.membership &b (convert.into.tree (rotate.left &l &a &r)).
  let proof there := Tree.Binary.conversion.membership &b (convert.into.tree (node &l &a &r)).
  leibniz (rotation.left.sequence &l &a &r) in &here.
  ipso (Biconditional.transitivity &here (Biconditional.symmetry &there)).
Qed.

(* Tree.Avl.rotation.left.size *)
Theorem size
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.size (convert.into.tree (rotate.left l a r)) = Tree.Binary.size (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  leibniz
    <- (Tree.Binary.conversion.size (convert.into.tree (rotate.left &l &a &r))),
    <- (Tree.Binary.conversion.size (convert.into.tree (node &l &a &r)))
    in |- *.
  leibniz (rotation.left.sequence &l &a &r) in |- *.
  quod idem est.
Qed.

(* Tree.Avl.rotation.left.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (rotate.left l a r).
Proof.
  intros A lt tr l a r o.
  simpl Ordered, node in &o.
  simpl Ordered, rotate.left in |- *.
  let proof o0 := simpl &o.
  match &o0 with | below o1 end.
  match &o1 with | above o2 end.
  match &o2 with | ordl ordr end.
  match &r with | Leaf | Node rl c rr hr end.
  - ipso &o.
  - simpl in &above.
    match &above with | arl a1 end.
    match &a1 with | ac arr end.
    simpl in &ordr.
    match &ordr with | crl c1 end.
    match &c1 with | crr c2 end.
    match &c2 with | orl orr end.
    match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
    + match &rl with | Leaf | Node rll d rlr hrl end.
      * ipso &o.
      * simpl in &arl.
        match &arl with | arll a2 end.
        match &a2 with | ad arlr end.
        simpl in &crl.
        match &crl with | crll c3 end.
        match &c3 with | dc crlr end.
        simpl in &orl.
        match &orl with | drll d1 end.
        match &d1 with | drlr d2 end.
        match &d2 with | orll orlr end.
        let proof dl
          := Tree.Binary.quantification.all.monotonicity
              (fun (x : &A) (h : &lt x &a) . &tr x &a &d h &ad) &below.
        let proof drr
          := Tree.Binary.quantification.all.monotonicity
              (fun (x : &A) (h : &lt &c x) . &tr &d &c x &dc h) &crr.
        simpl node in |- *.
        simpl in |- *.
        ipso
          (conjoin (conjoin &dl, (conjoin &ad, &drll)),
            (conjoin (conjoin &drlr, (conjoin &dc, &drr)),
              (conjoin (conjoin &below, (conjoin &arll, (conjoin &ordl, &orll))),
                (conjoin &crlr, (conjoin &crr, (conjoin &orlr, &orr)))))).
    + let proof cl
        := Tree.Binary.quantification.all.monotonicity
            (fun (x : &A) (h : &lt x &a) . &tr x &a &c h &ac) &below.
      simpl node in |- *.
      simpl in |- *.
      ipso
        (conjoin (conjoin &cl, (conjoin &ac, &crl)),
          (conjoin &crr,
            (conjoin (conjoin &below, (conjoin &arl, (conjoin &ordl, &orl))), &orr))).
Qed.

(* Tree.Avl.rotation.left.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (rotate.left l a r).
Proof.
  intros A l a r ml mr.
  simpl rotate.left in |- *.
  match &r with | Leaf | Node rl b rr hr end.
  - ipso (construction.measurement _ _ _ &ml &mr).
  - let proof mr0 := simpl &mr.
    match &mr0 with | _ mr' end.
    match &mr' with | mrl mrr end.
    match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
    + match &rl with | Leaf | Node rll c rlr hrl end.
      * ipso (construction.measurement _ _ _ &ml &mr).
      * let proof mrl0 := simpl &mrl.
        match &mrl0 with | _ mrl' end.
        match &mrl' with | mrll mrlr end.
        ipso
          (construction.measurement _ _ _
            (construction.measurement _ _ _ &ml &mrll)
            (construction.measurement _ _ _ &mrlr &mrr)).
    + ipso (construction.measurement _ _ _ (construction.measurement _ _ _ &ml &mrl) &mrr).
Qed.

(* Tree.Avl.rotation.left.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured r -> Balanced l -> Balanced r ->
      height r = ++ (++ (height l)) -> Balanced (rotate.left l a r).
Proof.
  intros A l a r mr bl br h.
  match &r with | Leaf | Node rl b rr hr end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) &h) quodlibet.
  - let proof mr0 := simpl &mr.
    match &mr0 with | hm mr' end.
    match &mr' with | mrl mrr end.
    let proof br0 := simpl &br.
    match &br0 with | rel br' end.
    match &br' with | brl brr end.
    simpl in &h.
    leibniz &hm in &h.
    let proof mx := incrementation_injectivity _ _ &h.
    simpl rotate.left in |- *.
    match &rel with | e | rel' end.
    (* The subtrees of [r] are equally high: a single rotation. *)
    + leibniz &e in &mx.
      leibniz (Ordered.maximum.idempotence (height &rr)) in &mx.
      match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
      * modus aequans
          (Ordered.comparison.equality.reflection (height &rl) (++ (height &rr))), &t
          |- e'.
        leibniz &e in &e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e') quodlibet.
      * simpl node in |- *.
        simpl in |- *.
        leibniz &e in |- *.
        leibniz &mx in |- *.
        leibniz (Ordered.maximum.commutativity (height &l) (++ (height &l))) in |- *.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &l)) (height &l)),
            (disjoin _, (incrementation_order_extensivity (height &l))))
          in |- *.
        ipso
          (conjoin (disjoin _, (disjoin (refl _), _)),
            (conjoin
              (conjoin (disjoin _, (disjoin _, (refl _))), (conjoin &bl, &brl)),
              &brr)).
    + match &rel' with | e | e end.
      (* The left subtree of [r] is the higher: a double rotation. *)
      * leibniz &e in &mx.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &rr)) (height &rr)),
            (disjoin _, (incrementation_order_extensivity (height &rr))))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
        -- match &rl with | Leaf | Node rll c rlr hrl end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) &e) quodlibet.
          ++ let proof mrl0 := simpl &mrl.
              match &mrl0 with | hm2 mrl' end.
              match &mrl' with | mrll mrlr end.
              let proof brl0 := simpl &brl.
              match &brl0 with | rel2 brl' end.
              match &brl' with | brll brlr end.
              simpl in &e.
              leibniz &hm2 in &e.
              let proof mx3 := incrementation_injectivity _ _ &e.
              simpl node in |- *.
              simpl in |- *.
              match &rel2 with | e3 | rel3 end.
              ** leibniz <- &e3 in &mx3.
                leibniz (Ordered.maximum.idempotence (height &rll)) in &mx3.
                leibniz <- &e3 in |- *.
                leibniz &mx3 in |- *.
                leibniz &mx2 in |- *.
                leibniz (Ordered.maximum.idempotence (height &l)) in |- *.
                ipso
                  (conjoin (disjoin (refl _), _),
                    (conjoin
                      (conjoin (disjoin (refl _), _), (conjoin &bl, &brll)),
                      (conjoin (disjoin (refl _), _), (conjoin &brlr, &brr)))).
              ** match &rel3 with | e3 | e3 end.
                --- leibniz &e3 in &mx3.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &rlr)) (height &rlr)),
                        (disjoin _, (incrementation_order_extensivity (height &rlr))))
                      in &mx3.
                    trans (symm &mx2), (symm &mx3) |- hx.
                    leibniz &e3 in |- *.
                    leibniz (symm &mx3) in |- *.
                    leibniz &hx in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (height &rlr))) in |- *.
                    leibniz
                      (Ordered.maximum.commutativity (height &rlr) (++ (height &rlr)))
                      in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &rlr)) (height &rlr)),
                        (disjoin _, (incrementation_order_extensivity (height &rlr))))
                      in |- *.
                    ipso
                      (conjoin (disjoin (refl _), _),
                        (conjoin
                          (conjoin (disjoin (refl _), _), (conjoin &bl, &brll)),
                          (conjoin (disjoin _, (disjoin _, (refl _))),
                            (conjoin &brlr, &brr)))).
                --- leibniz &e3 in &mx3.
                    leibniz
                      (Ordered.maximum.commutativity (height &rll) (++ (height &rll)))
                      in &mx3.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &rll)) (height &rll)),
                        (disjoin _, (incrementation_order_extensivity (height &rll))))
                      in &mx3.
                    trans (symm &mx2), (symm &mx3) |- hx.
                    leibniz &e3 in |- *.
                    leibniz (symm &mx3) in |- *.
                    leibniz &hx in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &rll)) (height &rll)),
                        (disjoin _, (incrementation_order_extensivity (height &rll))))
                      in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (height &rll))) in |- *.
                    ipso
                      (conjoin (disjoin (refl _), _),
                        (conjoin
                          (conjoin (disjoin _, (disjoin (refl _), _)),
                            (conjoin &bl, &brll)),
                          (conjoin (disjoin (refl _), _), (conjoin &brlr, &brr)))).
        -- modus aequans
            (Ordered.comparison.equality.reflection (height &rl) (++ (height &rr))), &e
            |- t'.
          leibniz &t' in &t.
          ex &t quodlibet.
      (* The right subtree of [r] is the higher: a single rotation. *)
      * leibniz &e in &mx.
        leibniz (Ordered.maximum.commutativity (height &rl) (++ (height &rl))) in &mx.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &rl)) (height &rl)),
            (disjoin _, (incrementation_order_extensivity (height &rl))))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
        -- modus aequans
            (Ordered.comparison.equality.reflection (height &rl) (++ (height &rr))), &t
            |- e'.
          leibniz &e in &e'.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _))
              &e')
            quodlibet.
        -- simpl node in |- *.
          simpl in |- *.
          leibniz &e in |- *.
          leibniz &mx2 in |- *.
          leibniz (Ordered.maximum.idempotence (height &l)) in |- *.
          ipso
            (conjoin (disjoin (refl _), _),
              (conjoin
                (conjoin (disjoin (refl _), _), (conjoin &bl, &brl)),
                &brr)).
Qed.

(* Tree.Avl.rotation.left.growth *)
Theorem growth
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured r -> Balanced r -> height r = ++ (++ (height l)) ->
      height (rotate.left l a r) = height r \/ height (rotate.left l a r) = ++ (height r).
Proof.
  intros A l a r mr br h.
  match &r with | Leaf | Node rl b rr hr end.
  - ex (order_strict_distinction _ _ (incrementation_order_positivity _) &h) quodlibet.
  - let proof mr0 := simpl &mr.
    match &mr0 with | hm mr' end.
    match &mr' with | mrl mrr end.
    let proof br0 := simpl &br.
    match &br0 with | rel br' end.
    match &br' with | brl brr end.
    simpl in &h.
    leibniz &hm in &h.
    let proof mx := incrementation_injectivity _ _ &h.
    simpl rotate.left in |- *.
    match &rel with | e | rel' end.
    + leibniz &e in &mx.
      leibniz (Ordered.maximum.idempotence (height &rr)) in &mx.
      match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
      * modus aequans
          (Ordered.comparison.equality.reflection (height &rl) (++ (height &rr))), &t
          |- e'.
        leibniz &e in &e'.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e') quodlibet.
      * simpl node in |- *.
        leibniz &hm in |- *.
        simpl in |- *.
        leibniz &e in |- *.
        leibniz &mx in |- *.
        leibniz (Ordered.maximum.commutativity (height &l) (++ (height &l))) in |- *.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &l)) (height &l)),
            (disjoin _, (incrementation_order_extensivity (height &l))))
          in |- *.
        leibniz (Ordered.maximum.idempotence (++ (height &l))) in |- *.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (++ (height &l))) (++ (height &l))),
            (disjoin _, (incrementation_order_extensivity (++ (height &l)))))
          in |- *.
        ipso (disjoin _, (refl _)).
    + match &rel' with | e | e end.
      * leibniz &e in &mx.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &rr)) (height &rr)),
            (disjoin _, (incrementation_order_extensivity (height &rr))))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
        -- match &rl with | Leaf | Node rll c rlr hrl end.
          ++ ex (order_strict_distinction _ _ (incrementation_order_positivity _) &e) quodlibet.
          ++ let proof mrl0 := simpl &mrl.
              match &mrl0 with | hm2 mrl' end.
              let proof brl0 := simpl &brl.
              match &brl0 with | rel2 brl' end.
              simpl in &e.
              simpl node in |- *.
              leibniz &hm in |- *.
              simpl in |- *.
              leibniz &e in |- *.
              leibniz
                (modus aequans
                  (Ordered.maximum.specification (++ (height &rr)) (height &rr)),
                  (disjoin _, (incrementation_order_extensivity (height &rr))))
                in |- *.
              leibniz &hm2 in &e.
              let proof mx3 := incrementation_injectivity _ _ &e.
              match &rel2 with | e3 | rel3 end.
              ** leibniz <- &e3 in &mx3.
                leibniz (Ordered.maximum.idempotence (height &rll)) in &mx3.
                leibniz <- &e3 in |- *.
                leibniz &mx3 in |- *.
                leibniz &mx2 in |- *.
                leibniz (Ordered.maximum.idempotence (height &l)) in |- *.
                leibniz (Ordered.maximum.idempotence (++ (height &l))) in |- *.
                ipso (disjoin (refl _), _).
              ** match &rel3 with | e3 | e3 end.
                --- leibniz &e3 in &mx3.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &rlr)) (height &rlr)),
                        (disjoin _, (incrementation_order_extensivity (height &rlr))))
                      in &mx3.
                    trans (symm &mx2), (symm &mx3) |- hx.
                    leibniz &e3 in |- *.
                    leibniz (symm &mx3) in |- *.
                    leibniz &hx in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (height &rlr))) in |- *.
                    leibniz
                      (Ordered.maximum.commutativity (height &rlr) (++ (height &rlr)))
                      in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &rlr)) (height &rlr)),
                        (disjoin _, (incrementation_order_extensivity (height &rlr))))
                      in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (++ (height &rlr)))) in |- *.
                    ipso (disjoin (refl _), _).
                --- leibniz &e3 in &mx3.
                    leibniz
                      (Ordered.maximum.commutativity (height &rll) (++ (height &rll)))
                      in &mx3.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &rll)) (height &rll)),
                        (disjoin _, (incrementation_order_extensivity (height &rll))))
                      in &mx3.
                    trans (symm &mx2), (symm &mx3) |- hx.
                    leibniz &e3 in |- *.
                    leibniz (symm &mx3) in |- *.
                    leibniz &hx in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &rll)) (height &rll)),
                        (disjoin _, (incrementation_order_extensivity (height &rll))))
                      in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (height &rll))) in |- *.
                    leibniz (Ordered.maximum.idempotence (++ (++ (height &rll)))) in |- *.
                    ipso (disjoin (refl _), _).
        -- modus aequans
            (Ordered.comparison.equality.reflection (height &rl) (++ (height &rr))), &e
            |- t'.
          leibniz &t' in &t.
          ex &t quodlibet.
      * leibniz &e in &mx.
        leibniz (Ordered.maximum.commutativity (height &rl) (++ (height &rl))) in &mx.
        leibniz
          (modus aequans
            (Ordered.maximum.specification (++ (height &rl)) (height &rl)),
            (disjoin _, (incrementation_order_extensivity (height &rl))))
          in &mx.
        let proof mx2 := incrementation_injectivity _ _ &mx.
        match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end |- t.
        -- modus aequans
            (Ordered.comparison.equality.reflection (height &rl) (++ (height &rr))), &t
            |- e'.
          leibniz &e in &e'.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _))
              &e')
            quodlibet.
        -- simpl node in |- *.
          leibniz &hm in |- *.
          simpl in |- *.
          leibniz &e in |- *.
          leibniz &mx2 in |- *.
          leibniz (Ordered.maximum.idempotence (height &l)) in |- *.
          leibniz (Ordered.maximum.idempotence (++ (height &l))) in |- *.
          leibniz (Ordered.maximum.commutativity (height &l) (++ (height &l))) in |- *.
          leibniz
            (modus aequans
              (Ordered.maximum.specification (++ (height &l)) (height &l)),
              (disjoin _, (incrementation_order_extensivity (height &l))))
            in |- *.
          ipso (disjoin (refl _), _).
Qed.

End left. (* Tree.Avl.rotation.left *)

End rotation. (* Tree.Avl.rotation *)

Module balancing. (* Tree.Avl.balancing *)

(* Tree.Avl.balancing.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (balance l a r).
Proof.
  intros A l a r ml mr.
  simpl balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - ipso (rotation.right.measurement &l &a &r &ml &mr).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + ipso (rotation.left.measurement &l &a &r &ml &mr).
    + ipso (construction.measurement &l &a &r &ml &mr).
Qed.

(* The heights of [l] and [r] may be up to two apart, as they are just
 * after one of them grew or shrank by one.
 *)
(* Tree.Avl.balancing.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r ->
      height l = height r
        \/ height l = ++ (height r)
        \/ height r = ++ (height l)
        \/ height l = ++ (++ (height r))
        \/ height r = ++ (++ (height l)) ->
      Balanced (balance l a r).
Proof.
  intros A l a r ml mr bl br near.
  simpl balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - modus aequans
      (Ordered.comparison.equality.reflection (height &l) (++ (++ (height &r)))), &t1
      |- e.
    ipso (rotation.right.balance &l &a &r &ml &bl &br &e).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + modus aequans
        (Ordered.comparison.equality.reflection (height &r) (++ (++ (height &l)))), &t2
        |- e.
      ipso (rotation.left.balance &l &a &r &mr &bl &br &e).
    + lemma rel
      : height &l = height &r \/ height &l = ++ (height &r) \/ height &r = ++ (height &l).
      {
        match &near with | e | n1 end.
        - ipso (disjoin &e, _).
        - match &n1 with | e | n2 end.
          + ipso (disjoin _, (disjoin &e, _)).
          + match &n2 with | e | n3 end.
            * ipso (disjoin _, (disjoin _, &e)).
            * match &n3 with | e | e end.
              -- modus aequans
                  (Ordered.comparison.equality.reflection
                    (height &l) (++ (++ (height &r)))),
                  &e
                  |- t.
                leibniz &t in &t1.
                ex &t1 quodlibet.
              -- modus aequans
                  (Ordered.comparison.equality.reflection
                    (height &r) (++ (++ (height &l)))),
                  &e
                  |- t.
                leibniz &t in &t2.
                ex &t2 quodlibet.
      }
      simpl node in |- *.
      simpl in |- *.
      ipso (conjoin &rel, (conjoin &bl, &br)).
Qed.

(* Tree.Avl.balancing.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (b : A),
      Tree.Binary.Contains b (convert.into.tree (Tree.Avl.balance l a r))
      <-> Tree.Binary.Contains b (convert.into.tree (node l a r)).
Proof.
  intros A l a r b.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - ipso (rotation.right.membership &l &a &r &b).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + ipso (rotation.left.membership &l &a &r &b).
    + ipso (Biconditional.reflexivity _).
Qed.

(* Tree.Avl.balancing.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (Tree.Avl.balance l a r).
Proof.
  intros A lt tr l a r o.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - ipso (rotation.right.order &tr &l &a &r &o).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + ipso (rotation.left.order &tr &l &a &r &o).
    + ipso &o.
Qed.

(* Tree.Avl.balancing.size *)
Theorem size
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Tree.Binary.size (convert.into.tree (Tree.Avl.balance l a r)) = Tree.Binary.size (convert.into.tree (node l a r)).
Proof.
  intros A l a r.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - ipso (rotation.right.size &l &a &r).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + ipso (rotation.left.size &l &a &r).
    + quod idem est.
Qed.

Module shrinkage. (* Tree.Avl.balancing.shrinkage *)

(* [h] is the height the left subtree had before it lost one level or none,
 * and [l] is what it became: the result is as high as a node over the old
 * subtree and [r], or one lower.
 *)
(* Tree.Avl.balancing.shrinkage.left *)
Lemma left
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (h : Nat0.Fast),
      Measured r -> Balanced r ->
      h = height r \/ h = ++ (height r) \/ height r = ++ h ->
      height l = h \/ ++ (height l) = h ->
      height (Tree.Avl.balance l a r) = ++ (Nat0.Fast.max h (height r))
      \/ ++ (height (Tree.Avl.balance l a r)) = ++ (Nat0.Fast.max h (height r)).
Proof.
  intros A l a r h mr br rel g.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - modus aequans
      (Ordered.comparison.equality.reflection (height &l) (++ (++ (height &r)))), &t1
      |- e1.
    match &rel with | q | rel' end.
    + match &g with | k | k end.
      * leibniz &k, &q in &e1.
        ex
          (order_strict_distinction _ _
            (Nat0.Fast.order.strict.transitivity
              (incrementation_order_extensivity _) (incrementation_order_extensivity _))
            &e1)
          quodlibet.
      * trans (symm &q), (symm &k) |- rx.
        leibniz &rx in &e1.
        ex
          (order_strict_distinction _ _
            (Nat0.Fast.order.strict.transitivity
              (incrementation_order_extensivity _)
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _)))
            &e1)
          quodlibet.
    + match &rel' with | q | q end.
      * match &g with | k | k end.
        -- leibniz &k, &q in &e1.
          let proof e1' := incrementation_injectivity _ _ &e1.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1') quodlibet.
        -- let proof xr := incrementation_injectivity _ _ (trans &k, &q).
          leibniz &xr in &e1.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _))
              &e1)
            quodlibet.
      * match &g with | k | k end.
        -- leibniz &k, &q in &e1.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _)
                (Nat0.Fast.order.strict.transitivity
                  (incrementation_order_extensivity _) (incrementation_order_extensivity _)))
              &e1)
            quodlibet.
        -- leibniz (symm &k) in &q.
          leibniz &q in &e1.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _)
                (Nat0.Fast.order.strict.transitivity
                  (incrementation_order_extensivity _)
                  (Nat0.Fast.order.strict.transitivity
                    (incrementation_order_extensivity _) (incrementation_order_extensivity _))))
              &e1)
            quodlibet.
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + modus aequans
        (Ordered.comparison.equality.reflection (height &r) (++ (++ (height &l)))), &t2
        |- e2.
      match &rel with | q | rel' end.
      * match &g with | k | k end.
        -- leibniz &k, &q in &e2.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _))
              &e2)
            quodlibet.
        -- trans (symm &q), (symm &k) |- rx.
          leibniz &rx in &e2.
          let proof e2' := incrementation_injectivity _ _ &e2.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e2') quodlibet.
      * match &rel' with | q | q end.
        -- match &g with | k | k end.
          ++ leibniz &k, &q in &e2.
              ex
                (order_strict_distinction _ _
                  (Nat0.Fast.order.strict.transitivity
                    (incrementation_order_extensivity _)
                    (Nat0.Fast.order.strict.transitivity
                      (incrementation_order_extensivity _) (incrementation_order_extensivity _)))
                  &e2)
                quodlibet.
          ++ let proof xr := incrementation_injectivity _ _ (trans &k, &q).
              leibniz &xr in &e2.
              ex
                (order_strict_distinction _ _
                  (Nat0.Fast.order.strict.transitivity
                    (incrementation_order_extensivity _) (incrementation_order_extensivity _))
                  &e2)
                quodlibet.
        -- match &g with | k | k end.
          ++ leibniz &k, &q in &e2.
              let proof e2' := incrementation_injectivity _ _ &e2.
              ex
                (order_strict_distinction _ _ (incrementation_order_extensivity _) &e2')
                quodlibet.
          (* The right subtree is now two above the left: a rotation. *)
          ++ let proof gr := rotation.left.growth &l &a &r &mr &br &e2.
              leibniz &q in |- *.
              leibniz (Ordered.maximum.commutativity &h (++ &h)) in |- *.
              leibniz
                (modus aequans
                  (Ordered.maximum.specification (++ &h) &h),
                  (disjoin _, (incrementation_order_extensivity &h)))
                in |- *.
              leibniz &q in &gr.
              match &gr with | u | u end.
              ** ipso (disjoin _, (congru Nat0.Fast.increment, &u)).
              ** ipso (disjoin &u, _).
    + simpl node in |- *.
      simpl in |- *.
      match &rel with | q | rel' end.
      * match &g with | k | k end.
        -- leibniz &k in |- *.
          ipso (disjoin (refl _), _).
        -- trans (symm &q), (symm &k) |- rx.
          leibniz &q in |- *.
          leibniz &rx in |- *.
          leibniz (Ordered.maximum.commutativity (height &l) (++ (height &l))) in |- *.
          leibniz
            (modus aequans
              (Ordered.maximum.specification (++ (height &l)) (height &l)),
              (disjoin _, (incrementation_order_extensivity (height &l))))
            in |- *.
          leibniz (Ordered.maximum.idempotence (++ (height &l))) in |- *.
          ipso (disjoin (refl _), _).
      * match &rel' with | q | q end.
        -- match &g with | k | k end.
          ++ leibniz &k in |- *.
              ipso (disjoin (refl _), _).
          ++ let proof xr := incrementation_injectivity _ _ (trans &k, &q).
              leibniz &xr, &q in |- *.
              leibniz (Ordered.maximum.idempotence (height &r)) in |- *.
              leibniz
                (modus aequans
                  (Ordered.maximum.specification (++ (height &r)) (height &r)),
                  (disjoin _, (incrementation_order_extensivity (height &r))))
                in |- *.
              ipso (disjoin _, (refl _)).
        -- match &g with | k | k end.
          ++ leibniz &k in |- *.
              ipso (disjoin (refl _), _).
          ++ leibniz (symm &k) in &q.
              modus aequans
                (Ordered.comparison.equality.reflection (height &r) (++ (++ (height &l)))),
                &q
                |- t.
              leibniz &t in &t2.
              ex &t2 quodlibet.
Qed.

(* The mirror of [balancing.shrinkage.left], for the right subtree. *)
(* Tree.Avl.balancing.shrinkage.right *)
Lemma right
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (h : Nat0.Fast),
      Measured l -> Balanced l ->
      height l = h \/ height l = ++ h \/ h = ++ (height l) ->
      height r = h \/ ++ (height r) = h ->
      height (Tree.Avl.balance l a r) = ++ (Nat0.Fast.max (height l) h)
      \/ ++ (height (Tree.Avl.balance l a r)) = ++ (Nat0.Fast.max (height l) h).
Proof.
  intros A l a r h ml bl rel g.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end |- t1.
  - modus aequans
      (Ordered.comparison.equality.reflection (height &l) (++ (++ (height &r)))), &t1
      |- e1.
    match &rel with | q | rel' end.
    + match &g with | k | k end.
      * leibniz &k in &e1.
        leibniz <- &q in &e1.
        ex
          (order_strict_distinction _ _
            (Nat0.Fast.order.strict.transitivity
              (incrementation_order_extensivity _) (incrementation_order_extensivity _))
            &e1)
          quodlibet.
      * trans &q, (symm &k) |- ly.
        leibniz &ly in &e1.
        let proof e1' := incrementation_injectivity _ _ &e1.
        ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1') quodlibet.
    + match &rel' with | q | q end.
      * match &g with | k | k end.
        -- leibniz &k, &q in &e1.
          let proof e1' := incrementation_injectivity _ _ &e1.
          ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1') quodlibet.
        (* The left subtree is now two above the right: a rotation. *)
        -- let proof gr := rotation.right.growth &l &a &r &ml &bl &e1.
          leibniz &q in |- *.
          leibniz
            (modus aequans
              (Ordered.maximum.specification (++ &h) &h),
              (disjoin _, (incrementation_order_extensivity &h)))
            in |- *.
          leibniz &q in &gr.
          match &gr with | u | u end.
          ++ ipso (disjoin _, (congru Nat0.Fast.increment, &u)).
          ++ ipso (disjoin &u, _).
      * match &g with | k | k end.
        -- leibniz &k, &q in &e1.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _)
                (Nat0.Fast.order.strict.transitivity
                  (incrementation_order_extensivity _) (incrementation_order_extensivity _)))
              &e1)
            quodlibet.
        -- let proof yl := incrementation_injectivity _ _ (trans &k, &q).
          leibniz &yl in &e1.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _))
              &e1)
            quodlibet.
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end |- t2.
    + modus aequans
        (Ordered.comparison.equality.reflection (height &r) (++ (++ (height &l)))), &t2
        |- e2.
      match &rel with | q | rel' end.
      * match &g with | k | k end.
        -- leibniz &k in &e2.
          leibniz <- &q in &e2.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _) (incrementation_order_extensivity _))
              &e2)
            quodlibet.
        -- trans &q, (symm &k) |- ly.
          leibniz &ly in &e2.
          ex
            (order_strict_distinction _ _
              (Nat0.Fast.order.strict.transitivity
                (incrementation_order_extensivity _)
                (Nat0.Fast.order.strict.transitivity
                  (incrementation_order_extensivity _) (incrementation_order_extensivity _)))
              &e2)
            quodlibet.
      * match &rel' with | q | q end.
        -- match &g with | k | k end.
          ++ leibniz &k, &q in &e2.
              ex
                (order_strict_distinction _ _
                  (Nat0.Fast.order.strict.transitivity
                    (incrementation_order_extensivity _)
                    (Nat0.Fast.order.strict.transitivity
                      (incrementation_order_extensivity _) (incrementation_order_extensivity _)))
                  &e2)
                quodlibet.
          ++ leibniz (symm &k) in &q.
              modus aequans
                (Ordered.comparison.equality.reflection (height &l) (++ (++ (height &r)))),
                &q
                |- t.
              leibniz &t in &t1.
              ex &t1 quodlibet.
        -- match &g with | k | k end.
          ++ leibniz &k, &q in &e2.
              let proof e2' := incrementation_injectivity _ _ &e2.
              ex
                (order_strict_distinction _ _ (incrementation_order_extensivity _) &e2')
                quodlibet.
          ++ let proof yl := incrementation_injectivity _ _ (trans &k, &q).
              leibniz &yl in &e2.
              ex
                (order_strict_distinction _ _
                  (Nat0.Fast.order.strict.transitivity
                    (incrementation_order_extensivity _) (incrementation_order_extensivity _))
                  &e2)
                quodlibet.
    + simpl node in |- *.
      simpl in |- *.
      match &rel with | q | rel' end.
      * match &g with | k | k end.
        -- leibniz &k in |- *.
          ipso (disjoin (refl _), _).
        -- trans &q, (symm &k) |- ly.
          leibniz (symm &k) in |- *.
          leibniz &ly in |- *.
          leibniz
            (modus aequans
              (Ordered.maximum.specification (++ (height &r)) (height &r)),
              (disjoin _, (incrementation_order_extensivity (height &r))))
            in |- *.
          leibniz (Ordered.maximum.idempotence (++ (height &r))) in |- *.
          ipso (disjoin (refl _), _).
      * match &rel' with | q | q end.
        -- match &g with | k | k end.
          ++ leibniz &k in |- *.
              ipso (disjoin (refl _), _).
          ++ leibniz (symm &k) in &q.
              modus aequans
                (Ordered.comparison.equality.reflection (height &l) (++ (++ (height &r)))),
                &q
                |- t.
              leibniz &t in &t1.
              ex &t1 quodlibet.
        -- match &g with | k | k end.
          ++ leibniz &k in |- *.
              ipso (disjoin (refl _), _).
          ++ let proof yl := incrementation_injectivity _ _ (trans &k, &q).
              leibniz &yl in |- *.
              leibniz &q in |- *.
              leibniz (Ordered.maximum.idempotence (height &l)) in |- *.
              leibniz (Ordered.maximum.commutativity (height &l) (++ (height &l))) in |- *.
              leibniz
                (modus aequans
                  (Ordered.maximum.specification (++ (height &l)) (height &l)),
                  (disjoin _, (incrementation_order_extensivity (height &l))))
                in |- *.
              ipso (disjoin _, (refl _)).
Qed.

End shrinkage. (* Tree.Avl.balancing.shrinkage *)

End balancing. (* Tree.Avl.balancing *)

Module insertion. (* Tree.Avl.insertion *)

(* This law asks for no ordered tree: [insert] adds [a] and loses nothing
 * on any tree.
 *)
(* Tree.Avl.insertion.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (b : A) (t : Avl A),
        Tree.Binary.Contains b (convert.into.tree (insert compare a t))
        <-> b = a \/ Tree.Binary.Contains b (convert.into.tree t).
Proof.
  intros A compare lt C a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) n end per Tree.Avl.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | f | h' end.
      * ex &f quodlibet.
      * match &h' with | e | f end.
        -- ipso (disjoin &e, _).
        -- ex &f quodlibet.
    + intro h.
      match &h with | e | f end.
      * ipso (disjoin _, (disjoin &e, _)).
      * ex &f quodlibet.
  - simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    + let proof bm := balancing.membership (insert &compare &a &l) &c &r &b.
      simpl node in &bm.
      simpl in &bm.
      lemma shift
        : (Tree.Binary.Contains &b (convert.into.tree (insert &compare &a &l))
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree &r))
          <-> &b = &a
            \/ Tree.Binary.Contains &b (convert.into.tree &l)
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree &r).
      {
        divide et impera.
        - intro h.
          match &h with | m | rest end.
          + modus aequans &IHl, &m |- found.
            match &found with | e | m' end.
            * ipso (disjoin &e, _).
            * ipso (disjoin _, (disjoin &m', _)).
          + ipso (disjoin _, (disjoin _, &rest)).
        - intro h.
          match &h with | e | h' end.
          + modus aequans &IHl, (disjoin &e, _) |- m.
            ipso (disjoin &m, _).
          + match &h' with | m | rest end.
            * modus aequans &IHl, (disjoin _, &m) |- m'.
              ipso (disjoin &m', _).
            * ipso (disjoin _, &rest).
      }
      ipso (Biconditional.transitivity &bm &shift).
    (* [a] is [c], already in the tree: [b = a] is [b = c]. *)
    + modus aequans (Ordered.comparison.equality.specification &a &c), &k |- ac.
      simpl in |- *.
      divide et impera.
      * intro h.
        ipso (disjoin _, &h).
      * intro h.
        match &h with | e | present end.
        -- trans &e, &ac |- bc.
          ipso (disjoin _, (disjoin &bc, _)).
        -- ipso &present.
    + let proof bm := balancing.membership &l &c (insert &compare &a &r) &b.
      simpl node in &bm.
      simpl in &bm.
      lemma shift
        : (Tree.Binary.Contains &b (convert.into.tree &l)
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree (insert &compare &a &r)))
          <-> &b = &a
            \/ Tree.Binary.Contains &b (convert.into.tree &l)
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree &r).
      {
        divide et impera.
        - intro h.
          match &h with | m | h' end.
          + ipso (disjoin _, (disjoin &m, _)).
          + match &h' with | e | m end.
            * ipso (disjoin _, (disjoin _, (disjoin &e, _))).
            * modus aequans &IHr, &m |- found.
              match &found with | e | m' end.
              -- ipso (disjoin &e, _).
              -- ipso (disjoin _, (disjoin _, (disjoin _, &m'))).
        - intro h.
          match &h with | e | h1 end.
          + modus aequans &IHr, (disjoin &e, _) |- m.
            ipso (disjoin _, (disjoin _, &m)).
          + match &h1 with | m | h2 end.
            * ipso (disjoin &m, _).
            * match &h2 with | e | m end.
              -- ipso (disjoin _, (disjoin &e, _)).
              -- modus aequans &IHr, (disjoin _, &m) |- m'.
                ipso (disjoin _, (disjoin _, &m')).
      }
      ipso (Biconditional.transitivity &bm &shift).
Qed.

Module preservation. (* Tree.Avl.insertion.preservation *)

(* Tree.Avl.insertion.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Measured (insert compare a t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro m.
    ipso (construction.measurement Tree.Avl.Leaf &a Tree.Avl.Leaf I I).
  - intro m.
    let proof m0 := simpl &m.
    match &m0 with | _ m' end.
    match &m' with | ml mr end.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + modus ponens &IHl, &ml |- ml'.
      ipso (balancing.measurement (insert &compare &a &l) &b &r &ml' &mr).
    + ipso &m.
    + modus ponens &IHr, &mr |- mr'.
      ipso (balancing.measurement &l &b (insert &compare &a &r) &ml &mr').
Qed.

(* Tree.Avl.insertion.preservation.order *)
Theorem order
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Avl A), Ordered lt t -> Ordered lt (insert compare a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    simpl Ordered in |- *.
    simpl in |- *.
    ipso (conjoin I, (conjoin I, (conjoin I, I))).
  - intro o.
    simpl Ordered in &o.
    let proof o0 := simpl &o.
    match &o0 with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | ordl ordr end.
    simpl Ordered in |- *.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    (* [a] goes into the left subtree, and is below [b] as all of it is. *)
    + modus aequans (Ordered.comparison.strict.specification &a &b), &c |- ab.
      modus ponens &IHl, &ordl |- kept.
      lemma each
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (insert &compare &a &l)) -> &lt x &b.
      {
        intros x m.
        modus aequans (insertion.membership &C &a &x &l), &m |- w.
        match &w with | e | m' end.
        - leibniz &e in |- *.
          ipso &ab.
        - modus aequans
            (Tree.Binary.quantification.all.specification (fun (y : &A) . &lt y &b) (convert.into.tree &l)),
            &below
            |- under.
          ipso (&under &x &m').
      }
      modus aequans
        (Tree.Binary.quantification.all.specification
          (fun (y : &A) . &lt y &b) (convert.into.tree (insert &compare &a &l))),
        &each
        |- inserted.
      lemma on : Ordered &lt (node (insert &compare &a &l) &b &r).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &inserted, (conjoin &above, (conjoin &kept, &ordr))).
      }
      ipso
        (balancing.order
          (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
          (insert &compare &a &l) &b &r &on).
    + ipso &o.
    (* [a] goes into the right subtree, and is above [b] as all of it is. *)
    + modus aequans
        (Ordered.comparison.strict.transposition.specification &a &b), &c |- ba.
      modus ponens &IHr, &ordr |- kept.
      lemma each
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (insert &compare &a &r)) -> &lt &b x.
      {
        intros x m.
        modus aequans (insertion.membership &C &a &x &r), &m |- w.
        match &w with | e | m' end.
        - leibniz &e in |- *.
          ipso &ba.
        - modus aequans
            (Tree.Binary.quantification.all.specification (fun (y : &A) . &lt &b y) (convert.into.tree &r)),
            &above
            |- over.
          ipso (&over &x &m').
      }
      modus aequans
        (Tree.Binary.quantification.all.specification
          (fun (y : &A) . &lt &b y) (convert.into.tree (insert &compare &a &r))),
        &each
        |- inserted.
      lemma on : Ordered &lt (node &l &b (insert &compare &a &r)).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &below, (conjoin &inserted, (conjoin &ordl, &kept))).
      }
      ipso
        (balancing.order
          (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
          &l &b (insert &compare &a &r) &on).
Qed.

(* The balance of [insert compare a t] and its height are proved by one
 * induction: [balance] needs the subtree it receives to be at most two
 * apart from its sibling, which is what the height bound says, and the
 * height bound reads the rotation laws, which need that subtree balanced.
 *)
(* Tree.Avl.insertion.preservation.invariance *)
Lemma invariance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t ->
        Balanced (insert compare a t)
        /\ (height (insert compare a t) = height t \/ height (insert compare a t) = ++ (height t)).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intros m bt.
    simpl in |- *.
    ipso
      (conjoin
        (conjoin (disjoin (refl _), _), (conjoin I, I)),
        (disjoin _, (refl _))).
  - intros m bt.
    let proof m0 := simpl &m.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    let proof b0 := simpl &bt.
    match &b0 with | rel b' end.
    match &b' with | bl br end.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    (* [a] goes into the left subtree. *)
    + modus ponens &IHl, &ml |- IHl'.
      modus ponens &IHl', &bl |- ih.
      match &ih with | bl' g end.
      let proof ml' := insertion.preservation.measurement &compare &a &l &ml.
      lemma near
        : height (insert &compare &a &l) = height &r
          \/ height (insert &compare &a &l) = ++ (height &r)
          \/ height &r = ++ (height (insert &compare &a &l))
          \/ height (insert &compare &a &l) = ++ (++ (height &r))
          \/ height &r = ++ (++ (height (insert &compare &a &l))).
      {
        match &rel with | q | rel' end.
        - match &g with | k | k end.
          + ipso (disjoin (trans &k, &q), _).
          + leibniz &q in &k.
            ipso (disjoin _, (disjoin &k, _)).
        - match &rel' with | q | q end.
          + match &g with | k | k end.
            * ipso (disjoin _, (disjoin (trans &k, &q), _)).
            * leibniz &q in &k.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin &k, _)))).
          + match &g with | k | k end.
            * leibniz <- &k in &q.
              ipso (disjoin _, (disjoin _, (disjoin &q, _))).
            * ipso (disjoin (trans &k, (symm &q)), _).
      }
      divide et impera.
      * ipso (balancing.balance (insert &compare &a &l) &b &r &ml' &mr &bl' &br &near).
      * leibniz &e in |- *.
        simpl balance in |- *.
        match (Nat0.Fast.equal_to (height (insert &compare &a &l)) (++ (++ (height &r)))) with | | end |- t1.
        -- modus aequans
            (Ordered.comparison.equality.reflection
              (height (insert &compare &a &l)) (++ (++ (height &r)))),
            &t1
            |- e1.
          match &rel with | q | rel' end.
          ++ match &g with | k | k end.
              ** leibniz &k, &q in &e1.
                ex
                  (order_strict_distinction _ _
                    (Nat0.Fast.order.strict.transitivity
                      (incrementation_order_extensivity _) (incrementation_order_extensivity _))
                    &e1)
                  quodlibet.
              ** leibniz &k in &e1.
                let proof e1' := incrementation_injectivity _ _ &e1.
                leibniz &q in &e1'.
                ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1')
                  quodlibet.
          ++ match &rel' with | q | q end.
              ** match &g with | k | k end.
                --- leibniz &k, &q in &e1.
                    let proof e1' := incrementation_injectivity _ _ &e1.
                    ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1')
                      quodlibet.
                --- leibniz &q in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &r)) (height &r)),
                        (disjoin _, (incrementation_order_extensivity (height &r))))
                      in |- *.
                    leibniz <- &e1 in |- *.
                    ipso (rotation.right.growth (insert &compare &a &l) &b &r &ml' &bl' &e1).
              ** match &g with | k | k end.
                --- leibniz &k, &q in &e1.
                    ex
                      (order_strict_distinction _ _
                        (Nat0.Fast.order.strict.transitivity
                          (incrementation_order_extensivity _)
                          (Nat0.Fast.order.strict.transitivity
                            (incrementation_order_extensivity _)
                            (incrementation_order_extensivity _)))
                        &e1)
                      quodlibet.
                --- leibniz &k in &e1.
                    let proof e1' := incrementation_injectivity _ _ &e1.
                    leibniz &q in &e1'.
                    ex
                      (order_strict_distinction _ _
                        (Nat0.Fast.order.strict.transitivity
                          (incrementation_order_extensivity _)
                          (incrementation_order_extensivity _))
                        &e1')
                      quodlibet.
        -- match (Nat0.Fast.equal_to (height &r) (++ (++ (height (insert &compare &a &l))))) with | | end |- t2.
          ++ modus aequans
                (Ordered.comparison.equality.reflection
                  (height &r) (++ (++ (height (insert &compare &a &l))))),
                &t2
                |- e2.
              match &rel with | q | rel' end.
              ** match &g with | k | k end.
                --- leibniz &k, &q in &e2.
                    ex
                      (order_strict_distinction _ _
                        (Nat0.Fast.order.strict.transitivity
                          (incrementation_order_extensivity _)
                          (incrementation_order_extensivity _))
                        &e2)
                      quodlibet.
                --- leibniz &k, &q in &e2.
                    ex
                      (order_strict_distinction _ _
                        (Nat0.Fast.order.strict.transitivity
                          (incrementation_order_extensivity _)
                          (Nat0.Fast.order.strict.transitivity
                            (incrementation_order_extensivity _)
                            (incrementation_order_extensivity _)))
                        &e2)
                      quodlibet.
              ** match &rel' with | q | q end.
                --- match &g with | k | k end.
                    +++ leibniz &k, &q in &e2.
                        ex
                          (order_strict_distinction _ _
                            (Nat0.Fast.order.strict.transitivity
                              (incrementation_order_extensivity _)
                              (Nat0.Fast.order.strict.transitivity
                                (incrementation_order_extensivity _)
                                (incrementation_order_extensivity _)))
                            &e2)
                          quodlibet.
                    +++ leibniz &q in &k.
                        modus aequans
                          (Ordered.comparison.equality.reflection
                            (height (insert &compare &a &l)) (++ (++ (height &r)))),
                          &k
                          |- t.
                        leibniz &t in &t1.
                        ex &t1 quodlibet.
                --- match &g with | k | k end.
                    +++ leibniz &k, &q in &e2.
                        let proof e2' := incrementation_injectivity _ _ &e2.
                        ex
                          (order_strict_distinction _ _
                            (incrementation_order_extensivity _) &e2')
                          quodlibet.
                    +++ leibniz &k, &q in &e2.
                        let proof e2' := incrementation_injectivity _ _ &e2.
                        ex
                          (order_strict_distinction _ _
                            (Nat0.Fast.order.strict.transitivity
                              (incrementation_order_extensivity _)
                              (incrementation_order_extensivity _))
                            &e2')
                          quodlibet.
          ++ simpl node in |- *.
              simpl in |- *.
              match &rel with | q | rel' end.
              ** match &g with | k | k end.
                --- leibniz &k in |- *.
                    ipso (disjoin (refl _), _).
                --- leibniz &k in |- *.
                    leibniz &q in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &r)) (height &r)),
                        (disjoin _, (incrementation_order_extensivity (height &r))))
                      in |- *.
                    leibniz (Ordered.maximum.idempotence (height &r)) in |- *.
                    ipso (disjoin _, (refl _)).
              ** match &rel' with | q | q end.
                --- match &g with | k | k end.
                    +++ leibniz &k in |- *.
                        ipso (disjoin (refl _), _).
                    +++ leibniz &q in &k.
                        modus aequans
                          (Ordered.comparison.equality.reflection
                            (height (insert &compare &a &l)) (++ (++ (height &r)))),
                          &k
                          |- t.
                        leibniz &t in &t1.
                        ex &t1 quodlibet.
                --- match &g with | k | k end.
                    +++ leibniz &k in |- *.
                        ipso (disjoin (refl _), _).
                    +++ leibniz &k in |- *.
                        leibniz &q in |- *.
                        leibniz (Ordered.maximum.idempotence (++ (height &l))) in |- *.
                        leibniz
                          (Ordered.maximum.commutativity (height &l) (++ (height &l)))
                          in |- *.
                        leibniz
                          (modus aequans
                            (Ordered.maximum.specification (++ (height &l)) (height &l)),
                            (disjoin _, (incrementation_order_extensivity (height &l))))
                          in |- *.
                        ipso (disjoin (refl _), _).
    (* [a] is [b], already in the tree: nothing changes. *)
    + simpl in |- *.
      ipso (conjoin &bt, (disjoin (refl _), _)).
    (* [a] goes into the right subtree. *)
    + modus ponens &IHr, &mr |- IHr'.
      modus ponens &IHr', &br |- ih.
      match &ih with | br' g end.
      let proof mr' := insertion.preservation.measurement &compare &a &r &mr.
      lemma near
        : height &l = height (insert &compare &a &r)
          \/ height &l = ++ (height (insert &compare &a &r))
          \/ height (insert &compare &a &r) = ++ (height &l)
          \/ height &l = ++ (++ (height (insert &compare &a &r)))
          \/ height (insert &compare &a &r) = ++ (++ (height &l)).
      {
        match &rel with | q | rel' end.
        - match &g with | k | k end.
          + ipso (disjoin (trans &q, (symm &k)), _).
          + leibniz <- &q in &k.
            ipso (disjoin _, (disjoin _, (disjoin &k, _))).
        - match &rel' with | q | q end.
          + match &g with | k | k end.
            * leibniz <- &k in &q.
              ipso (disjoin _, (disjoin &q, _)).
            * ipso (disjoin (trans &q, (symm &k)), _).
          + match &g with | k | k end.
            * ipso (disjoin _, (disjoin _, (disjoin (trans &k, &q), _))).
            * leibniz &q in &k.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin _, &k)))).
      }
      divide et impera.
      * ipso (balancing.balance &l &b (insert &compare &a &r) &ml &mr' &bl &br' &near).
      * leibniz &e in |- *.
        simpl balance in |- *.
        match (Nat0.Fast.equal_to (height &l) (++ (++ (height (insert &compare &a &r))))) with | | end |- t1.
        -- modus aequans
            (Ordered.comparison.equality.reflection
              (height &l) (++ (++ (height (insert &compare &a &r))))),
            &t1
            |- e1.
          match &rel with | q | rel' end.
          ++ match &g with | k | k end.
              ** leibniz &k in &e1.
                leibniz <- &q in &e1.
                ex
                  (order_strict_distinction _ _
                    (Nat0.Fast.order.strict.transitivity
                      (incrementation_order_extensivity _) (incrementation_order_extensivity _))
                    &e1)
                  quodlibet.
              ** leibniz &k in &e1.
                leibniz <- &q in &e1.
                ex
                  (order_strict_distinction _ _
                    (Nat0.Fast.order.strict.transitivity
                      (incrementation_order_extensivity _)
                      (Nat0.Fast.order.strict.transitivity
                        (incrementation_order_extensivity _)
                        (incrementation_order_extensivity _)))
                    &e1)
                  quodlibet.
          ++ match &rel' with | q | q end.
              ** match &g with | k | k end.
                --- leibniz &k, &q in &e1.
                    let proof e1' := incrementation_injectivity _ _ &e1.
                    ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e1')
                      quodlibet.
                --- leibniz &k, &q in &e1.
                    let proof e1' := incrementation_injectivity _ _ &e1.
                    ex
                      (order_strict_distinction _ _
                        (Nat0.Fast.order.strict.transitivity
                          (incrementation_order_extensivity _)
                          (incrementation_order_extensivity _))
                        &e1')
                      quodlibet.
              ** match &g with | k | k end.
                --- leibniz &k, &q in &e1.
                    ex
                      (order_strict_distinction _ _
                        (Nat0.Fast.order.strict.transitivity
                          (incrementation_order_extensivity _)
                          (Nat0.Fast.order.strict.transitivity
                            (incrementation_order_extensivity _)
                            (incrementation_order_extensivity _)))
                        &e1)
                      quodlibet.
                --- leibniz &k, &q in &e1.
                    ex
                      (order_strict_distinction _ _
                        (Nat0.Fast.order.strict.transitivity
                          (incrementation_order_extensivity _)
                          (Nat0.Fast.order.strict.transitivity
                            (incrementation_order_extensivity _)
                            (Nat0.Fast.order.strict.transitivity
                              (incrementation_order_extensivity _)
                              (incrementation_order_extensivity _))))
                        &e1)
                      quodlibet.
        -- match (Nat0.Fast.equal_to (height (insert &compare &a &r)) (++ (++ (height &l)))) with | | end |- t2.
          ++ modus aequans
                (Ordered.comparison.equality.reflection
                  (height (insert &compare &a &r)) (++ (++ (height &l)))),
                &t2
                |- e2.
              match &rel with | q | rel' end.
              ** match &g with | k | k end.
                --- leibniz &k in &e2.
                    leibniz <- &q in &e2.
                    ex
                      (order_strict_distinction _ _
                        (Nat0.Fast.order.strict.transitivity
                          (incrementation_order_extensivity _)
                          (incrementation_order_extensivity _))
                        &e2)
                      quodlibet.
                --- leibniz &k in &e2.
                    let proof e2' := incrementation_injectivity _ _ &e2.
                    leibniz <- &q in &e2'.
                    ex (order_strict_distinction _ _ (incrementation_order_extensivity _) &e2')
                      quodlibet.
              ** match &rel' with | q | q end.
                --- match &g with | k | k end.
                    +++ leibniz &k in &e2.
                        leibniz &q in &e2.
                        ex
                          (order_strict_distinction _ _
                            (Nat0.Fast.order.strict.transitivity
                              (incrementation_order_extensivity _)
                              (Nat0.Fast.order.strict.transitivity
                                (incrementation_order_extensivity _)
                                (incrementation_order_extensivity _)))
                            &e2)
                          quodlibet.
                    +++ leibniz &k in &e2.
                        let proof e2' := incrementation_injectivity _ _ &e2.
                        leibniz &q in &e2'.
                        ex
                          (order_strict_distinction _ _
                            (Nat0.Fast.order.strict.transitivity
                              (incrementation_order_extensivity _)
                              (incrementation_order_extensivity _))
                            &e2')
                          quodlibet.
                --- match &g with | k | k end.
                    +++ leibniz &k in &e2.
                        leibniz &q in &e2.
                        let proof e2' := incrementation_injectivity _ _ &e2.
                        ex
                          (order_strict_distinction _ _
                            (incrementation_order_extensivity _) &e2')
                          quodlibet.
                    +++ leibniz &q in |- *.
                        leibniz
                          (Ordered.maximum.commutativity (height &l) (++ (height &l)))
                          in |- *.
                        leibniz
                          (modus aequans
                            (Ordered.maximum.specification (++ (height &l)) (height &l)),
                            (disjoin _, (incrementation_order_extensivity (height &l))))
                          in |- *.
                        leibniz <- &e2 in |- *.
                        ipso (rotation.left.growth &l &b (insert &compare &a &r) &mr' &br' &e2).
          ++ simpl node in |- *.
              simpl in |- *.
              match &rel with | q | rel' end.
              ** match &g with | k | k end.
                --- leibniz &k in |- *.
                    ipso (disjoin (refl _), _).
                --- leibniz &k in |- *.
                    leibniz &q in |- *.
                    leibniz
                      (Ordered.maximum.commutativity (height &r) (++ (height &r)))
                      in |- *.
                    leibniz
                      (modus aequans
                        (Ordered.maximum.specification (++ (height &r)) (height &r)),
                        (disjoin _, (incrementation_order_extensivity (height &r))))
                      in |- *.
                    leibniz (Ordered.maximum.idempotence (height &r)) in |- *.
                    ipso (disjoin _, (refl _)).
              ** match &rel' with | q | q end.
                --- match &g with | k | k end.
                    +++ leibniz &k in |- *.
                        ipso (disjoin (refl _), _).
                    +++ leibniz &k in |- *.
                        leibniz &q in |- *.
                        leibniz (Ordered.maximum.idempotence (++ (height &r))) in |- *.
                        leibniz
                          (modus aequans
                            (Ordered.maximum.specification (++ (height &r)) (height &r)),
                            (disjoin _, (incrementation_order_extensivity (height &r))))
                          in |- *.
                        ipso (disjoin (refl _), _).
                --- match &g with | k | k end.
                    +++ leibniz &k in |- *.
                        ipso (disjoin (refl _), _).
                    +++ leibniz &q in &k.
                        modus aequans
                          (Ordered.comparison.equality.reflection
                            (height (insert &compare &a &r)) (++ (++ (height &l)))),
                          &k
                          |- t.
                        leibniz &t in &t2.
                        ex &t2 quodlibet.
Qed.

(* Tree.Avl.insertion.preservation.balance *)
Theorem balance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t -> Balanced (insert compare a t).
Proof.
  intros A compare a t m bt.
  match (insertion.preservation.invariance &compare &a &t &m &bt) with | kept _ end.
  ipso &kept.
Qed.

End preservation. (* Tree.Avl.insertion.preservation *)

(* Tree.Avl.insertion.growth *)
Theorem growth
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t ->
      height (insert compare a t) = height t \/ height (insert compare a t) = ++ (height t).
Proof.
  intros A compare a t m bt.
  match (insertion.preservation.invariance &compare &a &t &m &bt) with | _ grown end.
  ipso &grown.
Qed.

(* [test.member] and [insert] walk the same path, so the size laws read the
 * tree's shape alone and ask for no ordered tree.
 *)
Module size. (* Tree.Avl.insertion.size *)

(* Tree.Avl.insertion.size.growth *)
Theorem growth
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      test.member compare a t = false ->
      Tree.Binary.size (convert.into.tree (insert compare a t)) = ++ (Tree.Binary.size (convert.into.tree t)).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) n end per Tree.Avl.induction.
  - intro e.
    quod idem est.
  - intro e.
    simpl in &e.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + leibniz (balancing.size (insert &compare &a &l) &b &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHl &e) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l)) in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r)) in |- *.
      leibniz (Nat0.incrementation.specification &x),
              (Nat0.addition.associativity 1%n0 &x &y),
              <- (Nat0.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + leibniz (balancing.size &l &b (insert &compare &a &r)) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHr &e) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l)) in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r)) in |- *.
      leibniz (Nat0.incrementation.specification &y),
              (Nat0.addition.left.commutativity &x 1%n0 &y),
              <- (Nat0.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
Qed.

(* Tree.Avl.insertion.size.invariance *)
Theorem invariance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      test.member compare a t = true ->
      Tree.Binary.size (convert.into.tree (insert compare a t)) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) n end per Tree.Avl.induction.
  - intro e.
    ex &e quodlibet.
  - intro e.
    simpl in &e.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + leibniz (balancing.size (insert &compare &a &l) &b &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHl &e) in |- *.
      quod idem est.
    + quod idem est.
    + leibniz (balancing.size &l &b (insert &compare &a &r)) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHr &e) in |- *.
      quod idem est.
Qed.

End size. (* Tree.Avl.insertion.size *)

End insertion. (* Tree.Avl.insertion *)

Module popping. (* Tree.Avl.popping *)

Module minimum. (* Tree.Avl.popping.minimum *)

Module absence. (* Tree.Avl.popping.minimum.absence *)

(* Tree.Avl.popping.minimum.absence.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A), pop.minimum t = None <-> t = Tree.Avl.Leaf.
Proof.
  intros A t.
  divide et impera.
  - match &t with | Leaf | Node l a r h end.
    + intro e.
      quod idem est.
    + simpl in |- *.
      match (pop.minimum &l) with | None | Some p end |- found.
      * intro e.
        ex &e quodlibet.
      * match &p with | m l' end.
        intro e.
        ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End absence. (* Tree.Avl.popping.minimum.absence *)

(* This law asks for no ordered tree: on any tree, the element taken out
 * and the tree that is left hold what the tree held.
 *)
(* Tree.Avl.popping.minimum.membership *)
Theorem membership
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      pop.minimum t = Some (Product.introduction m rest) ->
      forall (b : A),
        Tree.Binary.Contains b (convert.into.tree t) <-> b = m \/ Tree.Binary.Contains b (convert.into.tree rest).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) n end per Tree.Avl.induction.
  - intros m rest e b.
    ex &e quodlibet.
  - intros m rest.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intros e b.
      modus aequans (popping.minimum.absence.specification &l), &found |- empty.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | am rr end.
      leibniz &empty in |- *.
      leibniz <- &am, <- &rr in |- *.
      simpl in |- *.
      divide et impera.
      * intro h.
        match &h with | f | h' end.
        -- ex &f quodlibet.
        -- ipso &h'.
      * intro h.
        ipso (disjoin _, &h).
    + match &p with | m' l' end.
      intros e b.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | mm nr end.
      leibniz <- &mm, <- &nr in |- *.
      let proof bm := balancing.membership &l' &a &r &b.
      simpl node in &bm.
      simpl in &bm.
      let proof spec
        := &IHl &m' &l' (refl (Some (Product.introduction &m' &l'))) &b.
      divide et impera.
      * intro h.
        match &h with | inside | others end.
        -- modus aequans &spec, &inside |- d.
          match &d with | least | kept end.
          ++ ipso (disjoin &least, _).
          ++ modus aequans &bm, (disjoin &kept, _) |- now.
              ipso (disjoin _, &now).
        -- modus aequans &bm, (disjoin _, &others) |- now.
          ipso (disjoin _, &now).
      * intro h.
        match &h with | least | h' end.
        -- modus aequans &spec, (disjoin &least, _) |- inside.
          ipso (disjoin &inside, _).
        -- modus aequans &bm, &h' |- h''.
          match &h'' with | kept | others end.
          ++ modus aequans &spec, (disjoin _, &kept) |- inside.
              ipso (disjoin &inside, _).
          ++ ipso (disjoin _, &others).
Qed.

(* Transitivity is the one property of [lt] this law reads, so it takes
 * that alone and no comparison.
 *)
(* Tree.Avl.popping.minimum.minimality *)
Theorem minimality
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Avl A) (m : A) (rest : Avl A),
        Ordered lt t -> pop.minimum t = Some (Product.introduction m rest) ->
        Tree.Binary.All (fun (b : A) . lt m b) (convert.into.tree rest).
Proof.
  intros A lt transitive t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intros m rest o e.
    ex &e quodlibet.
  - intros m rest o.
    simpl Ordered in &o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | am rr end.
      leibniz <- &am, <- &rr in |- *.
      ipso &above.
    (* The element taken out is in the left subtree, so it is below [a],
     * and through [a] below all of the right subtree.
     *)
    + match &p with | m' l' end.
      intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | mm nr end.
      leibniz <- &mm, <- &nr in |- *.
      let proof smaller
        := &IHl &m' &l' &lower (refl (Some (Product.introduction &m' &l'))).
      lemma inside : Tree.Binary.Contains &m' (convert.into.tree &l).
      {
        modus aequans
          (popping.minimum.membership &l &m' &l' &found &m'), (disjoin (refl &m'), _)
          |- member.
        ipso &member.
      }
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (b : &A) . &lt b &a) (convert.into.tree &l)),
        &below
        |- each.
      let proof ma : &lt &m' &a := &each &m' &inside.
      lemma beyond : Tree.Binary.All (fun (b : &A) . &lt &m' b) (convert.into.tree &r).
      {
        ipso
          (Tree.Binary.quantification.all.monotonicity
            (fun (b : &A) (ab : &lt &a b) . &transitive &m' &a b &ma ab) &above).
      }
      lemma whole : Tree.Binary.All (fun (b : &A) . &lt &m' b) (convert.into.tree (node &l' &a &r)).
      {
        simpl node in |- *.
        simpl in |- *.
        ipso (conjoin &smaller, (conjoin &ma, &beyond)).
      }
      modus aequans
        (Tree.Binary.quantification.all.specification
          (fun (b : &A) . &lt &m' b) (convert.into.tree (node &l' &a &r))),
        &whole
        |- every.
      lemma moved
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (balance &l' &a &r)) -> &lt &m' x.
      {
        intros x member.
        modus aequans (balancing.membership &l' &a &r &x), &member |- there.
        ipso (&every &x &there).
      }
      modus aequans
        (Tree.Binary.quantification.all.specification
          (fun (b : &A) . &lt &m' b) (convert.into.tree (balance &l' &a &r))),
        &moved
        |- done.
      ipso &done.
Qed.

Module preservation. (* Tree.Avl.popping.minimum.preservation *)

(* What is left of the left subtree was in it, so it is still below [a]. *)
(* Tree.Avl.popping.minimum.preservation.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : Avl A) (m : A) (rest : Avl A),
        Ordered lt t -> pop.minimum t = Some (Product.introduction m rest) -> Ordered lt rest.
Proof.
  intros A lt transitive t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intros m rest o e.
    ex &e quodlibet.
  - intros m rest o.
    simpl Ordered in &o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | am rr end.
      leibniz <- &rr in |- *.
      ipso &upper.
    + match &p with | m' l' end.
      intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | mm nr end.
      leibniz <- &nr in |- *.
      let proof kept
        := &IHl &m' &l' &lower (refl (Some (Product.introduction &m' &l'))).
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (b : &A) . &lt b &a) (convert.into.tree &l)),
        &below
        |- each.
      lemma every : forall (x : &A), Tree.Binary.Contains x (convert.into.tree &l') -> &lt x &a.
      {
        intros x member.
        modus aequans (popping.minimum.membership &l &m' &l' &found &x), (disjoin _, &member)
          |- inside.
        ipso (&each &x &inside).
      }
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (b : &A) . &lt b &a) (convert.into.tree &l')),
        &every
        |- smaller.
      lemma on : Ordered &lt (node &l' &a &r).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &smaller, (conjoin &above, (conjoin &kept, &upper))).
      }
      ipso (balancing.order &transitive &l' &a &r &on).
Qed.

(* Tree.Avl.popping.minimum.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      Measured t -> pop.minimum t = Some (Product.introduction m rest) -> Measured rest.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intros m rest mt e.
    ex &e quodlibet.
  - intros m rest mt.
    let proof m0 := simpl &mt.
    match &m0 with | _ m' end.
    match &m' with | ml mr end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | am rr end.
      leibniz <- &rr in |- *.
      ipso &mr.
    + match &p with | m'' l' end.
      intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | mm nr end.
      leibniz <- &nr in |- *.
      let proof ml'
        := &IHl &m'' &l' &ml (refl (Some (Product.introduction &m'' &l'))).
      ipso (balancing.measurement &l' &a &r &ml' &mr).
Qed.

(* The balance of what [pop.minimum] leaves and its height are proved by one
 * induction, as for [insert]: the height bound keeps the two subtrees of
 * each rebuilt node within [balance]'s reach.
 *)
(* Tree.Avl.popping.minimum.preservation.invariance *)
Lemma invariance
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      Measured t -> Balanced t -> pop.minimum t = Some (Product.introduction m rest) ->
      Balanced rest /\ (height rest = height t \/ ++ (height rest) = height t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intros m rest mt bt e.
    ex &e quodlibet.
  - intros m rest mt bt.
    let proof m0 := simpl &mt.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    let proof b0 := simpl &bt.
    match &b0 with | rel b' end.
    match &b' with | bl br end.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e'.
      modus aequans (popping.minimum.absence.specification &l), &found |- empty.
      match (Product.introduction.injectivity (Option.some.injectivity &e')) with | am rr end.
      leibniz <- &rr in |- *.
      divide et impera.
      * ipso &br.
      * leibniz &e in |- *.
        leibniz &empty in |- *.
        let proof z : height (@Tree.Avl.Leaf &A) = Nat0.Fast.Zero := refl _.
        leibniz &z in |- *.
        match (Nat0.Fast.maximum.identity (height &r)) with | left _ end.
        leibniz &left in |- *.
        ipso (disjoin _, (refl _)).
    + match &p with | m'' l' end.
      intro e'.
      match (Product.introduction.injectivity (Option.some.injectivity &e')) with | mm nr end.
      leibniz <- &nr in |- *.
      let proof ml' := popping.minimum.preservation.measurement &l &m'' &l' &ml &found.
      let proof ih
        := &IHl &m'' &l' &ml &bl (refl (Some (Product.introduction &m'' &l'))).
      match &ih with | bl' g end.
      lemma near
        : height &l' = height &r
          \/ height &l' = ++ (height &r)
          \/ height &r = ++ (height &l')
          \/ height &l' = ++ (++ (height &r))
          \/ height &r = ++ (++ (height &l')).
      {
        match &rel with | q | rel' end.
        - match &g with | k | k end.
          + ipso (disjoin (trans &k, &q), _).
          + ipso (disjoin _, (disjoin _, (disjoin (symm (trans &k, &q)), _))).
        - match &rel' with | q | q end.
          + match &g with | k | k end.
            * ipso (disjoin _, (disjoin (trans &k, &q), _)).
            * ipso (disjoin (incrementation_injectivity _ _ (trans &k, &q)), _).
          + match &g with | k | k end.
            * leibniz <- &k in &q.
              ipso (disjoin _, (disjoin _, (disjoin &q, _))).
            * leibniz (symm &k) in &q.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin _, &q)))).
      }
      divide et impera.
      * ipso (balancing.balance &l' &a &r &ml' &mr &bl' &br &near).
      * leibniz &e in |- *.
        ipso (balancing.shrinkage.left &l' &a &r (height &l) &mr &br &rel &g).
Qed.

(* Tree.Avl.popping.minimum.preservation.balance *)
Theorem balance
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      Measured t -> Balanced t -> pop.minimum t = Some (Product.introduction m rest) ->
      Balanced rest.
Proof.
  intros A t m rest mt bt e.
  match (popping.minimum.preservation.invariance &t &m &rest &mt &bt &e) with | kept _ end.
  ipso &kept.
Qed.

End preservation. (* Tree.Avl.popping.minimum.preservation *)

(* Tree.Avl.popping.minimum.shrinkage *)
Theorem shrinkage
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      Measured t -> Balanced t -> pop.minimum t = Some (Product.introduction m rest) ->
      height rest = height t \/ ++ (height rest) = height t.
Proof.
  intros A t m rest mt bt e.
  match (popping.minimum.preservation.invariance &t &m &rest &mt &bt &e) with | _ shrunk end.
  ipso &shrunk.
Qed.

(* Tree.Avl.popping.minimum.size *)
Theorem size
  : forall {A : Type} (t : Avl A) (m : A) (rest : Avl A),
      pop.minimum t = Some (Product.introduction m rest) ->
      ++ (Tree.Binary.size (convert.into.tree rest)) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) n end per Tree.Avl.induction.
  - intros m rest e.
    ex &e quodlibet.
  - intros m rest.
    simpl in |- *.
    match (pop.minimum &l) with | None | Some p end |- found.
    + intro e.
      modus aequans (popping.minimum.absence.specification &l), &found |- empty.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | am rr end.
      leibniz &empty, <- &rr in |- *.
      quod idem est.
    + match &p with | m' l' end.
      intro e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with | mm nr end.
      let proof spec
        := &IHl &m' &l' (refl (Some (Product.introduction &m' &l'))).
      leibniz <- &nr, (balancing.size &l' &a &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz <- &spec in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l')) in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r)) in |- *.
      leibniz (Nat0.incrementation.specification &x),
              (Nat0.addition.associativity 1%n0 &x &y),
              <- (Nat0.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
Qed.

End minimum. (* Tree.Avl.popping.minimum *)

End popping. (* Tree.Avl.popping *)

Module joining. (* Tree.Avl.joining *)

(* Tree.Avl.joining.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (r : Avl A) (b : A),
      Tree.Binary.Contains b (convert.into.tree (join l r))
      <-> Tree.Binary.Contains b (convert.into.tree l) \/ Tree.Binary.Contains b (convert.into.tree r).
Proof.
  intros A l r b.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - modus aequans (popping.minimum.absence.specification &r), &found |- empty.
    leibniz &empty in |- *.
    simpl in |- *.
    divide et impera.
    + intro h.
      ipso (disjoin &h, _).
    + intro h.
      match &h with | m | f end.
      * ipso &m.
      * ex &f quodlibet.
  - match &p with | m r' end.
    let proof bm := balancing.membership &l &m &r' &b.
    simpl node in &bm.
    simpl in &bm.
    let proof spec := popping.minimum.membership &r &m &r' &found &b.
    divide et impera.
    + intro h.
      modus aequans &bm, &h |- h'.
      match &h' with | inside | rest end.
      * ipso (disjoin &inside, _).
      * ipso (disjoin _, (modus aequans &spec, &rest)).
    + intro h.
      match &h with | inside | beyond end.
      * modus aequans &bm, (disjoin &inside, _) |- now.
        ipso &now.
      * modus aequans &spec, &beyond |- rest.
        modus aequans &bm, (disjoin _, &rest) |- now.
        ipso &now.
Qed.

(* Tree.Avl.joining.size *)
Theorem size
  : forall {A : Type} (l : Avl A) (r : Avl A),
      Tree.Binary.size (convert.into.tree (join l r))
      = Tree.Binary.size (convert.into.tree l) + Tree.Binary.size (convert.into.tree r).
Proof.
  intros A l r.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - modus aequans (popping.minimum.absence.specification &r), &found |- empty.
    leibniz &empty in |- *.
    simpl in |- *.
    match (Nat0.Fast.addition.identity (Tree.Binary.size (convert.into.tree &l))) with | _ ri end.
    leibniz &ri in |- *.
    quod idem est.
  - match &p with | m r' end.
    let proof spec := popping.minimum.size &r &m &r' &found.
    leibniz (balancing.size &l &m &r') in |- *.
    simpl node in |- *.
    simpl in |- *.
    leibniz <- &spec in |- *.
    mutatis mutandis in |- *.
    let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l)) in |- *.
    let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r')) in |- *.
    leibniz (Nat0.incrementation.specification &y),
            (Nat0.addition.left.commutativity &x 1%n0 &y),
            <- (Nat0.incrementation.specification (&x + &y)%n0) in |- *.
    quod idem est.
Qed.

Module preservation. (* Tree.Avl.joining.preservation *)

(* [b] stands between the two trees: every element of [l] is below it, and
 * every element of [r] above it.
 *)
(* Tree.Avl.joining.preservation.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (b : A) (l : Avl A) (r : Avl A),
        Tree.Binary.All (fun (x : A) . lt x b) (convert.into.tree l) ->
        Tree.Binary.All (fun (x : A) . lt b x) (convert.into.tree r) ->
        Ordered lt l -> Ordered lt r -> Ordered lt (join l r).
Proof.
  intros A lt transitive b l r below above lower upper.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - ipso &lower.
  - match &p with | m r' end.
    lemma inside : Tree.Binary.Contains &m (convert.into.tree &r).
    {
      modus aequans
        (popping.minimum.membership &r &m &r' &found &m), (disjoin (refl &m), _)
        |- member.
      ipso &member.
    }
    modus aequans
      (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt &b x) (convert.into.tree &r)),
      &above
      |- each.
    let proof bm : &lt &b &m := &each &m &inside.
    lemma smaller : Tree.Binary.All (fun (x : &A) . &lt x &m) (convert.into.tree &l).
    {
      ipso
        (Tree.Binary.quantification.all.monotonicity
          (fun (x : &A) (xb : &lt x &b) . &transitive x &b &m xb &bm) &below).
    }
    let proof larger := popping.minimum.minimality &transitive &r &m &r' &upper &found.
    let proof kept := popping.minimum.preservation.order &transitive &r &m &r' &upper &found.
    lemma on : Ordered &lt (node &l &m &r').
    {
      simpl Ordered, node in |- *.
      simpl in |- *.
      ipso (conjoin &smaller, (conjoin &larger, (conjoin &lower, &kept))).
    }
    ipso (balancing.order &transitive &l &m &r' &on).
Qed.

(* Tree.Avl.joining.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (r : Avl A),
      Measured l -> Measured r -> Measured (join l r).
Proof.
  intros A l r ml mr.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - ipso &ml.
  - match &p with | m r' end.
    ipso
      (balancing.measurement &l &m &r'
        &ml (popping.minimum.preservation.measurement &r &m &r' &mr &found)).
Qed.

(* The two trees are within one level of each other, as the subtrees of a
 * balanced node are.
 *)
(* Tree.Avl.joining.preservation.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r ->
      height l = height r \/ height l = ++ (height r) \/ height r = ++ (height l) ->
      Balanced (join l r).
Proof.
  intros A l r ml mr bl br rel.
  simpl join in |- *.
  match (pop.minimum &r) with | None | Some p end |- found.
  - ipso &bl.
  - match &p with | m r' end.
    let proof mr' := popping.minimum.preservation.measurement &r &m &r' &mr &found.
    let proof inv := popping.minimum.preservation.invariance &r &m &r' &mr &br &found.
    match &inv with | br' g end.
    lemma near
      : height &l = height &r'
        \/ height &l = ++ (height &r')
        \/ height &r' = ++ (height &l)
        \/ height &l = ++ (++ (height &r'))
        \/ height &r' = ++ (++ (height &l)).
    {
      match &rel with | q | rel' end.
      - match &g with | k | k end.
        + ipso (disjoin (trans &q, (symm &k)), _).
        + ipso (disjoin _, (disjoin (trans &q, (symm &k)), _)).
      - match &rel' with | q | q end.
        + match &g with | k | k end.
          * leibniz <- &k in &q.
            ipso (disjoin _, (disjoin &q, _)).
          * leibniz (symm &k) in &q.
            ipso (disjoin _, (disjoin _, (disjoin _, (disjoin &q, _)))).
        + match &g with | k | k end.
          * ipso (disjoin _, (disjoin _, (disjoin (trans &k, &q), _))).
          * ipso (disjoin (symm (incrementation_injectivity _ _ (trans &k, &q))), _).
    }
    ipso (balancing.balance &l &m &r' &ml &mr' &bl &br' &near).
Qed.

End preservation. (* Tree.Avl.joining.preservation *)

End joining. (* Tree.Avl.joining *)

(* Laws of [Nat0] stated for [Nat0.Fast], and facts on heights, which the
 * laws of [link] share.
 *)
(* Tree.Avl.incrementation_order_discreteness *)
Local Lemma incrementation_order_discreteness
  : forall (m : Nat0.Fast) (n : Nat0.Fast), m < ++ n -> m <= n.
Proof.
  intros m n h.
  mutatis mutandis in &h |- *.
  let n' := Nat0.Fast.convert.into.nat0 &n in *.
  let m' := Nat0.Fast.convert.into.nat0 &m in *.
  leibniz
    (Nat0.incrementation.specification &n'),
    (Nat0.addition.commutativity (Nat0.Positive Nat.One) &n')
    in &h.
  ipso (modus aequans (Nat0.order.discreteness &m' &n'), &h).
Qed.

(* Tree.Avl.incrementation_order_twice *)
Local Lemma incrementation_order_twice : forall (n : Nat0.Fast), n < ++ (++ n).
Proof.
  intros n.
  ipso
    (Ordered.transitivity &n (++ &n) (++ (++ &n))
      (incrementation_order_extensivity &n) (incrementation_order_extensivity (++ &n))).
Qed.

(* Tree.Avl.maximum_incrementation *)
Local Lemma maximum_incrementation
  : forall (n : Nat0.Fast), Nat0.Fast.max (++ n) n = ++ n /\ Nat0.Fast.max n (++ n) = ++ n.
Proof.
  intros n.
  lemma left : Nat0.Fast.max (++ &n) &n = ++ &n.
  {
    lemma r : Closure.Reflexive Nat0.Fast.LessThan &n (++ &n).
    {
      simpl Closure.Reflexive in |- *.
      ipso (disjoin _, (incrementation_order_extensivity &n)).
    }
    ipso (modus aequans (Ordered.maximum.specification (++ &n) &n), &r).
  }
  lemma right : Nat0.Fast.max &n (++ &n) = ++ &n.
  {
    leibniz (Ordered.maximum.commutativity &n (++ &n)) in |- *.
    ipso &left.
  }
  ipso (conjoin &left, &right).
Qed.

(* Tree.Avl.strict_decision *)
Local Lemma strict_decision : forall (m : Nat0.Fast) (n : Nat0.Fast), m < n \/ ~ (m < n).
Proof.
  intros m n.
  match (Nat0.Fast.compare &m &n) with | | | end |- c.
  - ipso (disjoin (modus aequans (Ordered.comparison.strict.specification &m &n), &c), _).
  - let proof e := modus aequans (Ordered.comparison.equality.specification &m &n), &c.
    lemma n' : ~ (&m < &n).
    {
      simpl (~ _) in |- *.
      intro g.
      leibniz &e in &g.
      ex (Ordered.order.strict.irreflexivity &n &g) quodlibet.
    }
    ipso (disjoin _, &n').
  - let proof g' := modus aequans (Ordered.comparison.strict.transposition.specification &m &n), &c.
    ipso (disjoin _, (Order.Partial.Strict.asymmetry &n &m &g')).
Qed.

(* Tree.Avl.zero_exclusion *)
Local Lemma zero_exclusion : forall (n : Nat0.Fast), ~ (++ n < 0).
Proof.
  intros n.
  simpl (~ _) in |- *.
  intro g.
  let proof z := Ordered.transitivity 0 (++ &n) 0 (incrementation_order_positivity &n) &g.
  ex (Ordered.order.strict.irreflexivity 0 &z) quodlibet.
Qed.

(* What is not below [z] and not more than one above it is [z] or one above. *)
(* Tree.Avl.closeness *)
Local Lemma closeness
  : forall (z : Nat0.Fast) (w : Nat0.Fast), z <= w -> ~ (++ z < w) -> w = z \/ w = ++ z.
Proof.
  intros z w le n.
  match (Nat0.Fast.compare (++ &z) &w) with | | | end |- c.
  - let proof g := modus aequans (Ordered.comparison.strict.specification (++ &z) &w), &c.
    ex (&n &g) quodlibet.
  - let proof e := modus aequans (Ordered.comparison.equality.specification (++ &z) &w), &c.
    ipso (disjoin _, (symm &e)).
  - let proof g
      := modus aequans (Ordered.comparison.strict.transposition.specification (++ &z) &w), &c.
    let proof wz := incrementation_order_discreteness &w &z &g.
    simpl (_ <= _), Closure.Reflexive in &wz, &le.
    match &wz with | e | s end.
    + ipso (disjoin &e, _).
    + match &le with | e' | s' end.
      * ipso (disjoin (symm &e'), _).
      * ex (Order.Partial.Strict.asymmetry &w &z &s &s') quodlibet.
Qed.

(* A tree more than one level above [z] whose root has the children [x] and
 * [y], equal or one apart, has a [y] no lower than [z].
 *)
(* Tree.Avl.descent_bound *)
Local Lemma descent_bound
  : forall (x : Nat0.Fast) (y : Nat0.Fast) (z : Nat0.Fast),
      x = y \/ x = ++ y \/ y = ++ x -> ++ z < ++ (Nat0.Fast.max x y) -> z <= y.
Proof.
  intros x y z rel g.
  let proof g' := incrementation_order_discreteness (++ &z) (Nat0.Fast.max &x &y) &g.
  lemma zm : &z < Nat0.Fast.max &x &y.
  {
    simpl (_ <= _), Closure.Reflexive in &g'.
    match &g' with | e | s end.
    - leibniz <- &e in |- *.
      ipso (incrementation_order_extensivity &z).
    - let proof zz := incrementation_order_extensivity &z.
      ipso (Ordered.transitivity &z (++ &z) (Nat0.Fast.max &x &y) &zz &s).
  }
  simpl (_ <= _), Closure.Reflexive in |- *.
  match &rel with | e | rel' end.
  - leibniz &e, (Ordered.maximum.idempotence &y) in &zm.
    ipso (disjoin _, &zm).
  - match &rel' with | e | e end.
    + leibniz &e in &zm.
      match (maximum_incrementation &y) with | m1 m2 end.
      leibniz &m1 in &zm.
      let proof d := incrementation_order_discreteness &z &y &zm.
      ipso &d.
    + leibniz &e in &zm.
      match (maximum_incrementation &x) with | m1 m2 end.
      leibniz &m2 in &zm.
      leibniz <- &e in &zm.
      ipso (disjoin _, &zm).
Qed.

(* Heights two apart are none of equal and one apart. *)
(* Tree.Avl.gap_exclusion *)
Local Lemma gap_exclusion
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      m = ++ (++ n) -> m = n \/ m = ++ n \/ n = ++ m -> Falsum.
Proof.
  intros m n e rel.
  match &rel with | f | rel' end.
  - leibniz &f in &e.
    ex (order_strict_distinction &n (++ (++ &n)) (incrementation_order_twice &n) &e) quodlibet.
  - match &rel' with | f | f end.
    + leibniz &f in &e.
      let proof e' := incrementation_injectivity &n (++ &n) &e.
      ex (order_strict_distinction &n (++ &n) (incrementation_order_extensivity &n) &e') quodlibet.
    + leibniz &f in &e.
      let proof three
        := Ordered.transitivity &m (++ &m) (++ (++ (++ &m)))
            (incrementation_order_extensivity &m) (incrementation_order_twice (++ &m)).
      ex (order_strict_distinction &m (++ (++ (++ &m))) &three &e) quodlibet.
Qed.

(* Tree.Avl.node_height *)
Local Lemma node_height
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A),
      height (node p b q) = ++ (Nat0.Fast.max (height p) (height q)).
Proof.
  intros A p b q.
  quod idem est.
Qed.

(* Tree.Avl.balance_as_node *)
Local Lemma balance_as_node
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A),
      height p = height q \/ height p = ++ (height q) \/ height q = ++ (height p)
      -> Tree.Avl.balance p b q = node p b q.
Proof.
  intros A p b q rel.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &p) (++ (++ (height &q)))) with | | end |- t1.
  - let proof e1
      := modus aequans
          (Ordered.comparison.equality.reflection (height &p) (++ (++ (height &q)))), &t1.
    ex (gap_exclusion (height &p) (height &q) &e1 &rel) quodlibet.
  - match (Nat0.Fast.equal_to (height &q) (++ (++ (height &p)))) with | | end |- t2.
    + let proof e2
        := modus aequans
            (Ordered.comparison.equality.reflection (height &q) (++ (++ (height &p)))), &t2.
      lemma flipped
        : height &q = height &p \/ height &q = ++ (height &p) \/ height &p = ++ (height &q).
      {
        match &rel with | f | rel' end.
        - ipso (disjoin (symm &f), _).
        - match &rel' with | f | f end.
          + ipso (disjoin _, (disjoin _, &f)).
          + ipso (disjoin _, (disjoin &f, _)).
      }
      ex (gap_exclusion (height &q) (height &p) &e2 &flipped) quodlibet.
    + quod idem est.
Qed.

(* Tree.Avl.balance_as_rotation_left *)
Local Lemma balance_as_rotation_left
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A),
      height q = ++ (++ (height p)) -> Tree.Avl.balance p b q = rotate.left p b q.
Proof.
  intros A p b q e.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &p) (++ (++ (height &q)))) with | | end |- t1.
  - let proof e1
      := modus aequans
          (Ordered.comparison.equality.reflection (height &p) (++ (++ (height &q)))), &t1.
    let proof pq := incrementation_order_twice (height &q).
    leibniz <- &e1 in &pq.
    let proof qp := incrementation_order_twice (height &p).
    leibniz <- &e in &qp.
    ex (Order.Partial.Strict.asymmetry (height &q) (height &p) &pq &qp) quodlibet.
  - match (Nat0.Fast.equal_to (height &q) (++ (++ (height &p)))) with | | end |- t2.
    + quod idem est.
    + let proof n
        := modus aequans
            (Ordered.comparison.equality.refutation (height &q) (++ (++ (height &p)))), &t2.
      ex (&n &e) quodlibet.
Qed.

(* Tree.Avl.balance_as_rotation_right *)
Local Lemma balance_as_rotation_right
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A),
      height p = ++ (++ (height q)) -> Tree.Avl.balance p b q = rotate.right p b q.
Proof.
  intros A p b q e.
  simpl Tree.Avl.balance in |- *.
  match (Nat0.Fast.equal_to (height &p) (++ (++ (height &q)))) with | | end |- t1.
  - quod idem est.
  - let proof n
      := modus aequans
          (Ordered.comparison.equality.refutation (height &p) (++ (++ (height &q)))), &t1.
    ex (&n &e) quodlibet.
Qed.

(* [balance] over a [p] at most one away from [y] and a [q] at [y] or one
 * above: the result is balanced, and as high as a node over [p] and a tree
 * of height [y], or one higher.
 *)
(* Tree.Avl.rebalance_right *)
Local Lemma rebalance_right
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A) (y : Nat0.Fast),
      Measured p -> Measured q -> Balanced p -> Balanced q ->
      height p = y \/ height p = ++ y \/ y = ++ (height p) ->
      height q = y \/ height q = ++ y ->
      Balanced (Tree.Avl.balance p b q)
      /\ (height (Tree.Avl.balance p b q) = ++ (Nat0.Fast.max (height p) y)
          \/ height (Tree.Avl.balance p b q) = ++ (++ (Nat0.Fast.max (height p) y))).
Proof.
  intros A p b q y mp mq bp bq rp rq.
  match (maximum_incrementation (height &p)) with | m1 m2 end.
  match &rp with | e | rp' end.
  - match &rq with | f | f end.
    + let proof rel : height &p = height &q := trans &e, (symm &f).
      let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin &rel, _).
      lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max (height &p) &y).
      {
        leibniz
          (balance_as_node &p &b &q (disjoin &rel, _)), (node_height &p &b &q), &f
          in |- *.
        quod idem est.
      }
      ipso (conjoin &bal, (disjoin &hb, _)).
    + lemma rel : height &q = ++ (height &p).
      {
        leibniz &f, <- &e in |- *.
        quod idem est.
      }
      let proof bal
        := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin &rel, _))).
      lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (++ (Nat0.Fast.max (height &p) &y)).
      {
        leibniz
          (balance_as_node &p &b &q (disjoin _, (disjoin _, &rel))), (node_height &p &b &q)
          in |- *.
        leibniz &rel, <- &e, &m2, (Ordered.maximum.idempotence (height &p)) in |- *.
        quod idem est.
      }
      ipso (conjoin &bal, (disjoin _, &hb)).
  - match &rp' with | e | e end.
    + match &rq with | f | f end.
      * lemma rel : height &p = ++ (height &q).
        {
          leibniz &e, &f in |- *.
          quod idem est.
        }
        let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin &rel, _)).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max (height &p) &y).
        {
          leibniz
            (balance_as_node &p &b &q (disjoin _, (disjoin &rel, _))), (node_height &p &b &q)
            in |- *.
          leibniz &f in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
      * let proof rel : height &p = height &q := trans &e, (symm &f).
        let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin &rel, _).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max (height &p) &y).
        {
          leibniz (balance_as_node &p &b &q (disjoin &rel, _)), (node_height &p &b &q) in |- *.
          leibniz &e, &f, (Ordered.maximum.idempotence (++ &y)) in |- *.
          match (maximum_incrementation &y) with | n1 n2 end.
          leibniz &n1 in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
    + match &rq with | f | f end.
      * let proof rel : height &q = ++ (height &p) := trans &f, &e.
        let proof bal
          := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin &rel, _))).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max (height &p) &y).
        {
          leibniz
            (balance_as_node &p &b &q (disjoin _, (disjoin _, &rel))), (node_height &p &b &q)
            in |- *.
          leibniz &rel, &e in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
      * let proof gap : height &q = ++ (++ (height &p))
          := trans &f, (congru Nat0.Fast.increment, &e).
        let proof bal
          := balancing.balance
              &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin _, (disjoin _, &gap)))).
        let proof growth := rotation.left.growth &p &b &q &mq &bq &gap.
        leibniz (balance_as_rotation_left &p &b &q &gap), &e, &m2 in |- *.
        leibniz (balance_as_rotation_left &p &b &q &gap) in &bal.
        leibniz &gap in &growth.
        ipso (conjoin &bal, &growth).
Qed.

(* The mirror of [rebalance_right], over a [q] at most one away from [y] and
 * a [p] at [y] or one above.
 *)
(* Tree.Avl.rebalance_left *)
Local Lemma rebalance_left
  : forall {A : Type} (p : Avl A) (b : A) (q : Avl A) (y : Nat0.Fast),
      Measured p -> Measured q -> Balanced p -> Balanced q ->
      y = height q \/ y = ++ (height q) \/ height q = ++ y ->
      height p = y \/ height p = ++ y ->
      Balanced (Tree.Avl.balance p b q)
      /\ (height (Tree.Avl.balance p b q) = ++ (Nat0.Fast.max y (height q))
          \/ height (Tree.Avl.balance p b q) = ++ (++ (Nat0.Fast.max y (height q)))).
Proof.
  intros A p b q y mp mq bp bq rq rp.
  match (maximum_incrementation (height &q)) with | m1 m2 end.
  match &rq with | e | rq' end.
  - match &rp with | f | f end.
    + let proof rel : height &p = height &q := trans &f, &e.
      let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin &rel, _).
      lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max &y (height &q)).
      {
        leibniz
          (balance_as_node &p &b &q (disjoin &rel, _)), (node_height &p &b &q), &f
          in |- *.
        quod idem est.
      }
      ipso (conjoin &bal, (disjoin &hb, _)).
    + lemma rel : height &p = ++ (height &q).
      {
        leibniz &f, &e in |- *.
        quod idem est.
      }
      let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin &rel, _)).
      lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (++ (Nat0.Fast.max &y (height &q))).
      {
        leibniz
          (balance_as_node &p &b &q (disjoin _, (disjoin &rel, _))), (node_height &p &b &q)
          in |- *.
        leibniz &rel, &e, &m1, (Ordered.maximum.idempotence (height &q)) in |- *.
        quod idem est.
      }
      ipso (conjoin &bal, (disjoin _, &hb)).
  - match &rq' with | e | e end.
    + match &rp with | f | f end.
      * let proof rel : height &p = ++ (height &q) := trans &f, &e.
        let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin &rel, _)).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max &y (height &q)).
        {
          leibniz
            (balance_as_node &p &b &q (disjoin _, (disjoin &rel, _))), (node_height &p &b &q)
            in |- *.
          leibniz &f in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
      * let proof gap : height &p = ++ (++ (height &q))
          := trans &f, (congru Nat0.Fast.increment, &e).
        let proof bal
          := balancing.balance
              &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin _, (disjoin &gap, _)))).
        let proof growth := rotation.right.growth &p &b &q &mp &bp &gap.
        leibniz (balance_as_rotation_right &p &b &q &gap), &e, &m1 in |- *.
        leibniz (balance_as_rotation_right &p &b &q &gap) in &bal.
        leibniz &gap in &growth.
        ipso (conjoin &bal, &growth).
    + match &rp with | f | f end.
      * lemma rel : height &q = ++ (height &p).
        {
          leibniz &e, &f in |- *.
          quod idem est.
        }
        let proof bal
          := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin _, (disjoin _, (disjoin &rel, _))).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max &y (height &q)).
        {
          leibniz
            (balance_as_node &p &b &q (disjoin _, (disjoin _, &rel))), (node_height &p &b &q)
            in |- *.
          leibniz &f in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
      * let proof rel : height &p = height &q := trans &f, (symm &e).
        let proof bal := balancing.balance &p &b &q &mp &mq &bp &bq (disjoin &rel, _).
        lemma hb : height (Tree.Avl.balance &p &b &q) = ++ (Nat0.Fast.max &y (height &q)).
        {
          leibniz (balance_as_node &p &b &q (disjoin &rel, _)), (node_height &p &b &q) in |- *.
          leibniz &f, &e, (Ordered.maximum.idempotence (++ &y)) in |- *.
          match (maximum_incrementation &y) with | n1 n2 end.
          leibniz &n2 in |- *.
          quod idem est.
        }
        ipso (conjoin &bal, (disjoin &hb, _)).
Qed.

(* One step of [link.right] down a node, and its end. *)
(* Tree.Avl.link_right_descent *)
Local Lemma link_right_descent
  : forall {A : Type} (ll : Avl A) (b : A) (lr : Avl A) (h : Nat0.Fast) (a : A) (r : Avl A),
      ++ (height r) < h
      -> link.right (Tree.Avl.Node ll b lr h) a r = Tree.Avl.balance ll b (link.right lr a r).
Proof.
  intros A ll b lr h a r g.
  let proof c := modus aequans (Ordered.comparison.strict.specification (++ (height &r)) &h), &g.
  simpl in |- *.
  leibniz &c in |- *.
  quod idem est.
Qed.

(* Tree.Avl.link_right_stop *)
Local Lemma link_right_stop
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      ~ (++ (height r) < height l) -> link.right l a r = node l a r.
Proof.
  intros A l a r n.
  match &l with | Leaf | Node ll b lr h end.
  - simpl in |- *.
    match (Nat0.Fast.compare (++ (height &r)) 0) with | | | end; quod idem est.
  - simpl in |- *.
    match (Nat0.Fast.compare (++ (height &r)) &h) with | | | end |- c.
    + let proof g
        := modus aequans (Ordered.comparison.strict.specification (++ (height &r)) &h), &c.
      ex (&n &g) quodlibet.
    + quod idem est.
    + quod idem est.
Qed.

(* Tree.Avl.link_left_descent *)
Local Lemma link_left_descent
  : forall {A : Type} (l : Avl A) (a : A) (rl : Avl A) (b : A) (rr : Avl A) (h : Nat0.Fast),
      ++ (height l) < h
      -> link.left l a (Tree.Avl.Node rl b rr h) = Tree.Avl.balance (link.left l a rl) b rr.
Proof.
  intros A l a rl b rr h g.
  let proof c := modus aequans (Ordered.comparison.strict.specification (++ (height &l)) &h), &g.
  simpl in |- *.
  leibniz &c in |- *.
  quod idem est.
Qed.

(* Tree.Avl.link_left_stop *)
Local Lemma link_left_stop
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      ~ (++ (height l) < height r) -> link.left l a r = node l a r.
Proof.
  intros A l a r n.
  match &r with | Leaf | Node rl b rr h end.
  - simpl in |- *.
    match (Nat0.Fast.compare (++ (height &l)) 0) with | | | end; quod idem est.
  - simpl in |- *.
    match (Nat0.Fast.compare (++ (height &l)) &h) with | | | end |- c.
    + let proof g
        := modus aequans (Ordered.comparison.strict.specification (++ (height &l)) &h), &c.
      ex (&n &g) quodlibet.
    + quod idem est.
    + quod idem est.
Qed.

(* A node where [link.right] stops: no rotation, one level above [l]. *)
(* Tree.Avl.link_base_right *)
Local Lemma link_base_right
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Balanced l -> Balanced r -> height r <= height l -> ~ (++ (height r) < height l) ->
      Balanced (node l a r)
      /\ (height (node l a r) = height l \/ height (node l a r) = ++ (height l)).
Proof.
  intros A l a r bl br le n.
  let proof rel := closeness (height &r) (height &l) &le &n.
  lemma rel3 : height &l = height &r \/ height &l = ++ (height &r) \/ height &r = ++ (height &l).
  {
    match &rel with | e | e end.
    - ipso (disjoin &e, _).
    - ipso (disjoin _, (disjoin &e, _)).
  }
  lemma hn : height (node &l &a &r) = ++ (height &l).
  {
    let proof m := modus aequans (Ordered.maximum.specification (height &l) (height &r)), &le.
    leibniz (node_height &l &a &r), &m in |- *.
    quod idem est.
  }
  ipso (conjoin (conjoin &rel3, (conjoin &bl, &br)), (disjoin _, &hn)).
Qed.

(* Tree.Avl.link_base_left *)
Local Lemma link_base_left
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Balanced l -> Balanced r -> height l <= height r -> ~ (++ (height l) < height r) ->
      Balanced (node l a r)
      /\ (height (node l a r) = height r \/ height (node l a r) = ++ (height r)).
Proof.
  intros A l a r bl br le n.
  let proof rel := closeness (height &l) (height &r) &le &n.
  lemma rel3 : height &l = height &r \/ height &l = ++ (height &r) \/ height &r = ++ (height &l).
  {
    match &rel with | e | e end.
    - ipso (disjoin (symm &e), _).
    - ipso (disjoin _, (disjoin _, &e)).
  }
  lemma hn : height (node &l &a &r) = ++ (height &r).
  {
    let proof m := modus aequans (Ordered.maximum.specification (height &r) (height &l)), &le.
    leibniz
      (node_height &l &a &r), (Ordered.maximum.commutativity (height &l) (height &r)), &m
      in |- *.
    quod idem est.
  }
  ipso (conjoin (conjoin &rel3, (conjoin &bl, &br)), (disjoin _, &hn)).
Qed.

(* Three ways of grouping one disjunction, which the membership laws of
 * [link] share.
 *)
(* Tree.Avl.regrouping *)
Local Lemma regrouping
  : forall (P : Prop) (Q : Prop) (R : Prop) (S : Prop) (T : Prop),
      P \/ Q \/ (R \/ S \/ T) <-> (P \/ Q \/ R) \/ S \/ T.
Proof.
  intros P Q R S T.
  divide et impera.
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin (disjoin &p, _), _).
    + match &d' with | q | d'' end.
      * ipso (disjoin (disjoin _, (disjoin &q, _)), _).
      * match &d'' with | r | rest end.
        -- ipso (disjoin (disjoin _, (disjoin _, &r)), _).
        -- ipso (disjoin _, &rest).
  - intro d.
    match &d with | d' | rest end.
    + match &d' with | p | d'' end.
      * ipso (disjoin &p, _).
      * match &d'' with | q | r end.
        -- ipso (disjoin _, (disjoin &q, _)).
        -- ipso (disjoin _, (disjoin _, (disjoin &r, _))).
    + ipso (disjoin _, (disjoin _, (disjoin _, &rest))).
Qed.

(* Tree.Avl.disjunction_last_congruence *)
Local Lemma disjunction_last_congruence
  : forall (P : Prop) (Q : Prop) (R : Prop) (R' : Prop),
      (R <-> R') -> (P \/ Q \/ R <-> P \/ Q \/ R').
Proof.
  intros P Q R R' e.
  divide et impera.
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin &p, _).
    + match &d' with | q | r end.
      * ipso (disjoin _, (disjoin &q, _)).
      * ipso (disjoin _, (disjoin _, (modus aequans &e, &r))).
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin &p, _).
    + match &d' with | q | r end.
      * ipso (disjoin _, (disjoin &q, _)).
      * ipso (disjoin _, (disjoin _, (modus aequans &e, &r))).
Qed.

(* Tree.Avl.disjunction_first_congruence *)
Local Lemma disjunction_first_congruence
  : forall (P : Prop) (P' : Prop) (Q : Prop) (R : Prop),
      (P <-> P') -> (P \/ Q \/ R <-> P' \/ Q \/ R).
Proof.
  intros P P' Q R e.
  divide et impera.
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin (modus aequans &e, &p), _).
    + ipso (disjoin _, &d').
  - intro d.
    match &d with | p | d' end.
    + ipso (disjoin (modus aequans &e, &p), _).
    + ipso (disjoin _, &d').
Qed.

Module linking. (* Tree.Avl.linking *)

Module right. (* Tree.Avl.linking.right *)

(* Tree.Avl.linking.right.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Contains c (convert.into.tree (link.right l a r))
      <-> Tree.Binary.Contains c (convert.into.tree (node l a r)).
Proof.
  intros A l a r c.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf &a &r &n) in |- *.
      ipso (Biconditional.reflexivity _).
  - match (strict_decision (++ (height &r)) &h) with | g | n end.
    + leibniz (link_right_descent &ll &b &lr &h &a &r &g) in |- *.
      let proof outer := balancing.membership &ll &b (link.right &lr &a &r) &c.
      let proof middle
        := disjunction_last_congruence
            (Tree.Binary.Contains &c (convert.into.tree &ll)) (&c = &b) _ _ &IHlr.
      let proof regrouped
        := regrouping
            (Tree.Binary.Contains &c (convert.into.tree &ll)) (&c = &b)
            (Tree.Binary.Contains &c (convert.into.tree &lr)) (&c = &a)
            (Tree.Binary.Contains &c (convert.into.tree &r)).
      ipso (Biconditional.transitivity &outer (Biconditional.transitivity &middle &regrouped)).
    + leibniz (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n) in |- *.
      ipso (Biconditional.reflexivity _).
Qed.

(* Tree.Avl.linking.right.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (link.right l a r).
Proof.
  intros A l a r.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - intros ml mr.
    match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf &a &r &n) in |- *.
      ipso (construction.measurement Tree.Avl.Leaf &a &r &ml &mr).
  - intros ml mr.
    match (strict_decision (++ (height &r)) &h) with | g | n end.
    + leibniz (link_right_descent &ll &b &lr &h &a &r &g) in |- *.
      simpl in &ml.
      match &ml with | mh rest end.
      match &rest with | mll mlr end.
      ipso (balancing.measurement &ll &b (link.right &lr &a &r) &mll (&IHlr &mlr &mr)).
    + leibniz (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n) in |- *.
      ipso (construction.measurement (Tree.Avl.Node &ll &b &lr &h) &a &r &ml &mr).
Qed.

(* [link.right] on an [l] no lower than [r] gives a balanced tree as high as
 * [l] or one higher.
 *)
(* Tree.Avl.linking.right.invariance *)
Lemma invariance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r -> height r <= height l ->
      Balanced (link.right l a r)
      /\ (height (link.right l a r) = height l \/ height (link.right l a r) = ++ (height l)).
Proof.
  intros A l a r.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - intros ml mr bl br le.
    match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf &a &r &n) in |- *.
      ipso (link_base_right Tree.Avl.Leaf &a &r &bl &br &le &n).
  - intros ml mr bl br le.
    match (strict_decision (++ (height &r)) &h) with | g | n end.
    + leibniz (link_right_descent &ll &b &lr &h &a &r &g) in |- *.
      simpl in &ml, &bl.
      match &ml with | mh rest end.
      match &rest with | mll mlr end.
      match &bl with | rel rest' end.
      match &rest' with | bll blr end.
      leibniz &mh in &g |- *.
      let proof zy := descent_bound (height &ll) (height &lr) (height &r) &rel &g.
      let proof inner := &IHlr &mlr &mr &blr &br &zy.
      match &inner with | bt ht end.
      let proof mt := linking.right.measurement &lr &a &r &mlr &mr.
      let proof facto
        := rebalance_right &ll &b (link.right &lr &a &r) (height &lr) &mll &mt &bll &bt &rel &ht.
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n) in |- *.
      ipso (link_base_right (Tree.Avl.Node &ll &b &lr &h) &a &r &bl &br &le &n).
Qed.

(* Tree.Avl.linking.right.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (link.right l a r).
Proof.
  intros A lt transitive l a r.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - intro o.
    match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + leibniz (link_right_stop Tree.Avl.Leaf &a &r &n) in |- *.
      ipso &o.
  - intro o.
    match (strict_decision (++ (height &r)) &h) with | g | n end.
    + leibniz (link_right_descent &ll &b &lr &h &a &r &g) in |- *.
      simpl Tree.Avl.Ordered in &o.
      simpl in &o.
      match &o with | below rest end.
      match &below with | below_ll rest1 end.
      match &rest1 with | ba below_lr end.
      match &rest with | above rest2 end.
      match &rest2 with | ol orr end.
      match &ol with | ll_b rest3 end.
      match &rest3 with | b_lr rest4 end.
      match &rest4 with | oll olr end.
      lemma inner : Ordered &lt (node &lr &a &r).
      {
        ipso (conjoin &below_lr, (conjoin &above, (conjoin &olr, &orr))).
      }
      let proof ot := &IHlr &inner.
      modus aequans (Tree.Binary.quantification.all.specification _ _), &b_lr |- b_lr'.
      modus aequans (Tree.Binary.quantification.all.specification _ _), &above |- above'.
      lemma after
        : forall (c : &A),
            Tree.Binary.Contains c (convert.into.tree (link.right &lr &a &r)) -> &lt &b c.
      {
        intros c m.
        modus aequans (linking.right.membership &lr &a &r &c), &m |- m'.
        simpl in &m'.
        match &m' with | mlr | m'' end.
        - ipso (&b_lr' &c &mlr).
        - match &m'' with | e | mr end.
          + leibniz &e in |- *.
            ipso &ba.
          + ipso (&transitive &b &a &c &ba (&above' &c &mr)).
      }
      let proof after' := modus aequans (Tree.Binary.quantification.all.specification _ _), &after.
      let proof facto
        := balancing.order
            &transitive &ll &b (link.right &lr &a &r)
            (conjoin &ll_b, (conjoin &after', (conjoin &oll, &ot))).
      ipso facto.
    + leibniz (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n) in |- *.
      ipso &o.
Qed.

End right. (* Tree.Avl.linking.right *)

Module left. (* Tree.Avl.linking.left *)

(* Tree.Avl.linking.left.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Contains c (convert.into.tree (link.left l a r))
      <-> Tree.Binary.Contains c (convert.into.tree (node l a r)).
Proof.
  intros A l a r c.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + leibniz (link_left_stop &l &a Tree.Avl.Leaf &n) in |- *.
      ipso (Biconditional.reflexivity _).
  - match (strict_decision (++ (height &l)) &h) with | g | n end.
    + leibniz (link_left_descent &l &a &rl &b &rr &h &g) in |- *.
      let proof outer := balancing.membership (link.left &l &a &rl) &b &rr &c.
      let proof middle
        := disjunction_first_congruence
            _ _ (&c = &b) (Tree.Binary.Contains &c (convert.into.tree &rr)) &IHrl.
      let proof regrouped
        := Biconditional.symmetry
            (regrouping
              (Tree.Binary.Contains &c (convert.into.tree &l)) (&c = &a)
              (Tree.Binary.Contains &c (convert.into.tree &rl)) (&c = &b)
              (Tree.Binary.Contains &c (convert.into.tree &rr))).
      ipso (Biconditional.transitivity &outer (Biconditional.transitivity &middle &regrouped)).
    + leibniz (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n) in |- *.
      ipso (Biconditional.reflexivity _).
Qed.

(* Tree.Avl.linking.left.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (link.left l a r).
Proof.
  intros A l a r.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - intros ml mr.
    match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + leibniz (link_left_stop &l &a Tree.Avl.Leaf &n) in |- *.
      ipso (construction.measurement &l &a Tree.Avl.Leaf &ml &mr).
  - intros ml mr.
    match (strict_decision (++ (height &l)) &h) with | g | n end.
    + leibniz (link_left_descent &l &a &rl &b &rr &h &g) in |- *.
      simpl in &mr.
      match &mr with | mh rest end.
      match &rest with | mrl mrr end.
      ipso (balancing.measurement (link.left &l &a &rl) &b &rr (&IHrl &ml &mrl) &mrr).
    + leibniz (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n) in |- *.
      ipso (construction.measurement &l &a (Tree.Avl.Node &rl &b &rr &h) &ml &mr).
Qed.

(* The mirror of [linking.right.invariance], on an [r] no lower than [l]. *)
(* Tree.Avl.linking.left.invariance *)
Lemma invariance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r -> height l <= height r ->
      Balanced (link.left l a r)
      /\ (height (link.left l a r) = height r \/ height (link.left l a r) = ++ (height r)).
Proof.
  intros A l a r.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - intros ml mr bl br le.
    match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + leibniz (link_left_stop &l &a Tree.Avl.Leaf &n) in |- *.
      ipso (link_base_left &l &a Tree.Avl.Leaf &bl &br &le &n).
  - intros ml mr bl br le.
    match (strict_decision (++ (height &l)) &h) with | g | n end.
    + leibniz (link_left_descent &l &a &rl &b &rr &h &g) in |- *.
      simpl in &mr, &br.
      match &mr with | mh rest end.
      match &rest with | mrl mrr end.
      match &br with | rel rest' end.
      match &rest' with | brl brr end.
      leibniz &mh, (Ordered.maximum.commutativity (height &rl) (height &rr)) in &g.
      lemma flipped
        : height &rr = height &rl \/ height &rr = ++ (height &rl) \/ height &rl = ++ (height &rr).
      {
        match &rel with | e | rel' end.
        - ipso (disjoin (symm &e), _).
        - match &rel' with | e | e end.
          + ipso (disjoin _, (disjoin _, &e)).
          + ipso (disjoin _, (disjoin &e, _)).
      }
      let proof zy := descent_bound (height &rr) (height &rl) (height &l) &flipped &g.
      let proof inner := &IHrl &ml &mrl &bl &brl &zy.
      match &inner with | bt ht end.
      let proof mt := linking.left.measurement &l &a &rl &ml &mrl.
      leibniz &mh in |- *.
      let proof facto
        := rebalance_left (link.left &l &a &rl) &b &rr (height &rl) &mt &mrr &bt &brr &rel &ht.
      ipso facto.
    + leibniz (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n) in |- *.
      ipso (link_base_left &l &a (Tree.Avl.Node &rl &b &rr &h) &bl &br &le &n).
Qed.

(* Tree.Avl.linking.left.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (link.left l a r).
Proof.
  intros A lt transitive l a r.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - intro o.
    match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + leibniz (link_left_stop &l &a Tree.Avl.Leaf &n) in |- *.
      ipso &o.
  - intro o.
    match (strict_decision (++ (height &l)) &h) with | g | n end.
    + leibniz (link_left_descent &l &a &rl &b &rr &h &g) in |- *.
      simpl Tree.Avl.Ordered in &o.
      simpl in &o.
      match &o with | below rest end.
      match &rest with | above rest1 end.
      match &above with | above_rl rest2 end.
      match &rest2 with | ab above_rr end.
      match &rest1 with | ol orr end.
      match &orr with | rl_b rest3 end.
      match &rest3 with | b_rr rest4 end.
      match &rest4 with | orl orr' end.
      lemma inner : Ordered &lt (node &l &a &rl).
      {
        ipso (conjoin &below, (conjoin &above_rl, (conjoin &ol, &orl))).
      }
      let proof ot := &IHrl &inner.
      modus aequans (Tree.Binary.quantification.all.specification _ _), &rl_b |- rl_b'.
      modus aequans (Tree.Binary.quantification.all.specification _ _), &below |- below'.
      lemma before
        : forall (c : &A),
            Tree.Binary.Contains c (convert.into.tree (link.left &l &a &rl)) -> &lt c &b.
      {
        intros c m.
        modus aequans (linking.left.membership &l &a &rl &c), &m |- m'.
        simpl in &m'.
        match &m' with | ml | m'' end.
        - ipso (&transitive &c &a &b (&below' &c &ml) &ab).
        - match &m'' with | e | mrl end.
          + leibniz &e in |- *.
            ipso &ab.
          + ipso (&rl_b' &c &mrl).
      }
      let proof before'
        := modus aequans (Tree.Binary.quantification.all.specification _ _), &before.
      let proof facto
        := balancing.order
            &transitive (link.left &l &a &rl) &b &rr
            (conjoin &before', (conjoin &b_rr, (conjoin &ot, &orr'))).
      ipso facto.
    + leibniz (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n) in |- *.
      ipso &o.
Qed.

End left. (* Tree.Avl.linking.left *)

(* [link] is [link.left] or [link.right] by the heights, each of whose
 * results is balanced and as high as the higher input or one higher.
 *)
(* Tree.Avl.linking.link_invariance *)
Local Lemma link_invariance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r ->
      Balanced (link l a r)
      /\ (height (link l a r) = Nat0.Fast.max (height l) (height r)
          \/ height (link l a r) = ++ (Nat0.Fast.max (height l) (height r))).
Proof.
  intros A l a r ml mr bl br.
  simpl link in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end |- c.
  - let proof g
      := modus aequans (Ordered.comparison.strict.specification (height &l) (height &r)), &c.
    lemma le : height &l <= height &r.
    {
      simpl (_ <= _), Closure.Reflexive in |- *.
      ipso (disjoin _, &g).
    }
    let proof m := modus aequans (Ordered.maximum.specification (height &r) (height &l)), &le.
    leibniz (Ordered.maximum.commutativity (height &l) (height &r)), &m in |- *.
    ipso (linking.left.invariance &l &a &r &ml &mr &bl &br &le).
  - let proof e
      := modus aequans (Ordered.comparison.equality.specification (height &l) (height &r)), &c.
    lemma le : height &r <= height &l.
    {
      simpl (_ <= _), Closure.Reflexive in |- *.
      ipso (disjoin (symm &e), _).
    }
    let proof m := modus aequans (Ordered.maximum.specification (height &l) (height &r)), &le.
    leibniz &m in |- *.
    ipso (linking.right.invariance &l &a &r &ml &mr &bl &br &le).
  - let proof g
      := modus aequans
          (Ordered.comparison.strict.transposition.specification (height &l) (height &r)), &c.
    lemma le : height &r <= height &l.
    {
      simpl (_ <= _), Closure.Reflexive in |- *.
      ipso (disjoin _, &g).
    }
    let proof m := modus aequans (Ordered.maximum.specification (height &l) (height &r)), &le.
    leibniz &m in |- *.
    ipso (linking.right.invariance &l &a &r &ml &mr &bl &br &le).
Qed.

(* Tree.Avl.linking.membership *)
Theorem membership
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A) (c : A),
      Tree.Binary.Contains c (convert.into.tree (link l a r))
      <-> Tree.Binary.Contains c (convert.into.tree (node l a r)).
Proof.
  intros A l a r c.
  simpl link in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end.
  - ipso (linking.left.membership &l &a &r &c).
  - ipso (linking.right.membership &l &a &r &c).
  - ipso (linking.right.membership &l &a &r &c).
Qed.

Module preservation. (* Tree.Avl.linking.preservation *)

(* Tree.Avl.linking.preservation.order *)
Theorem order
  : forall {A : Type} {lt : A -> A -> Prop},
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : Avl A) (a : A) (r : Avl A),
        Ordered lt (node l a r) -> Ordered lt (link l a r).
Proof.
  intros A lt transitive l a r o.
  simpl link in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end.
  - ipso (linking.left.order &transitive &l &a &r &o).
  - ipso (linking.right.order &transitive &l &a &r &o).
  - ipso (linking.right.order &transitive &l &a &r &o).
Qed.

(* Tree.Avl.linking.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Measured (link l a r).
Proof.
  intros A l a r ml mr.
  simpl link in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end.
  - ipso (linking.left.measurement &l &a &r &ml &mr).
  - ipso (linking.right.measurement &l &a &r &ml &mr).
  - ipso (linking.right.measurement &l &a &r &ml &mr).
Qed.

(* Tree.Avl.linking.preservation.balance *)
Theorem balance
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r -> Balanced (link l a r).
Proof.
  intros A l a r ml mr bl br.
  match (linking.link_invariance &l &a &r &ml &mr &bl &br) with | bal h end.
  ipso &bal.
Qed.

End preservation. (* Tree.Avl.linking.preservation *)

(* As high as the higher of [l] and [r], or one higher. *)
(* Tree.Avl.linking.height *)
Theorem height
  : forall {A : Type} (l : Avl A) (a : A) (r : Avl A),
      Measured l -> Measured r -> Balanced l -> Balanced r ->
      height (link l a r) = Nat0.Fast.max (height l) (height r)
      \/ height (link l a r) = ++ (Nat0.Fast.max (height l) (height r)).
Proof.
  intros A l a r ml mr bl br.
  match (linking.link_invariance &l &a &r &ml &mr &bl &br) with | bal h end.
  ipso &h.
Qed.

End linking. (* Tree.Avl.linking *)

Module removal. (* Tree.Avl.removal *)

(* Tree.Avl.removal.membership *)
Theorem membership
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (b : A) (t : Avl A),
        Ordered lt t ->
        (Tree.Binary.Contains b (convert.into.tree (remove compare a t))
          <-> Tree.Binary.Contains b (convert.into.tree t) /\ ~ (b = a)).
Proof.
  intros A compare lt C a b t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) n end per Tree.Avl.induction.
  - intro o.
    simpl in |- *.
    divide et impera.
    + intro f.
      ex &f quodlibet.
    + intro h.
      match &h with | f differs end.
      ex &f quodlibet.
  - intro o.
    simpl Ordered in &o.
    simpl in &o.
    match &o with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    modus ponens &IHl, &lower |- left.
    modus ponens &IHr, &upper |- right.
    modus aequans
      (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt x &c) (convert.into.tree &l)),
      &below
      |- under.
    modus aequans
      (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt &c x) (convert.into.tree &r)),
      &above
      |- over.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    (* [a] is below [c]: it is removed from the left subtree. *)
    + modus aequans (Ordered.comparison.strict.specification &a &c), &k |- ac.
      let proof bm := balancing.membership (remove &compare &a &l) &c &r &b.
      simpl node in &bm.
      simpl in &bm.
      lemma shift
        : (Tree.Binary.Contains &b (convert.into.tree (remove &compare &a &l))
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree &r))
          <-> (Tree.Binary.Contains &b (convert.into.tree &l)
                \/ &b = &c
                \/ Tree.Binary.Contains &b (convert.into.tree &r))
              /\ ~ (&b = &a).
      {
        divide et impera.
        - intro h.
          match &h with | m | h' end.
          + modus aequans &left, &m |- both.
            match &both with | inside differs end.
            ipso (conjoin (disjoin &inside, _), &differs).
          + match &h' with | e | m end.
            * lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                leibniz <- &ba in &ac.
                leibniz &e in &ac.
                ex (Ordered.order.strict.irreflexivity &c &ac) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &e, _)), &differs).
            * lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                let proof cb : &lt &c &b := &over &b &m.
                leibniz &ba in &cb.
                ex (Order.Partial.Strict.asymmetry &a &c &ac &cb) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin _, &m)), &differs).
        - intro h.
          match &h with | present differs end.
          match &present with | m | rest end.
          + modus aequans &left, (conjoin &m, &differs) |- kept.
            ipso (disjoin &kept, _).
          + ipso (disjoin _, &rest).
      }
      ipso (Biconditional.transitivity &bm &shift).
    (* [a] is [c]: the node goes, and its two subtrees are joined. *)
    + modus aequans (Ordered.comparison.equality.specification &a &c), &k |- ac.
      let proof joined := joining.membership &l &r &b.
      divide et impera.
      * intro h.
        modus aequans &joined, &h |- either.
        match &either with | m | m end.
        -- lemma differs : ~ (&b = &a).
          {
            simpl (~ _) in |- *.
            intro ba.
            let proof bc : &lt &b &c := &under &b &m.
            leibniz &ba in &bc.
            leibniz &ac in &bc.
            ex (Ordered.order.strict.irreflexivity &c &bc) quodlibet.
          }
          ipso (conjoin (disjoin &m, _), &differs).
        -- lemma differs : ~ (&b = &a).
          {
            simpl (~ _) in |- *.
            intro ba.
            let proof cb : &lt &c &b := &over &b &m.
            leibniz &ba in &cb.
            leibniz &ac in &cb.
            ex (Ordered.order.strict.irreflexivity &c &cb) quodlibet.
          }
          ipso (conjoin (disjoin _, (disjoin _, &m)), &differs).
      * intro h.
        match &h with | present differs end.
        match &present with | m | rest end.
        -- ipso (modus aequans &joined, (disjoin &m, _)).
        -- match &rest with | e | m end.
          ++ trans &e, (symm &ac) |- ba.
              ex (&differs &ba) quodlibet.
          ++ ipso (modus aequans &joined, (disjoin _, &m)).
    (* [a] is above [c]: it is removed from the right subtree. *)
    + modus aequans
        (Ordered.comparison.strict.transposition.specification &a &c), &k |- ca.
      let proof bm := balancing.membership &l &c (remove &compare &a &r) &b.
      simpl node in &bm.
      simpl in &bm.
      lemma shift
        : (Tree.Binary.Contains &b (convert.into.tree &l)
            \/ &b = &c
            \/ Tree.Binary.Contains &b (convert.into.tree (remove &compare &a &r)))
          <-> (Tree.Binary.Contains &b (convert.into.tree &l)
                \/ &b = &c
                \/ Tree.Binary.Contains &b (convert.into.tree &r))
              /\ ~ (&b = &a).
      {
        divide et impera.
        - intro h.
          match &h with | m | h' end.
          + lemma differs : ~ (&b = &a).
            {
              simpl (~ _) in |- *.
              intro ba.
              let proof bc : &lt &b &c := &under &b &m.
              leibniz &ba in &bc.
              ex (Order.Partial.Strict.asymmetry &a &c &bc &ca) quodlibet.
            }
            ipso (conjoin (disjoin &m, _), &differs).
          + match &h' with | e | m end.
            * lemma differs : ~ (&b = &a).
              {
                simpl (~ _) in |- *.
                intro ba.
                leibniz <- &ba in &ca.
                leibniz &e in &ca.
                ex (Ordered.order.strict.irreflexivity &c &ca) quodlibet.
              }
              ipso (conjoin (disjoin _, (disjoin &e, _)), &differs).
            * modus aequans &right, &m |- both.
              match &both with | inside differs end.
              ipso (conjoin (disjoin _, (disjoin _, &inside)), &differs).
        - intro h.
          match &h with | present differs end.
          match &present with | m | rest end.
          + ipso (disjoin &m, _).
          + match &rest with | e | m end.
            * ipso (disjoin _, (disjoin &e, _)).
            * modus aequans &right, (conjoin &m, &differs) |- kept.
              ipso (disjoin _, (disjoin _, &kept)).
      }
      ipso (Biconditional.transitivity &bm &shift).
Qed.

Module preservation. (* Tree.Avl.removal.preservation *)

(* Tree.Avl.removal.preservation.order *)
Theorem order
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered.T compare lt ->
      forall (a : A) (t : Avl A), Ordered lt t -> Ordered lt (remove compare a t).
Proof.
  intros A compare lt C a t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) n end per Tree.Avl.induction.
  - intro o.
    ipso I.
  - intro o.
    simpl Ordered in &o.
    let proof o0 := simpl &o.
    match &o0 with | below o1 end.
    match &o1 with | above o2 end.
    match &o2 with | lower upper end.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    (* What is left of the left subtree was in it, so it is still below [c]. *)
    + modus ponens &IHl, &lower |- kept.
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt x &c) (convert.into.tree &l)),
        &below
        |- under.
      lemma every
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (remove &compare &a &l)) -> &lt x &c.
      {
        intros x member.
        modus aequans (removal.membership &C &a &x &l &lower), &member |- both.
        match &both with | inside differs end.
        ipso (&under &x &inside).
      }
      modus aequans
        (Tree.Binary.quantification.all.specification
          (fun (x : &A) . &lt x &c) (convert.into.tree (remove &compare &a &l))),
        &every
        |- smaller.
      lemma on : Ordered &lt (node (remove &compare &a &l) &c &r).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &smaller, (conjoin &above, (conjoin &kept, &upper))).
      }
      ipso
        (balancing.order
          (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
          (remove &compare &a &l) &c &r &on).
    + ipso
        (joining.preservation.order
          (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
          &c &l &r &below &above &lower &upper).
    (* What is left of the right subtree was in it, so it is still above [c]. *)
    + modus ponens &IHr, &upper |- kept.
      modus aequans
        (Tree.Binary.quantification.all.specification (fun (x : &A) . &lt &c x) (convert.into.tree &r)),
        &above
        |- over.
      lemma every
        : forall (x : &A), Tree.Binary.Contains x (convert.into.tree (remove &compare &a &r)) -> &lt &c x.
      {
        intros x member.
        modus aequans (removal.membership &C &a &x &r &upper), &member |- both.
        match &both with | inside differs end.
        ipso (&over &x &inside).
      }
      modus aequans
        (Tree.Binary.quantification.all.specification
          (fun (x : &A) . &lt &c x) (convert.into.tree (remove &compare &a &r))),
        &every
        |- larger.
      lemma on : Ordered &lt (node &l &c (remove &compare &a &r)).
      {
        simpl Ordered, node in |- *.
        simpl in |- *.
        ipso (conjoin &below, (conjoin &larger, (conjoin &lower, &kept))).
      }
      ipso
        (balancing.order
          (fun (x : &A) (y : &A) (z : &A) . Ordered.transitivity x y z)
          &l &c (remove &compare &a &r) &on).
Qed.

(* Tree.Avl.removal.preservation.measurement *)
Theorem measurement
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Measured (remove compare a t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) n end per Tree.Avl.induction.
  - intro m.
    ipso I.
  - intro m.
    let proof m0 := simpl &m.
    match &m0 with | _ m' end.
    match &m' with | ml mr end.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    + modus ponens &IHl, &ml |- ml'.
      ipso (balancing.measurement (remove &compare &a &l) &c &r &ml' &mr).
    + ipso (joining.preservation.measurement &l &r &ml &mr).
    + modus ponens &IHr, &mr |- mr'.
      ipso (balancing.measurement &l &c (remove &compare &a &r) &ml &mr').
Qed.

(* The balance of [remove compare a t] and its height are proved by one
 * induction, as for [insert]: the height bound keeps the two subtrees of
 * each rebuilt node within [balance]'s reach.
 *)
(* Tree.Avl.removal.preservation.invariance *)
Lemma invariance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t ->
        Balanced (remove compare a t)
        /\ (height (remove compare a t) = height t \/ ++ (height (remove compare a t)) = height t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) c (r by IHr) h end per Tree.Avl.induction.
  - intros mt bt.
    ipso (conjoin I, (disjoin (refl _), _)).
  - intros mt bt.
    let proof m0 := simpl &mt.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    let proof b0 := simpl &bt.
    match &b0 with | rel b' end.
    match &b' with | bl br end.
    simpl in |- *.
    match (&compare &a &c) with | | | end |- k.
    (* [a] is removed from the left subtree. *)
    + modus ponens &IHl, &ml |- IHl'.
      modus ponens &IHl', &bl |- ih.
      match &ih with | bl' g end.
      let proof ml' := removal.preservation.measurement &compare &a &l &ml.
      lemma near
        : height (remove &compare &a &l) = height &r
          \/ height (remove &compare &a &l) = ++ (height &r)
          \/ height &r = ++ (height (remove &compare &a &l))
          \/ height (remove &compare &a &l) = ++ (++ (height &r))
          \/ height &r = ++ (++ (height (remove &compare &a &l))).
      {
        match &rel with | q | rel' end.
        - match &g with | k' | k' end.
          + ipso (disjoin (trans &k', &q), _).
          + ipso (disjoin _, (disjoin _, (disjoin (symm (trans &k', &q)), _))).
        - match &rel' with | q | q end.
          + match &g with | k' | k' end.
            * ipso (disjoin _, (disjoin (trans &k', &q), _)).
            * ipso (disjoin (incrementation_injectivity _ _ (trans &k', &q)), _).
          + match &g with | k' | k' end.
            * leibniz <- &k' in &q.
              ipso (disjoin _, (disjoin _, (disjoin &q, _))).
            * leibniz (symm &k') in &q.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin _, &q)))).
      }
      divide et impera.
      * ipso (balancing.balance (remove &compare &a &l) &c &r &ml' &mr &bl' &br &near).
      * leibniz &e in |- *.
        ipso (balancing.shrinkage.left (remove &compare &a &l) &c &r (height &l) &mr &br &rel &g).
    (* [a] is [c]: the node goes, and its two subtrees are joined. *)
    + divide et impera.
      * ipso (joining.preservation.balance &l &r &ml &mr &bl &br &rel).
      * leibniz &e in |- *.
        simpl join in |- *.
        match (pop.minimum &r) with | None | Some p end |- found.
        -- modus aequans (popping.minimum.absence.specification &r), &found |- empty.
          leibniz &empty in |- *.
          let proof z : height (@Tree.Avl.Leaf &A) = Nat0.Fast.Zero := refl _.
          leibniz &z in |- *.
          match (Nat0.Fast.maximum.identity (height &l)) with | _ right end.
          leibniz &right in |- *.
          ipso (disjoin _, (refl _)).
        -- match &p with | m r' end.
          let proof inv := popping.minimum.preservation.invariance &r &m &r' &mr &br &found.
          match &inv with | br' g end.
          ipso (balancing.shrinkage.right &l &m &r' (height &r) &ml &bl &rel &g).
    (* [a] is removed from the right subtree. *)
    + modus ponens &IHr, &mr |- IHr'.
      modus ponens &IHr', &br |- ih.
      match &ih with | br' g end.
      let proof mr' := removal.preservation.measurement &compare &a &r &mr.
      lemma near
        : height &l = height (remove &compare &a &r)
          \/ height &l = ++ (height (remove &compare &a &r))
          \/ height (remove &compare &a &r) = ++ (height &l)
          \/ height &l = ++ (++ (height (remove &compare &a &r)))
          \/ height (remove &compare &a &r) = ++ (++ (height &l)).
      {
        match &rel with | q | rel' end.
        - match &g with | k' | k' end.
          + ipso (disjoin (trans &q, (symm &k')), _).
          + ipso (disjoin _, (disjoin (trans &q, (symm &k')), _)).
        - match &rel' with | q | q end.
          + match &g with | k' | k' end.
            * leibniz <- &k' in &q.
              ipso (disjoin _, (disjoin &q, _)).
            * leibniz (symm &k') in &q.
              ipso (disjoin _, (disjoin _, (disjoin _, (disjoin &q, _)))).
          + match &g with | k' | k' end.
            * ipso (disjoin _, (disjoin _, (disjoin (trans &k', &q), _))).
            * ipso (disjoin (symm (incrementation_injectivity _ _ (trans &k', &q))), _).
      }
      divide et impera.
      * ipso (balancing.balance &l &c (remove &compare &a &r) &ml &mr' &bl &br' &near).
      * leibniz &e in |- *.
        ipso (balancing.shrinkage.right &l &c (remove &compare &a &r) (height &r) &ml &bl &rel &g).
Qed.

(* Tree.Avl.removal.preservation.balance *)
Theorem balance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t -> Balanced (remove compare a t).
Proof.
  intros A compare a t m bt.
  match (removal.preservation.invariance &compare &a &t &m &bt) with | kept _ end.
  ipso &kept.
Qed.

End preservation. (* Tree.Avl.removal.preservation *)

(* Tree.Avl.removal.shrinkage *)
Theorem shrinkage
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      Measured t -> Balanced t ->
      height (remove compare a t) = height t \/ ++ (height (remove compare a t)) = height t.
Proof.
  intros A compare a t m bt.
  match (removal.preservation.invariance &compare &a &t &m &bt) with | _ shrunk end.
  ipso &shrunk.
Qed.

(* [test.member] and [remove] walk the same path, so the size laws read the
 * tree's shape alone and ask for no ordered tree.
 *)
Module size. (* Tree.Avl.removal.size *)

(* Tree.Avl.removal.size.shrinkage *)
Theorem shrinkage
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      test.member compare a t = true ->
      ++ (Tree.Binary.size (convert.into.tree (remove compare a t))) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) n end per Tree.Avl.induction.
  - intro e.
    ex &e quodlibet.
  - intro e.
    simpl in &e.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + leibniz (balancing.size (remove &compare &a &l) &b &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz <- (&IHl &e) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree (remove &compare &a &l)))
        in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &r)) in |- *.
      leibniz (Nat0.incrementation.specification &x),
              (Nat0.addition.associativity 1%n0 &x &y),
              <- (Nat0.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
    + leibniz (joining.size &l &r) in |- *.
      quod idem est.
    + leibniz (balancing.size &l &b (remove &compare &a &r)) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz <- (&IHr &e) in |- *.
      mutatis mutandis in |- *.
      let x := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree &l)) in |- *.
      let y := Nat0.Fast.convert.into.nat0 (Tree.Binary.size (convert.into.tree (remove &compare &a &r)))
        in |- *.
      leibniz (Nat0.incrementation.specification &y),
              (Nat0.addition.left.commutativity &x 1%n0 &y),
              <- (Nat0.incrementation.specification (&x + &y)%n0) in |- *.
      quod idem est.
Qed.

(* Tree.Avl.removal.size.invariance *)
Theorem invariance
  : forall {A : Type} (compare : A -> A -> Comparison) (a : A) (t : Avl A),
      test.member compare a t = false ->
      Tree.Binary.size (convert.into.tree (remove compare a t)) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A compare a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) n end per Tree.Avl.induction.
  - intro e.
    quod idem est.
  - intro e.
    simpl in &e.
    simpl in |- *.
    match (&compare &a &b) with | | | end |- c.
    + leibniz (balancing.size (remove &compare &a &l) &b &r) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHl &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + leibniz (balancing.size &l &b (remove &compare &a &r)) in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz (&IHr &e) in |- *.
      quod idem est.
Qed.

End size. (* Tree.Avl.removal.size *)

End removal. (* Tree.Avl.removal *)

(* [map] keeps every stored height, and the operations below choose their
 * branch by heights alone, so each of them takes the same branch on a tree
 * and on its image.
 *)
Module mapping. (* Tree.Avl.mapping *)

Module invariance. (* Tree.Avl.mapping.invariance *)

(* Tree.Avl.mapping.invariance.height *)
Theorem height
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A), height (map f t) = height t.
Proof.
  intros A B f t.
  match &t with | Leaf | Node l a r h end.
  - quod idem est.
  - quod idem est.
Qed.

End invariance. (* Tree.Avl.mapping.invariance *)

Module commutation. (* Tree.Avl.mapping.commutation *)

(* Tree.Avl.mapping.commutation.construction *)
Theorem construction
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (node l a r) = node (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl node in |- *.
  simpl in |- *.
  leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
  quod idem est.
Qed.

Module rotation. (* Tree.Avl.mapping.commutation.rotation *)

(* Tree.Avl.mapping.commutation.rotation.right *)
Theorem right
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (rotate.right l a r) = rotate.right (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl rotate.right in |- *.
  match &l with | Leaf | Node ll b lr hl end.
  - simpl in |- *.
    simpl node in |- *.
    simpl in |- *.
    leibniz (mapping.invariance.height &f &r) in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (mapping.invariance.height &f &lr), (mapping.invariance.height &f &ll) in |- *.
    match (Nat0.Fast.equal_to (height &lr) (++ (height &ll))) with | | end.
    + match &lr with | Leaf | Node lrl c lrr hlr end.
      * simpl in |- *.
        simpl node in |- *.
        simpl in |- *.
        leibniz (mapping.invariance.height &f &r) in |- *.
        quod idem est.
      * simpl in |- *.
        simpl node in |- *.
        simpl in |- *.
        leibniz
          (mapping.invariance.height &f &ll), (mapping.invariance.height &f &lrl),
          (mapping.invariance.height &f &lrr), (mapping.invariance.height &f &r)
          in |- *.
        quod idem est.
    + simpl in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz
        (mapping.invariance.height &f &ll), (mapping.invariance.height &f &lr),
        (mapping.invariance.height &f &r)
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.mapping.commutation.rotation.left *)
Theorem left
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (rotate.left l a r) = rotate.left (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl rotate.left in |- *.
  match &r with | Leaf | Node rl b rr hr end.
  - simpl in |- *.
    simpl node in |- *.
    simpl in |- *.
    leibniz (mapping.invariance.height &f &l) in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (mapping.invariance.height &f &rl), (mapping.invariance.height &f &rr) in |- *.
    match (Nat0.Fast.equal_to (height &rl) (++ (height &rr))) with | | end.
    + match &rl with | Leaf | Node rll c rlr hrl end.
      * simpl in |- *.
        simpl node in |- *.
        simpl in |- *.
        leibniz (mapping.invariance.height &f &l) in |- *.
        quod idem est.
      * simpl in |- *.
        simpl node in |- *.
        simpl in |- *.
        leibniz
          (mapping.invariance.height &f &l), (mapping.invariance.height &f &rll),
          (mapping.invariance.height &f &rlr), (mapping.invariance.height &f &rr)
          in |- *.
        quod idem est.
    + simpl in |- *.
      simpl node in |- *.
      simpl in |- *.
      leibniz
        (mapping.invariance.height &f &l), (mapping.invariance.height &f &rl),
        (mapping.invariance.height &f &rr)
        in |- *.
      quod idem est.
Qed.

End rotation. (* Tree.Avl.mapping.commutation.rotation *)

(* Tree.Avl.mapping.commutation.balancing *)
Theorem balancing
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (balance l a r) = balance (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl balance in |- *.
  leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
  match (Nat0.Fast.equal_to (height &l) (++ (++ (height &r)))) with | | end.
  - ipso (mapping.commutation.rotation.right &f &l &a &r).
  - match (Nat0.Fast.equal_to (height &r) (++ (++ (height &l)))) with | | end.
    + ipso (mapping.commutation.rotation.left &f &l &a &r).
    + ipso (mapping.commutation.construction &f &l &a &r).
Qed.

Module popping. (* Tree.Avl.mapping.commutation.popping *)

(* Tree.Avl.mapping.commutation.popping.minimum *)
Theorem minimum
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A),
      pop.minimum (map f t) = Option.map (Product.map.both f (map f)) (pop.minimum t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl in |- *.
    match (pop.minimum &l) with | | p end.
    + quod idem est.
    + match &p with | introduction m l' end.
      simpl in |- *.
      leibniz (mapping.commutation.balancing &f &l' &a &r) in |- *.
      quod idem est.
Qed.

End popping. (* Tree.Avl.mapping.commutation.popping *)

(* Tree.Avl.mapping.commutation.joining *)
Theorem joining
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (r : Avl A),
      map f (join l r) = join (map f l) (map f r).
Proof.
  intros A B f l r.
  simpl join in |- *.
  leibniz (mapping.commutation.popping.minimum &f &r) in |- *.
  match (pop.minimum &r) with | | p end.
  - quod idem est.
  - match &p with | introduction m r' end.
    simpl in |- *.
    ipso (mapping.commutation.balancing &f &l &m &r').
Qed.

(* [map] keeps every height, so [link.right] takes the same steps on the
 * mapped trees.
 *)
(* Tree.Avl.mapping.commutation.link_right_mapping *)
Local Lemma link_right_mapping
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link.right l a r) = link.right (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  match &l with | Leaf | Node (ll by IHll) b (lr by IHlr) h end per Tree.Avl.induction.
  - match (strict_decision (++ (height &r)) 0) with | g | n end.
    + ex (zero_exclusion (height &r) &g) quodlibet.
    + lemma n' : ~ (++ (height (map &f &r)) < height (map &f (@Tree.Avl.Leaf &A))).
      {
        leibniz (mapping.invariance.height &f &r) in |- *.
        ipso &n.
      }
      leibniz
        (link_right_stop Tree.Avl.Leaf &a &r &n),
        (link_right_stop (map &f Tree.Avl.Leaf) (&f &a) (map &f &r) &n'),
        (mapping.commutation.construction &f Tree.Avl.Leaf &a &r)
        in |- *.
      quod idem est.
  - lemma shape
      : map &f (Tree.Avl.Node &ll &b &lr &h) = Tree.Avl.Node (map &f &ll) (&f &b) (map &f &lr) &h.
    {
      quod idem est.
    }
    leibniz &shape in |- *.
    match (strict_decision (++ (height &r)) &h) with | g | n end.
    + lemma g' : ++ (height (map &f &r)) < &h.
      {
        leibniz (mapping.invariance.height &f &r) in |- *.
        ipso &g.
      }
      leibniz
        (link_right_descent &ll &b &lr &h &a &r &g),
        (link_right_descent (map &f &ll) (&f &b) (map &f &lr) &h (&f &a) (map &f &r) &g'),
        (mapping.commutation.balancing &f &ll &b (link.right &lr &a &r)),
        &IHlr
        in |- *.
      quod idem est.
    + lemma n'
        : ~ (++ (height (map &f &r))
              < height (Tree.Avl.Node (map &f &ll) (&f &b) (map &f &lr) &h)).
      {
        leibniz (mapping.invariance.height &f &r) in |- *.
        ipso &n.
      }
      leibniz
        (link_right_stop (Tree.Avl.Node &ll &b &lr &h) &a &r &n),
        (link_right_stop
          (Tree.Avl.Node (map &f &ll) (&f &b) (map &f &lr) &h) (&f &a) (map &f &r) &n'),
        (mapping.commutation.construction &f (Tree.Avl.Node &ll &b &lr &h) &a &r),
        &shape
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.mapping.commutation.link_left_mapping *)
Local Lemma link_left_mapping
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link.left l a r) = link.left (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  match &r with | Leaf | Node (rl by IHrl) b (rr by IHrr) h end per Tree.Avl.induction.
  - match (strict_decision (++ (height &l)) 0) with | g | n end.
    + ex (zero_exclusion (height &l) &g) quodlibet.
    + lemma n' : ~ (++ (height (map &f &l)) < height (map &f (@Tree.Avl.Leaf &A))).
      {
        leibniz (mapping.invariance.height &f &l) in |- *.
        ipso &n.
      }
      leibniz
        (link_left_stop &l &a Tree.Avl.Leaf &n),
        (link_left_stop (map &f &l) (&f &a) (map &f Tree.Avl.Leaf) &n'),
        (mapping.commutation.construction &f &l &a Tree.Avl.Leaf)
        in |- *.
      quod idem est.
  - lemma shape
      : map &f (Tree.Avl.Node &rl &b &rr &h) = Tree.Avl.Node (map &f &rl) (&f &b) (map &f &rr) &h.
    {
      quod idem est.
    }
    leibniz &shape in |- *.
    match (strict_decision (++ (height &l)) &h) with | g | n end.
    + lemma g' : ++ (height (map &f &l)) < &h.
      {
        leibniz (mapping.invariance.height &f &l) in |- *.
        ipso &g.
      }
      leibniz
        (link_left_descent &l &a &rl &b &rr &h &g),
        (link_left_descent (map &f &l) (&f &a) (map &f &rl) (&f &b) (map &f &rr) &h &g'),
        (mapping.commutation.balancing &f (link.left &l &a &rl) &b &rr),
        &IHrl
        in |- *.
      quod idem est.
    + lemma n'
        : ~ (++ (height (map &f &l))
              < height (Tree.Avl.Node (map &f &rl) (&f &b) (map &f &rr) &h)).
      {
        leibniz (mapping.invariance.height &f &l) in |- *.
        ipso &n.
      }
      leibniz
        (link_left_stop &l &a (Tree.Avl.Node &rl &b &rr &h) &n),
        (link_left_stop
          (map &f &l) (&f &a) (Tree.Avl.Node (map &f &rl) (&f &b) (map &f &rr) &h) &n'),
        (mapping.commutation.construction &f &l &a (Tree.Avl.Node &rl &b &rr &h)),
        &shape
        in |- *.
      quod idem est.
Qed.

(* Tree.Avl.mapping.commutation.linking *)
Theorem linking
  : forall {A : Type} {B : Type} (f : A -> B) (l : Avl A) (a : A) (r : Avl A),
      map f (link l a r) = link (map f l) (f a) (map f r).
Proof.
  intros A B f l a r.
  simpl link in |- *.
  leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
  match (Nat0.Fast.compare (height &l) (height &r)) with | | | end.
  - ipso (link_left_mapping &f &l &a &r).
  - ipso (link_right_mapping &f &l &a &r).
  - ipso (link_right_mapping &f &l &a &r).
Qed.

(* [split] reads an element through [key], so the mapped tree is split
 * through [key] after [f].
 *)
(* Tree.Avl.mapping.commutation.splitting *)
Theorem splitting
  : forall {A : Type} {B : Type} {K : Type} (compare : K -> K -> Comparison) (key : B -> K)
      (f : A -> B) (k : K) (t : Avl A),
      split compare key k (map f t)
      = Product.map.both (map f) (Product.map.both (Option.map f) (map f))
          (split compare (fun (a : A) . key (f a)) k t).
Proof.
  intros A B K compare key f k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - simpl in |- *.
    match (&compare &k (&key (&f &x))) with | | | end.
    + leibniz &IHl in |- *.
      match (split &compare (fun (a : &A) . &key (&f a)) &k &l) with | introduction s1 rest end.
      match &rest with | introduction mid s2 end.
      simpl in |- *.
      leibniz (mapping.commutation.linking &f &s2 &x &r) in |- *.
      quod idem est.
    + quod idem est.
    + leibniz &IHr in |- *.
      match (split &compare (fun (a : &A) . &key (&f a)) &k &r) with | introduction s1 rest end.
      match &rest with | introduction mid s2 end.
      simpl in |- *.
      leibniz (mapping.commutation.linking &f &l &x &s1) in |- *.
      quod idem est.
Qed.

Module conversion. (* Tree.Avl.mapping.commutation.conversion *)

(* Tree.Avl.mapping.commutation.conversion.tree *)
Theorem tree
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A),
      convert.into.tree (map f t) = Tree.Binary.map f (convert.into.tree t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

End conversion. (* Tree.Avl.mapping.commutation.conversion *)

End commutation. (* Tree.Avl.mapping.commutation *)

Module preservation. (* Tree.Avl.mapping.preservation *)

(* Tree.Avl.mapping.preservation.measurement *)
Theorem measurement
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A), Measured t -> Measured (map f t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intro m.
    simpl in |- *.
    ipso I.
  - intro m.
    let proof m0 := simpl &m.
    match &m0 with | e m' end.
    match &m' with | ml mr end.
    simpl in |- *.
    leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
    ipso (conjoin &e, (conjoin (&IHl &ml), (&IHr &mr))).
Qed.

(* Tree.Avl.mapping.preservation.balance *)
Theorem balance
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A), Balanced t -> Balanced (map f t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - intro b.
    simpl in |- *.
    ipso I.
  - intro b.
    let proof b0 := simpl &b.
    match &b0 with | e b' end.
    match &b' with | bl br end.
    simpl in |- *.
    leibniz (mapping.invariance.height &f &l), (mapping.invariance.height &f &r) in |- *.
    ipso (conjoin &e, (conjoin (&IHl &bl), (&IHr &br))).
Qed.

(* Tree.Avl.mapping.preservation.size *)
Theorem size
  : forall {A : Type} {B : Type} (f : A -> B) (t : Avl A),
      Tree.Binary.size (convert.into.tree (map f t)) = Tree.Binary.size (convert.into.tree t).
Proof.
  intros A B f t.
  leibniz (mapping.commutation.conversion.tree &f &t) in |- *.
  ipso (Tree.Binary.mapping.preservation.size &f (convert.into.tree &t)).
Qed.

(* One direction only, as for [Tree.Binary.map]: where [f] sends two
 * elements to one, [f a] is a member through either of them.
 *)
(* Tree.Avl.mapping.preservation.membership *)
Theorem membership
  : forall {A : Type} {B : Type} (f : A -> B) (a : A) (t : Avl A),
      Tree.Binary.Contains a (convert.into.tree t)
      -> Tree.Binary.Contains (f a) (convert.into.tree (map f t)).
Proof.
  intros A B f a t c.
  leibniz (mapping.commutation.conversion.tree &f &t) in |- *.
  ipso (Tree.Binary.mapping.preservation.membership &f &a (convert.into.tree &t) &c).
Qed.

End preservation. (* Tree.Avl.mapping.preservation *)

(* Tree.Avl.mapping.identity *)
Theorem identity
  : forall {A : Type} (t : Avl A), map (fun (a : A) . a) t = t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

(* Tree.Avl.mapping.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} (f : A -> B) (g : B -> C) (t : Avl A),
      map g (map f t) = map (fun (a : A) . g (f a)) t.
Proof.
  intros A B C f g t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

(* Tree.Avl.mapping.extensionality *)
Theorem extensionality
  : forall {A : Type} {B : Type} (f : A -> B) (g : A -> B) (t : Avl A),
      (forall (a : A), f a = g a) -> map f t = map g t.
Proof.
  intros A B f g t e.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr, (&e &a) in |- *.
    quod idem est.
Qed.

End mapping. (* Tree.Avl.mapping *)

Module equality. (* Tree.Avl.equality *)

(* Tree.Avl.equality.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (t : Avl A) (u : Avl A),
      equal_to Comparable.equal_to t u = true <-> t = u.
Proof.
  intros A C t u.
  divide et impera.
  - extro &u.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
    + intros u e.
      match &u with | | l2 a2 r2 h2 end.
      * quod idem est.
      * ex &e quodlibet.
    + intros u e.
      match &u with | | l2 a2 r2 h2 end.
      * ex &e quodlibet.
      * simpl in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s1.
        match &s1 with | el rest1 end.
        modus aequans (Bool.conjunction.truth.specification _ _), &rest1 |- s2.
        match &s2 with | ea rest2 end.
        modus aequans (Bool.conjunction.truth.specification _ _), &rest2 |- s3.
        match &s3 with | er eh end.
        let proof ra : Comparable.equal_to &a &a2 = true <-> &a = &a2 := Comparable.reflection &a &a2.
        let proof rh : Nat0.Fast.equal_to &h &h2 = true <-> &h = &h2
          := Ordered.comparison.equality.reflection &h &h2.
        leibniz
          (&IHl &l2 &el), (modus aequans &ra, &ea), (&IHr &r2 &er), (modus aequans &rh, &eh)
          in |- *.
        quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction.
    + quod idem est.
    + let proof ra : Comparable.equal_to &a &a = true <-> &a = &a := Comparable.reflection &a &a.
      let proof ta := modus aequans &ra, (Identity.reflexivity &a).
      let proof rh : Nat0.Fast.equal_to &h &h = true <-> &h = &h
        := Ordered.comparison.equality.reflection &h &h.
      let proof th := modus aequans &rh, (Identity.reflexivity &h).
      let proof part3 := conjoin &IHr, &th.
      modus aequans
        (Bool.conjunction.truth.specification (equal_to Comparable.equal_to &r &r) (Nat0.Fast.equal_to &h &h)),
        &part3 |- test3.
      let proof part2 := conjoin &ta, &test3.
      modus aequans
        (Bool.conjunction.truth.specification
          (Comparable.equal_to &a &a) (Bool.and (equal_to Comparable.equal_to &r &r) (Nat0.Fast.equal_to &h &h))),
        &part2 |- test2.
      let proof part1 := conjoin &IHl, &test2.
      modus aequans
        (Bool.conjunction.truth.specification
          (equal_to Comparable.equal_to &l &l)
          (Bool.and
            (Comparable.equal_to &a &a)
            (Bool.and (equal_to Comparable.equal_to &r &r) (Nat0.Fast.equal_to &h &h)))),
        &part1 |- whole.
      ipso &whole.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Avl.equality.reflection) :: known ().

End equality. (* Tree.Avl.equality *)

(* The order of a tree read through [key], taken apart at its root, which the
 * laws of the four lookups share.
 *)
(* Tree.Avl.order_decomposition *)
Local Lemma order_decomposition
  : forall {A : Type} {K : Type} {lt : K -> K -> Prop} (key : A -> K) (l : Avl A) (b : A)
      (r : Avl A) (h : Nat0.Fast),
      Ordered lt (map key (Tree.Avl.Node l b r h))
      -> (forall (c : A), Tree.Binary.Contains c (convert.into.tree l) -> lt (key c) (key b))
         /\ (forall (c : A), Tree.Binary.Contains c (convert.into.tree r) -> lt (key b) (key c))
         /\ Ordered lt (map key l)
         /\ Ordered lt (map key r).
Proof.
  intros A K lt key l b r h o.
  simpl Tree.Avl.Ordered in &o.
  simpl in &o.
  match &o with | al rest end.
  match &rest with | ar rest' end.
  match &rest' with | ol or end.
  modus aequans (Tree.Binary.quantification.all.specification _ _), &al |- below.
  modus aequans (Tree.Binary.quantification.all.specification _ _), &ar |- above.
  lemma left
    : forall (c : &A), Tree.Binary.Contains c (convert.into.tree &l) -> &lt (&key c) (&key &b).
  {
    intros c m.
    ipso (&below (&key c) (mapping.preservation.membership &key c &l &m)).
  }
  lemma right
    : forall (c : &A), Tree.Binary.Contains c (convert.into.tree &r) -> &lt (&key &b) (&key c).
  {
    intros c m.
    ipso (&above (&key c) (mapping.preservation.membership &key c &r &m)).
  }
  ipso (conjoin &left, (conjoin &right, (conjoin &ol, &or))).
Qed.

(* What is below [y] is not at or above it. *)
(* Tree.Avl.closure_exclusion *)
Local Lemma closure_exclusion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt -> forall (x : K) (y : K), lt x y -> ~ Closure.Reflexive lt y x.
Proof.
  intros K compare lt C x y g.
  simpl (~ _) in |- *.
  simpl Closure.Reflexive in |- *.
  intro d.
  match &d with | e | g' end.
  - leibniz &e in &g.
    ex (Ordered.order.strict.irreflexivity &x &g) quodlibet.
  - ex (Order.Partial.Strict.asymmetry &x &y &g &g') quodlibet.
Qed.

(* What is not at or below [x] is above it, [compare] deciding which. *)
(* Tree.Avl.closure_complement *)
Local Lemma closure_complement
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt -> forall (x : K) (y : K), ~ Closure.Reflexive lt y x -> lt x y.
Proof.
  intros K compare lt C x y n.
  match (Ordered.order.strict.trichotomy &x &y) with | g | d end.
  - ipso &g.
  - lemma reflexive : Closure.Reflexive &lt &y &x.
    {
      simpl Closure.Reflexive in |- *.
      match &d with | e | g end.
      * ipso (disjoin (symm &e), _).
      * ipso (disjoin _, &g).
    }
    ex (&n &reflexive) quodlibet.
Qed.

Module minimum. (* Tree.Avl.minimum *)

Module absence. (* Tree.Avl.minimum.absence *)

(* Tree.Avl.minimum.absence.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A),
      minimum t = None <-> (forall (a : A), ~ Tree.Binary.Contains a (convert.into.tree t)).
Proof.
  intros A t.
  match &t with | Leaf | Node l x r h end.
  - simpl in |- *.
    divide et impera.
    + intros e a.
      simpl (~ _) in |- *.
      intro m.
      ex &m quodlibet.
    + intro n.
      quod idem est.
  - simpl in |- *.
    divide et impera.
    + match (minimum &l) with | None | Some y end |- found.
      * intro e.
        ex &e quodlibet.
      * intro e.
        ex &e quodlibet.
    + intro n.
      ex (&n &x (disjoin _, (disjoin (refl &x), _))) quodlibet.
Qed.

End absence. (* Tree.Avl.minimum.absence *)

(* Tree.Avl.minimum.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (a : A) (t : Avl A),
        Ordered lt (map key t)
        -> (minimum t = Some a
            <-> Tree.Binary.Contains a (convert.into.tree t)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (convert.into.tree t)
                      -> Closure.Reflexive lt (key a) (key b))).
Proof.
  intros A K compare lt C key a t.
  extro &a.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intros a o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m least end.
      ex &m quodlibet.
  - intros a o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (minimum &l) with | None | Some y end |- found.
    + modus aequans (minimum.absence.specification &l), &found |- empty.
      divide et impera.
      * intro e.
        let proof xa := Option.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma least
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> Closure.Reflexive &lt (&key &x) (&key b).
        {
          intros b m.
          simpl in &m.
          simpl Closure.Reflexive in |- *.
          match &m with | mb | m' end.
          - ex (&empty &b &mb) quodlibet.
          - match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso (disjoin (refl (&key &x)), _).
            + ipso (disjoin _, (&above &b &mr)).
        }
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), &least).
      * intro d.
        match &d with | m least end.
        match &m with | ml | m' end.
        -- ex (&empty &a &ml) quodlibet.
        -- match &m' with | same | mr end.
          ++ leibniz &same in |- *.
            quod idem est.
          ++ let proof ax := &least &x (disjoin _, (disjoin (refl &x), _)).
            ex (closure_exclusion &C (&key &x) (&key &a) (&above &a &mr) &ax) quodlibet.
    + let proof inner := modus aequans (&IHl &y &ol), (refl (Some &y)).
      match &inner with | my below' end.
      divide et impera.
      * intro e.
        let proof ya := Option.some.injectivity &e.
        leibniz <- &ya in |- *.
        lemma least
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> Closure.Reflexive &lt (&key &y) (&key b).
        {
          intros b m.
          simpl in &m.
          match &m with | mb | m' end.
          - ipso (&below' &b &mb).
          - simpl Closure.Reflexive in |- *.
            match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso (disjoin _, (&below &y &my)).
            + let proof yx := &below &y &my.
              let proof xb := &above &b &mr.
              let proof yb := Ordered.transitivity (&key &y) (&key &x) (&key &b) &yx &xb.
              ipso (disjoin _, &yb).
        }
        ipso (conjoin (disjoin &my, _), &least).
      * intro d.
        match &d with | m least end.
        match &m with | ml | m' end.
        -- lemma inside
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree &l)
                -> Closure.Reflexive &lt (&key &a) (&key b).
          {
            intros b mb.
            ipso (&least &b (disjoin &mb, _)).
          }
          ipso (modus aequans (&IHl &a &ol), (conjoin &ml, &inside)).
        -- match &m' with | same | mr end.
          ++ leibniz &same in &least.
            let proof xy := &least &y (disjoin &my, _).
            ex (closure_exclusion &C (&key &y) (&key &x) (&below &y &my) &xy) quodlibet.
          ++ let proof ay := &least &y (disjoin &my, _).
            let proof ya
              := Ordered.transitivity (&key &y) (&key &x) (&key &a) (&below &y &my) (&above &a &mr).
            ex (closure_exclusion &C (&key &y) (&key &a) &ya &ay) quodlibet.
Qed.

End minimum. (* Tree.Avl.minimum *)

Module maximum. (* Tree.Avl.maximum *)

Module absence. (* Tree.Avl.maximum.absence *)

(* Tree.Avl.maximum.absence.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A),
      maximum t = None <-> (forall (a : A), ~ Tree.Binary.Contains a (convert.into.tree t)).
Proof.
  intros A t.
  match &t with | Leaf | Node l x r h end.
  - simpl in |- *.
    divide et impera.
    + intros e a.
      simpl (~ _) in |- *.
      intro m.
      ex &m quodlibet.
    + intro n.
      quod idem est.
  - simpl in |- *.
    divide et impera.
    + match (maximum &r) with | None | Some y end |- found.
      * intro e.
        ex &e quodlibet.
      * intro e.
        ex &e quodlibet.
    + intro n.
      ex (&n &x (disjoin _, (disjoin (refl &x), _))) quodlibet.
Qed.

End absence. (* Tree.Avl.maximum.absence *)

(* Tree.Avl.maximum.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (a : A) (t : Avl A),
        Ordered lt (map key t)
        -> (maximum t = Some a
            <-> Tree.Binary.Contains a (convert.into.tree t)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (convert.into.tree t)
                      -> Closure.Reflexive lt (key b) (key a))).
Proof.
  intros A K compare lt C key a t.
  extro &a.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intros a o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m greatest end.
      ex &m quodlibet.
  - intros a o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (maximum &r) with | None | Some y end |- found.
    + modus aequans (maximum.absence.specification &r), &found |- empty.
      divide et impera.
      * intro e.
        let proof xa := Option.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma greatest
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> Closure.Reflexive &lt (&key b) (&key &x).
        {
          intros b m.
          simpl in &m.
          simpl Closure.Reflexive in |- *.
          match &m with | mb | m' end.
          - ipso (disjoin _, (&below &b &mb)).
          - match &m' with | same | mr end.
            + leibniz &same in |- *.
              ipso (disjoin (refl (&key &x)), _).
            + ex (&empty &b &mr) quodlibet.
        }
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), &greatest).
      * intro d.
        match &d with | m greatest end.
        match &m with | ml | m' end.
        -- let proof xa := &greatest &x (disjoin _, (disjoin (refl &x), _)).
          ex (closure_exclusion &C (&key &a) (&key &x) (&below &a &ml) &xa) quodlibet.
        -- match &m' with | same | mr end.
          ++ leibniz &same in |- *.
            quod idem est.
          ++ ex (&empty &a &mr) quodlibet.
    + let proof inner := modus aequans (&IHr &y &or), (refl (Some &y)).
      match &inner with | my above' end.
      divide et impera.
      * intro e.
        let proof ya := Option.some.injectivity &e.
        leibniz <- &ya in |- *.
        lemma greatest
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> Closure.Reflexive &lt (&key b) (&key &y).
        {
          intros b m.
          simpl in &m.
          match &m with | mb | m' end.
          - simpl Closure.Reflexive in |- *.
            let proof by'
              := Ordered.transitivity (&key &b) (&key &x) (&key &y) (&below &b &mb) (&above &y &my).
            ipso (disjoin _, &by').
          - match &m' with | same | mr end.
            + simpl Closure.Reflexive in |- *.
              leibniz &same in |- *.
              ipso (disjoin _, (&above &y &my)).
            + ipso (&above' &b &mr).
        }
        ipso (conjoin (disjoin _, (disjoin _, &my)), &greatest).
      * intro d.
        match &d with | m greatest end.
        match &m with | ml | m' end.
        -- let proof ya := &greatest &y (disjoin _, (disjoin _, &my)).
          let proof ay
            := Ordered.transitivity (&key &a) (&key &x) (&key &y) (&below &a &ml) (&above &y &my).
          ex (closure_exclusion &C (&key &a) (&key &y) &ay &ya) quodlibet.
        -- match &m' with | same | mr end.
          ++ leibniz &same in &greatest.
            let proof yx := &greatest &y (disjoin _, (disjoin _, &my)).
            ex (closure_exclusion &C (&key &x) (&key &y) (&above &y &my) &yx) quodlibet.
          ++ lemma inside
              : forall (b : &A),
                  Tree.Binary.Contains b (convert.into.tree &r)
                  -> Closure.Reflexive &lt (&key b) (&key &a).
            {
              intros b mb.
              ipso (&greatest &b (disjoin _, (disjoin _, &mb))).
            }
            ipso (modus aequans (&IHr &a &or), (conjoin &mr, &inside)).
Qed.

End maximum. (* Tree.Avl.maximum *)

Module floor. (* Tree.Avl.floor *)

Module absence. (* Tree.Avl.floor.absence *)

(* Tree.Avl.floor.absence.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A),
        Ordered lt (map key t)
        -> (floor compare key k t = None
            <-> (forall (a : A), Tree.Binary.Contains a (convert.into.tree t) -> lt k (key a))).
Proof.
  intros A K compare lt C key k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intros e a m.
      ex &m quodlibet.
    + intro above.
      quod idem est.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- c.
    + let proof kx := modus aequans (Ordered.comparison.strict.specification &k (&key &x)), &c.
      divide et impera.
      * intros e a m.
        match &m with | ml | m' end.
        -- modus aequans (&IHl &ol), &e |- every.
          ipso (&every &a &ml).
        -- match &m' with | same | mr end.
          ++ leibniz &same in |- *.
            ipso &kx.
          ++ ipso (Ordered.transitivity &k (&key &x) (&key &a) &kx (&above &a &mr)).
      * intro every.
        lemma left
          : forall (a : &A), Tree.Binary.Contains a (convert.into.tree &l) -> &lt &k (&key a).
        {
          intros a m.
          ipso (&every &a (disjoin &m, _)).
        }
        ipso (modus aequans (&IHl &ol), &left).
    + let proof kx := modus aequans (Ordered.comparison.equality.specification &k (&key &x)), &c.
      divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro every.
        let proof g := &every &x (disjoin _, (disjoin (refl &x), _)).
        leibniz <- &kx in &g.
        ex (Ordered.order.strict.irreflexivity &k &g) quodlibet.
    + let proof xk
        := modus aequans (Ordered.comparison.strict.transposition.specification &k (&key &x)), &c.
      divide et impera.
      * match (floor &compare &key &k &r) with | None | Some y end |- found.
        -- intro e.
          ex &e quodlibet.
        -- intro e.
          ex &e quodlibet.
      * intro every.
        let proof g := &every &x (disjoin _, (disjoin (refl &x), _)).
        ex (Order.Partial.Strict.asymmetry &k (&key &x) &g &xk) quodlibet.
Qed.

End absence. (* Tree.Avl.floor.absence *)

(* Tree.Avl.floor.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (a : A) (t : Avl A),
        Ordered lt (map key t)
        -> (floor compare key k t = Some a
            <-> Tree.Binary.Contains a (convert.into.tree t)
                /\ Closure.Reflexive lt (key a) k
                /\ (forall (b : A),
                      Tree.Binary.Contains b (convert.into.tree t)
                      -> lt (key a) (key b) -> ~ Closure.Reflexive lt (key b) k)).
Proof.
  intros A K compare lt C key k a t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m rest end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- c.
    + let proof kx := modus aequans (Ordered.comparison.strict.specification &k (&key &x)), &c.
      divide et impera.
      * intro e.
        modus aequans (&IHl &ol), &e |- found.
        match &found with | ml rest2 end.
        match &rest2 with | ak between end.
        lemma beyond
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> &lt (&key &a) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
        {
          intros b m g.
          simpl in &m.
          match &m with | mb | m' end.
          - ipso (&between &b &mb &g).
          - match &m' with | same | mb end.
            + leibniz &same in |- *.
              ipso (closure_exclusion &C &k (&key &x) &kx).
            + let proof kb := Ordered.transitivity &k (&key &x) (&key &b) &kx (&above &b &mb).
              ipso (closure_exclusion &C &k (&key &b) &kb).
        }
        ipso (conjoin (disjoin &ml, _), (conjoin &ak, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        -- lemma inside
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree &l)
                -> &lt (&key &a) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
          {
            intros b mb g.
            ipso (&between &b (disjoin &mb, _) &g).
          }
          ipso (modus aequans (&IHl &ol), (conjoin &ml, (conjoin &ak, &inside))).
        -- match &m' with | same | mr end.
          ++ leibniz &same in &ak.
            ex (closure_exclusion &C &k (&key &x) &kx &ak) quodlibet.
          ++ let proof ka := Ordered.transitivity &k (&key &x) (&key &a) &kx (&above &a &mr).
            ex (closure_exclusion &C &k (&key &a) &ka &ak) quodlibet.
    + let proof kx := modus aequans (Ordered.comparison.equality.specification &k (&key &x)), &c.
      lemma xk : Closure.Reflexive &lt (&key &x) &k.
      {
        simpl Closure.Reflexive in |- *.
        ipso (disjoin (symm &kx), _).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma beyond
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> &lt (&key &x) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
        {
          intros b m g.
          leibniz <- &kx in &g.
          ipso (closure_exclusion &C &k (&key &b) &g).
        }
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (conjoin &xk, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        -- ex (&between &x (disjoin _, (disjoin (refl &x), _)) (&below &a &ml) &xk) quodlibet.
        -- match &m' with | same | mr end.
          ++ leibniz &same in |- *.
            quod idem est.
          ++ leibniz &kx in &ak.
            ex (closure_exclusion &C (&key &x) (&key &a) (&above &a &mr) &ak) quodlibet.
    + let proof xk
        := modus aequans (Ordered.comparison.strict.transposition.specification &k (&key &x)), &c.
      divide et impera.
      * match (floor &compare &key &k &r) with | None | Some y end |- found.
        -- intro e.
          let proof xa := Option.some.injectivity &e.
          leibniz <- &xa in |- *.
          modus aequans (floor.absence.specification &C &key &k &r &or), &found |- higher.
          lemma beyond
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
                -> &lt (&key &x) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - let proof bx := &below &b &mb.
              ex (Order.Partial.Strict.asymmetry (&key &b) (&key &x) &bx &g) quodlibet.
            - match &m' with | same | mr end.
              + leibniz &same in &g.
                ex (Ordered.order.strict.irreflexivity (&key &x) &g) quodlibet.
              + ipso (closure_exclusion &C &k (&key &b) (&higher &b &mr)).
          }
          ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (conjoin (disjoin _, &xk), &beyond)).
        -- intro e.
          modus aequans (&IHr &or), &e |- inner.
          match &inner with | mr rest2 end.
          match &rest2 with | ak between end.
          lemma beyond
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
                -> &lt (&key &a) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - let proof bx := &below &b &mb.
              let proof xa := &above &a &mr.
              let proof under := Ordered.transitivity (&key &b) (&key &x) (&key &a) &bx &xa.
              ex (Order.Partial.Strict.asymmetry (&key &a) (&key &b) &g &under) quodlibet.
            - match &m' with | same | mb end.
              + leibniz &same in &g.
                let proof xa := &above &a &mr.
                ex (Order.Partial.Strict.asymmetry (&key &a) (&key &x) &g &xa) quodlibet.
              + ipso (&between &b &mb &g).
          }
          ipso (conjoin (disjoin _, (disjoin _, &mr)), (conjoin &ak, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        -- let proof xk' := &between &x (disjoin _, (disjoin (refl &x), _)) (&below &a &ml).
          ex (&xk' (disjoin _, &xk)) quodlibet.
        -- match &m' with | same | mr end.
          ++ leibniz &same in &between |- *.
            lemma higher
              : forall (b : &A), Tree.Binary.Contains b (convert.into.tree &r) -> &lt &k (&key b).
            {
              intros b mb.
              let proof n := &between &b (disjoin _, (disjoin _, &mb)) (&above &b &mb).
              ipso (closure_complement &C &k (&key &b) &n).
            }
            modus aequans (floor.absence.specification &C &key &k &r &or), &higher |- none.
            leibniz &none in |- *.
            quod idem est.
          ++ lemma inside
              : forall (b : &A),
                  Tree.Binary.Contains b (convert.into.tree &r)
                  -> &lt (&key &a) (&key b) -> ~ Closure.Reflexive &lt (&key b) &k.
            {
              intros b mb g.
              ipso (&between &b (disjoin _, (disjoin _, &mb)) &g).
            }
            modus aequans (&IHr &or), (conjoin &mr, (conjoin &ak, &inside)) |- found.
            leibniz &found in |- *.
            quod idem est.
Qed.

End floor. (* Tree.Avl.floor *)

Module ceiling. (* Tree.Avl.ceiling *)

Module absence. (* Tree.Avl.ceiling.absence *)

(* Tree.Avl.ceiling.absence.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A),
        Ordered lt (map key t)
        -> (ceiling compare key k t = None
            <-> (forall (a : A), Tree.Binary.Contains a (convert.into.tree t) -> lt (key a) k)).
Proof.
  intros A K compare lt C key k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intros e a m.
      ex &m quodlibet.
    + intro below.
      quod idem est.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- c.
    + let proof kx := modus aequans (Ordered.comparison.strict.specification &k (&key &x)), &c.
      divide et impera.
      * match (ceiling &compare &key &k &l) with | None | Some y end |- found.
        -- intro e.
          ex &e quodlibet.
        -- intro e.
          ex &e quodlibet.
      * intro every.
        let proof g := &every &x (disjoin _, (disjoin (refl &x), _)).
        ex (Order.Partial.Strict.asymmetry &k (&key &x) &kx &g) quodlibet.
    + let proof kx := modus aequans (Ordered.comparison.equality.specification &k (&key &x)), &c.
      divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro every.
        let proof g := &every &x (disjoin _, (disjoin (refl &x), _)).
        leibniz <- &kx in &g.
        ex (Ordered.order.strict.irreflexivity &k &g) quodlibet.
    + let proof xk
        := modus aequans (Ordered.comparison.strict.transposition.specification &k (&key &x)), &c.
      divide et impera.
      * intros e a m.
        match &m with | ml | m' end.
        -- ipso (Ordered.transitivity (&key &a) (&key &x) &k (&below &a &ml) &xk).
        -- match &m' with | same | mr end.
          ++ leibniz &same in |- *.
            ipso &xk.
          ++ modus aequans (&IHr &or), &e |- every.
            ipso (&every &a &mr).
      * intro every.
        lemma right
          : forall (a : &A), Tree.Binary.Contains a (convert.into.tree &r) -> &lt (&key a) &k.
        {
          intros a m.
          ipso (&every &a (disjoin _, (disjoin _, &m))).
        }
        ipso (modus aequans (&IHr &or), &right).
Qed.

End absence. (* Tree.Avl.ceiling.absence *)

(* Tree.Avl.ceiling.specification *)
Theorem specification
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (a : A) (t : Avl A),
        Ordered lt (map key t)
        -> (ceiling compare key k t = Some a
            <-> Tree.Binary.Contains a (convert.into.tree t)
                /\ Closure.Reflexive lt k (key a)
                /\ (forall (b : A),
                      Tree.Binary.Contains b (convert.into.tree t)
                      -> lt (key b) (key a) -> ~ Closure.Reflexive lt k (key b))).
Proof.
  intros A K compare lt C key k a t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m rest end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- c.
    + let proof kx := modus aequans (Ordered.comparison.strict.specification &k (&key &x)), &c.
      divide et impera.
      * match (ceiling &compare &key &k &l) with | None | Some y end |- found.
        -- intro e.
          let proof xa := Option.some.injectivity &e.
          leibniz <- &xa in |- *.
          modus aequans (ceiling.absence.specification &C &key &k &l &ol), &found |- lower.
          lemma beyond
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
                -> &lt (&key b) (&key &x) -> ~ Closure.Reflexive &lt &k (&key b).
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - ipso (closure_exclusion &C (&key &b) &k (&lower &b &mb)).
            - match &m' with | same | mr end.
              + leibniz &same in &g.
                ex (Ordered.order.strict.irreflexivity (&key &x) &g) quodlibet.
              + let proof xb := &above &b &mr.
                ex (Order.Partial.Strict.asymmetry (&key &x) (&key &b) &xb &g) quodlibet.
          }
          ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (conjoin (disjoin _, &kx), &beyond)).
        -- intro e.
          modus aequans (&IHl &ol), &e |- inner.
          match &inner with | ml rest2 end.
          match &rest2 with | ak between end.
          lemma beyond
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
                -> &lt (&key b) (&key &a) -> ~ Closure.Reflexive &lt &k (&key b).
          {
            intros b m g.
            simpl in &m.
            match &m with | mb | m' end.
            - ipso (&between &b &mb &g).
            - match &m' with | same | mb end.
              + leibniz &same in &g.
                let proof ax := &below &a &ml.
                ex (Order.Partial.Strict.asymmetry (&key &x) (&key &a) &g &ax) quodlibet.
              + let proof ax := &below &a &ml.
                let proof xb := &above &b &mb.
                let proof over := Ordered.transitivity (&key &a) (&key &x) (&key &b) &ax &xb.
                ex (Order.Partial.Strict.asymmetry (&key &b) (&key &a) &g &over) quodlibet.
          }
          ipso (conjoin (disjoin &ml, _), (conjoin &ak, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        -- lemma inside
            : forall (b : &A),
                Tree.Binary.Contains b (convert.into.tree &l)
                -> &lt (&key b) (&key &a) -> ~ Closure.Reflexive &lt &k (&key b).
          {
            intros b mb g.
            ipso (&between &b (disjoin &mb, _) &g).
          }
          modus aequans (&IHl &ol), (conjoin &ml, (conjoin &ak, &inside)) |- found.
          leibniz &found in |- *.
          quod idem est.
        -- match &m' with | same | mr end.
          ++ leibniz &same in &between |- *.
            lemma lower
              : forall (b : &A), Tree.Binary.Contains b (convert.into.tree &l) -> &lt (&key b) &k.
            {
              intros b mb.
              let proof n := &between &b (disjoin &mb, _) (&below &b &mb).
              ipso (closure_complement &C (&key &b) &k &n).
            }
            modus aequans (ceiling.absence.specification &C &key &k &l &ol), &lower |- none.
            leibniz &none in |- *.
            quod idem est.
          ++ let proof kx' := &between &x (disjoin _, (disjoin (refl &x), _)) (&above &a &mr).
            ex (&kx' (disjoin _, &kx)) quodlibet.
    + let proof kx := modus aequans (Ordered.comparison.equality.specification &k (&key &x)), &c.
      lemma kx' : Closure.Reflexive &lt &k (&key &x).
      {
        simpl Closure.Reflexive in |- *.
        ipso (disjoin &kx, _).
      }
      divide et impera.
      * intro e.
        let proof xa := Option.some.injectivity &e.
        leibniz <- &xa in |- *.
        lemma beyond
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> &lt (&key b) (&key &x) -> ~ Closure.Reflexive &lt &k (&key b).
        {
          intros b m g.
          leibniz <- &kx in &g.
          ipso (closure_exclusion &C (&key &b) &k &g).
        }
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (conjoin &kx', &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        -- leibniz &kx in &ak.
          ex (closure_exclusion &C (&key &a) (&key &x) (&below &a &ml) &ak) quodlibet.
        -- match &m' with | same | mr end.
          ++ leibniz &same in |- *.
            quod idem est.
          ++ ex (&between &x (disjoin _, (disjoin (refl &x), _)) (&above &a &mr) &kx') quodlibet.
    + let proof xk
        := modus aequans (Ordered.comparison.strict.transposition.specification &k (&key &x)), &c.
      divide et impera.
      * intro e.
        modus aequans (&IHr &or), &e |- inner.
        match &inner with | mr rest2 end.
        match &rest2 with | ak between end.
        lemma beyond
          : forall (b : &A),
              Tree.Binary.Contains b (convert.into.tree (Tree.Avl.Node &l &x &r &h))
              -> &lt (&key b) (&key &a) -> ~ Closure.Reflexive &lt &k (&key b).
        {
          intros b m g.
          simpl in &m.
          match &m with | mb | m' end.
          - let proof bk := Ordered.transitivity (&key &b) (&key &x) &k (&below &b &mb) &xk.
            ipso (closure_exclusion &C (&key &b) &k &bk).
          - match &m' with | same | mb end.
            + leibniz &same in |- *.
              ipso (closure_exclusion &C (&key &x) &k &xk).
            + ipso (&between &b &mb &g).
        }
        ipso (conjoin (disjoin _, (disjoin _, &mr)), (conjoin &ak, &beyond)).
      * intro d.
        match &d with | m rest2 end.
        match &rest2 with | ak between end.
        match &m with | ml | m' end.
        -- let proof ak' := Ordered.transitivity (&key &a) (&key &x) &k (&below &a &ml) &xk.
          ex (closure_exclusion &C (&key &a) &k &ak' &ak) quodlibet.
        -- match &m' with | same | mr end.
          ++ leibniz &same in &ak.
            ex (closure_exclusion &C (&key &x) &k &xk &ak) quodlibet.
          ++ lemma inside
              : forall (b : &A),
                  Tree.Binary.Contains b (convert.into.tree &r)
                  -> &lt (&key b) (&key &a) -> ~ Closure.Reflexive &lt &k (&key b).
            {
              intros b mb g.
              ipso (&between &b (disjoin _, (disjoin _, &mb)) &g).
            }
            ipso (modus aequans (&IHr &or), (conjoin &mr, (conjoin &ak, &inside))).
Qed.

End ceiling. (* Tree.Avl.ceiling *)

(* What holds of [f c] for every element [c] holds of every element of the
 * mapped tree.
 *)
(* Tree.Avl.all_mapping *)
Local Lemma all_mapping
  : forall {A : Type} {B : Type} (f : A -> B) (P : B -> Prop) (t : Avl A),
      (forall (c : A), Tree.Binary.Contains c (convert.into.tree t) -> P (f c))
      -> Tree.Binary.All P (convert.into.tree (map f t)).
Proof.
  intros A B f P t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per Tree.Avl.induction.
  - intro every.
    ipso I.
  - intro every.
    lemma left : forall (c : &A), Tree.Binary.Contains c (convert.into.tree &l) -> &P (&f c).
    {
      intros c m.
      ipso (&every &c (disjoin &m, _)).
    }
    lemma right : forall (c : &A), Tree.Binary.Contains c (convert.into.tree &r) -> &P (&f c).
    {
      intros c m.
      ipso (&every &c (disjoin _, (disjoin _, &m))).
    }
    let proof pb := &every &b (disjoin _, (disjoin (refl &b), _)).
    ipso (conjoin (&IHl &left), (conjoin &pb, (&IHr &right))).
Qed.

Module splitting. (* Tree.Avl.splitting *)

(* Tree.Avl.splitting.below *)
Theorem below
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A) (c : A),
        Ordered lt (map key t)
        -> (Tree.Binary.Contains c (convert.into.tree (Product.first (split compare key k t)))
            <-> Tree.Binary.Contains c (convert.into.tree t) /\ lt (key c) k).
Proof.
  intros A K compare lt C key k t c.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro m.
      ex &m quodlibet.
    + intro d.
      match &d with | m g end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- cmp.
    + let proof kx := modus aequans (Ordered.comparison.strict.specification &k (&key &x)), &cmp.
      let proof ih := &IHl &ol.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      divide et impera.
      * intro ms.
        modus aequans &ih, &ms |- d.
        match &d with | ml g end.
        ipso (conjoin (disjoin &ml, _), &g).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- ipso (modus aequans &ih, (conjoin &ml, &g)).
        -- match &m' with | e | mr end.
          ++ leibniz &e in &g.
            ex (Order.Partial.Strict.asymmetry (&key &x) &k &g &kx) quodlibet.
          ++ let proof kc := Ordered.transitivity &k (&key &x) (&key &c) &kx (&above &c &mr).
            ex (Order.Partial.Strict.asymmetry (&key &c) &k &g &kc) quodlibet.
    + let proof kx := modus aequans (Ordered.comparison.equality.specification &k (&key &x)), &cmp.
      divide et impera.
      * intro ml.
        let proof cx := &below &c &ml.
        leibniz <- &kx in &cx.
        ipso (conjoin (disjoin &ml, _), &cx).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- ipso &ml.
        -- match &m' with | e | mr end.
          ++ leibniz &e, &kx in &g.
            ex (Ordered.order.strict.irreflexivity (&key &x) &g) quodlibet.
          ++ leibniz &kx in &g.
            ex (Order.Partial.Strict.asymmetry (&key &c) (&key &x) &g (&above &c &mr)) quodlibet.
    + let proof xk
        := modus aequans (Ordered.comparison.strict.transposition.specification &k (&key &x)), &cmp.
      let proof ih := &IHr &or.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      let proof lm := linking.membership &l &x &s1 &c.
      divide et impera.
      * intro ml'.
        modus aequans &lm, &ml' |- d.
        simpl in &d.
        match &d with | ml | d' end.
        -- let proof ck := Ordered.transitivity (&key &c) (&key &x) &k (&below &c &ml) &xk.
          ipso (conjoin (disjoin &ml, _), &ck).
        -- match &d' with | e | ms end.
          ++ leibniz &e in |- *.
            ipso (conjoin (disjoin _, (disjoin (refl &x), _)), &xk).
          ++ modus aequans &ih, &ms |- d''.
            match &d'' with | mr g end.
            ipso (conjoin (disjoin _, (disjoin _, &mr)), &g).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- ipso (Biconditional.backward.elimination &lm (disjoin &ml, _)).
        -- match &m' with | e | mr end.
          ++ ipso (Biconditional.backward.elimination &lm (disjoin _, (disjoin &e, _))).
          ++ let proof ms := modus aequans &ih, (conjoin &mr, &g).
            ipso (Biconditional.backward.elimination &lm (disjoin _, (disjoin _, &ms))).
Qed.

(* Tree.Avl.splitting.middle *)
Theorem middle
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A) (b : A),
        Ordered lt (map key t)
        -> (Product.first (Product.second (split compare key k t)) = Some b
            <-> Tree.Binary.Contains b (convert.into.tree t) /\ key b = k).
Proof.
  intros A K compare lt C key k t b.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro d.
      match &d with | m e end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- cmp.
    + let proof kx := modus aequans (Ordered.comparison.strict.specification &k (&key &x)), &cmp.
      let proof ih := &IHl &ol.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      divide et impera.
      * intro e.
        modus aequans &ih, &e |- d.
        match &d with | ml f end.
        ipso (conjoin (disjoin &ml, _), &f).
      * intro d.
        match &d with | m f end.
        match &m with | ml | m' end.
        -- ipso (modus aequans &ih, (conjoin &ml, &f)).
        -- match &m' with | e | mr end.
          ++ leibniz &e in &f.
            leibniz &f in &kx.
            ex (Ordered.order.strict.irreflexivity &k &kx) quodlibet.
          ++ let proof xb := &above &b &mr.
            leibniz &f in &xb.
            ex (Order.Partial.Strict.asymmetry &k (&key &x) &kx &xb) quodlibet.
    + let proof kx := modus aequans (Ordered.comparison.equality.specification &k (&key &x)), &cmp.
      divide et impera.
      * intro e.
        let proof xb := Option.some.injectivity &e.
        leibniz <- &xb in |- *.
        ipso (conjoin (disjoin _, (disjoin (refl &x), _)), (symm &kx)).
      * intro d.
        match &d with | m f end.
        match &m with | ml | m' end.
        -- let proof bx := &below &b &ml.
          leibniz &f, &kx in &bx.
          ex (Ordered.order.strict.irreflexivity (&key &x) &bx) quodlibet.
        -- match &m' with | e | mr end.
          ++ leibniz &e in |- *.
            quod idem est.
          ++ let proof xb := &above &b &mr.
            leibniz &f, &kx in &xb.
            ex (Ordered.order.strict.irreflexivity (&key &x) &xb) quodlibet.
    + let proof xk
        := modus aequans (Ordered.comparison.strict.transposition.specification &k (&key &x)), &cmp.
      let proof ih := &IHr &or.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      divide et impera.
      * intro e.
        modus aequans &ih, &e |- d.
        match &d with | mr f end.
        ipso (conjoin (disjoin _, (disjoin _, &mr)), &f).
      * intro d.
        match &d with | m f end.
        match &m with | ml | m' end.
        -- let proof bx := &below &b &ml.
          leibniz &f in &bx.
          ex (Order.Partial.Strict.asymmetry &k (&key &x) &bx &xk) quodlibet.
        -- match &m' with | e | mr end.
          ++ leibniz &e in &f.
            leibniz &f in &xk.
            ex (Ordered.order.strict.irreflexivity &k &xk) quodlibet.
          ++ ipso (modus aequans &ih, (conjoin &mr, &f)).
Qed.

(* Tree.Avl.splitting.above *)
Theorem above
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A) (c : A),
        Ordered lt (map key t)
        -> (Tree.Binary.Contains c
              (convert.into.tree (Product.second (Product.second (split compare key k t))))
            <-> Tree.Binary.Contains c (convert.into.tree t) /\ lt k (key c)).
Proof.
  intros A K compare lt C key k t c.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    divide et impera.
    + intro m.
      ex &m quodlibet.
    + intro d.
      match &d with | m g end.
      ex &m quodlibet.
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end |- cmp.
    + let proof kx := modus aequans (Ordered.comparison.strict.specification &k (&key &x)), &cmp.
      let proof ih := &IHl &ol.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      let proof lm := linking.membership &s2 &x &r &c.
      divide et impera.
      * intro ml'.
        modus aequans &lm, &ml' |- d.
        simpl in &d.
        match &d with | ms | d' end.
        -- modus aequans &ih, &ms |- d''.
          match &d'' with | ml g end.
          ipso (conjoin (disjoin &ml, _), &g).
        -- match &d' with | e | mr end.
          ++ leibniz &e in |- *.
            ipso (conjoin (disjoin _, (disjoin (refl &x), _)), &kx).
          ++ let proof kc := Ordered.transitivity &k (&key &x) (&key &c) &kx (&above &c &mr).
            ipso (conjoin (disjoin _, (disjoin _, &mr)), &kc).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- let proof ms := modus aequans &ih, (conjoin &ml, &g).
          ipso (Biconditional.backward.elimination &lm (disjoin &ms, _)).
        -- match &m' with | e | mr end.
          ++ ipso (Biconditional.backward.elimination &lm (disjoin _, (disjoin &e, _))).
          ++ ipso (Biconditional.backward.elimination &lm (disjoin _, (disjoin _, &mr))).
    + let proof kx := modus aequans (Ordered.comparison.equality.specification &k (&key &x)), &cmp.
      divide et impera.
      * intro mr.
        let proof xc := &above &c &mr.
        leibniz <- &kx in &xc.
        ipso (conjoin (disjoin _, (disjoin _, &mr)), &xc).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- leibniz &kx in &g.
          ex (Order.Partial.Strict.asymmetry (&key &c) (&key &x) (&below &c &ml) &g) quodlibet.
        -- match &m' with | e | mr end.
          ++ leibniz &e, &kx in &g.
            ex (Ordered.order.strict.irreflexivity (&key &x) &g) quodlibet.
          ++ ipso &mr.
    + let proof xk
        := modus aequans (Ordered.comparison.strict.transposition.specification &k (&key &x)), &cmp.
      let proof ih := &IHr &or.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      divide et impera.
      * intro ms.
        modus aequans &ih, &ms |- d.
        match &d with | mr g end.
        ipso (conjoin (disjoin _, (disjoin _, &mr)), &g).
      * intro d.
        match &d with | m g end.
        match &m with | ml | m' end.
        -- let proof ck := Ordered.transitivity (&key &c) (&key &x) &k (&below &c &ml) &xk.
          ex (Order.Partial.Strict.asymmetry (&key &c) &k &ck &g) quodlibet.
        -- match &m' with | e | mr end.
          ++ leibniz &e in &g.
            ex (Order.Partial.Strict.asymmetry (&key &x) &k &xk &g) quodlibet.
          ++ ipso (modus aequans &ih, (conjoin &mr, &g)).
Qed.

Module preservation. (* Tree.Avl.splitting.preservation *)

(* Tree.Avl.splitting.preservation.measurement *)
Theorem measurement
  : forall {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
      (t : Avl A),
      Measured t
      -> Measured (Product.first (split compare key k t))
         /\ Measured (Product.second (Product.second (split compare key k t))).
Proof.
  intros A K compare key k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro mt.
    ipso (conjoin I, I).
  - intro mt.
    simpl in &mt.
    match &mt with | mh rest end.
    match &rest with | ml mr end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end.
    + let proof ih := &IHl &ml.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      match &ih with | m1 m2 end.
      ipso (conjoin &m1, (linking.preservation.measurement &s2 &x &r &m2 &mr)).
    + ipso (conjoin &ml, &mr).
    + let proof ih := &IHr &mr.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih |- *.
      match &ih with | m1 m2 end.
      ipso (conjoin (linking.preservation.measurement &l &x &s1 &ml &m1), &m2).
Qed.

(* Tree.Avl.splitting.preservation.balance *)
Theorem balance
  : forall {A : Type} {K : Type} (compare : K -> K -> Comparison) (key : A -> K) (k : K)
      (t : Avl A),
      Measured t -> Balanced t
      -> Balanced (Product.first (split compare key k t))
         /\ Balanced (Product.second (Product.second (split compare key k t))).
Proof.
  intros A K compare key k t.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intros mt bt.
    ipso (conjoin I, I).
  - intros mt bt.
    simpl in &mt, &bt.
    match &mt with | mh rest end.
    match &rest with | ml mr end.
    match &bt with | rel rest' end.
    match &rest' with | bl br end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end.
    + let proof ih := &IHl &ml &bl.
      let proof ms := splitting.preservation.measurement &compare &key &k &l &ml.
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih, &ms |- *.
      match &ih with | b1 b2 end.
      match &ms with | m1 m2 end.
      ipso (conjoin &b1, (linking.preservation.balance &s2 &x &r &m2 &mr &b2 &br)).
    + ipso (conjoin &bl, &br).
    + let proof ih := &IHr &mr &br.
      let proof ms := splitting.preservation.measurement &compare &key &k &r &mr.
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih, &ms |- *.
      match &ih with | b1 b2 end.
      match &ms with | m1 m2 end.
      ipso (conjoin (linking.preservation.balance &l &x &s1 &ml &m1 &bl &b1), &b2).
Qed.

(* Tree.Avl.splitting.preservation.order *)
Theorem order
  : forall {A : Type} {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
      Ordered.T compare lt ->
      forall (key : A -> K) (k : K) (t : Avl A),
        Ordered lt (map key t)
        -> Ordered lt (map key (Product.first (split compare key k t)))
           /\ Ordered lt (map key (Product.second (Product.second (split compare key k t)))).
Proof.
  intros A K compare lt C key k t.
  let proof transitive : forall (x : &K) (y : &K) (z : &K), &lt x y -> &lt y z -> &lt x z
    := Ordered.transitivity.
  match &t with | Leaf | Node (l by IHl) x (r by IHr) h end per Tree.Avl.induction.
  - intro o.
    ipso (conjoin I, I).
  - intro o.
    match (order_decomposition &key &l &x &r &h &o) with | below rest end.
    match &rest with | above rest' end.
    match &rest' with | ol or end.
    simpl in |- *.
    match (&compare &k (&key &x)) with | | | end.
    + let proof ih := &IHl &ol.
      lemma sub
        : forall (c : &A),
            Tree.Binary.Contains c
              (convert.into.tree (Product.second (Product.second (split &compare &key &k &l))))
            -> Tree.Binary.Contains c (convert.into.tree &l).
      {
        intros c m.
        modus aequans (splitting.above &C &key &k &l &c &ol), &m |- d.
        match &d with | ml g end.
        ipso &ml.
      }
      match (split &compare &key &k &l) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih, &sub |- *.
      match &ih with | o1 o2 end.
      leibniz (mapping.commutation.linking &key &s2 &x &r) in |- *.
      let proof left
        := all_mapping &key (fun (y : &K) . &lt y (&key &x)) &s2
            (fun (c : &A) (m : Tree.Binary.Contains c (convert.into.tree &s2)) .
              &below c (&sub c &m)).
      let proof right := all_mapping &key (fun (y : &K) . &lt (&key &x) y) &r &above.
      let proof joined
        := linking.preservation.order
            &transitive (map &key &s2) (&key &x) (map &key &r)
            (conjoin &left, (conjoin &right, (conjoin &o2, &or))).
      ipso (conjoin &o1, &joined).
    + ipso (conjoin &ol, &or).
    + let proof ih := &IHr &or.
      lemma sub
        : forall (c : &A),
            Tree.Binary.Contains c (convert.into.tree (Product.first (split &compare &key &k &r)))
            -> Tree.Binary.Contains c (convert.into.tree &r).
      {
        intros c m.
        modus aequans (splitting.below &C &key &k &r &c &or), &m |- d.
        match &d with | mr g end.
        ipso &mr.
      }
      match (split &compare &key &k &r) with | introduction s1 rest2 end.
      match &rest2 with | introduction mid s2 end.
      simpl in &ih, &sub |- *.
      match &ih with | o1 o2 end.
      leibniz (mapping.commutation.linking &key &l &x &s1) in |- *.
      let proof left := all_mapping &key (fun (y : &K) . &lt y (&key &x)) &l &below.
      let proof right
        := all_mapping &key (fun (y : &K) . &lt (&key &x) y) &s1
            (fun (c : &A) (m : Tree.Binary.Contains c (convert.into.tree &s1)) .
              &above c (&sub c &m)).
      let proof joined
        := linking.preservation.order
            &transitive (map &key &l) (&key &x) (map &key &s1)
            (conjoin &left, (conjoin &right, (conjoin &ol, &o1))).
      ipso (conjoin &joined, &o2).
Qed.

End preservation. (* Tree.Avl.splitting.preservation *)

End splitting. (* Tree.Avl.splitting *)

(* A tree walks as the list of its elements in order, its heights left out. *)
Instance Tree_Avl_iterable
  : forall {A : Type}, Iterable (Avl A) A :=
  fun (A : Type) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (t : Avl A) . Tree.Binary.convert.into.list (convert.into.tree t)
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . List.pop l ; Iterator.wf := List.wf |} |}).

Module iteration. (* Tree.Avl.iteration *)

(* Tree.Avl.iteration.specification *)
Theorem specification
  : forall {A : Type} (t : Avl A),
      List.convert.from.iterator (Iterable.seed t)
      = Tree.Binary.convert.into.list (convert.into.tree t).
Proof.
  intros A t.
  ipso (List.conversion.iterator.identity (Tree.Binary.convert.into.list (convert.into.tree &t))).
Qed.

End iteration. (* Tree.Avl.iteration *)

(* A tree tells its values apart when its elements do. *)
Instance Avl_comparable
  : forall {A : Type} {C : Comparable A}, Comparable (Avl A) :=
  fun (A : Type) (C : Comparable A) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := equality.reflection |}).

End Avl. (* Tree.Avl *)

Abbreviation Avl := Avl.T.

(* A leftist heap is a binary tree that stores at each node its rank, the
 * length of its rightmost path, and keeps that path the shortest, so that a
 * merge walks a short path.
 *)
Module Heap. (* Tree.Heap *)

(* A node holds its left subtree, its element, its right subtree, and last
 * its rank.
 *)
(* Tree.Heap.T *)
Inductive T (A : Type) : Type :=
  | Leaf : T A
  | Node : T A -> A -> T A -> Nat0.Fast -> T A.

Arguments Leaf {A}.
Arguments Node {A} l a r k.

Abbreviation Heap := T.

Local Open Scope principia_nat0_fast_scope.
Local Open Scope principia_list_scope.
Local Open Scope principia_product_scope.

(* The eliminator that [match ... per] takes, written out. *)
(* Tree.Heap.induction *)
Definition induction
  : forall (A : Type) (P : Heap A -> Prop),
      P Leaf ->
      (forall (l : Heap A), P l ->
        forall (a : A) (r : Heap A), P r -> forall (k : Nat0.Fast), P (Node l a r k)) ->
      (forall (h : Heap A), P h)
  := fun (A : Type) (P : Heap A -> Prop) (base : P Leaf)
      (step : forall (l : Heap A), P l ->
        forall (a : A) (r : Heap A), P r -> forall (k : Nat0.Fast), P (Node l a r k)) .
      fix go (h : Heap A) : P h :=
        match h with
        | Leaf         => base
        | Node l a r k => step l (go l) a r (go r) k
        end.

(* The stored rank, read in one step; a leaf has rank zero. *)
(* Tree.Heap.rank *)
(* [forall {A : Type}, Heap A -> Nat0.Fast] *)
Definition rank := fun {A : Type} (h : Heap A) .
  match h with
  | Tree.Heap.Leaf         => Nat0.Fast.Zero
  | Tree.Heap.Node _ _ _ k => k
  end.

(* A node over [l] and [r] that puts the subtree of higher rank on the left. *)
(* Tree.Heap.node *)
(* [forall {A : Type}, Heap A -> A -> Heap A -> Heap A] *)
Definition node := fun {A : Type} (l : Heap A) (a : A) (r : Heap A) .
  match Nat0.Fast.compare (rank l) (rank r) with
  | Comparison.Less    => Tree.Heap.Node r a l (++ rank l)
  | Comparison.Equal   => Tree.Heap.Node l a r (++ rank r)
  | Comparison.Greater => Tree.Heap.Node l a r (++ rank r)
  end.

(* The element at the root, and [None] on a leaf. *)
(* Tree.Heap.top *)
(* [forall {A : Type}, Heap A -> Option A] *)
Definition top := fun {A : Type} (h : Heap A) .
  match h with
  | Tree.Heap.Leaf         => None
  | Tree.Heap.Node _ a _ _ => Some a
  end.

Module convert. (* Tree.Heap.convert *)

Module into. (* Tree.Heap.convert.into *)

(* The elements as the tree holds them: the left subtree, the node's own,
 * then the right subtree.
 *)
(* Tree.Heap.convert.into.list *)
(* [forall {A : Type}, Heap A -> List A] *)
Fixpoint list {A : Type} (h : Heap A) : List A :=
  match h with
  | Leaf         => []
  | Node l a r _ => list l ++ a :: list r
  end.

End into. (* Tree.Heap.convert.into *)

End convert. (* Tree.Heap.convert *)

(* [a] is an element of [h], read on the list of its elements. *)
(* Tree.Heap.Contains *)
(* [forall {A : Type}, A -> Heap A -> Prop] *)
Definition Contains := fun {A : Type} (a : A) (h : Heap A) .
  List.Contains a (convert.into.list h).

(* Tree.Heap.All *)
(* [forall {A : Type}, (A -> Prop) -> Heap A -> Prop] *)
Fixpoint All {A : Type} (P : A -> Prop) (h : Heap A) : Prop :=
  match h with
  | Leaf         => Verum
  | Node l a r _ => All P l /\ P a /\ All P r
  end.

(* The leftist property: each stored rank is one above the right subtree's,
 * and no right subtree has a higher rank than its left sibling.
 *)
(* Tree.Heap.Ranked *)
(* [forall {A : Type}, Heap A -> Prop] *)
Fixpoint Ranked {A : Type} (h : Heap A) : Prop :=
  match h with
  | Leaf         => Verum
  | Node l _ r k => k = (++ rank r) /\ rank r <= rank l /\ Ranked l /\ Ranked r
  end.

Module test. (* Tree.Heap.test *)

(* Whether [a] is an element of [h], read on the list of its elements. *)
(* Tree.Heap.test.member *)
(* [forall {A : Type} {C : Comparable A}, A -> Heap A -> Bool] *)
Definition member := fun {A : Type} {C : Comparable A} (a : A) (h : Heap A) .
  List.test.member a (convert.into.list h).

End test. (* Tree.Heap.test *)

Module quantification. (* Tree.Heap.quantification *)

Module all. (* Tree.Heap.quantification.all *)

(* Tree.Heap.quantification.all.monotonicity *)
Theorem monotonicity
  : forall {A : Type} {P : A -> Prop} {Q : A -> Prop} {h : Heap A},
      (forall (a : A), P a -> Q a) -> All P h -> All Q h.
Proof.
  intros A P Q h weaker.
  match &h with | Leaf | Node (l by IHl) a (r by IHr) k end per Tree.Heap.induction.
  - intro v.
    ipso &v.
  - intro p.
    let proof p0 := simpl &p.
    match &p0 with | pl p1 end.
    match &p1 with | pa pr end.
    simpl in |- *.
    ipso (conjoin (&IHl &pl), (conjoin (&weaker &a &pa), (&IHr &pr))).
Qed.

End all. (* Tree.Heap.quantification.all *)

End quantification. (* Tree.Heap.quantification *)

Module conversion. (* Tree.Heap.conversion *)

(* Tree.Heap.conversion.counting *)
Theorem counting
  : forall {A : Type} (p : A -> Bool) (l : Heap A) (a : A) (r : Heap A) (k : Nat0.Fast),
      List.count p (convert.into.list (Node l a r k))
      = List.count p (convert.into.list l)
        + (List.count p (a :: []) + List.count p (convert.into.list r)).
Proof.
  intros A p l a r k.
  let proof e : convert.into.list (Node &l &a &r &k)
                  = convert.into.list &l ++ (&a :: []) ++ convert.into.list &r
    := Identity.reflexivity _.
  leibniz &e in |- *.
  leibniz (List.counting.additivity.over.concatenation
            &p (convert.into.list &l) ((&a :: []) ++ convert.into.list &r)) in |- *.
  leibniz (List.counting.additivity.over.concatenation
            &p (&a :: []) (convert.into.list &r)) in |- *.
  quod idem est.
Qed.

End conversion. (* Tree.Heap.conversion *)

Module membership. (* Tree.Heap.membership *)

(* Tree.Heap.membership.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (a : A) (h : Heap A),
      Assert (test.member a h) <-> Contains a h.
Proof.
  intros A C a h.
  simpl test.member, Contains in |- *.
  ipso (List.membership.reflection &a (convert.into.list &h)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Tree.Heap.membership.reflection) :: known ().

End membership. (* Tree.Heap.membership *)

(* A law of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* Tree.Heap.addition_left_commutativity *)
Local Lemma addition_left_commutativity
  : forall (x : Nat0.Fast) (y : Nat0.Fast) (z : Nat0.Fast), x + (y + z) = y + (x + z).
Proof.
  intros x y z.
  mutatis mutandis in |- *.
  ipso (Nat0.addition.left.commutativity _ _ _).
Qed.

Module construction. (* Tree.Heap.construction *)

(* Tree.Heap.construction.quantification *)
Theorem quantification
  : forall {A : Type} (P : A -> Prop) (l : Heap A) (a : A) (r : Heap A),
      All P l -> P a -> All P r -> All P (node l a r).
Proof.
  intros A P l a r pl pa pr.
  simpl node in |- *.
  match (Nat0.Fast.compare (rank &l) (rank &r)) with | | | end.
  - simpl in |- *.
    ipso (conjoin &pr, (conjoin &pa, &pl)).
  - simpl in |- *.
    ipso (conjoin &pl, (conjoin &pa, &pr)).
  - simpl in |- *.
    ipso (conjoin &pl, (conjoin &pa, &pr)).
Qed.

(* Tree.Heap.construction.counting *)
Theorem counting
  : forall {A : Type} (p : A -> Bool) (l : Heap A) (a : A) (r : Heap A),
      List.count p (convert.into.list (node l a r))
      = List.count p (convert.into.list l)
        + (List.count p (a :: []) + List.count p (convert.into.list r)).
Proof.
  intros A p l a r.
  simpl node in |- *.
  match (Nat0.Fast.compare (rank &l) (rank &r)) with | | | end;
    try? [ipso (conversion.counting &p &l &a &r (++ rank &r))].
  leibniz (conversion.counting &p &r &a &l (++ rank &l)) in |- *.
  leibniz
    (Nat0.Fast.addition.commutativity
      (List.count &p (&a :: [])) (List.count &p (convert.into.list &l)))
    in |- *.
  leibniz
    (addition_left_commutativity
      (List.count &p (convert.into.list &r))
      (List.count &p (convert.into.list &l))
      (List.count &p (&a :: [])))
    in |- *.
  leibniz
    (Nat0.Fast.addition.commutativity
      (List.count &p (convert.into.list &r)) (List.count &p (&a :: [])))
    in |- *.
  quod idem est.
Qed.

(* Tree.Heap.construction.rank *)
Theorem rank
  : forall {A : Type} (l : Heap A) (a : A) (r : Heap A),
      Ranked l -> Ranked r -> Ranked (node l a r).
Proof.
  intros A l a r rl rr.
  simpl node in |- *.
  match (Nat0.Fast.compare (rank &l) (rank &r)) with | | | end |- c.
  - modus aequans (Ordered.comparison.strict.specification (rank &l) (rank &r)), &c |- lt.
    simpl in |- *.
    ipso (conjoin (refl _), (conjoin (disjoin _, &lt), (conjoin &rr, &rl))).
  - modus aequans (Ordered.comparison.equality.specification (rank &l) (rank &r)), &c |- e.
    simpl in |- *.
    ipso (conjoin (refl _), (conjoin (disjoin (symm &e), _), (conjoin &rl, &rr))).
  - let proof t := Nat0.Fast.comparison.antisymmetry (rank &r) (rank &l).
    leibniz &c in &t.
    simpl in &t.
    modus aequans (Ordered.comparison.strict.specification (rank &r) (rank &l)), &t |- lt.
    simpl in |- *.
    ipso (conjoin (refl _), (conjoin (disjoin _, &lt), (conjoin &rl, &rr))).
Qed.

End construction. (* Tree.Heap.construction *)

(* A heap walks as the list of its elements as the tree holds them. *)
Instance Tree_Heap_iterable
  : forall {A : Type}, Iterable (Heap A) A :=
  fun (A : Type) .
    ({| Iterable.State := List A
      ; Iterable.seed := fun (h : Heap A) . convert.into.list h
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List A) . List.pop l ; Iterator.wf := List.wf |} |}).

Module iteration. (* Tree.Heap.iteration *)

(* Tree.Heap.iteration.specification *)
Theorem specification
  : forall {A : Type} (h : Heap A),
      List.convert.from.iterator (Iterable.seed h) = convert.into.list h.
Proof.
  intros A h.
  ipso (List.conversion.iterator.identity (convert.into.list &h)).
Qed.

End iteration. (* Tree.Heap.iteration *)

(* The heap whose root may come first under [le], so that [top] is the least element. *)
Module Min. (* Tree.Heap.Min *)

(* Heap order: each element may come before every element below it. *)
(* Tree.Heap.Min.Ordered *)
(* [forall {A : Type}, (A -> A -> Bool) -> Heap A -> Prop] *)
Fixpoint Ordered {A : Type} (le : A -> A -> Bool) (h : Heap A) : Prop :=
  match h with
  | Leaf         => Verum
  | Node l a r _ =>
      All (fun (b : A) . le a b = true) l
      /\ All (fun (b : A) . le a b = true) r
      /\ Ordered le l
      /\ Ordered le r
  end.

(* [merge] walks down the right paths of both heaps and takes, at each step,
 * the root that may come first; the inner [fix] recurses on the second
 * heap alone.
 *)
(* Tree.Heap.Min.merge *)
(* [forall {A : Type}, (A -> A -> Bool) -> Heap A -> Heap A -> Heap A] *)
Fixpoint merge {A : Type} (le : A -> A -> Bool) (h1 : Heap A) (h2 : Heap A) : Heap A :=
  match h1 with
  | Leaf            => h2
  | Node l1 a1 r1 _ =>
      (fix go (h2 : Heap A) : Heap A :=
        match h2 with
        | Leaf            => h1
        | Node l2 a2 r2 _ =>
            match le a1 a2 with
            | true  => node l1 a1 (merge le r1 h2)
            | false => node l2 a2 (go r2)
            end
        end) h2
  end.

(* Tree.Heap.Min.push *)
(* [forall {A : Type}, (A -> A -> Bool) -> A -> Heap A -> Heap A] *)
Definition push := fun {A : Type} (le : A -> A -> Bool) (a : A) (h : Heap A) .
  merge le (node Leaf a Leaf) h.

(* The root, with the merge of its two subtrees, and [None] on a leaf. *)
(* Tree.Heap.Min.pop *)
(* [forall {A : Type}, (A -> A -> Bool) -> Heap A -> Option (A * Heap A)] *)
Definition pop := fun {A : Type} (le : A -> A -> Bool) (h : Heap A) .
  match h return Option (A * Heap A) with
  | Leaf         => None
  | Node l a r _ => Some (a, merge le l r)
  end.

Module construction. (* Tree.Heap.Min.construction *)

(* Tree.Heap.Min.construction.order *)
Theorem order
  : forall {A : Type} {le : A -> A -> Bool} (l : Heap A) (a : A) (r : Heap A),
      All (fun (b : A) . le a b = true) l ->
      All (fun (b : A) . le a b = true) r ->
      Ordered le l -> Ordered le r -> Ordered le (node l a r).
Proof.
  intros A le l a r al ar sl sr.
  simpl node in |- *.
  match (Nat0.Fast.compare (rank &l) (rank &r)) with | | | end.
  - simpl in |- *.
    ipso (conjoin &ar, (conjoin &al, (conjoin &sr, &sl))).
  - simpl in |- *.
    ipso (conjoin &al, (conjoin &ar, (conjoin &sl, &sr))).
  - simpl in |- *.
    ipso (conjoin &al, (conjoin &ar, (conjoin &sl, &sr))).
Qed.

End construction. (* Tree.Heap.Min.construction *)

Module top. (* Tree.Heap.Min.top *)

(* Tree.Heap.Min.top.minimality *)
Theorem minimality
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      forall (h : Heap A) (m : A),
        Ordered le h -> top h = Some m -> All (fun (b : A) . le m b = true) h.
Proof.
  intros A le total h m s e.
  match &h with | | l a r k end.
  - ex &e quodlibet.
  - simpl in &e.
    let proof am := Option.some.injectivity &e.
    let proof s0 := simpl &s.
    match &s0 with | al s1 end.
    match &s1 with | ar _ end.
    lemma aa : &le &a &a = true.
    {
      match (&total &a &a) with | t | t end.
      + ipso &t.
      + ipso &t.
    }
    leibniz <- &am in |- *.
    simpl in |- *.
    ipso (conjoin &al, (conjoin &aa, &ar)).
Qed.

End top. (* Tree.Heap.Min.top *)

Module merging. (* Tree.Heap.Min.merging *)

Module left. (* Tree.Heap.Min.merging.left *)

(* Tree.Heap.Min.merging.left.identity *)
Theorem identity
  : forall {A : Type} (le : A -> A -> Bool) (h : Heap A), merge le Leaf h = h.
Proof.
  intros A le h.
  quod idem est.
Qed.

(* Tree.Heap.Min.merging.left.specification *)
Theorem specification
  : forall {A : Type} (le : A -> A -> Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : Nat0.Fast),
      le a1 a2 = true ->
      merge le (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l1 a1 (merge le r1 (Node l2 a2 r2 k2)).
Proof.
  intros A le l1 a1 r1 k1 l2 a2 r2 k2 c.
  simpl in |- *.
  leibniz &c in |- *.
  quod idem est.
Qed.

End left. (* Tree.Heap.Min.merging.left *)

Module right. (* Tree.Heap.Min.merging.right *)

(* Tree.Heap.Min.merging.right.identity *)
Theorem identity
  : forall {A : Type} (le : A -> A -> Bool) (h : Heap A), merge le h Leaf = h.
Proof.
  intros A le h.
  match &h with | | l a r k end.
  - quod idem est.
  - quod idem est.
Qed.

(* Tree.Heap.Min.merging.right.specification *)
Theorem specification
  : forall {A : Type} (le : A -> A -> Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : Nat0.Fast),
      le a1 a2 = false ->
      merge le (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l2 a2 (merge le (Node l1 a1 r1 k1) r2).
Proof.
  intros A le l1 a1 r1 k1 l2 a2 r2 k2 c.
  simpl in |- *.
  leibniz &c in |- *.
  quod idem est.
Qed.

End right. (* Tree.Heap.Min.merging.right *)

Module preservation. (* Tree.Heap.Min.merging.preservation *)

(* Tree.Heap.Min.merging.preservation.quantification *)
Theorem quantification
  : forall {A : Type} (le : A -> A -> Bool) (P : A -> Prop) (h1 : Heap A) (h2 : Heap A),
      All P h1 -> All P h2 -> All P (merge le h1 h2).
Proof.
  intros A le P h1.
  match &h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end per Tree.Heap.induction.
  - intros h2 p1 p2.
    leibniz (merging.left.identity &le &h2) in |- *.
    ipso &p2.
  - intro h2.
    match &h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end per Tree.Heap.induction.
    + intros p1 p2.
      leibniz (merging.right.identity &le (Node &l1 &a1 &r1 &k1)) in |- *.
      ipso &p1.
    + intros p1 p2.
      let proof q1 := simpl &p1.
      match &q1 with | pl1 q1' end.
      match &q1' with | pa1 pr1 end.
      let proof q2 := simpl &p2.
      match &q2 with | pl2 q2' end.
      match &q2' with | pa2 pr2 end.
      match (&le &a1 &a2) with | | end |- c.
      * leibniz (merging.left.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        ipso (Heap.construction.quantification &P &l1 &a1 _ &pl1 &pa1 (&IH1 _ &pr1 &p2)).
      * leibniz (merging.right.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        ipso (Heap.construction.quantification &P &l2 &a2 _ &pl2 &pa2 (&IH2 &p1 &pr2)).
Qed.

(* Tree.Heap.Min.merging.preservation.order *)
Theorem order
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (h1 : Heap A) (h2 : Heap A),
        Ordered le h1 -> Ordered le h2 -> Ordered le (merge le h1 h2).
Proof.
  intros A le total transitive h1.
  match &h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end per Tree.Heap.induction.
  - intros h2 s1 s2.
    leibniz (merging.left.identity &le &h2) in |- *.
    ipso &s2.
  - intro h2.
    match &h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end per Tree.Heap.induction.
    + intros s1 s2.
      leibniz (merging.right.identity &le (Node &l1 &a1 &r1 &k1)) in |- *.
      ipso &s1.
    + intros s1 s2.
      let proof m1
        := top.minimality &total (Node &l1 &a1 &r1 &k1) &a1 &s1 (Identity.reflexivity _).
      let proof m2
        := top.minimality &total (Node &l2 &a2 &r2 &k2) &a2 &s2 (Identity.reflexivity _).
      let proof q1 := simpl &s1.
      match &q1 with | al1 q1' end.
      match &q1' with | ar1 q1'' end.
      match &q1'' with | sl1 sr1 end.
      let proof q2 := simpl &s2.
      match &q2 with | al2 q2' end.
      match &q2' with | ar2 q2'' end.
      match &q2'' with | sl2 sr2 end.
      match (&le &a1 &a2) with | | end |- c.
      * leibniz (merging.left.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        let proof b2 : All (fun (b : &A) . &le &a1 b = true) (Node &l2 &a2 &r2 &k2)
          := Heap.quantification.all.monotonicity
              (fun (b : &A) (t : &le &a2 b = true) . &transitive &a1 &a2 b &c t) &m2.
        ipso
          (construction.order &l1 &a1 _
            &al1 (merging.preservation.quantification &le _ &r1 _ &ar1 &b2)
            &sl1 (&IH1 _ &sr1 &s2)).
      * lemma d : &le &a2 &a1 = true.
        {
          match (&total &a1 &a2) with | t | t end.
          + leibniz &c in &t.
            ex &t quodlibet.
          + ipso &t.
        }
        leibniz (merging.right.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        let proof b1 : All (fun (b : &A) . &le &a2 b = true) (Node &l1 &a1 &r1 &k1)
          := Heap.quantification.all.monotonicity
              (fun (b : &A) (t : &le &a1 b = true) . &transitive &a2 &a1 b &d t) &m1.
        ipso
          (construction.order &l2 &a2 _
            &al2 (merging.preservation.quantification &le _ _ &r2 &b1 &ar2)
            &sl2 (&IH2 &s1 &sr2)).
Qed.

(* Tree.Heap.Min.merging.preservation.rank *)
Theorem rank
  : forall {A : Type} (le : A -> A -> Bool) (h1 : Heap A) (h2 : Heap A),
      Ranked h1 -> Ranked h2 -> Ranked (merge le h1 h2).
Proof.
  intros A le h1.
  match &h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end per Tree.Heap.induction.
  - intros h2 g1 g2.
    leibniz (merging.left.identity &le &h2) in |- *.
    ipso &g2.
  - intro h2.
    match &h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end per Tree.Heap.induction.
    + intros g1 g2.
      leibniz (merging.right.identity &le (Node &l1 &a1 &r1 &k1)) in |- *.
      ipso &g1.
    + intros g1 g2.
      let proof q1 := simpl &g1.
      match &q1 with | _ q1' end.
      match &q1' with | _ q1'' end.
      match &q1'' with | gl1 gr1 end.
      let proof q2 := simpl &g2.
      match &q2 with | _ q2' end.
      match &q2' with | _ q2'' end.
      match &q2'' with | gl2 gr2 end.
      match (&le &a1 &a2) with | | end |- c.
      * leibniz (merging.left.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        ipso (Heap.construction.rank &l1 &a1 _ &gl1 (&IH1 _ &gr1 &g2)).
      * leibniz (merging.right.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        ipso (Heap.construction.rank &l2 &a2 _ &gl2 (&IH2 &g1 &gr2)).
Qed.

End preservation. (* Tree.Heap.Min.merging.preservation *)

(* Tree.Heap.Min.merging.counting *)
Theorem counting
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (h1 : Heap A) (h2 : Heap A),
      List.count p (convert.into.list (merge le h1 h2))
      = List.count p (convert.into.list h1) + List.count p (convert.into.list h2).
Proof.
  intros A le p h1.
  match &h1 with | Leaf | Node (l1 by _) a1 (r1 by IH1) k1 end per Tree.Heap.induction.
  - intro h2.
    leibniz (merging.left.identity &le &h2) in |- *.
    quod idem est.
  - intro h2.
    match &h2 with | Leaf | Node (l2 by _) a2 (r2 by IH2) k2 end per Tree.Heap.induction.
    + leibniz (merging.right.identity &le (Node &l1 &a1 &r1 &k1)) in |- *.
      match (Nat0.Fast.addition.identity (List.count &p (convert.into.list (Node &l1 &a1 &r1 &k1))))
        with | _ z end.
      let proof e : List.count &p (convert.into.list (@Leaf &A)) = Nat0.Fast.Zero
        := Identity.reflexivity _.
      leibniz &e, &z in |- *.
      quod idem est.
    + match (&le &a1 &a2) with | | end |- c.
      * leibniz (merging.left.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        leibniz (Heap.construction.counting &p &l1 &a1 (merge &le &r1 (Node &l2 &a2 &r2 &k2)))
          in |- *.
        leibniz (&IH1 (Node &l2 &a2 &r2 &k2)) in |- *.
        leibniz (Heap.conversion.counting &p &l1 &a1 &r1 &k1) in |- *.
        leibniz
          (Nat0.Fast.addition.associativity
            (List.count &p (convert.into.list &l1))
            (List.count &p (&a1 :: []) + List.count &p (convert.into.list &r1))
            (List.count &p (convert.into.list (Node &l2 &a2 &r2 &k2))))
          in |- *.
        leibniz
          (Nat0.Fast.addition.associativity
            (List.count &p (&a1 :: []))
            (List.count &p (convert.into.list &r1))
            (List.count &p (convert.into.list (Node &l2 &a2 &r2 &k2))))
          in |- *.
        quod idem est.
      * leibniz (merging.right.specification &le &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c) in |- *.
        leibniz (Heap.construction.counting &p &l2 &a2 (merge &le (Node &l1 &a1 &r1 &k1) &r2))
          in |- *.
        leibniz &IH2 in |- *.
        leibniz (Heap.conversion.counting &p &l2 &a2 &r2 &k2) in |- *.
        leibniz
          (addition_left_commutativity
            (List.count &p (&a2 :: []))
            (List.count &p (convert.into.list (Node &l1 &a1 &r1 &k1)))
            (List.count &p (convert.into.list &r2)))
          in |- *.
        leibniz
          (addition_left_commutativity
            (List.count &p (convert.into.list &l2))
            (List.count &p (convert.into.list (Node &l1 &a1 &r1 &k1)))
            (List.count &p (&a2 :: []) + List.count &p (convert.into.list &r2)))
          in |- *.
        quod idem est.
Qed.

End merging. (* Tree.Heap.Min.merging *)

Module pushing. (* Tree.Heap.Min.pushing *)

Module preservation. (* Tree.Heap.Min.pushing.preservation *)

(* Tree.Heap.Min.pushing.preservation.order *)
Theorem order
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (a : A) (h : Heap A), Ordered le h -> Ordered le (push le a h).
Proof.
  intros A le total transitive a h s.
  simpl push in |- *.
  ipso
    (merging.preservation.order &total &transitive _ _
      (construction.order Leaf &a Leaf I I I I) &s).
Qed.

(* Tree.Heap.Min.pushing.preservation.rank *)
Theorem rank
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (h : Heap A),
      Ranked h -> Ranked (push le a h).
Proof.
  intros A le a h g.
  simpl push in |- *.
  ipso (merging.preservation.rank &le _ _ (Heap.construction.rank Leaf &a Leaf I I) &g).
Qed.

End preservation. (* Tree.Heap.Min.pushing.preservation *)

(* Tree.Heap.Min.pushing.counting *)
Theorem counting
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (a : A) (h : Heap A),
      List.count p (convert.into.list (push le a h)) = List.count p (a :: convert.into.list h).
Proof.
  intros A le p a h.
  simpl push in |- *.
  leibniz (merging.counting &le &p (node Leaf &a Leaf) &h) in |- *.
  let proof e : convert.into.list (node Leaf &a Leaf) = &a :: []
    := Identity.reflexivity _.
  let proof f : &a :: convert.into.list &h = (&a :: []) ++ convert.into.list &h
    := Identity.reflexivity _.
  leibniz &e, &f in |- *.
  leibniz (List.counting.additivity.over.concatenation &p (&a :: []) (convert.into.list &h))
    in |- *.
  quod idem est.
Qed.

End pushing. (* Tree.Heap.Min.pushing *)

Module popping. (* Tree.Heap.Min.popping *)

Module preservation. (* Tree.Heap.Min.popping.preservation *)

(* Tree.Heap.Min.popping.preservation.order *)
Theorem order
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (h : Heap A) (a : A) (h' : Heap A),
        Ordered le h -> pop le h = Some (a, h') -> Ordered le h'.
Proof.
  intros A le total transitive h a h' s e.
  match &h with | | l b r k end.
  - ex &e quodlibet.
  - simpl in &e.
    let proof f := Option.some.injectivity &e.
    match (Product.introduction.injectivity &f) with | _ g end.
    leibniz <- &g in |- *.
    let proof s0 := simpl &s.
    match &s0 with | _ s1 end.
    match &s1 with | _ s2 end.
    match &s2 with | sl sr end.
    ipso (merging.preservation.order &total &transitive _ _ &sl &sr).
Qed.

(* Tree.Heap.Min.popping.preservation.rank *)
Theorem rank
  : forall {A : Type} (le : A -> A -> Bool) (h : Heap A) (a : A) (h' : Heap A),
      Ranked h -> pop le h = Some (a, h') -> Ranked h'.
Proof.
  intros A le h a h' g e.
  match &h with | | l b r k end.
  - ex &e quodlibet.
  - simpl in &e.
    let proof f := Option.some.injectivity &e.
    match (Product.introduction.injectivity &f) with | _ d end.
    leibniz <- &d in |- *.
    let proof g0 := simpl &g.
    match &g0 with | _ g1 end.
    match &g1 with | _ g2 end.
    match &g2 with | gl gr end.
    ipso (merging.preservation.rank &le _ _ &gl &gr).
Qed.

End preservation. (* Tree.Heap.Min.popping.preservation *)

(* Tree.Heap.Min.popping.minimality *)
Theorem minimality
  : forall {A : Type} {le : A -> A -> Bool} (h : Heap A) (a : A) (h' : Heap A),
      Ordered le h -> pop le h = Some (a, h') -> All (fun (b : A) . le a b = true) h'.
Proof.
  intros A le h a h' s e.
  match &h with | | l b r k end.
  - ex &e quodlibet.
  - simpl in &e.
    let proof f := Option.some.injectivity &e.
    match (Product.introduction.injectivity &f) with | ba g end.
    leibniz <- &g, <- &ba in |- *.
    let proof s0 := simpl &s.
    match &s0 with | al s1 end.
    match &s1 with | ar _ end.
    ipso (merging.preservation.quantification &le _ _ _ &al &ar).
Qed.

(* Tree.Heap.Min.popping.counting *)
Theorem counting
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (h : Heap A) (a : A) (h' : Heap A),
      pop le h = Some (a, h') ->
      List.count p (convert.into.list h) = List.count p (a :: convert.into.list h').
Proof.
  intros A le p h a h' e.
  match &h with | | l b r k end.
  - ex &e quodlibet.
  - simpl in &e.
    let proof f := Option.some.injectivity &e.
    match (Product.introduction.injectivity &f) with | ba g end.
    leibniz <- &g, <- &ba in |- *.
    leibniz (Heap.conversion.counting &p &l &b &r &k) in |- *.
    let proof d : &b :: convert.into.list (merge &le &l &r)
                    = (&b :: []) ++ convert.into.list (merge &le &l &r)
      := Identity.reflexivity _.
    leibniz &d in |- *.
    leibniz
      (List.counting.additivity.over.concatenation
        &p (&b :: []) (convert.into.list (merge &le &l &r)))
      in |- *.
    leibniz (merging.counting &le &p &l &r) in |- *.
    leibniz
      (addition_left_commutativity
        (List.count &p (convert.into.list &l))
        (List.count &p (&b :: []))
        (List.count &p (convert.into.list &r)))
      in |- *.
    quod idem est.
Qed.

End popping. (* Tree.Heap.Min.popping *)

End Min. (* Tree.Heap.Min *)

(* The heap whose root may come last under [le], so that [top] is the
 * greatest element; each operation is [Min]'s under the converse order.
 *)
Module Max. (* Tree.Heap.Max *)

(* Tree.Heap.Max.Ordered *)
(* [forall {A : Type}, (A -> A -> Bool) -> Heap A -> Prop] *)
Definition Ordered := fun {A : Type} (le : A -> A -> Bool) (h : Heap A) .
  Min.Ordered (fun (x : A) (y : A) . le y x) h.

(* Tree.Heap.Max.merge *)
(* [forall {A : Type}, (A -> A -> Bool) -> Heap A -> Heap A -> Heap A] *)
Definition merge := fun {A : Type} (le : A -> A -> Bool) (h1 : Heap A) (h2 : Heap A) .
  Min.merge (fun (x : A) (y : A) . le y x) h1 h2.

(* Tree.Heap.Max.push *)
(* [forall {A : Type}, (A -> A -> Bool) -> A -> Heap A -> Heap A] *)
Definition push := fun {A : Type} (le : A -> A -> Bool) (a : A) (h : Heap A) .
  Min.push (fun (x : A) (y : A) . le y x) a h.

(* Tree.Heap.Max.pop *)
(* [forall {A : Type}, (A -> A -> Bool) -> Heap A -> Option (A * Heap A)] *)
Definition pop := fun {A : Type} (le : A -> A -> Bool) (h : Heap A) .
  Min.pop (fun (x : A) (y : A) . le y x) h.

Module construction. (* Tree.Heap.Max.construction *)

(* Tree.Heap.Max.construction.order *)
Theorem order
  : forall {A : Type} {le : A -> A -> Bool} (l : Heap A) (a : A) (r : Heap A),
      All (fun (b : A) . le b a = true) l ->
      All (fun (b : A) . le b a = true) r ->
      Ordered le l -> Ordered le r -> Ordered le (node l a r).
Proof.
  intros A le l a r al ar sl sr.
  ipso (@Min.construction.order &A (fun (x : &A) (y : &A) . &le y x) &l &a &r &al &ar &sl &sr).
Qed.

End construction. (* Tree.Heap.Max.construction *)

Module top. (* Tree.Heap.Max.top *)

(* Tree.Heap.Max.top.maximality *)
Theorem maximality
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      forall (h : Heap A) (m : A),
        Ordered le h -> top h = Some m -> All (fun (b : A) . le b m = true) h.
Proof.
  intros A le total h m s e.
  ipso
    (@Min.top.minimality &A (fun (x : &A) (y : &A) . &le y x)
      (fun (x : &A) (y : &A) . &total y x) &h &m &s &e).
Qed.

End top. (* Tree.Heap.Max.top *)

Module merging. (* Tree.Heap.Max.merging *)

Module left. (* Tree.Heap.Max.merging.left *)

(* Tree.Heap.Max.merging.left.identity *)
Theorem identity
  : forall {A : Type} (le : A -> A -> Bool) (h : Heap A), merge le Leaf h = h.
Proof.
  intros A le h.
  ipso (Min.merging.left.identity (fun (x : &A) (y : &A) . &le y x) &h).
Qed.

(* Tree.Heap.Max.merging.left.specification *)
Theorem specification
  : forall {A : Type} (le : A -> A -> Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : Nat0.Fast),
      le a2 a1 = true ->
      merge le (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l1 a1 (merge le r1 (Node l2 a2 r2 k2)).
Proof.
  intros A le l1 a1 r1 k1 l2 a2 r2 k2 c.
  ipso
    (Min.merging.left.specification (fun (x : &A) (y : &A) . &le y x)
      &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c).
Qed.

End left. (* Tree.Heap.Max.merging.left *)

Module right. (* Tree.Heap.Max.merging.right *)

(* Tree.Heap.Max.merging.right.identity *)
Theorem identity
  : forall {A : Type} (le : A -> A -> Bool) (h : Heap A), merge le h Leaf = h.
Proof.
  intros A le h.
  ipso (Min.merging.right.identity (fun (x : &A) (y : &A) . &le y x) &h).
Qed.

(* Tree.Heap.Max.merging.right.specification *)
Theorem specification
  : forall {A : Type} (le : A -> A -> Bool)
      (l1 : Heap A) (a1 : A) (r1 : Heap A) (k1 : Nat0.Fast)
      (l2 : Heap A) (a2 : A) (r2 : Heap A) (k2 : Nat0.Fast),
      le a2 a1 = false ->
      merge le (Node l1 a1 r1 k1) (Node l2 a2 r2 k2)
      = node l2 a2 (merge le (Node l1 a1 r1 k1) r2).
Proof.
  intros A le l1 a1 r1 k1 l2 a2 r2 k2 c.
  ipso
    (Min.merging.right.specification (fun (x : &A) (y : &A) . &le y x)
      &l1 &a1 &r1 &k1 &l2 &a2 &r2 &k2 &c).
Qed.

End right. (* Tree.Heap.Max.merging.right *)

Module preservation. (* Tree.Heap.Max.merging.preservation *)

(* Tree.Heap.Max.merging.preservation.quantification *)
Theorem quantification
  : forall {A : Type} (le : A -> A -> Bool) (P : A -> Prop) (h1 : Heap A) (h2 : Heap A),
      All P h1 -> All P h2 -> All P (merge le h1 h2).
Proof.
  intros A le P h1 h2 p1 p2.
  ipso
    (Min.merging.preservation.quantification (fun (x : &A) (y : &A) . &le y x)
      &P &h1 &h2 &p1 &p2).
Qed.

(* Tree.Heap.Max.merging.preservation.order *)
Theorem order
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (h1 : Heap A) (h2 : Heap A),
        Ordered le h1 -> Ordered le h2 -> Ordered le (merge le h1 h2).
Proof.
  intros A le total transitive h1 h2 s1 s2.
  ipso
    (@Min.merging.preservation.order &A (fun (x : &A) (y : &A) . &le y x)
      (fun (x : &A) (y : &A) . &total y x)
      (fun (x : &A) (y : &A) (z : &A) (u : &le y x = true) (v : &le z y = true) .
        &transitive z y x v u)
      &h1 &h2 &s1 &s2).
Qed.

(* Tree.Heap.Max.merging.preservation.rank *)
Theorem rank
  : forall {A : Type} (le : A -> A -> Bool) (h1 : Heap A) (h2 : Heap A),
      Ranked h1 -> Ranked h2 -> Ranked (merge le h1 h2).
Proof.
  intros A le h1 h2 g1 g2.
  ipso (Min.merging.preservation.rank (fun (x : &A) (y : &A) . &le y x) &h1 &h2 &g1 &g2).
Qed.

End preservation. (* Tree.Heap.Max.merging.preservation *)

(* Tree.Heap.Max.merging.counting *)
Theorem counting
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (h1 : Heap A) (h2 : Heap A),
      List.count p (convert.into.list (merge le h1 h2))
      = List.count p (convert.into.list h1) + List.count p (convert.into.list h2).
Proof.
  intros A le p h1 h2.
  ipso (Min.merging.counting (fun (x : &A) (y : &A) . &le y x) &p &h1 &h2).
Qed.

End merging. (* Tree.Heap.Max.merging *)

Module pushing. (* Tree.Heap.Max.pushing *)

Module preservation. (* Tree.Heap.Max.pushing.preservation *)

(* Tree.Heap.Max.pushing.preservation.order *)
Theorem order
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (a : A) (h : Heap A), Ordered le h -> Ordered le (push le a h).
Proof.
  intros A le total transitive a h s.
  ipso
    (@Min.pushing.preservation.order &A (fun (x : &A) (y : &A) . &le y x)
      (fun (x : &A) (y : &A) . &total y x)
      (fun (x : &A) (y : &A) (z : &A) (u : &le y x = true) (v : &le z y = true) .
        &transitive z y x v u)
      &a &h &s).
Qed.

(* Tree.Heap.Max.pushing.preservation.rank *)
Theorem rank
  : forall {A : Type} (le : A -> A -> Bool) (a : A) (h : Heap A),
      Ranked h -> Ranked (push le a h).
Proof.
  intros A le a h g.
  ipso (Min.pushing.preservation.rank (fun (x : &A) (y : &A) . &le y x) &a &h &g).
Qed.

End preservation. (* Tree.Heap.Max.pushing.preservation *)

(* Tree.Heap.Max.pushing.counting *)
Theorem counting
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (a : A) (h : Heap A),
      List.count p (convert.into.list (push le a h)) = List.count p (a :: convert.into.list h).
Proof.
  intros A le p a h.
  ipso (Min.pushing.counting (fun (x : &A) (y : &A) . &le y x) &p &a &h).
Qed.

End pushing. (* Tree.Heap.Max.pushing *)

Module popping. (* Tree.Heap.Max.popping *)

Module preservation. (* Tree.Heap.Max.popping.preservation *)

(* Tree.Heap.Max.popping.preservation.order *)
Theorem order
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (h : Heap A) (a : A) (h' : Heap A),
        Ordered le h -> pop le h = Some (a, h') -> Ordered le h'.
Proof.
  intros A le total transitive h a h' s e.
  ipso
    (@Min.popping.preservation.order &A (fun (x : &A) (y : &A) . &le y x)
      (fun (x : &A) (y : &A) . &total y x)
      (fun (x : &A) (y : &A) (z : &A) (u : &le y x = true) (v : &le z y = true) .
        &transitive z y x v u)
      &h &a &h' &s &e).
Qed.

(* Tree.Heap.Max.popping.preservation.rank *)
Theorem rank
  : forall {A : Type} (le : A -> A -> Bool) (h : Heap A) (a : A) (h' : Heap A),
      Ranked h -> pop le h = Some (a, h') -> Ranked h'.
Proof.
  intros A le h a h' g e.
  ipso (Min.popping.preservation.rank (fun (x : &A) (y : &A) . &le y x) &h &a &h' &g &e).
Qed.

End preservation. (* Tree.Heap.Max.popping.preservation *)

(* Tree.Heap.Max.popping.maximality *)
Theorem maximality
  : forall {A : Type} {le : A -> A -> Bool} (h : Heap A) (a : A) (h' : Heap A),
      Ordered le h -> pop le h = Some (a, h') -> All (fun (b : A) . le b a = true) h'.
Proof.
  intros A le h a h' s e.
  ipso (@Min.popping.minimality &A (fun (x : &A) (y : &A) . &le y x) &h &a &h' &s &e).
Qed.

(* Tree.Heap.Max.popping.counting *)
Theorem counting
  : forall {A : Type} (le : A -> A -> Bool) (p : A -> Bool) (h : Heap A) (a : A) (h' : Heap A),
      pop le h = Some (a, h') ->
      List.count p (convert.into.list h) = List.count p (a :: convert.into.list h').
Proof.
  intros A le p h a h' e.
  ipso (Min.popping.counting (fun (x : &A) (y : &A) . &le y x) &p &h &a &h' &e).
Qed.

End popping. (* Tree.Heap.Max.popping *)

End Max. (* Tree.Heap.Max *)

End Heap. (* Tree.Heap *)

Abbreviation Heap := Heap.T.

End Tree. (* Tree *)

Existing Instance Tree.Binary.Binary_comparable.

Existing Instance Tree.Avl.Avl_comparable.

Existing Instance Tree.Binary.Tree_Binary_iterable.

Existing Instance Tree.Avl.Tree_Avl_iterable.

Existing Instance Tree.Heap.Tree_Heap_iterable.

Instance Tree_Binary_functor
  : Functor Tree.Binary :=
  {| Functor.map := fun (A : Type) (B : Type) . Tree.Binary.map
   ; Functor.identity := Tree.Binary.mapping.identity
   ; Functor.composition := Tree.Binary.mapping.composition |}.

Instance Tree_Binary_sized
  : forall {A : Type}, Sized (Tree.Binary A) :=
  fun (A : Type) . ({| Sized.cardinality := @Tree.Binary.size A |}).

Instance Tree_Binary_container
  : forall {A : Type}, Container (Tree.Binary A) A :=
  fun (A : Type) . ({| Container.Contains := @Tree.Binary.Contains A |}).

Instance Tree_Avl_sized
  : forall {A : Type}, Sized (Tree.Avl A) :=
  fun (A : Type) .
    ({| Sized.cardinality :=
          fun (t : Tree.Avl A) . Tree.Binary.size (Tree.Avl.convert.into.tree t) |}).

Instance Tree_Avl_container
  : forall {A : Type}, Container (Tree.Avl A) A :=
  fun (A : Type) . ({| Container.Contains := @Tree.Avl.Contains A |}).

Instance Tree_Heap_sized
  : forall {A : Type}, Sized (Tree.Heap A) :=
  fun (A : Type) .
    ({| Sized.cardinality :=
          fun (h : Tree.Heap A) . List.length (Tree.Heap.convert.into.list h) |}).

Instance Tree_Heap_container
  : forall {A : Type}, Container (Tree.Heap A) A :=
  fun (A : Type) . ({| Container.Contains := @Tree.Heap.Contains A |}).
