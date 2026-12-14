(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Tree.
From Principia Require Import Types.Collection.Tree.Bst.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Tree. (* Tree *)

(* A canonical tree is a search tree whose shape its elements alone fix: the
 * lower middle element at the root, the smaller ones in the left subtree and
 * the greater ones in the right, each subtree built the same way. Two values
 * with the same elements are therefore equal.
 *)
Module Canonical. (* Tree.Canonical *)

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_list_scope.

(* The constructor asserts [canonical], which reads [build] and [fill], so
 * the three stand before the [Inductive], and [test] takes [canonical] by
 * abbreviation.
 *)

(* The canonical shape of [n] places, filled from left to right with the
 * first [n] elements of [l], beside the elements left over. The root is the
 * lower middle of the [n]: the left subtree takes the smaller half of the
 * others, the right subtree the larger. [fuel] bounds the recursion, one
 * level per element, and suffices where [n] is at most its length.
 *)
(* Tree.Canonical.fill *)
(* [\forall {A : \Universe}, \List[A] -> \Nat0.Fast -> \List[A] -> Tree.Binary A \Product
 *   \List[A]]
 *)
Definition fill := \fun {A : \Universe} (fuel : \List[A]) (n : \Nat0.Fast) (l : \List[A]) .
  (fix go (fuel : \List[A]) (n : \Nat0.Fast) (l : \List[A])
    (k : Tree.Binary A \Product \List[A] -> Tree.Binary A \Product \List[A])
    : Tree.Binary A \Product \List[A] :=
    match fuel with
    | []         => k (Tree.Binary.Leaf \product l)
    | _ :: fuel' =>
        match n with
        | Nat0.Fast.Zero       => k (Tree.Binary.Leaf \product l)
        | Nat0.Fast.Positive _ =>
            go fuel' (Nat0.Fast.halve (Nat0.Fast.sub.saturating n 1)) l
              (\fun (p : Tree.Binary A \Product \List[A]) .
                match p with
                | left \product rest =>
                    match rest with
                    | []         => k (left \product [])
                    | a :: rest' =>
                        go fuel' (Nat0.Fast.halve n) rest'
                          (\fun (q : Tree.Binary A \Product \List[A]) .
                            match q with
                            | right \product rest'' =>
                                k ((Tree.Binary.Node left a right) \product rest'')
                            end)
                    end
                end)
        end
    end)
    fuel n l (\fun (p : Tree.Binary A \Product \List[A]) . p).

#[global]
Arguments fill : simpl never.

(* The tree that lists the elements of [l] in their order, each root the
 * lower middle of its subtree; it is canonical where [l] is sorted.
 *)
(* Tree.Canonical.build *)
(* [\forall {A : \Universe}, \List[A] -> Tree.Binary A] *)
Definition build := \fun {A : \Universe} (l : \List[A]) . \pi_1 (fill l (\cardinality l) l).

(* Whether [t] is ordered and is the tree [build] makes of its elements. *)
(* Tree.Canonical.canonical *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Tree.Binary A -> \Bool]
 *)
Definition canonical
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (t : Tree.Binary A) .
  (Tree.Bst.test.ordered t) \and (t == build (t \into \List[A])).

(* The proof is a [Bool] check under [Assert], whose proofs are all equal,
 * so two values with the same tree are the same value.
 *)
(* Tree.Canonical.T *)
Inductive T (A : \Universe) {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} : \Universe :=
  | introduction : \forall (t : Tree.Binary A), Assert (canonical t) -> T A.

#[global]
Arguments introduction {A} {E} {R} {O} t p.

#[export]
Abbreviation Canonical := T.

(* The tree inside. *)
#[export]
Instance Tree_Canonical_into_tree
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Canonical A \Into Tree.Binary A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (t : Canonical A) .
          match t with
          | Tree.Canonical.introduction u _ => u
          end |}).

(* The elements in order. *)
#[export]
Instance Tree_Canonical_into_list
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Canonical A \Into \List[A] :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (t : Canonical A) .
          (t \into Tree.Binary A) \into \List[A] |}).

Module test. (* Tree.Canonical.test *)

(* Tree.Canonical.test.canonical *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Tree.Binary A -> \Bool]
 *)
#[export]
Abbreviation canonical := Tree.Canonical.canonical.

(* The search of [Tree.Bst.test.member] on the tree inside, which follows
 * one path from the root.
 *)
(* Tree.Canonical.test.member *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Canonical A -> \Bool]
 *)
Definition member
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (t : Canonical A) .
  Tree.Bst.test.member a (t \into Tree.Binary A).

End test. (* Tree.Canonical.test *)

(* Whether [s] and [t] hold the same tree, which is whether they hold the
 * same elements.
 *)
(* Tree.Canonical.equal_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Canonical A -> Canonical A -> \Bool]
 *)
Definition equal_to
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Canonical A) (t : Canonical A) .
  (s \into Tree.Binary A) == (t \into Tree.Binary A).

(* [a] is an element of [t]. *)
(* Tree.Canonical.Contains *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> A -> Canonical A -> \Prop]
 *)
Definition Contains
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
      (t : Canonical A) .
  Tree.Binary.Contains a (t \into Tree.Binary A).

(* The number of elements. *)
(* Tree.Canonical.size *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Canonical A -> \Nat0.Fast]
 *)
Definition size
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (t : Canonical A) .
  \cardinality (t \into Tree.Binary A).

#[export]
Instance Tree_Canonical_sized
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Sized (Canonical A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Sized.cardinality := @size A E R O |}).

Module hash. (* Tree.Canonical.hash *)

(* A value is read as its tree. *)
(* Tree.Canonical.hash.absorb *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \forall {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> Hash A -> Canonical A -> S -> S]
 *)
Definition absorb
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      {S : \Universe} {Code : \Universe} {H : Hasher S Code} {X : Hash A} (t : Canonical A) .
  Hash.absorb (H := H) (t \into Tree.Binary A).

End hash. (* Tree.Canonical.hash *)

Module Law. (* Tree.Canonical.Law *)

(* Tree.Canonical.Law.halving_partition *)
#[local]
Lemma halving_partition
  : \forall (n : \Nat0.Fast),
      \neg (n = 0)
        -> (\increment (Nat0.Fast.halve (Nat0.Fast.sub.saturating n 1) \add Nat0.Fast.halve n)) = n.
Proof.
  intros n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &h |- *.
  lemma facto
    : \forall (m : \Nat0),
        \neg (m = 0%n0)
          -> ((\increment (Nat0.halve (Nat0.sub.saturating m 1) \add Nat0.halve m)) = m)%n0.
  {
    intros m z.
    match &m : Nat0 with | Zero | Positive q end.
    - ex (&z (refl 0%n0)) quodlibet.
    - let proof one
        : (1 <= Nat0.Positive &q)%n0
        := Nat0.Law.order.succession 0%n0 (Nat0.Positive &q)
            (Nat0.Law.positive.order.positivity &q).
      let proof e := Nat0.Law.subtraction.saturating.specification &one.
      leibniz
        (symm (Nat0.Law.incrementation.specification
          (Nat0.sub.saturating (Nat0.Positive &q) 1)))
        in &e.
      let m := Nat0.sub.saturating (Nat0.Positive &q) 1 in &e |- *.
      leibniz (symm &e) in |- *.
      leibniz (Nat0.Law.halving.partition &m) in |- *.
      quod idem est.
  }
  ipso (&facto (&n \into \Nat0) &h).
Qed.

(* Tree.Canonical.Law.summand_bounds *)
#[local]
Lemma summand_bounds
  : \forall (k : \Nat0.Fast) (j : \Nat0.Fast) (n : \Nat0.Fast) (f : \Nat0.Fast) (l : \Nat0.Fast),
      (\increment (k \add j)) = n -> n <= (\increment f) -> n <= l
        -> k <= f \Conjunction j <= f \Conjunction k <= l.
Proof.
  lemma facto
    : \forall (k : \Nat0) (j : \Nat0) (n : \Nat0) (f : \Nat0) (l : \Nat0),
        ((\increment (k \add j)) = n -> n <= (\increment f) -> n <= l
          -> k <= f \Conjunction j <= f \Conjunction k <= l)%n0.
  {
    intros k j n f l e hf hl.
    let proof below := Nat0.Law.incrementation.order.extensivity (&k \add &j).
    leibniz &e in &below.
    let proof within := Closure.Reflexive.Law.right.absorption &below &hf.
    leibniz
      -> (Nat0.Law.incrementation.specification &f),
      -> (Nat0.Law.addition.commutativity 1%n0 &f)
      in &within.
    modus aequans (Nat0.Law.order.discreteness (&k \add &j) &f), &within |- sum.
    let proof left := Nat0.Law.addition.right.order.extensivity &j &k.
    leibniz (Nat0.Law.addition.commutativity &j &k) in &left.
    let proof right := Nat0.Law.addition.right.order.extensivity &k &j.
    let proof kn
      := Closure.Reflexive.Law.inclusion &k &n (Closure.Reflexive.Law.left.absorption &left &below).
    let proof kl := Closure.Reflexive.Law.transitivity &k &n &l &kn &hl.
    let proof kf := Closure.Reflexive.Law.transitivity &k (&k \add &j) &f &left &sum.
    let proof jf := Closure.Reflexive.Law.transitivity &j (&k \add &j) &f &right &sum.
    ipso (&kf \conj &jf \conj &kl).
  }
  intros k j n f l e hf hl.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &e, &hf, &hl.
  let proof bounds := &facto _ _ _ _ _ &e &hf &hl.
  match &bounds with | kf rest end.
  match &rest with | jf kl end.
  divide et impera.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso &kf.
  - divide et impera.
    + mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &jf.
    + mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &kl.
Qed.

(* Tree.Canonical.Law.remainder_bound *)
#[local]
Lemma remainder_bound
  : \forall (k : \Nat0.Fast) (j : \Nat0.Fast) (n : \Nat0.Fast) (l : \Nat0.Fast) (r : \Nat0.Fast),
      (\increment (k \add j)) = n -> n <= l -> l = k \add r -> (\increment j) <= r.
Proof.
  lemma facto
    : \forall (k : \Nat0) (j : \Nat0) (n : \Nat0) (l : \Nat0) (r : \Nat0),
        ((\increment (k \add j)) = n -> n <= l -> l = k \add r -> (\increment j) <= r)%n0.
  {
    intros k j n l r e hl d.
    leibniz?
      &e,
      &d
      in &hl.
    leibniz?
      (Nat0.Law.incrementation.specification (&k \add &j)),
      (Nat0.Law.addition.left.commutativity 1%n0 &k &j),
      (Nat0.Law.incrementation.specification &j)
      in &hl.
    ipso (Nat0.Law.addition.order.cancellation &k (\increment &j) &r &hl).
  }
  intros k j n l r e hl d.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &e, &hl, &d |- *.
  ipso (&facto _ _ _ _ _ &e &hl &d).
Qed.

(* Tree.Canonical.Law.bottom_uniqueness *)
#[local]
Lemma bottom_uniqueness : \forall (n : \Nat0.Fast), n <= 0 -> n = 0.
Proof.
  intros n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  ipso (Closure.Reflexive.Law.antisymmetry _ 0%n0 &h (Nat0.Law.order.bottom _)).
Qed.

(* Tree.Canonical.Law.increment_absence *)
#[local]
Lemma increment_absence : \forall (n : \Nat0.Fast), \neg ((\increment n) = 0).
Proof.
  intro n.
  intro e.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &e.
  let proof positive := Nat0.Law.incrementation.order.positivity (&n \into \Nat0).
  leibniz &e in &positive.
  ex (Nat0.Law.order.strict.irreflexivity 0%n0 &positive) quodlibet.
Qed.

(* Tree.Canonical.Law.increment_bottom *)
#[local]
Lemma increment_bottom : \forall (n : \Nat0.Fast), \neg ((\increment n) <= 0).
Proof.
  intro n.
  intro h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h.
  let proof positive := Nat0.Law.incrementation.order.positivity (&n \into \Nat0).
  let proof falso := Closure.Reflexive.Law.right.absorption &positive &h.
  ex (Nat0.Law.order.strict.irreflexivity 0%n0 &falso) quodlibet.
Qed.

(* Tree.Canonical.Law.increment_cancellation *)
#[local]
Lemma increment_cancellation
  : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), (\increment m) <= (\increment n) -> m <= n.
Proof.
  intros m n h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  leibniz
    -> (Nat0.Law.incrementation.specification (&m \into \Nat0)),
    -> (Nat0.Law.incrementation.specification (&n \into \Nat0))
    in &h.
  ipso (Nat0.Law.addition.order.cancellation 1%n0 _ _ &h).
Qed.

(* Tree.Canonical.Law.addition_vanishing *)
#[local]
Lemma addition_vanishing : \forall (m : \Nat0.Fast) (n : \Nat0.Fast), m = m \add n -> n = 0.
Proof.
  intros m n e.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &e |- *.
  trans (Nat0.Law.addition.right.identity (&m \into \Nat0)), &e |- e'.
  ipso (symm (Nat0.Law.addition.left.cancellation &e')).
Qed.

(* Tree.Canonical.Law.halving_boundedness *)
#[local]
Lemma halving_boundedness
  : \forall (n : \Nat0.Fast), Nat0.Fast.halve n \add Nat0.Fast.halve n <= n.
Proof.
  intro n.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.halving.doubling.boundedness _).
Qed.

(* Tree.Canonical.Law.halving_predecessor *)
#[local]
Lemma halving_predecessor
  : \forall (n : \Nat0.Fast),
      Nat0.Fast.halve (Nat0.Fast.sub.saturating n 1)
      \add Nat0.Fast.halve (Nat0.Fast.sub.saturating n 1) <= n.
Proof.
  lemma facto : \forall (m : \Nat0), (Nat0.sub.saturating m 1 <= m)%n0.
  {
    intro m.
    match &m : Nat0 with | Zero | Positive q end.
    - ipso (Closure.Reflexive.Law.reflexivity 0%n0).
    - let proof one
        : (1 <= Nat0.Positive &q)%n0
        := Nat0.Law.order.succession 0%n0 (Nat0.Positive &q)
            (Nat0.Law.positive.order.positivity &q).
      let proof e := Nat0.Law.subtraction.saturating.specification &one.
      let proof grow
        := Nat0.Law.addition.right.order.extensivity 1%n0
            (Nat0.sub.saturating (Nat0.Positive &q) 1).
      leibniz &e in &grow.
      ipso &grow.
  }
  intro n.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  let m := Nat0.sub.saturating (&n \into \Nat0) 1 in |- *.
  let proof facto
    := Closure.Reflexive.Law.transitivity _ &m _
        (Nat0.Law.halving.doubling.boundedness &m) (&facto (&n \into \Nat0)).
  ipso facto.
Qed.

(* Tree.Canonical.Law.power_doubling *)
#[local]
Lemma power_doubling
  : \forall (n : \Nat0.Fast) (x : \Nat0.Fast) (h : \Nat0.Fast),
      \neg (n = 0) -> x \add x <= n -> (h = 0 \Disjunction 2%nat0_fast_decimal \pow h <= x \add x)
        -> 2%nat0_fast_decimal \pow (\increment h) <= n \add n.
Proof.
  lemma facto
    : \forall (n : \Nat0) (h : \Nat0),
        \neg (n = 0%n0) -> (h = 0 \Disjunction 2 \pow h <= n)%n0
          -> (2 \pow (\increment h) <= n \add n)%n0.
  {
    intros n h z c.
    lemma one : (1 <= n)%n0.
    {
      match &n : Nat0 with | Zero | Positive q end.
      - ex (&z (refl 0%n0)) quodlibet.
      - ipso
          (Nat0.Law.order.succession 0%n0 (Nat0.Positive &q)
            (Nat0.Law.positive.order.positivity &q)).
    }
    match &c with | e | b end.
    - leibniz &e in |- *.
      ipso (Nat0.Law.addition.order.accumulation _ _ _ _ &one &one).
    - lemma twice : (2 \pow (\increment h) = 2 \pow h \add 2 \pow h)%n0.
      {
        leibniz
          -> (Nat0.Law.incrementation.specification &h),
          -> (Nat0.Law.exponentiation.addition.homomorphism 2%n0 1%n0 &h)
          in |- *.
        ipso (Nat0.Law.multiplication.left.doubling (2 \pow &h)%n0).
      }
      leibniz &twice in |- *.
      ipso (Nat0.Law.addition.order.accumulation _ _ _ _ &b &b).
  }
  intros n x h z s c.
  match &c with | e | b end.
  - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &z, &e |- *.
    ipso (&facto _ _ &z (&e \disj _)).
  - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &z, &s, &b |- *.
    let proof below := Closure.Reflexive.Law.transitivity _ _ _ &b &s.
    ipso (&facto _ _ &z (_ \disj &below)).
Qed.

(* Tree.Canonical.Law.power_bound *)
#[local]
Lemma power_bound
  : \forall (n : \Nat0.Fast) (h : \Nat0.Fast),
    (h = 0 \Disjunction 2%nat0_fast_decimal \pow h <= n \add n)
    -> 2%nat0_fast_decimal \pow h <= 2%nat0_fast_decimal \mul n \add 1.
Proof.
  lemma facto
    : \forall (n : \Nat0) (h : \Nat0),
      (h = 0 \Disjunction 2 \pow h <= n \add n -> 2 \pow h <= 2 \mul n \add 1)%n0.
  {
    intros n h c.
    let proof d
      : (2 \mul n = n \add n)%n0
      := Nat0.Law.multiplication.left.doubling &n.
    leibniz &d in |- *.
    match &c with | e | b end.
    - leibniz &e in |- *.
      ipso (Nat0.Law.addition.right.order.extensivity (&n \add &n) 1%n0).
    - let proof grow := Nat0.Law.addition.right.order.extensivity 1%n0 (&n \add &n).
      leibniz (Nat0.Law.addition.commutativity 1%n0 (&n \add &n)) in &grow.
      ipso (Closure.Reflexive.Law.transitivity _ _ _ &b &grow).
  }
  intros n h c.
  match &c with | e | b end.
  - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e |- *.
    ipso (&facto _ _ (&e \disj _)).
  - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &b |- *.
    ipso (&facto _ _ (_ \disj &b)).
Qed.

(* Tree.Canonical.Law.maximum_selection *)
#[local]
Lemma maximum_selection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (a : A)
    (b : A),
      \max a b = a \Disjunction \max a b = b.
Proof.
  intros A E R O a b.
  match (Ordered.trichotomy &a &b) with | ab | rest end.
  - let proof r
      := modus aequans
          (Ordered.Law.maximum.specification &b &a), (Closure.Reflexive.Law.inclusion &a &b &ab).
    leibniz (Ordered.Law.maximum.commutativity &b &a) in &r.
    disj _, &r.
  - match &rest with | e | ba end.
    + leibniz &e in |- *.
      disj (Ordered.Law.maximum.idempotence &b), _.
    + let proof r
        := modus aequans
            (Ordered.Law.maximum.specification &a &b), (Closure.Reflexive.Law.inclusion &b &a &ba).
      disj &r, _.
Qed.

(* Tree.Canonical.Law.zero_dichotomy *)
#[local]
Lemma zero_dichotomy : \forall (n : \Nat0.Fast), n = 0 \Disjunction (\neg (n = 0)).
Proof.
  intro n.
  match &n : Nat0.Fast with | Zero | Positive p end.
  - disj (refl Nat0.Fast.Zero), _.
  - lemma facto : \neg (Nat0.Fast.Positive &p = 0).
    {
      quod est absurdum.
    }
    disj _, &facto.
Qed.

Module filling. (* Tree.Canonical.Law.filling *)

(* The loop of [fill] hands the pair [fill] gives to its continuation. *)
#[local]
Lemma loop
  : \forall {A : \Universe} (fuel : \List[A]) (n : \Nat0.Fast) (l : \List[A])
      (k : Tree.Binary A \Product \List[A] -> Tree.Binary A \Product \List[A]),
      (fix go (fuel : \List[A]) (n : \Nat0.Fast) (l : \List[A])
        (k : Tree.Binary A \Product \List[A] -> Tree.Binary A \Product \List[A])
        : Tree.Binary A \Product \List[A] :=
        match fuel with
        | []         => k (Tree.Binary.Leaf \product l)
        | _ :: fuel' =>
            match n with
            | Nat0.Fast.Zero       => k (Tree.Binary.Leaf \product l)
            | Nat0.Fast.Positive _ =>
                go fuel' (Nat0.Fast.halve (Nat0.Fast.sub.saturating n 1)) l
                  (\fun (p : Tree.Binary A \Product \List[A]) .
                    match p with
                    | left \product rest =>
                        match rest with
                        | []         => k (left \product [])
                        | a :: rest' =>
                            go fuel' (Nat0.Fast.halve n) rest'
                              (\fun (q : Tree.Binary A \Product \List[A]) .
                                match q with
                                | right \product rest'' =>
                                    k ((Tree.Binary.Node left a right) \product rest'')
                                end)
                        end
                    end)
            end
        end)
        fuel n l k
      = k (fill fuel n l).
Proof.
  intros A fuel.
  match &fuel with | Nil | Cons b (fuel' by IH) end by List.induction;
    intros n l k; try? [quod idem est].
  match &n : Nat0.Fast with | Zero | Positive p end; try? [quod idem est].
  let proof first := &IH (Nat0.Fast.halve (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1)) &l.
  match (fill &fuel' (Nat0.Fast.halve (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1)) &l)
    with | introduction left rest end.
  match &rest with | Nil | Cons a rest' end.
  - ipso (trans (&first _), (symm (congru &k, (&first _)))).
  - let proof second := &IH (Nat0.Fast.halve (Nat0.Fast.Positive &p)) &rest'.
    match (fill &fuel' (Nat0.Fast.halve (Nat0.Fast.Positive &p)) &rest')
      with | introduction right rest'' end.
    ipso (trans (&first _),
      (trans (&second _), (symm (congru &k, (trans (&first _), (&second _)))))).
Qed.

Module case. (* Tree.Canonical.Law.filling.case *)

(* [fill] one step unfolded, on a count other than [0] kept as it is. *)
(* Tree.Canonical.Law.filling.case.recurrence *)
#[local]
Lemma recurrence
  : \forall {A : \Universe} (b : A) (fuel : \List[A]) (n : \Nat0.Fast) (l : \List[A]),
      \neg (n = 0) ->
        fill (b :: fuel) n l
        = match fill fuel (Nat0.Fast.halve (Nat0.Fast.sub.saturating n 1)) l with
          | left \product rest =>
              match rest with
              | []         => left \product []
              | a :: rest' =>
                  match fill fuel (Nat0.Fast.halve n) rest' with
                  | right \product rest'' => (Tree.Binary.Node left a right) \product rest''
                  end
              end
          end.
Proof.
  intros A b fuel n l z.
  match &n : Nat0.Fast with | Zero | Positive p end.
  - ex (&z (refl Nat0.Fast.Zero)) quodlibet.
  - let proof first
      := filling.loop &fuel
          (Nat0.Fast.halve (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1)) &l.
    match (fill &fuel (Nat0.Fast.halve (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1)) &l)
      with | introduction left rest end.
    match &rest with | Nil | Cons a rest' end.
    + ipso (&first _).
    + let proof second := filling.loop &fuel (Nat0.Fast.halve (Nat0.Fast.Positive &p)) &rest'.
      match (fill &fuel (Nat0.Fast.halve (Nat0.Fast.Positive &p)) &rest')
        with | introduction right rest'' end.
      ipso (trans (&first _), (&second _)).
Qed.

End case. (* Tree.Canonical.Law.filling.case *)

(* Tree.Canonical.Law.filling.specification *)
Theorem specification
  : \forall {A : \Universe} (fuel : \List[A]) (n : \Nat0.Fast) (l : \List[A]),
      n <= \cardinality fuel -> n <= \cardinality l ->
        ((\pi_1 (fill fuel n l)) \into \List[A]) ++ \pi_2 (fill fuel n l) = l
        \Conjunction \cardinality (\pi_1 (fill fuel n l)) = n.
Proof.
  intros A fuel.
  apply \delta-reduction (\cardinality _), List.List_sized, Tree.Binary.Tree_Binary_sized to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  lemma cons : \forall (a : &A) (m : \List[&A]), List.length (a :: m) = \increment (List.length m).
  {
    intros a m.
    ipso (List.Law.length.case.recurrence &a &m).
  }
  match &fuel with | | b (fuel' by IH) end by List.induction.
  - intros n l hf hl.
    simpl.
    let proof zero := bottom_uniqueness &n &hf.
    conj (refl &l), (symm &zero).
  - intros n l hf hl.
    leibniz (&cons &b &fuel') in &hf.
    match (zero_dichotomy &n) with | z | z end.
    + leibniz &z in |- *.
      simpl.
      conj (refl &l), (refl Nat0.Fast.Zero).
    + leibniz (filling.case.recurrence &b &fuel' &n &l &z) in |- *.
      let proof e := halving_partition &n &z.
      let k := Nat0.Fast.halve (Nat0.Fast.sub.saturating &n 1) in &e |- *.
      let j := Nat0.Fast.halve &n in &e |- *.
      let proof bounds
        := summand_bounds &k &j &n _ _ &e &hf &hl.
      match &bounds with | kf rest end.
      match &rest with | jf kl end.
      let proof first := &IH &k &l &kf &kl.
      match (fill &fuel' &k &l) with | t rest end.
      simpl &first.
      match &first with | tl tk end.
      let proof len
        := List.Law.length.additivity.over.concatenation (&t \into \List[&A]) &rest.
      let proof count := Tree.Binary.Law.conversion.size &t.
      apply \delta-reduction (\cardinality _), List.List_sized to &len.
      apply \beta-reduction to &len.
      apply \iota-reduction to &len.
      apply \delta-reduction (\cardinality _), List.List_sized, Tree.Binary.Tree_Binary_sized to &count.
      apply \beta-reduction to &count.
      apply \iota-reduction to &count.
      leibniz
        -> &tl,
        -> &count,
        -> &tk
        in &len.
      let proof r := remainder_bound &k &j &n _ _ &e &hl &len.
      match &rest with | | a rest' end.
      * ex (increment_bottom &j &r) quodlibet.
      * leibniz (&cons &a &rest') in &r.
        let proof jr := increment_cancellation &j _ &r.
        let proof second := &IH &j &rest' &jf &jr.
        match (fill &fuel' &j &rest') with | u rest'' end.
        simpl &second |- *.
        match &second with | ur uj end.
        divide et impera.
        --
          leibniz (Tree.Binary.Law.conversion.into.list.case.recurrence &t &a &u) in |- *.
          leibniz
            (List.Law.concatenation.associativity
              (&t \into \List[&A]) (&a :: (&u \into \List[&A])) &rest'')
            in |- *.
          leibniz
            (List.Law.concatenation.case.recurrence &a (&u \into \List[&A]) &rest'')
            in |- *.
          leibniz &ur in |- *.
          ipso &tl.
        --
          leibniz
            -> (Tree.Binary.Law.size.case.recurrence &t &a &u),
            -> &tk,
            -> &uj
            in |- *.
          ipso &e.
Qed.

(* A tree of [n] elements is a leaf, or [2 \pow h <= n \add n] for its height [h]. *)
(* Tree.Canonical.Law.filling.height *)
#[local]
Lemma height
  : \forall {A : \Universe} (fuel : \List[A]) (n : \Nat0.Fast) (l : \List[A]),
      n <= \cardinality fuel -> n <= \cardinality l ->
        Tree.Binary.height (\pi_1 (fill fuel n l)) = 0
        \Disjunction 2%nat0_fast_decimal \pow Tree.Binary.height (\pi_1 (fill fuel n l))
          <= n \add n.
Proof.
  intros A fuel.
  match &fuel with | | b (fuel' by IH) end by List.induction.
  - intros n l hf hl.
    simpl.
    disj (refl Nat0.Fast.Zero), _.
  - intros n l hf hl.
    leibniz (List.Law.length.case.recurrence &b &fuel') in &hf.
    match (zero_dichotomy &n) with | z | z end.
    + leibniz &z in |- *.
      simpl.
      disj (refl Nat0.Fast.Zero), _.
    + leibniz (filling.case.recurrence &b &fuel' &n &l &z) in |- *.
      let proof e := halving_partition &n &z.
      let proof kn := halving_predecessor &n.
      let proof jn := halving_boundedness &n.
      let k := Nat0.Fast.halve (Nat0.Fast.sub.saturating &n 1) in &e, &kn |- *.
      let j := Nat0.Fast.halve &n in &e, &jn |- *.
      let proof bounds
        := summand_bounds &k &j &n _ _ &e &hf &hl.
      match &bounds with | kf rest end.
      match &rest with | jf kl end.
      let proof first := filling.specification &fuel' &k &l &kf &kl.
      let proof low := &IH &k &l &kf &kl.
      match (fill &fuel' &k &l) with | t rest end.
      simpl &first, &low.
      match &first with | tl tk end.
      let proof len
        := List.Law.length.additivity.over.concatenation (&t \into \List[&A]) &rest.
      leibniz
        -> &tl,
        -> (Tree.Binary.Law.conversion.size &t),
        -> &tk
        in &len.
      let proof r := remainder_bound &k &j &n _ _ &e &hl &len.
      match &rest with | | a rest' end.
      * ex (increment_bottom &j &r) quodlibet.
      *
        leibniz (List.Law.length.case.recurrence &a &rest') in &r.
        let proof jr := increment_cancellation &j _ &r.
        let proof high := &IH &j &rest' &jf &jr.
        match (fill &fuel' &j &rest') with | u rest'' end.
        apply \delta-reduction Product.first to |- *.
        apply \beta-reduction to |- *.
        apply \iota-reduction to |- *.
        leibniz (Tree.Binary.Law.height.case.recurrence &t &a &u) in |- *.
        simpl &high.
        match (maximum_selection (Tree.Binary.height &t) (Tree.Binary.height &u)) with | m | m end.
        --
          leibniz &m in |- *.
          disj _, (power_doubling &n &k (Tree.Binary.height &t) &z &kn &low).
        --
          leibniz &m in |- *.
          disj _, (power_doubling &n &j (Tree.Binary.height &u) &z &jn &high).
Qed.

End filling. (* Tree.Canonical.Law.filling *)

Module building. (* Tree.Canonical.Law.building *)

(* Tree.Canonical.Law.building.flattening *)
Theorem flattening
  : \forall {A : \Universe} (l : \List[A]), (build l) \into \List[A] = l.
Proof.
  intros A l.
  let proof whole
    : \cardinality &l <= \cardinality &l
    := Closure.Reflexive.Law.reflexivity (\cardinality &l).
  let proof parts := filling.specification &l (\cardinality &l) &l &whole &whole.
  apply \delta-reduction build to |- *.
  apply \beta-reduction to |- *.
  match (fill &l (\cardinality &l) &l) with | t rest end.
  simpl &parts |- *.
  match &parts with | tl ts end.
  let proof len
    := List.Law.length.additivity.over.concatenation (&t \into \List[&A]) &rest.
  leibniz
    -> &tl,
    -> (Tree.Binary.Law.conversion.size &t),
    -> &ts
    in &len.
  let proof empty := addition_vanishing _ _ &len.
  match &rest with | | a rest' end.
  - leibniz (List.Law.concatenation.right.identity (&t \into \List[&A])) in &tl.
    ipso &tl.
  - leibniz (List.Law.length.case.recurrence &a &rest') in &empty.
    ex (increment_absence _ &empty) quodlibet.
Qed.

(* Tree.Canonical.Law.building.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]),
      List.Sorted (\precedes) l -> Tree.Bst.Ordered R (build l).
Proof.
  intros A E R O l s.
  let proof c := Tree.Bst.Law.order.characterization (build &l).
  leibniz (building.flattening &l) in &c.
  ipso (modus aequans &c, &s).
Qed.

(* Tree.Canonical.Law.building.canonicity *)
Theorem canonicity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (l : \List[A]),
      List.Sorted (\precedes) l -> test.canonical (build l) = true.
Proof.
  intros A E R O l s.
  unfold test.canonical in |- *.
  leibniz (building.flattening &l) in |- *.
  modus aequans (Tree.Bst.Law.order.reflection (build &l)), (building.order &l &s) |- o.
  modus aequans (Assert.Law.specification _), &o |- o'.
  modus aequans (Comparable.Law.equality.reflection (build &l) (build &l)), (refl (build &l)) |- q.
  ipso (modus aequans (Bool.Law.and.truth.specification _ _), (&o' \conj &q)).
Qed.

(* The height of a canonical tree of [n] elements is at most the base-two
 * logarithm of [2 \mul n \add 1].
 *)
(* Tree.Canonical.Law.building.height *)
Theorem height
  : \forall {A : \Universe} (l : \List[A]),
      2%nat0_fast_decimal \pow Tree.Binary.height (build l)
        <= 2%nat0_fast_decimal \mul (\cardinality l) \add 1.
Proof.
  intros A l.
  let proof whole
    : \cardinality &l <= \cardinality &l
    := Closure.Reflexive.Law.reflexivity (\cardinality &l).
  let proof bound := filling.height &l (\cardinality &l) &l &whole &whole.
  unfold build in |- *.
  ipso (power_bound _ _ &bound).
Qed.

End building. (* Tree.Canonical.Law.building *)

Module conversion. (* Tree.Canonical.Law.conversion *)

Module into. (* Tree.Canonical.Law.conversion.into *)

Module list. (* Tree.Canonical.Law.conversion.into.list *)

(* Tree.Canonical.Law.conversion.into.list.computation *)
Theorem computation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (t : Canonical A),
      t \into \List[A] = (t \into Tree.Binary A) \into \List[A].
Proof.
  intros A E R O t.
  quod idem est.
Qed.

End list. (* Tree.Canonical.Law.conversion.into.list *)

End into. (* Tree.Canonical.Law.conversion.into *)

(* Tree.Canonical.Law.conversion.order *)
Theorem order
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (t : Canonical A),
      Tree.Bst.Ordered R (t \into Tree.Binary A).
Proof.
  intros A E R O t.
  match &t : Canonical with | introduction u p end.
  unfold test.canonical in &p.
  modus aequans (Assert.Law.conjunction _ _), &p |- parts.
  match &parts with | o _ end.
  ipso (modus aequans (Tree.Bst.Law.order.reflection &u), &o).
Qed.

(* Tree.Canonical.Law.conversion.sortedness *)
Theorem sortedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (t : Canonical A),
      List.Sorted (\precedes) (t \into \List[A]).
Proof.
  intros A E R O t.
  ipso (Tree.Bst.Law.order.sortedness (&t \into Tree.Binary &A) (conversion.order &t)).
Qed.

End conversion. (* Tree.Canonical.Law.conversion *)

(* Tree.Canonical.Law.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Canonical A) (t : Canonical A),
      (s \into \List[A]) = (t \into \List[A]) -> s = t.
Proof.
  intros A E R O s t.
  lemma fixed
    : \forall (w : Tree.Binary &A),
        Assert (test.canonical w) -> w = build (w \into \List[&A]).
  {
    intros w c.
    unfold test.canonical in &c.
    modus aequans (Assert.Law.conjunction _ _), &c |- parts.
    match &parts with | _ same end.
    modus aequans (Assert.Law.specification _), &same |- same'.
    ipso (modus aequans (Comparable.Law.equality.reflection _ _), &same').
  }
  match &s : Canonical with | introduction u p end.
  match &t : Canonical with | introduction v q end.
  intro e.
  let proof uv
    : &u = &v
    := euclid &u
        = build (&u \into \List[&A]) per &fixed &u &p
        = build ((Tree.Canonical.introduction &u &p) \into \List[&A]) per definitionem
        = build ((Tree.Canonical.introduction &v &q) \into \List[&A]) per &e
        = build (&v \into \List[&A]) per definitionem
        = &v per &fixed &v &q.
  extros &q &e.
  match &uv with end.
  intros q e.
  ipso (congru (Tree.Canonical.introduction &u), (Assert.Law.uniqueness _ &p &q)).
Qed.

Module membership. (* Tree.Canonical.Law.membership *)

(* Tree.Canonical.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (t : Canonical A),
      test.member a t = true \Biconditional (a \in (t \into \List[A]))%list.
Proof.
  intros A E R O a t.
  match &t : Canonical with | introduction u p end.
  unfold test.canonical in &p.
  modus aequans (Assert.Law.conjunction _ _), &p |- parts.
  match &parts with | o _ end.
  modus aequans (Tree.Bst.Law.order.reflection &u), &o |- o'.
  let proof found := Tree.Bst.Law.search.specification &a &u &o'.
  let proof listed := Tree.Binary.Law.conversion.membership &a &u.
  ipso (Biconditional.Law.transitivity &found &listed).
Qed.

(* Tree.Canonical.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a : A) (t : Canonical A),
      test.member a t = true \Biconditional Contains a t.
Proof.
  intros A E R O a t.
  match &t : Canonical with | introduction u p end.
  unfold test.canonical in &p.
  modus aequans (Assert.Law.conjunction _ _), &p |- parts.
  match &parts with | o _ end.
  modus aequans (Tree.Bst.Law.order.reflection &u), &o |- o'.
  ipso (Tree.Bst.Law.search.specification &a &u &o').
Qed.

End membership. (* Tree.Canonical.Law.membership *)

Module equality. (* Tree.Canonical.Law.equality *)

(* Tree.Canonical.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (s : Canonical A) (t : Canonical A),
      equal_to s t = true \Biconditional s = t.
Proof.
  intros A E R O s t.
  lemma forward : equal_to &s &t = true -> &s = &t.
  {
    intro e.
    unfold equal_to in &e.
    modus aequans (Comparable.Law.equality.reflection _ _), &e |- same.
    let proof listed := congru (\into \List[&A]), &same.
    ipso (extensionality &s &t &listed).
  }
  lemma backward : &s = &t -> equal_to &s &t = true.
  {
    intro e.
    match &e with end.
    unfold equal_to in |- *.
    ipso (modus aequans (Comparable.Law.equality.reflection _ _), (refl (&s \into Tree.Binary &A))).
  }
  ipso (&forward \iff &backward).
Qed.

End equality. (* Tree.Canonical.Law.equality *)

End Law. (* Tree.Canonical.Law *)

End Canonical. (* Tree.Canonical *)

#[export]
Abbreviation Canonical := Canonical.T.

End Tree. (* Tree *)

#[export]
Existing Instance Tree.Canonical.Tree_Canonical_into_tree.

#[export]
Existing Instance Tree.Canonical.Tree_Canonical_into_list.

#[export]
Existing Instance Tree.Canonical.Tree_Canonical_sized.

(* Two values are equal exactly when they hold the same elements. *)
#[export]
Instance Tree_Canonical_comparable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Comparable (Tree.Canonical A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Setoid.Decidable.equal_to := @Tree.Canonical.equal_to A E R O
      ; Setoid.Decidable.reflection := @Tree.Canonical.Law.equality.reflection A E R O |}).

#[export]
Instance Tree_Canonical_container
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Container (Tree.Canonical A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Container.Contains := @Tree.Canonical.Contains A E R O |}).

(* A canonical tree walks as the list of its elements in order. *)
#[export]
Instance Tree_Canonical_iterable
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R}, Iterable (Tree.Canonical A) A :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (t : Tree.Canonical A) . t \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

#[export]
Instance Tree_Canonical_hash
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} {X : Hash A},
      Hash (Tree.Canonical A) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) (X : Hash A) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
      Tree.Canonical.hash.absorb |}).
