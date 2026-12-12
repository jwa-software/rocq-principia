(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Collection.Map.Avl.Annotated.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

(* A multiset holds each element some number of times. *)
Module Multiset. (* Multiset *)

(* A multiset of elements kept in the order of the elements: a sorted map from the
 * elements to [Nat0.Fast], read as annotated, so an element the map does not hold
 * occurs zero times, as one it holds at zero does.
 *)
Module Sorted. (* Multiset.Sorted *)

(* Multiset.Sorted.T *)
(* [\forall (K : \Universe) {E : Comparable K} {R : K -> K -> \Prop}, Ordered R -> \Universe] *)
Definition T
  := fun (K : \Universe) {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} .
  Map.Avl K Nat0.Fast.

#[export]
Abbreviation Sorted := T.

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_list_scope.

(* Multiset.Sorted.empty *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K]
 *)
Definition empty := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} .
  @Map.Avl.empty K E R O Nat0.Fast.

(* How many times [a] occurs in [x]. *)
(* Multiset.Sorted.count *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Sorted K -> Nat0.Fast]
 *)
Definition count
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (a : K)
      (x : Sorted K) .
  Map.Avl.Annotated.annotation Nat0.Fast.Zero a x.

(* Multiset.Sorted.singleton *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Sorted K]
 *)
Definition singleton
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) .
  Map.Avl.Annotated.singleton a (Nat0.Fast.Positive Nat.Fast.Unity).

(* One occurrence more of [a]. *)
(* Multiset.Sorted.insert *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Sorted K -> Sorted K]
 *)
Definition insert
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) (x : Sorted K) .
  Map.Avl.insert (a \product (\increment count a x)) x.

(* One occurrence fewer of [a], and none still where [a] has none. *)
(* Multiset.Sorted.remove *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Sorted K -> Sorted K]
 *)
Definition remove
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) (x : Sorted K) .
  Map.Avl.insert (a \product (Nat0.Fast.sub.saturating (count a x) (Nat0.Fast.Positive Nat.Fast.Unity))) x.

(* The number of elements, each counted as often as it occurs. *)
(* Multiset.Sorted.size *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> Nat0.Fast]
 *)
Definition size
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (x : Sorted K) .
  Map.Avl.Annotated.sum (\add) Nat0.Fast.Zero x.

#[export]
Instance Multiset_Sorted_sized
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R}, Sized (Sorted K) :=
  fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Sized.cardinality := @size K E R O |}).

(* Each element as often as in [x] and [y] together. *)
(* Multiset.Sorted.union *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> Sorted K -> Sorted K]
 *)
Definition union
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) .
  Map.Avl.Annotated.add (\add) Nat0.Fast.Zero x y.

(* Each count of [x] capped at the count in [y], which [scale] hands over as
 * the first argument.
 *)
(* Multiset.Sorted.intersection *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> Sorted K -> Sorted K]
 *)
Definition intersection := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
                            (x : Sorted K) (y : Sorted K) .
  Map.Avl.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . \min n c) (fun (k : K) . count k y) x.

(* Each element as often as in [x] or in [y], whichever is more. *)
(* Multiset.Sorted.supremum *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> Sorted K -> Sorted K]
 *)
Definition supremum
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) .
  Map.Avl.Annotated.add (\max) Nat0.Fast.Zero x y.

(* Each count of [x] less the count in [y], down to zero at most. *)
(* Multiset.Sorted.difference *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> Sorted K -> Sorted K]
 *)
Definition difference := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
                          (x : Sorted K) (y : Sorted K) .
  Map.Avl.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.sub.saturating n c) (fun (k : K) . count k y) x.

(* Every element occurs in [x] at most as often as in [y]. *)
(* Multiset.Sorted.Included *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> Sorted K -> \Prop]
 *)
Definition Included
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (x : Sorted K)
      (y : Sorted K) .
  \forall (a : K), count a x <= count a y.

(* [a] occurs in [x] at least once. *)
(* Multiset.Sorted.Contains *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Sorted K -> \Prop]
 *)
Definition Contains
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (a : K)
      (x : Sorted K) .
  \neg (count a x = Nat0.Fast.Zero).

Module test. (* Multiset.Sorted.test *)

(* Whether [a] occurs in [x] at least once. *)
(* Multiset.Sorted.test.member *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Sorted K -> Bool]
 *)
Definition member
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (a : K)
      (x : Sorted K) .
  Support.test Nat0.Fast.Zero (count a x).

(* [x] is a submultiset of [y] when nothing of [x] is left after [y] is taken
 * away.
 *)
(* Multiset.Sorted.test.included *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> Sorted K -> Bool]
 *)
Definition included
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) .
  Map.Avl.Annotated.test.coincident Nat0.Fast.Zero (difference x y) empty.

End test. (* Multiset.Sorted.test *)

(* Each element of [x] once. *)
(* Multiset.Sorted.distinct *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> Sorted K]
 *)
Definition distinct
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (x : Sorted K) .
  Map.Avl.Annotated.map
    (fun (n : Nat0.Fast) .
      Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
    x.

(* The occurrences of the elements [p] accepts: each count of [x] times one
 * or zero, which [scale] hands over as the second argument.
 *)
(* Multiset.Sorted.filter *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> (K -> Bool) -> Sorted K -> Sorted K]
 *)
Definition filter := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
                      (p : K -> Bool) (x : Sorted K) .
  Map.Avl.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . (n \mul c))
    (fun (k : K) . Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (p k))
    x.

Module convert. (* Multiset.Sorted.convert *)

Module into. (* Multiset.Sorted.convert.into *)

(* Each element as many times as it occurs, the elements in their order. *)
(* Multiset.Sorted.convert.into.list *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Sorted K -> \List[K]]
 *)
Definition list
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (x : Sorted K) .
  (Map.Avl.convert.into.list x)
    \bind (fun (p : Product K Nat0.Fast) . List.replicate (\pi_2 p) (\pi_1 p)).

End into. (* Multiset.Sorted.convert.into *)

Module from. (* Multiset.Sorted.convert.from *)

(* Each element of [l] inserted in turn. *)
(* Multiset.Sorted.convert.from.list *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[K] -> Sorted K]
 *)
Definition list
  := fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (l : \List[K]) .
  List.fold.left (fun (x : Sorted K) (a : K) . insert a x) empty l.

End from. (* Multiset.Sorted.convert.from *)

End convert. (* Multiset.Sorted.convert *)

(* A multiset walks as the list of its elements, each as many times as it occurs. *)
#[export]
Instance Multiset_Sorted_iterable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R}, Iterable (Sorted K) K :=
  fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Iterable.State := \List[K]
      ; Iterable.seed := fun (x : Sorted K) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : \List[K]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Multiset.Sorted.Law *)

(* [scale] reads each count through [times], so a count of zero stays zero
 * where [times] keeps zero at zero.
 *)
(* Multiset.Sorted.Law.scaling *)
Lemma scaling
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (times : Nat0.Fast -> Nat0.Fast -> Nat0.Fast) (f : K -> Nat0.Fast) (u : K) (x : Sorted K),
      (\forall (c : Nat0.Fast), times c Nat0.Fast.Zero = Nat0.Fast.Zero) ->
      count u (Map.Avl.Annotated.scale times f x) = times (f u) (count u x).
Proof.
  intros K E R O times f u x z.
  match &x with | introduction t p end.
  unfold count, Map.Avl.Annotated.annotation, Map.Avl.Annotated.scale, Map.Avl.find,
    Map.Avl.convert.into.avl in |- *.
  leibniz
    (Map.Avl.Annotated.Law.tree.revaluation.search
      (fun (k0 : &K) (a : Nat0.Fast) . &times (&f k0) a) &u &t)
    in |- *.
  match (Map.Avl.tree.find &u &t) with | | a end.
  - simpl.
    ipso (&z (&f &u)).
  - quod idem est.
Qed.

Module emptiness. (* Multiset.Sorted.Law.emptiness *)

(* Multiset.Sorted.Law.emptiness.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K), count u empty = Nat0.Fast.Zero.
Proof.
  intros K E R O u.
  ipso (Map.Avl.Annotated.Law.annotation.emptiness Nat0.Fast.Zero &u).
Qed.

End emptiness. (* Multiset.Sorted.Law.emptiness *)

Module singleton. (* Multiset.Sorted.Law.singleton *)

(* Multiset.Sorted.Law.singleton.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) (u : K),
      count u (singleton a)
      = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (a == u).
Proof.
  intros K E R O a u.
  ipso (Map.Avl.Annotated.Law.singleton.specification Nat0.Fast.Zero &a (Nat0.Fast.Positive Nat.Fast.Unity) &u).
Qed.

End singleton. (* Multiset.Sorted.Law.singleton *)

Module insertion. (* Multiset.Sorted.Law.insertion *)

(* Multiset.Sorted.Law.insertion.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) (x : Sorted K) (u : K),
      count u (insert a x)
      = count u x \add Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (a == u).
Proof.
  intros K E R O a x u.
  let proof e
    : count &u (insert &a &x)
      = Support.iverson (count &u &x) (\increment count &a &x) (&a == &u)
    := Map.Avl.Annotated.Law.annotation.insertion Nat0.Fast.Zero &a (\increment count &a &x) &u &x.
  leibniz &e in |- *.
  match (&a == &u) with | true | false end |- c.
  - modus aequans (Setoid.Decidable.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    unfold Support.iverson in |- *.
    mutatis mutandis (Nat0.Fast -> Nat0), (Nat.Fast -> Nat) in |- *.
    let n := Nat0.Fast.convert.into.nat0 (count &u &x) in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification &n),
      -> (Nat0.Law.addition.commutativity Nat.One &n)
      in |- *.
    quod idem est.
  - unfold Support.iverson in |- *.
    match (Nat0.Fast.Law.addition.identity (count &u &x)) with | _ r end.
    ipso &r.
Qed.

(* Multiset.Sorted.Law.insertion.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) (x : Sorted K) (x' : Sorted K),
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero (insert a x) (insert a x').
Proof.
  intros K E R O a x x' h.
  unfold Map.Avl.Annotated.Coincident in &h |- *.
  intro u.
  lemma g : count &u (insert &a &x) = count &u (insert &a &x').
  {
    let proof e
      : count &u &x = count &u &x'
      := &h &u.
    leibniz
      -> (insertion.specification &a &x &u),
      -> (insertion.specification &a &x' &u),
      -> &e
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

End insertion. (* Multiset.Sorted.Law.insertion *)

Module removal. (* Multiset.Sorted.Law.removal *)

(* Multiset.Sorted.Law.removal.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) (x : Sorted K) (u : K),
      count u (remove a x)
      = Nat0.Fast.sub.saturating (count u x)
          (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (a == u)).
Proof.
  intros K E R O a x u.
  let proof e
    : count &u (remove &a &x)
      = Support.iverson (count &u &x)
          (Nat0.Fast.sub.saturating (count &a &x) (Nat0.Fast.Positive Nat.Fast.Unity))
          (&a == &u)
    := Map.Avl.Annotated.Law.annotation.insertion Nat0.Fast.Zero &a
        (Nat0.Fast.sub.saturating (count &a &x) (Nat0.Fast.Positive Nat.Fast.Unity)) &u &x.
  leibniz &e in |- *.
  match (&a == &u) with | true | false end |- c.
  - modus aequans (Setoid.Decidable.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    quod idem est.
  - unfold Support.iverson in |- *.
    mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
    ipso (Nat0.Law.subtraction.saturating.right.identity (Nat0.Fast.convert.into.nat0 (count &u &x))).
Qed.

(* Multiset.Sorted.Law.removal.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) (x : Sorted K) (x' : Sorted K),
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero (remove a x) (remove a x').
Proof.
  intros K E R O a x x' h.
  unfold Map.Avl.Annotated.Coincident in &h |- *.
  intro u.
  lemma g : count &u (remove &a &x) = count &u (remove &a &x').
  {
    let proof e
      : count &u &x = count &u &x'
      := &h &u.
    leibniz
      -> (removal.specification &a &x &u),
      -> (removal.specification &a &x' &u),
      -> &e
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

End removal. (* Multiset.Sorted.Law.removal *)

Module union. (* Multiset.Sorted.Law.union *)

(* Multiset.Sorted.Law.union.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) (u : K),
      count u (union x y) = count u x \add count u y.
Proof.
  intros K E R O x y u.
  ipso (@Map.Avl.Annotated.Law.addition.specification &K &E &R &O Nat0.Fast (\add) Nat0.Fast.Zero _ &x &y &u).
Qed.

(* Multiset.Sorted.Law.union.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (x' : Sorted K) (y : Sorted K) (y' : Sorted K),
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero (union x y) (union x' y').
Proof.
  intros K E R O x x' y y' hx hy.
  ipso
    (@Map.Avl.Annotated.Law.addition.congruence &K &E &R &O Nat0.Fast (\add) Nat0.Fast.Zero _
      &x &x' &y &y' &hx &hy).
Qed.

End union. (* Multiset.Sorted.Law.union *)

Module intersection. (* Multiset.Sorted.Law.intersection *)

(* Multiset.Sorted.Law.intersection.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) (u : K),
      count u (intersection x y) = \min (count u x) (count u y).
Proof.
  intros K E R O x y u.
  lemma annihilation : \forall (c : Nat0.Fast), \min 0 c = 0.
  {
    intros c.
    mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
    ipso (Nat0.Law.minimum.left.annihilation _).
  }
  ipso
    (scaling (fun (c : Nat0.Fast) (n : Nat0.Fast) . \min n c) (fun (k : &K) . count k &y)
      &u &x &annihilation).
Qed.

(* Multiset.Sorted.Law.intersection.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (x' : Sorted K) (y : Sorted K) (y' : Sorted K),
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero (intersection x y) (intersection x' y').
Proof.
  intros K E R O x x' y y' hx hy.
  unfold Map.Avl.Annotated.Coincident in &hx, &hy |- *.
  intro u.
  lemma g : count &u (intersection &x &y) = count &u (intersection &x' &y').
  {
    let proof ex
      : count &u &x = count &u &x'
      := &hx &u.
    let proof ey
      : count &u &y = count &u &y'
      := &hy &u.
    leibniz
      -> (intersection.specification &x &y &u),
      -> (intersection.specification &x' &y' &u),
      -> &ex,
      -> &ey
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

(* Multiset.Sorted.Law.intersection.infimum *)
Theorem infimum
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) (z : Sorted K),
      Included z (intersection x y) \Biconditional (Included z x \Conjunction Included z y).
Proof.
  intros K E R O x y z.
  unfold Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro u.
      let proof b := &h &u.
      leibniz (intersection.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.Law.transitivity _ _ _ &b
          (Ordered.Law.minimum.left.projection (count &u &x) (count &u &y))).
    + intro u.
      let proof b := &h &u.
      leibniz (intersection.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.Law.transitivity _ _ _ &b
          (Ordered.Law.minimum.right.projection (count &u &x) (count &u &y))).
  - intro h.
    match &h with | zx zy end.
    intro u.
    leibniz (intersection.specification &x &y &u) in |- *.
    ipso
      (Ordered.Law.minimum.universality (count &u &z) (count &u &x) (count &u &y) (&zx &u) (&zy &u)).
Qed.

End intersection. (* Multiset.Sorted.Law.intersection *)

Module supremum. (* Multiset.Sorted.Law.supremum *)

(* Multiset.Sorted.Law.supremum.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) (u : K),
      count u (supremum x y) = \max (count u x) (count u y).
Proof.
  intros K E R O x y u.
  ipso
    (@Map.Avl.Annotated.Law.addition.specification
      &K &E &R &O Nat0.Fast (\max) Nat0.Fast.Zero _ &x &y &u).
Qed.

(* Multiset.Sorted.Law.supremum.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (x' : Sorted K) (y : Sorted K) (y' : Sorted K),
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero (supremum x y) (supremum x' y').
Proof.
  intros K E R O x x' y y' hx hy.
  unfold Map.Avl.Annotated.Coincident in &hx, &hy |- *.
  intro u.
  lemma g : count &u (supremum &x &y) = count &u (supremum &x' &y').
  {
    let proof ex
      : count &u &x = count &u &x'
      := &hx &u.
    let proof ey
      : count &u &y = count &u &y'
      := &hy &u.
    leibniz
      -> (supremum.specification &x &y &u),
      -> (supremum.specification &x' &y' &u),
      -> &ex,
      -> &ey
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

(* Multiset.Sorted.Law.supremum.characterization *)
Theorem characterization
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) (z : Sorted K),
      Included (supremum x y) z \Biconditional (Included x z \Conjunction Included y z).
Proof.
  intros K E R O x y z.
  unfold Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro u.
      let proof b := &h &u.
      leibniz (supremum.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.Law.transitivity _ _ _
          (Ordered.Law.maximum.left.injection (count &u &x) (count &u &y)) &b).
    + intro u.
      let proof b := &h &u.
      leibniz (supremum.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.Law.transitivity _ _ _
          (Ordered.Law.maximum.right.injection (count &u &x) (count &u &y)) &b).
  - intro h.
    match &h with | xz yz end.
    intro u.
    leibniz (supremum.specification &x &y &u) in |- *.
    ipso
      (Ordered.Law.maximum.universality (count &u &z) (count &u &x) (count &u &y) (&xz &u) (&yz &u)).
Qed.

Module left. (* Multiset.Sorted.Law.supremum.left *)

Module distributivity. (* Multiset.Sorted.Law.supremum.left.distributivity *)

(* Count by count, this is [min] distributing over [max] in [Nat0.Fast]. *)
(* Multiset.Sorted.Law.supremum.left.distributivity.intersection *)
#[local]
Lemma intersection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) (z : Sorted K),
      Included (intersection x (supremum y z)) (supremum (intersection x y) (intersection x z))
      \Conjunction Included (supremum (intersection x y) (intersection x z)) (intersection x (supremum y z)).
Proof.
  intros K E R O x y z.
  unfold Included in |- *.
  divide et impera.
  - intro u.
    leibniz
      -> (intersection.specification &x (supremum &y &z) &u),
      -> (supremum.specification &y &z &u),
      -> (supremum.specification (intersection &x &y) (intersection &x &z) &u),
      -> (intersection.specification &x &y &u),
      -> (intersection.specification &x &z &u)
      in |- *.
    let proof d
      := Lattice.Distributive.Law.meeting.left.distributivity.over.joining
        (count &u &x) (count &u &y) (count &u &z).
    unfold Lattice.Equivalent in &d.
    match &d with | forth _ end.
    ipso &forth.
  - intro u.
    leibniz
      -> (intersection.specification &x (supremum &y &z) &u),
      -> (supremum.specification &y &z &u),
      -> (supremum.specification (intersection &x &y) (intersection &x &z) &u),
      -> (intersection.specification &x &y &u),
      -> (intersection.specification &x &z &u)
      in |- *.
    let proof d
      := Lattice.Distributive.Law.meeting.left.distributivity.over.joining
        (count &u &x) (count &u &y) (count &u &z).
    unfold Lattice.Equivalent in &d.
    match &d with | _ back end.
    ipso &back.
Qed.

End distributivity. (* Multiset.Sorted.Law.supremum.left.distributivity *)

End left. (* Multiset.Sorted.Law.supremum.left *)

End supremum. (* Multiset.Sorted.Law.supremum *)

Module difference. (* Multiset.Sorted.Law.difference *)

(* Multiset.Sorted.Law.difference.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K) (u : K),
      count u (difference x y) = Nat0.Fast.sub.saturating (count u x) (count u y).
Proof.
  intros K E R O x y u.
  lemma floor : \forall (c : Nat0.Fast), Nat0.Fast.sub.saturating 0 c = 0.
  {
    intros c.
    mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
    ipso (Nat0.Law.subtraction.saturating.truncation (Nat0.Law.order.bottom _)).
  }
  ipso
    (scaling (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.sub.saturating n c)
      (fun (k : &K) . count k &y) &u &x &floor).
Qed.

(* Multiset.Sorted.Law.difference.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (x' : Sorted K) (y : Sorted K) (y' : Sorted K),
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero (difference x y) (difference x' y').
Proof.
  intros K E R O x x' y y' hx hy.
  unfold Map.Avl.Annotated.Coincident in &hx, &hy |- *.
  intro u.
  lemma g : count &u (difference &x &y) = count &u (difference &x' &y').
  {
    let proof ex
      : count &u &x = count &u &x'
      := &hx &u.
    let proof ey
      : count &u &y = count &u &y'
      := &hy &u.
    leibniz
      -> (difference.specification &x &y &u),
      -> (difference.specification &x' &y' &u),
      -> &ex,
      -> &ey
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

End difference. (* Multiset.Sorted.Law.difference *)

Module inclusion. (* Multiset.Sorted.Law.inclusion *)

(* Multiset.Sorted.Law.inclusion.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K),
      test.included x y = true \Biconditional (\forall (a : K), count a x <= count a y).
Proof.
  intros K E R O x y.
  let proof r
    : test.included &x &y = true
      \Biconditional Map.Avl.Annotated.Coincident Nat0.Fast.Zero (difference &x &y) empty
    := Map.Avl.Annotated.Law.coincidence.reflection Nat0.Fast.Zero (difference &x &y) empty.
  divide et impera.
  - intros i a.
    modus aequans &r, &i |- k.
    unfold Map.Avl.Annotated.Coincident in &k.
    let proof e
      : count &a (difference &x &y) = count &a empty
      := &k &a.
    leibniz
      -> (difference.specification &x &y &a),
      -> (emptiness.specification &a)
      in &e.
    mutatis mutandis (Nat0.Fast -> Nat0) in &e |- *.
    ipso (modus aequans (Nat0.Law.subtraction.saturating.zero.specification _ _), &e).
  - intro l.
    lemma k : Map.Avl.Annotated.Coincident Nat0.Fast.Zero (difference &x &y) empty.
    {
      unfold Map.Avl.Annotated.Coincident in |- *.
      intro a.
      lemma g : count &a (difference &x &y) = count &a empty.
      {
        leibniz
          -> (difference.specification &x &y &a),
          -> (emptiness.specification &a)
          in |- *.
        let proof h := &l &a.
        mutatis mutandis (Nat0.Fast -> Nat0) in &h |- *.
        ipso (Nat0.Law.subtraction.saturating.truncation &h).
      }
      ipso &g.
    }
    ipso (modus aequans &r, &k).
Qed.

(* Multiset.Sorted.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K), Included x x.
Proof.
  intros K E R O x.
  unfold Included in |- *.
  intro a.
  ipso (Closure.Reflexive.Law.reflexivity (count &a &x)).
Qed.

(* Multiset.Sorted.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (x : Sorted K)
      (y : Sorted K)
      (z : Sorted K),
      Included x y -> Included y z -> Included x z.
Proof.
  intros K E R O x y z xy yz.
  unfold Included in &xy, &yz |- *.
  intro a.
  ipso (Closure.Reflexive.Law.transitivity _ _ _ (&xy &a) (&yz &a)).
Qed.

(* Multiset.Sorted.Law.inclusion.bottom *)
Theorem bottom
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K), Included empty x.
Proof.
  intros K E R O x.
  unfold Included in |- *.
  intro a.
  leibniz (emptiness.specification &a) in |- *.
  mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
  ipso (Nat0.Law.order.bottom (Nat0.Fast.convert.into.nat0 (count &a &x))).
Qed.

End inclusion. (* Multiset.Sorted.Law.inclusion *)

Module membership. (* Multiset.Sorted.Law.membership *)

(* Multiset.Sorted.Law.membership.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (a : K)
      (x : Sorted K),
      test.member a x = true \Biconditional \neg (count a x = Nat0.Fast.Zero).
Proof.
  intros K E R O a x.
  ipso (Support.Law.testing.reflection Nat0.Fast.Zero (count &a &x)).
Qed.

(* Multiset.Sorted.Law.membership.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (a : K)
      (x : Sorted K),
      Assert (test.member a x) \Biconditional Contains a x.
Proof.
  intros K E R O a x.
  ipso
    (Biconditional.Law.transitivity
      (Assert.Law.specification (test.member &a &x)) (membership.specification &a &x)).
Qed.

End membership. (* Multiset.Sorted.Law.membership *)

Module distinct. (* Multiset.Sorted.Law.distinct *)

(* Multiset.Sorted.Law.distinct.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (x : Sorted K)
      (u : K),
      count u (distinct x)
      = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (test.member u x).
Proof.
  intros K E R O x u.
  ipso
    (Map.Avl.Annotated.Law.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (fun (n : Nat0.Fast) .
        Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
      &u &x (Identity.reflexivity Nat0.Fast.Zero)).
Qed.

(* Multiset.Sorted.Law.distinct.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (x : Sorted K)
      (x' : Sorted K),
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero (distinct x) (distinct x').
Proof.
  intros K E R O x x' h.
  ipso
    (Map.Avl.Annotated.Law.mapping.congruence Nat0.Fast.Zero Nat0.Fast.Zero
      (fun (n : Nat0.Fast) .
        Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
      &x &x' (Identity.reflexivity Nat0.Fast.Zero) &h).
Qed.

End distinct. (* Multiset.Sorted.Law.distinct *)

Module filtering. (* Multiset.Sorted.Law.filtering *)

(* Multiset.Sorted.Law.filtering.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (p : K -> Bool) (x : Sorted K) (u : K),
      count u (filter p x) = Support.iverson Nat0.Fast.Zero (count u x) (p u).
Proof.
  intros K E R O p x u.
  let proof e
    : count &u (filter &p &x)
      = ((count &u &x) \mul (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&p &u)))
    := scaling
        (fun (c : Nat0.Fast) (n : Nat0.Fast) . (n \mul c))
        (fun (k : &K) . Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&p k))
        &u &x (fun (c : Nat0.Fast) . Identity.reflexivity Nat0.Fast.Zero).
  leibniz &e in |- *.
  match (&p &u) with | | end.
  - unfold Support.iverson in |- *.
    match (Nat0.Fast.Law.multiplication.identity (count &u &x)) with | _ r end.
    ipso &r.
  - unfold Support.iverson in |- *.
    match (Nat0.Fast.Law.multiplication.annihilativity (count &u &x)) with | _ r end.
    ipso &r.
Qed.

(* Multiset.Sorted.Law.filtering.congruence *)
Theorem congruence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (p : K -> Bool) (x : Sorted K) (x' : Sorted K),
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Avl.Annotated.Coincident Nat0.Fast.Zero (filter p x) (filter p x').
Proof.
  intros K E R O p x x' h.
  unfold Map.Avl.Annotated.Coincident in &h |- *.
  intro u.
  lemma g : count &u (filter &p &x) = count &u (filter &p &x').
  {
    let proof e
      : count &u &x = count &u &x'
      := &h &u.
    leibniz
      -> (filtering.specification &p &x &u),
      -> (filtering.specification &p &x' &u),
      -> &e
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

End filtering. (* Multiset.Sorted.Law.filtering *)

Module size. (* Multiset.Sorted.Law.size *)

(* Multiset.Sorted.Law.size.emptiness *)
Theorem emptiness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R}, \cardinality (empty (K := K)) = Nat0.Fast.Zero.
Proof.
  intros K E R O.
  ipso (Map.Avl.Annotated.Law.sum.emptiness (\add) Nat0.Fast.Zero).
Qed.

(* Multiset.Sorted.Law.size.additivity *)
Theorem additivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (y : Sorted K),
      \cardinality (union x y) = \cardinality x \add \cardinality y.
Proof.
  intros K E R O x y.
  ipso (@Map.Avl.Annotated.Law.sum.additivity &K &E &R &O Nat0.Fast (\add) Nat0.Fast.Zero _ &x &y).
Qed.

(* Multiset.Sorted.Law.size.insertion *)
Theorem insertion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (a : K) (x : Sorted K),
      \cardinality (insert a x) = (\increment \cardinality x).
Proof.
  intros K E R O a x.
  (* [insert a x] and the union with [singleton a] differ as maps but
   * coincide as multisets, and coinciding multisets have one size.
   *)
  lemma k
    : Map.Avl.Annotated.Coincident Nat0.Fast.Zero (insert &a &x) (union (singleton &a) &x).
  {
    unfold Map.Avl.Annotated.Coincident in |- *.
    intro u.
    lemma g : count &u (insert &a &x) = count &u (union (singleton &a) &x).
    {
      leibniz
        -> (insertion.specification &a &x &u),
        -> (union.specification (singleton &a) &x &u),
        -> (singleton.specification &a &u)
        in |- *.
      ipso (Nat0.Fast.Law.addition.commutativity _ _).
    }
    ipso &g.
  }
  let proof s
    : \cardinality (insert &a &x) = \cardinality (union (singleton &a) &x)
    := @Map.Avl.Annotated.Law.sum.congruence
        &K &E &R &O Nat0.Fast (\add) Nat0.Fast.Zero _ _ _ &k.
  leibniz
    -> &s,
    -> (size.additivity (singleton &a) &x)
    in |- *.
  unfold (\cardinality _), Multiset_Sorted_sized in |- *.
  let proof o
    : size (singleton &a) = Nat0.Fast.Positive Nat.Fast.Unity
    := Identity.reflexivity _.
  leibniz &o in |- *.
  mutatis mutandis (Nat0.Fast -> Nat0), (Nat.Fast -> Nat) in |- *.
  ipso (symm (Nat0.Law.incrementation.specification (Nat0.Fast.convert.into.nat0 (size &x)))).
Qed.

End size. (* Multiset.Sorted.Law.size *)

Module conversion. (* Multiset.Sorted.Law.conversion *)

Module from. (* Multiset.Sorted.Law.conversion.from *)

(* Inserting the elements of [l] into [x] adds their count to the count in
 * [x].
 *)
(* Multiset.Sorted.Law.conversion.from.accumulation *)
Lemma accumulation
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (l : \List[K]) (x : Sorted K),
      count u (List.fold.left (fun (y : Sorted K) (a : K) . insert a y) x l)
      = count u x \add List.count (fun (b : K) . (b == u)) l.
Proof.
  intros K E R O u l.
  match &l with | | a l' by IH end per List.induction.
  - intro x.
    unfold List.fold.left, List.count in |- *.
    match (Nat0.Fast.Law.addition.identity (count &u &x)) with | _ r end.
    ipso &r.
  - intro x.
    let proof f
      : List.fold.left (fun (y : Sorted &K) (b : &K) . insert b y) &x (&a :: &l')
        = List.fold.left (fun (y : Sorted &K) (b : &K) . insert b y) (insert &a &x) &l'
      := Identity.reflexivity _.
    let proof e
      : List.count (fun (b : &K) . (b == &u)) (&a :: &l')
        = List.count (fun (b : &K) . (b == &u)) (&a :: [])
          \add List.count (fun (b : &K) . (b == &u)) &l'
      := List.Law.counting.additivity.over.concatenation _ (&a :: []) &l'.
    let proof s
      : List.count (fun (b : &K) . (b == &u)) (&a :: [])
        = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&a == &u)
      := List.Law.counting.replication _ (Nat0.Fast.Positive Nat.Fast.Unity) &a.
    leibniz
      -> &f,
      -> (&IH (insert &a &x)),
      -> (insertion.specification &a &x &u),
      -> &e,
      -> &s
      in |- *.
    ipso
      (Nat0.Fast.Law.addition.associativity
        (count &u &x)
        (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&a == &u))
        (List.count (fun (b : &K) . (b == &u)) &l')).
Qed.

(* Multiset.Sorted.Law.conversion.from.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (l : \List[K]) (u : K),
      count u (convert.from.list l) = List.count (fun (b : K) . (b == u)) l.
Proof.
  intros K E R O l u.
  unfold convert.from.list in |- *.
  leibniz
    -> (conversion.from.accumulation &u &l empty),
    -> (emptiness.specification &u)
    in |- *.
  match (Nat0.Fast.Law.addition.identity (List.count (fun (b : &K) . (b == &u)) &l))
    with | z _ end.
  ipso &z.
Qed.

End from. (* Multiset.Sorted.Law.conversion.from *)

Module into. (* Multiset.Sorted.Law.conversion.into *)

(* Multiset.Sorted.Law.conversion.into.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (x : Sorted K) (u : K),
      List.count (fun (b : K) . (b == u)) (convert.into.list x) = count u x.
Proof.
  intros K E R O x u.
  let proof e
    : count &u &x
      = List.summation (\add) Nat0.Fast.Zero
          (fun (p : Product &K Nat0.Fast) .
            Support.iverson Nat0.Fast.Zero (\pi_2 p)
              ((\pi_1 p) == &u))
          (Map.Avl.convert.into.list &x)
    := @Map.Avl.Annotated.Law.annotation.expansion &K &E &R &O Nat0.Fast (\add) Nat0.Fast.Zero _ &u &x.
  leibniz &e in |- *.
  unfold convert.into.list in |- *.
  let ps := Map.Avl.convert.into.list &x in |- *.
  let proof ps := &ps.
  extro &ps.
  intro ps.
  match &ps with | | q ps' by IH end per List.induction.
  - quod idem est.
  - let proof b
      : (&q :: &ps')
          \bind (fun (p : Product &K Nat0.Fast) . List.replicate (\pi_2 p) (\pi_1 p))
        = List.replicate (\pi_2 &q) (\pi_1 &q)
          ++ (&ps'
              \bind (fun (p : Product &K Nat0.Fast) . List.replicate (\pi_2 p) (\pi_1 p)))
      := Identity.reflexivity _.
    leibniz &b in |- *.
    leibniz
      (List.Law.counting.additivity.over.concatenation
        (fun (b : &K) . (b == &u))
        (List.replicate (\pi_2 &q) (\pi_1 &q))
        (&ps'
          \bind (fun (p : Product &K Nat0.Fast) . List.replicate (\pi_2 p) (\pi_1 p))))
      in |- *.
    leibniz &IH in |- *.
    let proof r
      : List.count (fun (b : &K) . (b == &u))
          (List.replicate (\pi_2 &q) (\pi_1 &q))
        = Support.iverson Nat0.Fast.Zero (\pi_2 &q)
            ((\pi_1 &q) == &u)
      := List.Law.counting.replication _ (\pi_2 &q) (\pi_1 &q).
    leibniz &r in |- *.
    quod idem est.
Qed.

End into. (* Multiset.Sorted.Law.conversion.into *)

End conversion. (* Multiset.Sorted.Law.conversion *)

Module iteration. (* Multiset.Sorted.Law.iteration *)

(* Multiset.Sorted.Law.iteration.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (x : Sorted K),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros K E R O x.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* Multiset.Sorted.Law.iteration *)

End Law. (* Multiset.Sorted.Law *)

End Sorted. (* Multiset.Sorted *)

#[export]
Abbreviation Sorted := Sorted.T.

End Multiset. (* Multiset *)

(* Instance search does not unfold a multiset into the map it is, so that a multiset finds the instances
 * of a multiset and a map of counts those of a map.
 *)
#[export]
Typeclasses Opaque Multiset.Sorted.

#[export]
Existing Instance Multiset.Sorted.Multiset_Sorted_iterable.

#[export]
Existing Instance Multiset.Sorted.Multiset_Sorted_sized.

(* The count is [Multiset.Sorted.size], every element counted as often as it occurs. *)
#[export]
Instance Multiset_Sorted_container
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R}, Container (Multiset.Sorted K) K :=
  fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Container.Contains := @Multiset.Sorted.Contains K E R O |}).

(* Under [Included], [intersection] is the greatest lower bound and [supremum] the least upper
 * bound.
 *)
#[export]
Instance Multiset_Sorted_intersection_supremum_lattice
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R},
      Lattice (@Multiset.Sorted.Included K E R O) (@Multiset.Sorted.intersection K E R O)
        (@Multiset.Sorted.supremum K E R O) :=
  fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Lattice.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Multiset.Sorted.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Multiset.Sorted.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := @Multiset.Sorted.Law.intersection.infimum K E R O
      ; Lattice.supremum := Multiset.Sorted.Law.supremum.characterization |}).

(* The empty multiset is included in every multiset. *)
#[export]
Instance Multiset_Sorted_intersection_supremum_bounded_below_lattice
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R},
      Lattice.Bounded.Below (@Multiset.Sorted.Included K E R O) (@Multiset.Sorted.intersection K E R O)
        (@Multiset.Sorted.supremum K E R O) Multiset.Sorted.empty :=
  fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Lattice.Bounded.Below.lattice := Multiset_Sorted_intersection_supremum_lattice
      ; Lattice.Bounded.Below.bottom := Multiset.Sorted.Law.inclusion.bottom |}).

#[export]
Instance Multiset_Sorted_intersection_supremum_distributive_lattice
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R},
      Lattice.Distributive (@Multiset.Sorted.Included K E R O) (@Multiset.Sorted.intersection K E R O)
        (@Multiset.Sorted.supremum K E R O) :=
  fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Lattice.Distributive.lattice := Multiset_Sorted_intersection_supremum_lattice
      ; Lattice.Distributive.distributivity :=
          @Multiset.Sorted.Law.supremum.left.distributivity.intersection K E R O |}).
