(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

(* A bag, or multiset, holds each element some number of times. *)
Module Bag. (* Bag *)

(* A bag of elements kept in the order [compare] decides: a sorted map from the
 * elements to [Nat0.Fast], read as annotated, so an element the map does not hold
 * occurs zero times, as one it holds at zero does.
 *)
Module Sorted. (* Bag.Sorted *)

(* Bag.Sorted.T *)
(* [forall {K : Type}, (K -> K -> Comparison) -> Type] *)
Definition T := fun {K : Type} (compare : K -> K -> Comparison) . Map.Sorted compare Nat0.Fast.

Abbreviation Sorted := T.

Local Open Scope principia_nat0_fast_scope.
Local Open Scope principia_list_scope.

(* Bag.Sorted.empty *)
(* [forall {K : Type} (compare : K -> K -> Comparison), Sorted compare] *)
Definition empty := fun {K : Type} (compare : K -> K -> Comparison) .
  @Map.Sorted.empty K compare Nat0.Fast.

(* How many times [a] occurs in [x]. *)
(* Bag.Sorted.count *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> Sorted compare -> Nat0.Fast] *)
Definition count := fun {K : Type} {compare : K -> K -> Comparison} (a : K) (x : Sorted compare) .
  Map.Sorted.Annotated.annotation Nat0.Fast.Zero a x.

(* Bag.Sorted.singleton *)
(* [forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Sorted compare]
 *)
Definition singleton
  := fun {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) .
  Map.Sorted.Annotated.singleton compare a (Nat0.Fast.Positive Nat.Fast.Unity).

(* One occurrence more of [a]. *)
(* Bag.Sorted.insert *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Sorted compare -> Sorted compare]
 *)
Definition insert
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) (x : Sorted compare) .
  Map.Sorted.insert a (++ count a x) x.

(* One occurrence fewer of [a], and none still where [a] has none. *)
(* Bag.Sorted.remove *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Sorted compare -> Sorted compare]
 *)
Definition remove
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) (x : Sorted compare) .
  Map.Sorted.insert a (Nat0.Fast.sub.saturating (count a x) (Nat0.Fast.Positive Nat.Fast.Unity)) x.

(* The number of elements, each counted as often as it occurs. *)
(* Bag.Sorted.size *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Sorted compare -> Nat0.Fast] *)
Definition size := fun {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare) .
  Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero x.

(* Each element as often as in [x] and [y] together. *)
(* Bag.Sorted.union *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Sorted compare -> Sorted compare -> Sorted compare]
 *)
Definition union
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) .
  Map.Sorted.Annotated.add Nat0.Fast.add Nat0.Fast.Zero x y.

(* Each count of [x] capped at the count in [y], which [scale] hands over as
 * the first argument.
 *)
(* Bag.Sorted.intersection *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Sorted compare -> Sorted compare -> Sorted compare] *)
Definition intersection := fun {K : Type} {compare : K -> K -> Comparison}
                            (x : Sorted compare) (y : Sorted compare) .
  Map.Sorted.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.min n c) (fun (k : K) . count k y) x.

(* Each element as often as in [x] or in [y], whichever is more. *)
(* Bag.Sorted.supremum *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Sorted compare -> Sorted compare -> Sorted compare]
 *)
Definition supremum
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) .
  Map.Sorted.Annotated.add Nat0.Fast.max Nat0.Fast.Zero x y.

(* Each count of [x] less the count in [y], down to zero at most. *)
(* Bag.Sorted.difference *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Sorted compare -> Sorted compare -> Sorted compare] *)
Definition difference := fun {K : Type} {compare : K -> K -> Comparison}
                          (x : Sorted compare) (y : Sorted compare) .
  Map.Sorted.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.sub.saturating n c) (fun (k : K) . count k y) x.

(* Every element occurs in [x] at most as often as in [y]. *)
(* Bag.Sorted.Included *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Sorted compare -> Sorted compare -> Prop] *)
Definition Included := fun {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare)
                        (y : Sorted compare) .
  forall (a : K), count a x <= count a y.

(* [a] occurs in [x] at least once. *)
(* Bag.Sorted.Contains *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> Sorted compare -> Prop] *)
Definition Contains := fun {K : Type} {compare : K -> K -> Comparison} (a : K) (x : Sorted compare) .
  ~ (count a x = Nat0.Fast.Zero).

Module test. (* Bag.Sorted.test *)

(* Whether [a] occurs in [x] at least once. *)
(* Bag.Sorted.test.member *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> Sorted compare -> Bool] *)
Definition member := fun {K : Type} {compare : K -> K -> Comparison} (a : K) (x : Sorted compare) .
  Support.test Nat0.Fast.Zero (count a x).

(* [x] is a sub-bag of [y] when nothing of [x] is left after [y] is taken
 * away.
 *)
(* Bag.Sorted.test.included *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Sorted compare -> Sorted compare -> Bool]
 *)
Definition included
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) .
  Map.Sorted.Annotated.test.coincident Nat0.Fast.Zero (difference x y) (empty compare).

End test. (* Bag.Sorted.test *)

(* Each element of [x] once. *)
(* Bag.Sorted.distinct *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Sorted compare -> Sorted compare] *)
Definition distinct := fun {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare) .
  Map.Sorted.Annotated.map
    (fun (n : Nat0.Fast) .
      Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
    x.

(* The occurrences of the elements [p] accepts: each count of [x] times one
 * or zero, which [scale] hands over as the second argument.
 *)
(* Bag.Sorted.filter *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, (K -> Bool) -> Sorted compare -> Sorted compare] *)
Definition filter := fun {K : Type} {compare : K -> K -> Comparison}
                      (p : K -> Bool) (x : Sorted compare) .
  Map.Sorted.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.mul n c)
    (fun (k : K) . Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (p k))
    x.

Module convert. (* Bag.Sorted.convert *)

Module into. (* Bag.Sorted.convert.into *)

(* Each element as many times as it occurs, the elements in their order. *)
(* Bag.Sorted.convert.into.list *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Sorted compare -> List K] *)
Definition list := fun {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare) .
  List.bind (Map.Sorted.convert.into.list x)
    (fun (p : Product K Nat0.Fast) . List.replicate (Product.second p) (Product.first p)).

End into. (* Bag.Sorted.convert.into *)

Module from. (* Bag.Sorted.convert.from *)

(* Each element of [l] inserted in turn. *)
(* Bag.Sorted.convert.from.list *)
(* [forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop},
 *   Ordered compare lt -> List K -> Sorted compare]
 *)
Definition list
  := fun {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop} {C : Ordered compare lt}
      (l : List K) .
  List.fold.left (fun (x : Sorted compare) (a : K) . insert a x) (empty compare) l.

End from. (* Bag.Sorted.convert.from *)

End convert. (* Bag.Sorted.convert *)

(* [scale] reads each count through [times], so a count of zero stays zero
 * where [times] keeps zero at zero.
 *)
(* Bag.Sorted.scaling *)
Lemma scaling
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (times : Nat0.Fast -> Nat0.Fast -> Nat0.Fast) (f : K -> Nat0.Fast) (u : K) (x : Sorted compare),
      (forall (c : Nat0.Fast), times c Nat0.Fast.Zero = Nat0.Fast.Zero) ->
      count u (Map.Sorted.Annotated.scale times f x) = times (f u) (count u x).
Proof.
  intros K compare lt C times f u x z.
  match &x with | introduction t p end.
  simpl count, Map.Sorted.Annotated.annotation, Map.Sorted.Annotated.scale, Map.Sorted.find,
    Map.Sorted.convert.into.avl in |- *.
  leibniz
    (Map.Sorted.Annotated.tree.revaluation.search
      (fun (k0 : &K) (a : Nat0.Fast) . &times (&f k0) a) &u &t)
    in |- *.
  match (Map.Sorted.tree.find &compare &u &t) with | | a end.
  - simpl in |- *.
    ipso (&z (&f &u)).
  - quod idem est.
Qed.

Module emptiness. (* Bag.Sorted.emptiness *)

(* Bag.Sorted.emptiness.specification *)
Theorem specification
  : forall {K : Type} (compare : K -> K -> Comparison) (u : K), count u (empty compare) = Nat0.Fast.Zero.
Proof.
  intros K compare u.
  ipso (Map.Sorted.Annotated.annotation.emptiness &compare Nat0.Fast.Zero &u).
Qed.

End emptiness. (* Bag.Sorted.emptiness *)

Module singleton. (* Bag.Sorted.singleton *)

(* Bag.Sorted.singleton.specification *)
Theorem specification
  : forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) (u : K),
      count u (singleton compare a)
      = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Ordered.equal_to compare a u).
Proof.
  intros K compare lt C a u.
  ipso (Map.Sorted.Annotated.singleton.specification &compare Nat0.Fast.Zero &a (Nat0.Fast.Positive Nat.Fast.Unity) &u).
Qed.

End singleton. (* Bag.Sorted.singleton *)

Module insertion. (* Bag.Sorted.insertion *)

(* Bag.Sorted.insertion.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) (x : Sorted compare) (u : K),
      count u (insert a x)
      = count u x + Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Ordered.equal_to compare a u).
Proof.
  intros K compare lt C a x u.
  let proof e
    : count &u (insert &a &x)
      = Support.iverson (count &u &x) (++ count &a &x) (Ordered.equal_to &compare &a &u)
    := Map.Sorted.Annotated.annotation.insertion Nat0.Fast.Zero &a (++ count &a &x) &u &x.
  leibniz &e in |- *.
  match (Ordered.equal_to &compare &a &u) with | | end |- c.
  - modus aequans (Ordered.comparison.equality.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    simpl Support.iverson in |- *.
    mutatis mutandis in |- *.
    let n := Nat0.Fast.convert.into.nat0 (count &u &x) in |- *.
    leibniz (Nat0.incrementation.specification &n),
            (Nat0.addition.commutativity Nat.One &n) in |- *.
    quod idem est.
  - simpl Support.iverson in |- *.
    match (Nat0.Fast.addition.identity (count &u &x)) with | _ r end.
    ipso &r.
Qed.

(* Bag.Sorted.insertion.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) (x : Sorted compare) (x' : Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (insert a x) (insert a x').
Proof.
  intros K compare lt C a x x' h.
  simpl Map.Sorted.Annotated.Coincident in &h |- *.
  intro u.
  lemma g : count &u (insert &a &x) = count &u (insert &a &x').
  {
    let proof e : count &u &x = count &u &x' := &h &u.
    leibniz (insertion.specification &a &x &u), (insertion.specification &a &x' &u), &e in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

End insertion. (* Bag.Sorted.insertion *)

Module removal. (* Bag.Sorted.removal *)

(* Bag.Sorted.removal.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) (x : Sorted compare) (u : K),
      count u (remove a x)
      = Nat0.Fast.sub.saturating (count u x)
          (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Ordered.equal_to compare a u)).
Proof.
  intros K compare lt C a x u.
  let proof e
    : count &u (remove &a &x)
      = Support.iverson (count &u &x)
          (Nat0.Fast.sub.saturating (count &a &x) (Nat0.Fast.Positive Nat.Fast.Unity))
          (Ordered.equal_to &compare &a &u)
    := Map.Sorted.Annotated.annotation.insertion Nat0.Fast.Zero &a
         (Nat0.Fast.sub.saturating (count &a &x) (Nat0.Fast.Positive Nat.Fast.Unity)) &u &x.
  leibniz &e in |- *.
  match (Ordered.equal_to &compare &a &u) with | | end |- c.
  - modus aequans (Ordered.comparison.equality.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    quod idem est.
  - simpl Support.iverson in |- *.
    mutatis mutandis in |- *.
    ipso (Nat0.subtraction.saturating.right.identity (Nat0.Fast.convert.into.nat0 (count &u &x))).
Qed.

(* Bag.Sorted.removal.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) (x : Sorted compare) (x' : Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (remove a x) (remove a x').
Proof.
  intros K compare lt C a x x' h.
  simpl Map.Sorted.Annotated.Coincident in &h |- *.
  intro u.
  lemma g : count &u (remove &a &x) = count &u (remove &a &x').
  {
    let proof e : count &u &x = count &u &x' := &h &u.
    leibniz (removal.specification &a &x &u), (removal.specification &a &x' &u), &e in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

End removal. (* Bag.Sorted.removal *)

Module union. (* Bag.Sorted.union *)

(* Bag.Sorted.union.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) (u : K),
      count u (union x y) = count u x + count u y.
Proof.
  intros K compare lt C x y u.
  ipso (@Map.Sorted.Annotated.addition.specification &K &compare &lt &C Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _ &x &y &u).
Qed.

(* Bag.Sorted.union.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (x' : Sorted compare) (y : Sorted compare) (y' : Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (union x y) (union x' y').
Proof.
  intros K compare lt C x x' y y' hx hy.
  ipso
    (@Map.Sorted.Annotated.addition.congruence &K &compare &lt &C Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _
      &x &x' &y &y' &hx &hy).
Qed.

End union. (* Bag.Sorted.union *)

Module intersection. (* Bag.Sorted.intersection *)

(* Bag.Sorted.intersection.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) (u : K),
      count u (intersection x y) = Nat0.Fast.min (count u x) (count u y).
Proof.
  intros K compare lt C x y u.
  lemma annihilation : forall (c : Nat0.Fast), Nat0.Fast.min 0 c = 0.
  {
    intros c.
    mutatis mutandis in |- *.
    ipso (Nat0.minimum.left.annihilation _).
  }
  ipso
    (scaling (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.min n c) (fun (k : &K) . count k &y)
      &u &x &annihilation).
Qed.

(* Bag.Sorted.intersection.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (x' : Sorted compare) (y : Sorted compare) (y' : Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (intersection x y) (intersection x' y').
Proof.
  intros K compare lt C x x' y y' hx hy.
  simpl Map.Sorted.Annotated.Coincident in &hx, &hy |- *.
  intro u.
  lemma g : count &u (intersection &x &y) = count &u (intersection &x' &y').
  {
    let proof ex : count &u &x = count &u &x' := &hx &u.
    let proof ey : count &u &y = count &u &y' := &hy &u.
    leibniz
      (intersection.specification &x &y &u), (intersection.specification &x' &y' &u), &ex, &ey
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

(* Bag.Sorted.intersection.infimum *)
Theorem infimum
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) (z : Sorted compare),
      Included z (intersection x y) <-> (Included z x /\ Included z y).
Proof.
  intros K compare lt C x y z.
  simpl Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro u.
      let proof b := &h &u.
      leibniz (intersection.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.transitivity _ _ _ &b
          (Ordered.minimum.left.projection (count &u &x) (count &u &y))).
    + intro u.
      let proof b := &h &u.
      leibniz (intersection.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.transitivity _ _ _ &b
          (Ordered.minimum.right.projection (count &u &x) (count &u &y))).
  - intro h.
    match &h with | zx zy end.
    intro u.
    leibniz (intersection.specification &x &y &u) in |- *.
    ipso
      (Ordered.minimum.universality (count &u &z) (count &u &x) (count &u &y) (&zx &u) (&zy &u)).
Qed.

End intersection. (* Bag.Sorted.intersection *)

Module supremum. (* Bag.Sorted.supremum *)

(* Bag.Sorted.supremum.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) (u : K),
      count u (supremum x y) = Nat0.Fast.max (count u x) (count u y).
Proof.
  intros K compare lt C x y u.
  ipso
    (@Map.Sorted.Annotated.addition.specification
      &K &compare &lt &C Nat0.Fast Nat0.Fast.max Nat0.Fast.Zero _ &x &y &u).
Qed.

(* Bag.Sorted.supremum.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (x' : Sorted compare) (y : Sorted compare) (y' : Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (supremum x y) (supremum x' y').
Proof.
  intros K compare lt C x x' y y' hx hy.
  simpl Map.Sorted.Annotated.Coincident in &hx, &hy |- *.
  intro u.
  lemma g : count &u (supremum &x &y) = count &u (supremum &x' &y').
  {
    let proof ex : count &u &x = count &u &x' := &hx &u.
    let proof ey : count &u &y = count &u &y' := &hy &u.
    leibniz
      (supremum.specification &x &y &u), (supremum.specification &x' &y' &u), &ex, &ey
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

(* Bag.Sorted.supremum.characterization *)
Theorem characterization
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) (z : Sorted compare),
      Included (supremum x y) z <-> (Included x z /\ Included y z).
Proof.
  intros K compare lt C x y z.
  simpl Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro u.
      let proof b := &h &u.
      leibniz (supremum.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.transitivity _ _ _
          (Ordered.maximum.left.injection (count &u &x) (count &u &y)) &b).
    + intro u.
      let proof b := &h &u.
      leibniz (supremum.specification &x &y &u) in &b.
      ipso
        (Closure.Reflexive.transitivity _ _ _
          (Ordered.maximum.right.injection (count &u &x) (count &u &y)) &b).
  - intro h.
    match &h with | xz yz end.
    intro u.
    leibniz (supremum.specification &x &y &u) in |- *.
    ipso
      (Ordered.maximum.universality (count &u &z) (count &u &x) (count &u &y) (&xz &u) (&yz &u)).
Qed.

Module left. (* Bag.Sorted.supremum.left *)

Module distributivity. (* Bag.Sorted.supremum.left.distributivity *)

(* Count by count, this is [min] distributing over [max] in [Nat0.Fast]. *)
(* Bag.Sorted.supremum.left.distributivity.intersection *)
Local Lemma intersection
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) (z : Sorted compare),
      Included (intersection x (supremum y z)) (supremum (intersection x y) (intersection x z))
      /\ Included (supremum (intersection x y) (intersection x z)) (intersection x (supremum y z)).
Proof.
  intros K compare lt C x y z.
  simpl Included in |- *.
  divide et impera.
  - intro u.
    leibniz
      (intersection.specification &x (supremum &y &z) &u),
      (supremum.specification &y &z &u),
      (supremum.specification (intersection &x &y) (intersection &x &z) &u),
      (intersection.specification &x &y &u),
      (intersection.specification &x &z &u)
      in |- *.
    let proof d :=
      Lattice.Distributive.meeting.left.distributivity.over.joining
        (count &u &x) (count &u &y) (count &u &z).
    simpl Lattice.Equivalent in &d.
    match &d with | forth _ end.
    ipso &forth.
  - intro u.
    leibniz
      (intersection.specification &x (supremum &y &z) &u),
      (supremum.specification &y &z &u),
      (supremum.specification (intersection &x &y) (intersection &x &z) &u),
      (intersection.specification &x &y &u),
      (intersection.specification &x &z &u)
      in |- *.
    let proof d :=
      Lattice.Distributive.meeting.left.distributivity.over.joining
        (count &u &x) (count &u &y) (count &u &z).
    simpl Lattice.Equivalent in &d.
    match &d with | _ back end.
    ipso &back.
Qed.

End distributivity. (* Bag.Sorted.supremum.left.distributivity *)

End left. (* Bag.Sorted.supremum.left *)

End supremum. (* Bag.Sorted.supremum *)

Module difference. (* Bag.Sorted.difference *)

(* Bag.Sorted.difference.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare) (u : K),
      count u (difference x y) = Nat0.Fast.sub.saturating (count u x) (count u y).
Proof.
  intros K compare lt C x y u.
  lemma floor : forall (c : Nat0.Fast), Nat0.Fast.sub.saturating 0 c = 0.
  {
    intros c.
    mutatis mutandis in |- *.
    ipso (Nat0.subtraction.saturating.truncation (Nat0.order.bottom _)).
  }
  ipso
    (scaling (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.sub.saturating n c)
      (fun (k : &K) . count k &y) &u &x &floor).
Qed.

(* Bag.Sorted.difference.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (x' : Sorted compare) (y : Sorted compare) (y' : Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (difference x y) (difference x' y').
Proof.
  intros K compare lt C x x' y y' hx hy.
  simpl Map.Sorted.Annotated.Coincident in &hx, &hy |- *.
  intro u.
  lemma g : count &u (difference &x &y) = count &u (difference &x' &y').
  {
    let proof ex : count &u &x = count &u &x' := &hx &u.
    let proof ey : count &u &y = count &u &y' := &hy &u.
    leibniz
      (difference.specification &x &y &u), (difference.specification &x' &y' &u), &ex, &ey
      in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

End difference. (* Bag.Sorted.difference *)

Module inclusion. (* Bag.Sorted.inclusion *)

(* Bag.Sorted.inclusion.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare),
      test.included x y = true <-> (forall (a : K), count a x <= count a y).
Proof.
  intros K compare lt C x y.
  let proof r
    : test.included &x &y = true
      <-> Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (difference &x &y) (empty &compare)
    := Map.Sorted.Annotated.coincidence.reflection Nat0.Fast.Zero (difference &x &y) (empty &compare).
  divide et impera.
  - intros i a.
    modus aequans &r, &i |- k.
    simpl Map.Sorted.Annotated.Coincident in &k.
    let proof e : count &a (difference &x &y) = count &a (empty &compare) := &k &a.
    leibniz (difference.specification &x &y &a), (emptiness.specification &compare &a) in &e.
    mutatis mutandis in &e |- *.
    ipso (modus aequans (Nat0.subtraction.saturating.zero.specification _ _), &e).
  - intro l.
    lemma k : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (difference &x &y) (empty &compare).
    {
      simpl Map.Sorted.Annotated.Coincident in |- *.
      intro a.
      lemma g : count &a (difference &x &y) = count &a (empty &compare).
      {
        leibniz (difference.specification &x &y &a), (emptiness.specification &compare &a) in |- *.
        let proof h := &l &a.
        mutatis mutandis in &h |- *.
        ipso (Nat0.subtraction.saturating.truncation &h).
      }
      ipso &g.
    }
    ipso (modus aequans &r, &k).
Qed.

(* Bag.Sorted.inclusion.reflexivity *)
Theorem reflexivity
  : forall {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare), Included x x.
Proof.
  intros K compare x.
  simpl Included in |- *.
  intro a.
  ipso (Closure.Reflexive.reflexivity (count &a &x)).
Qed.

(* Bag.Sorted.inclusion.transitivity *)
Theorem transitivity
  : forall {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare) (y : Sorted compare)
      (z : Sorted compare),
      Included x y -> Included y z -> Included x z.
Proof.
  intros K compare x y z xy yz.
  simpl Included in &xy, &yz |- *.
  intro a.
  ipso (Closure.Reflexive.transitivity _ _ _ (&xy &a) (&yz &a)).
Qed.

(* Bag.Sorted.inclusion.bottom *)
Theorem bottom
  : forall {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare), Included (empty compare) x.
Proof.
  intros K compare x.
  simpl Included in |- *.
  intro a.
  leibniz (emptiness.specification &compare &a) in |- *.
  mutatis mutandis in |- *.
  ipso (Nat0.order.bottom (Nat0.Fast.convert.into.nat0 (count &a &x))).
Qed.

End inclusion. (* Bag.Sorted.inclusion *)

Module membership. (* Bag.Sorted.membership *)

(* Bag.Sorted.membership.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} (a : K) (x : Sorted compare),
      test.member a x = true <-> ~ (count a x = Nat0.Fast.Zero).
Proof.
  intros K compare a x.
  ipso (Support.testing.reflection Nat0.Fast.Zero (count &a &x)).
Qed.

(* Bag.Sorted.membership.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} (a : K) (x : Sorted compare),
      Assert (test.member a x) <-> Contains a x.
Proof.
  intros K compare a x.
  ipso
    (Biconditional.transitivity
      (Assert.specification (test.member &a &x)) (membership.specification &a &x)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Bag.Sorted.membership.reflection) :: known ().

End membership. (* Bag.Sorted.membership *)

Module distinct. (* Bag.Sorted.distinct *)

(* Bag.Sorted.distinct.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare) (u : K),
      count u (distinct x)
      = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (test.member u x).
Proof.
  intros K compare x u.
  ipso
    (Map.Sorted.Annotated.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (fun (n : Nat0.Fast) .
        Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
      &u &x (Identity.reflexivity Nat0.Fast.Zero)).
Qed.

(* Bag.Sorted.distinct.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare) (x' : Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (distinct x) (distinct x').
Proof.
  intros K compare x x' h.
  ipso
    (Map.Sorted.Annotated.mapping.congruence Nat0.Fast.Zero Nat0.Fast.Zero
      (fun (n : Nat0.Fast) .
        Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
      &x &x' (Identity.reflexivity Nat0.Fast.Zero) &h).
Qed.

End distinct. (* Bag.Sorted.distinct *)

Module filtering. (* Bag.Sorted.filtering *)

(* Bag.Sorted.filtering.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (p : K -> Bool) (x : Sorted compare) (u : K),
      count u (filter p x) = Support.iverson Nat0.Fast.Zero (count u x) (p u).
Proof.
  intros K compare lt C p x u.
  let proof e
    : count &u (filter &p &x)
      = Nat0.Fast.mul (count &u &x) (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&p &u))
    := scaling
         (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.mul n c)
         (fun (k : &K) . Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (&p k))
         &u &x (fun (c : Nat0.Fast) . Identity.reflexivity Nat0.Fast.Zero).
  leibniz &e in |- *.
  match (&p &u) with | | end.
  - simpl Support.iverson in |- *.
    match (Nat0.Fast.multiplication.identity (count &u &x)) with | _ r end.
    ipso &r.
  - simpl Support.iverson in |- *.
    match (Nat0.Fast.multiplication.annihilation (count &u &x)) with | _ r end.
    ipso &r.
Qed.

(* Bag.Sorted.filtering.congruence *)
Theorem congruence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (p : K -> Bool) (x : Sorted compare) (x' : Sorted compare),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (filter p x) (filter p x').
Proof.
  intros K compare lt C p x x' h.
  simpl Map.Sorted.Annotated.Coincident in &h |- *.
  intro u.
  lemma g : count &u (filter &p &x) = count &u (filter &p &x').
  {
    let proof e : count &u &x = count &u &x' := &h &u.
    leibniz (filtering.specification &p &x &u), (filtering.specification &p &x' &u), &e in |- *.
    quod idem est.
  }
  ipso &g.
Qed.

End filtering. (* Bag.Sorted.filtering *)

Module size. (* Bag.Sorted.size *)

(* Bag.Sorted.size.emptiness *)
Theorem emptiness
  : forall {K : Type} (compare : K -> K -> Comparison), size (empty compare) = Nat0.Fast.Zero.
Proof.
  intros K compare.
  ipso (Map.Sorted.Annotated.sum.emptiness &compare Nat0.Fast.add Nat0.Fast.Zero).
Qed.

(* Bag.Sorted.size.additivity *)
Theorem additivity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (y : Sorted compare),
      size (union x y) = size x + size y.
Proof.
  intros K compare lt C x y.
  ipso (@Map.Sorted.Annotated.sum.additivity &K &compare &lt &C Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _ &x &y).
Qed.

(* Bag.Sorted.size.insertion *)
Theorem insertion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (a : K) (x : Sorted compare),
      size (insert a x) = ++ size x.
Proof.
  intros K compare lt C a x.
  (* [insert a x] and the union with [singleton compare a] differ as maps but
   * coincide as bags, and coinciding bags have one size.
   *)
  lemma k
    : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (insert &a &x) (union (singleton &compare &a) &x).
  {
    simpl Map.Sorted.Annotated.Coincident in |- *.
    intro u.
    lemma g : count &u (insert &a &x) = count &u (union (singleton &compare &a) &x).
    {
      leibniz
        (insertion.specification &a &x &u),
        (union.specification (singleton &compare &a) &x &u),
        (singleton.specification &compare &a &u)
        in |- *.
      ipso (Nat0.Fast.addition.commutativity _ _).
    }
    ipso &g.
  }
  let proof s : size (insert &a &x) = size (union (singleton &compare &a) &x)
    := @Map.Sorted.Annotated.sum.congruence
         &K &compare &lt &C Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _ _ _ &k.
  leibniz &s, (size.additivity (singleton &compare &a) &x) in |- *.
  let proof o : size (singleton &compare &a) = Nat0.Fast.Positive Nat.Fast.Unity
    := Identity.reflexivity _.
  leibniz &o in |- *.
  mutatis mutandis in |- *.
  ipso (symm (Nat0.incrementation.specification (Nat0.Fast.convert.into.nat0 (size &x)))).
Qed.

End size. (* Bag.Sorted.size *)

Module conversion. (* Bag.Sorted.conversion *)

Module from. (* Bag.Sorted.conversion.from *)

(* Inserting the elements of [l] into [x] adds their count to the count in
 * [x].
 *)
(* Bag.Sorted.conversion.from.accumulation *)
Lemma accumulation
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (u : K) (l : List K) (x : Sorted compare),
      count u (List.fold.left (fun (y : Sorted compare) (a : K) . insert a y) x l)
      = count u x + List.count (fun (b : K) . Ordered.equal_to compare b u) l.
Proof.
  intros K compare lt C u l.
  match &l with | | a l' by IH end per List.induction.
  - intro x.
    simpl List.fold.left, List.count in |- *.
    match (Nat0.Fast.addition.identity (count &u &x)) with | _ r end.
    ipso &r.
  - intro x.
    let proof f
      : List.fold.left (fun (y : Sorted &compare) (b : &K) . insert b y) &x (&a :: &l')
        = List.fold.left (fun (y : Sorted &compare) (b : &K) . insert b y) (insert &a &x) &l'
      := Identity.reflexivity _.
    let proof e
      : List.count (fun (b : &K) . Ordered.equal_to &compare b &u) (&a :: &l')
        = List.count (fun (b : &K) . Ordered.equal_to &compare b &u) (&a :: [])
          + List.count (fun (b : &K) . Ordered.equal_to &compare b &u) &l'
      := List.counting.additivity.over.concatenation _ (&a :: []) &l'.
    let proof s
      : List.count (fun (b : &K) . Ordered.equal_to &compare b &u) (&a :: [])
        = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Ordered.equal_to &compare &a &u)
      := List.counting.replication _ (Nat0.Fast.Positive Nat.Fast.Unity) &a.
    leibniz &f, (&IH (insert &a &x)), (insertion.specification &a &x &u), &e, &s in |- *.
    ipso
      (Nat0.Fast.addition.associativity
        (count &u &x)
        (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Ordered.equal_to &compare &a &u))
        (List.count (fun (b : &K) . Ordered.equal_to &compare b &u) &l')).
Qed.

(* Bag.Sorted.conversion.from.specification *)
Theorem specification
  : forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop} {C : Ordered compare lt}
      (l : List K) (u : K),
      count u (convert.from.list compare l) = List.count (fun (b : K) . Ordered.equal_to compare b u) l.
Proof.
  intros K compare lt C l u.
  simpl convert.from.list in |- *.
  leibniz
    (conversion.from.accumulation &u &l (empty &compare)), (emptiness.specification &compare &u)
    in |- *.
  match (Nat0.Fast.addition.identity (List.count (fun (b : &K) . Ordered.equal_to &compare b &u) &l))
    with | z _ end.
  ipso &z.
Qed.

End from. (* Bag.Sorted.conversion.from *)

Module into. (* Bag.Sorted.conversion.into *)

(* Bag.Sorted.conversion.into.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (x : Sorted compare) (u : K),
      List.count (fun (b : K) . Ordered.equal_to compare b u) (convert.into.list x) = count u x.
Proof.
  intros K compare lt C x u.
  let proof e
    : count &u &x
      = List.summation Nat0.Fast.add Nat0.Fast.Zero
          (fun (p : Product &K Nat0.Fast) .
            Support.iverson Nat0.Fast.Zero (Product.second p)
              (Ordered.equal_to &compare (Product.first p) &u))
          (Map.Sorted.convert.into.list &x)
    := @Map.Sorted.Annotated.annotation.expansion &K &compare &lt &C Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _ &u &x.
  leibniz &e in |- *.
  simpl convert.into.list in |- *.
  let ps := Map.Sorted.convert.into.list &x in |- *.
  let proof ps := &ps.
  extro &ps.
  intro ps.
  match &ps with | | q ps' by IH end per List.induction.
  - quod idem est.
  - let proof b
      : List.bind (&q :: &ps')
          (fun (p : Product &K Nat0.Fast) . List.replicate (Product.second p) (Product.first p))
        = List.replicate (Product.second &q) (Product.first &q)
          ++ List.bind &ps'
               (fun (p : Product &K Nat0.Fast) . List.replicate (Product.second p) (Product.first p))
      := Identity.reflexivity _.
    leibniz &b in |- *.
    leibniz
      (List.counting.additivity.over.concatenation
        (fun (b : &K) . Ordered.equal_to &compare b &u)
        (List.replicate (Product.second &q) (Product.first &q))
        (List.bind &ps'
          (fun (p : Product &K Nat0.Fast) . List.replicate (Product.second p) (Product.first p))))
      in |- *.
    leibniz &IH in |- *.
    let proof r
      : List.count (fun (b : &K) . Ordered.equal_to &compare b &u)
          (List.replicate (Product.second &q) (Product.first &q))
        = Support.iverson Nat0.Fast.Zero (Product.second &q)
            (Ordered.equal_to &compare (Product.first &q) &u)
      := List.counting.replication _ (Product.second &q) (Product.first &q).
    leibniz &r in |- *.
    quod idem est.
Qed.

End into. (* Bag.Sorted.conversion.into *)

End conversion. (* Bag.Sorted.conversion *)

(* A bag walks as the list of its elements, each as many times as it occurs. *)
Instance Bag_Sorted_iterable
  : forall {K : Type} {compare : K -> K -> Comparison}, Iterable (Sorted compare) K :=
  fun (K : Type) (compare : K -> K -> Comparison) .
    ({| Iterable.State := List K
      ; Iterable.seed := fun (x : Sorted compare) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List K) . List.pop l ; Iterator.wf := List.wf |} |}).

Module iteration. (* Bag.Sorted.iteration *)

(* Bag.Sorted.iteration.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} (x : Sorted compare),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros K compare x.
  ipso (List.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* Bag.Sorted.iteration *)

End Sorted. (* Bag.Sorted *)

Abbreviation Sorted := Sorted.T.

End Bag. (* Bag *)

(* Instance search does not unfold a bag into the map it is, so that a bag finds the instances
 * of a bag and a map of counts those of a map.
 *)
#[export] Typeclasses Opaque Bag.Sorted.T.

Existing Instance Bag.Sorted.Bag_Sorted_iterable.

(* The count is [Bag.Sorted.size], every element counted as often as it occurs. *)
Instance Bag_Sorted_sized
  : forall {K : Type} {compare : K -> K -> Comparison}, Sized (Bag.Sorted compare) :=
  fun (K : Type) (compare : K -> K -> Comparison) .
    ({| Sized.cardinality := @Bag.Sorted.size K compare |}).

Instance Bag_Sorted_container
  : forall {K : Type} {compare : K -> K -> Comparison}, Container (Bag.Sorted compare) K :=
  fun (K : Type) (compare : K -> K -> Comparison) .
    ({| Container.Contains := @Bag.Sorted.Contains K compare |}).

(* Under [Included], [intersection] is the greatest lower bound and [supremum] the least upper
 * bound.
 *)
#[export] Instance Bag_Sorted_intersection_supremum_lattice
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt},
      Lattice (@Bag.Sorted.Included K compare) (@Bag.Sorted.intersection K compare)
        (@Bag.Sorted.supremum K compare lt C) :=
  fun (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt) .
    ({| Lattice.pre :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Bag.Sorted.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Bag.Sorted.inclusion.transitivity |} |}
      ; Lattice.infimum := @Bag.Sorted.intersection.infimum K compare lt C
      ; Lattice.supremum := Bag.Sorted.supremum.characterization |}).

(* The empty bag is included in every bag. *)
#[export] Instance Bag_Sorted_intersection_supremum_bounded_below_lattice
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt},
      Lattice.Bounded.Below (@Bag.Sorted.Included K compare) (@Bag.Sorted.intersection K compare)
        (@Bag.Sorted.supremum K compare lt C) (Bag.Sorted.empty compare) :=
  fun (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt) .
    ({| Lattice.Bounded.Below.lattice := Bag_Sorted_intersection_supremum_lattice
      ; Lattice.Bounded.Below.bottom := Bag.Sorted.inclusion.bottom |}).

#[export] Instance Bag_Sorted_intersection_supremum_distributive_lattice
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt},
      Lattice.Distributive (@Bag.Sorted.Included K compare) (@Bag.Sorted.intersection K compare)
        (@Bag.Sorted.supremum K compare lt C) :=
  fun (K : Type) (compare : K -> K -> Comparison) (lt : K -> K -> Prop) (C : Ordered compare lt) .
    ({| Lattice.Distributive.lattice := Bag_Sorted_intersection_supremum_lattice
      ; Lattice.Distributive.distributivity :=
          @Bag.Sorted.supremum.left.distributivity.intersection K compare lt C |}).
