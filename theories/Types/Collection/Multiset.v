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

(* A multiset holds each element some number of times. *)
Module Multiset. (* Multiset *)

(* A multiset of elements kept in the order of the elements: a sorted map from the
 * elements to [Nat0.Fast], read as annotated, so an element the map does not hold
 * occurs zero times, as one it holds at zero does.
 *)
Module Sorted. (* Multiset.Sorted *)

(* Multiset.Sorted.T *)
(* [forall (K : Type) {E : Comparable K} {lt : K -> K -> Prop}, Ordered lt -> Type] *)
Definition T
  := fun (K : Type) {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} .
  Map.Sorted K Nat0.Fast.

Abbreviation Sorted := T.

Local Open Scope principia_nat0_fast_scope.
Local Open Scope principia_list_scope.

(* Multiset.Sorted.empty *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K]
 *)
Definition empty := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} .
  @Map.Sorted.empty K E lt O Nat0.Fast.

(* How many times [a] occurs in [x]. *)
(* Multiset.Sorted.count *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> K -> Sorted K -> Nat0.Fast]
 *)
Definition count
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (a : K)
      (x : Sorted K) .
  Map.Sorted.Annotated.annotation Nat0.Fast.Zero a x.

(* Multiset.Sorted.singleton *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> K -> Sorted K]
 *)
Definition singleton
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) .
  Map.Sorted.Annotated.singleton a (Nat0.Fast.Positive Nat.Fast.Unity).

(* One occurrence more of [a]. *)
(* Multiset.Sorted.insert *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> K -> Sorted K -> Sorted K]
 *)
Definition insert
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) (x : Sorted K) .
  Map.Sorted.insert a (++ count a x) x.

(* One occurrence fewer of [a], and none still where [a] has none. *)
(* Multiset.Sorted.remove *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> K -> Sorted K -> Sorted K]
 *)
Definition remove
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) (x : Sorted K) .
  Map.Sorted.insert a (Nat0.Fast.sub.saturating (count a x) (Nat0.Fast.Positive Nat.Fast.Unity)) x.

(* The number of elements, each counted as often as it occurs. *)
(* Multiset.Sorted.size *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> Nat0.Fast]
 *)
Definition size
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (x : Sorted K) .
  Map.Sorted.Annotated.sum Nat0.Fast.add Nat0.Fast.Zero x.

(* Each element as often as in [x] and [y] together. *)
(* Multiset.Sorted.union *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> Sorted K -> Sorted K]
 *)
Definition union
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) .
  Map.Sorted.Annotated.add Nat0.Fast.add Nat0.Fast.Zero x y.

(* Each count of [x] capped at the count in [y], which [scale] hands over as
 * the first argument.
 *)
(* Multiset.Sorted.intersection *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> Sorted K -> Sorted K]
 *)
Definition intersection := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
                            (x : Sorted K) (y : Sorted K) .
  Map.Sorted.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . Ordered.min n c) (fun (k : K) . count k y) x.

(* Each element as often as in [x] or in [y], whichever is more. *)
(* Multiset.Sorted.supremum *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> Sorted K -> Sorted K]
 *)
Definition supremum
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) .
  Map.Sorted.Annotated.add Ordered.max Nat0.Fast.Zero x y.

(* Each count of [x] less the count in [y], down to zero at most. *)
(* Multiset.Sorted.difference *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> Sorted K -> Sorted K]
 *)
Definition difference := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
                          (x : Sorted K) (y : Sorted K) .
  Map.Sorted.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.sub.saturating n c) (fun (k : K) . count k y) x.

(* Every element occurs in [x] at most as often as in [y]. *)
(* Multiset.Sorted.Included *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> Sorted K -> Prop]
 *)
Definition Included
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (x : Sorted K)
      (y : Sorted K) .
  forall (a : K), count a x <= count a y.

(* [a] occurs in [x] at least once. *)
(* Multiset.Sorted.Contains *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> K -> Sorted K -> Prop]
 *)
Definition Contains
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (a : K)
      (x : Sorted K) .
  ~ (count a x = Nat0.Fast.Zero).

Module test. (* Multiset.Sorted.test *)

(* Whether [a] occurs in [x] at least once. *)
(* Multiset.Sorted.test.member *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> K -> Sorted K -> Bool]
 *)
Definition member
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (a : K)
      (x : Sorted K) .
  Support.test Nat0.Fast.Zero (count a x).

(* [x] is a submultiset of [y] when nothing of [x] is left after [y] is taken
 * away.
 *)
(* Multiset.Sorted.test.included *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> Sorted K -> Bool]
 *)
Definition included
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) .
  Map.Sorted.Annotated.test.coincident Nat0.Fast.Zero (difference x y) empty.

End test. (* Multiset.Sorted.test *)

(* Each element of [x] once. *)
(* Multiset.Sorted.distinct *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> Sorted K]
 *)
Definition distinct
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (x : Sorted K) .
  Map.Sorted.Annotated.map
    (fun (n : Nat0.Fast) .
      Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
    x.

(* The occurrences of the elements [p] accepts: each count of [x] times one
 * or zero, which [scale] hands over as the second argument.
 *)
(* Multiset.Sorted.filter *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> (K -> Bool) -> Sorted K -> Sorted K]
 *)
Definition filter := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
                      (p : K -> Bool) (x : Sorted K) .
  Map.Sorted.Annotated.scale
    (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.mul n c)
    (fun (k : K) . Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (p k))
    x.

Module convert. (* Multiset.Sorted.convert *)

Module into. (* Multiset.Sorted.convert.into *)

(* Each element as many times as it occurs, the elements in their order. *)
(* Multiset.Sorted.convert.into.list *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> Sorted K -> List K]
 *)
Definition list
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (x : Sorted K) .
  List.bind (Map.Sorted.convert.into.list x)
    (fun (p : Product K Nat0.Fast) . List.replicate (Product.second p) (Product.first p)).

End into. (* Multiset.Sorted.convert.into *)

Module from. (* Multiset.Sorted.convert.from *)

(* Each element of [l] inserted in turn. *)
(* Multiset.Sorted.convert.from.list *)
(* [forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop},
 *   Ordered lt -> List K -> Sorted K]
 *)
Definition list
  := fun {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (l : List K) .
  List.fold.left (fun (x : Sorted K) (a : K) . insert a x) empty l.

End from. (* Multiset.Sorted.convert.from *)

End convert. (* Multiset.Sorted.convert *)

(* A multiset walks as the list of its elements, each as many times as it occurs. *)
Instance Multiset_Sorted_iterable
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop}
      {O : Ordered lt}, Iterable (Sorted K) K :=
  fun (K : Type) (E : Comparable K) (lt : K -> K -> Prop) (O : Ordered lt) .
    ({| Iterable.State := List K
      ; Iterable.seed := fun (x : Sorted K) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := fun (l : List K) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Multiset.Sorted.Law *)

(* [scale] reads each count through [times], so a count of zero stays zero
 * where [times] keeps zero at zero.
 *)
(* Multiset.Sorted.Law.scaling *)
Lemma scaling
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (times : Nat0.Fast -> Nat0.Fast -> Nat0.Fast) (f : K -> Nat0.Fast) (u : K) (x : Sorted K),
      (forall (c : Nat0.Fast), times c Nat0.Fast.Zero = Nat0.Fast.Zero) ->
      count u (Map.Sorted.Annotated.scale times f x) = times (f u) (count u x).
Proof.
  intros K E lt O times f u x z.
  match &x with | introduction t p end.
  simpl count, Map.Sorted.Annotated.annotation, Map.Sorted.Annotated.scale, Map.Sorted.find,
    Map.Sorted.convert.into.avl in |- *.
  leibniz
    (Map.Sorted.Annotated.Law.tree.revaluation.search
      (fun (k0 : &K) (a : Nat0.Fast) . &times (&f k0) a) &u &t)
    in |- *.
  match (Map.Sorted.tree.find &u &t) with | | a end.
  - simpl in |- *.
    ipso (&z (&f &u)).
  - quod idem est.
Qed.

Module emptiness. (* Multiset.Sorted.Law.emptiness *)

(* Multiset.Sorted.Law.emptiness.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (u : K), count u empty = Nat0.Fast.Zero.
Proof.
  intros K E lt O u.
  ipso (Map.Sorted.Annotated.Law.annotation.emptiness Nat0.Fast.Zero &u).
Qed.

End emptiness. (* Multiset.Sorted.Law.emptiness *)

Module singleton. (* Multiset.Sorted.Law.singleton *)

(* Multiset.Sorted.Law.singleton.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) (u : K),
      count u (singleton a)
      = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Comparable.equal_to a u).
Proof.
  intros K E lt O a u.
  ipso (Map.Sorted.Annotated.Law.singleton.specification Nat0.Fast.Zero &a (Nat0.Fast.Positive Nat.Fast.Unity) &u).
Qed.

End singleton. (* Multiset.Sorted.Law.singleton *)

Module insertion. (* Multiset.Sorted.Law.insertion *)

(* Multiset.Sorted.Law.insertion.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) (x : Sorted K) (u : K),
      count u (insert a x)
      = count u x + Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Comparable.equal_to a u).
Proof.
  intros K E lt O a x u.
  let proof e
    : count &u (insert &a &x)
      = Support.iverson (count &u &x) (++ count &a &x) (Comparable.equal_to &a &u)
    := Map.Sorted.Annotated.Law.annotation.insertion Nat0.Fast.Zero &a (++ count &a &x) &u &x.
  leibniz &e in |- *.
  match (Comparable.equal_to &a &u) with | true | false end |- c.
  - modus aequans (Comparable.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    simpl Support.iverson in |- *.
    mutatis mutandis in |- *.
    let n := Nat0.Fast.convert.into.nat0 (count &u &x) in |- *.
    leibniz (Nat0.Law.incrementation.specification &n),
            (Nat0.Law.addition.commutativity Nat.One &n) in |- *.
    quod idem est.
  - simpl Support.iverson in |- *.
    match (Nat0.Fast.Law.addition.identity (count &u &x)) with | _ r end.
    ipso &r.
Qed.

(* Multiset.Sorted.Law.insertion.congruence *)
Theorem congruence
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) (x : Sorted K) (x' : Sorted K),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (insert a x) (insert a x').
Proof.
  intros K E lt O a x x' h.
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

End insertion. (* Multiset.Sorted.Law.insertion *)

Module removal. (* Multiset.Sorted.Law.removal *)

(* Multiset.Sorted.Law.removal.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) (x : Sorted K) (u : K),
      count u (remove a x)
      = Nat0.Fast.sub.saturating (count u x)
          (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Comparable.equal_to a u)).
Proof.
  intros K E lt O a x u.
  let proof e
    : count &u (remove &a &x)
      = Support.iverson (count &u &x)
          (Nat0.Fast.sub.saturating (count &a &x) (Nat0.Fast.Positive Nat.Fast.Unity))
          (Comparable.equal_to &a &u)
    := Map.Sorted.Annotated.Law.annotation.insertion Nat0.Fast.Zero &a
        (Nat0.Fast.sub.saturating (count &a &x) (Nat0.Fast.Positive Nat.Fast.Unity)) &u &x.
  leibniz &e in |- *.
  match (Comparable.equal_to &a &u) with | true | false end |- c.
  - modus aequans (Comparable.reflection &a &u), &c |- d.
    leibniz &d in |- *.
    quod idem est.
  - simpl Support.iverson in |- *.
    mutatis mutandis in |- *.
    ipso (Nat0.Law.subtraction.saturating.right.identity (Nat0.Fast.convert.into.nat0 (count &u &x))).
Qed.

(* Multiset.Sorted.Law.removal.congruence *)
Theorem congruence
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) (x : Sorted K) (x' : Sorted K),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (remove a x) (remove a x').
Proof.
  intros K E lt O a x x' h.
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

End removal. (* Multiset.Sorted.Law.removal *)

Module union. (* Multiset.Sorted.Law.union *)

(* Multiset.Sorted.Law.union.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) (u : K),
      count u (union x y) = count u x + count u y.
Proof.
  intros K E lt O x y u.
  ipso (@Map.Sorted.Annotated.Law.addition.specification &K &E &lt &O Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _ &x &y &u).
Qed.

(* Multiset.Sorted.Law.union.congruence *)
Theorem congruence
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (x' : Sorted K) (y : Sorted K) (y' : Sorted K),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (union x y) (union x' y').
Proof.
  intros K E lt O x x' y y' hx hy.
  ipso
    (@Map.Sorted.Annotated.Law.addition.congruence &K &E &lt &O Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _
      &x &x' &y &y' &hx &hy).
Qed.

End union. (* Multiset.Sorted.Law.union *)

Module intersection. (* Multiset.Sorted.Law.intersection *)

(* Multiset.Sorted.Law.intersection.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) (u : K),
      count u (intersection x y) = Ordered.min (count u x) (count u y).
Proof.
  intros K E lt O x y u.
  lemma annihilation : forall (c : Nat0.Fast), Ordered.min 0 c = 0.
  {
    intros c.
    mutatis mutandis in |- *.
    ipso (Nat0.Law.minimum.left.annihilation _).
  }
  ipso
    (scaling (fun (c : Nat0.Fast) (n : Nat0.Fast) . Ordered.min n c) (fun (k : &K) . count k &y)
      &u &x &annihilation).
Qed.

(* Multiset.Sorted.Law.intersection.congruence *)
Theorem congruence
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (x' : Sorted K) (y : Sorted K) (y' : Sorted K),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (intersection x y) (intersection x' y').
Proof.
  intros K E lt O x x' y y' hx hy.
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

(* Multiset.Sorted.Law.intersection.infimum *)
Theorem infimum
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) (z : Sorted K),
      Included z (intersection x y) <-> (Included z x /\ Included z y).
Proof.
  intros K E lt O x y z.
  simpl Included in |- *.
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
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) (u : K),
      count u (supremum x y) = Ordered.max (count u x) (count u y).
Proof.
  intros K E lt O x y u.
  ipso
    (@Map.Sorted.Annotated.Law.addition.specification
      &K &E &lt &O Nat0.Fast Ordered.max Nat0.Fast.Zero _ &x &y &u).
Qed.

(* Multiset.Sorted.Law.supremum.congruence *)
Theorem congruence
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (x' : Sorted K) (y : Sorted K) (y' : Sorted K),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (supremum x y) (supremum x' y').
Proof.
  intros K E lt O x x' y y' hx hy.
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

(* Multiset.Sorted.Law.supremum.characterization *)
Theorem characterization
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) (z : Sorted K),
      Included (supremum x y) z <-> (Included x z /\ Included y z).
Proof.
  intros K E lt O x y z.
  simpl Included in |- *.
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
Local Lemma intersection
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) (z : Sorted K),
      Included (intersection x (supremum y z)) (supremum (intersection x y) (intersection x z))
      /\ Included (supremum (intersection x y) (intersection x z)) (intersection x (supremum y z)).
Proof.
  intros K E lt O x y z.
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
      Lattice.Distributive.Law.meeting.left.distributivity.over.joining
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
      Lattice.Distributive.Law.meeting.left.distributivity.over.joining
        (count &u &x) (count &u &y) (count &u &z).
    simpl Lattice.Equivalent in &d.
    match &d with | _ back end.
    ipso &back.
Qed.

End distributivity. (* Multiset.Sorted.Law.supremum.left.distributivity *)

End left. (* Multiset.Sorted.Law.supremum.left *)

End supremum. (* Multiset.Sorted.Law.supremum *)

Module difference. (* Multiset.Sorted.Law.difference *)

(* Multiset.Sorted.Law.difference.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K) (u : K),
      count u (difference x y) = Nat0.Fast.sub.saturating (count u x) (count u y).
Proof.
  intros K E lt O x y u.
  lemma floor : forall (c : Nat0.Fast), Nat0.Fast.sub.saturating 0 c = 0.
  {
    intros c.
    mutatis mutandis in |- *.
    ipso (Nat0.Law.subtraction.saturating.truncation (Nat0.Law.order.bottom _)).
  }
  ipso
    (scaling (fun (c : Nat0.Fast) (n : Nat0.Fast) . Nat0.Fast.sub.saturating n c)
      (fun (k : &K) . count k &y) &u &x &floor).
Qed.

(* Multiset.Sorted.Law.difference.congruence *)
Theorem congruence
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (x' : Sorted K) (y : Sorted K) (y' : Sorted K),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero y y' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (difference x y) (difference x' y').
Proof.
  intros K E lt O x x' y y' hx hy.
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

End difference. (* Multiset.Sorted.Law.difference *)

Module inclusion. (* Multiset.Sorted.Law.inclusion *)

(* Multiset.Sorted.Law.inclusion.reflection *)
Theorem reflection
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K),
      test.included x y = true <-> (forall (a : K), count a x <= count a y).
Proof.
  intros K E lt O x y.
  let proof r
    : test.included &x &y = true
      <-> Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (difference &x &y) empty
    := Map.Sorted.Annotated.Law.coincidence.reflection Nat0.Fast.Zero (difference &x &y) empty.
  divide et impera.
  - intros i a.
    modus aequans &r, &i |- k.
    simpl Map.Sorted.Annotated.Coincident in &k.
    let proof e : count &a (difference &x &y) = count &a empty := &k &a.
    leibniz (difference.specification &x &y &a), (emptiness.specification &a) in &e.
    mutatis mutandis in &e |- *.
    ipso (modus aequans (Nat0.Law.subtraction.saturating.zero.specification _ _), &e).
  - intro l.
    lemma k : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (difference &x &y) empty.
    {
      simpl Map.Sorted.Annotated.Coincident in |- *.
      intro a.
      lemma g : count &a (difference &x &y) = count &a empty.
      {
        leibniz (difference.specification &x &y &a), (emptiness.specification &a) in |- *.
        let proof h := &l &a.
        mutatis mutandis in &h |- *.
        ipso (Nat0.Law.subtraction.saturating.truncation &h).
      }
      ipso &g.
    }
    ipso (modus aequans &r, &k).
Qed.

(* Multiset.Sorted.Law.inclusion.reflexivity *)
Theorem reflexivity
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K), Included x x.
Proof.
  intros K E lt O x.
  simpl Included in |- *.
  intro a.
  ipso (Closure.Reflexive.Law.reflexivity (count &a &x)).
Qed.

(* Multiset.Sorted.Law.inclusion.transitivity *)
Theorem transitivity
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (x : Sorted K)
      (y : Sorted K)
      (z : Sorted K),
      Included x y -> Included y z -> Included x z.
Proof.
  intros K E lt O x y z xy yz.
  simpl Included in &xy, &yz |- *.
  intro a.
  ipso (Closure.Reflexive.Law.transitivity _ _ _ (&xy &a) (&yz &a)).
Qed.

(* Multiset.Sorted.Law.inclusion.bottom *)
Theorem bottom
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K), Included empty x.
Proof.
  intros K E lt O x.
  simpl Included in |- *.
  intro a.
  leibniz (emptiness.specification &a) in |- *.
  mutatis mutandis in |- *.
  ipso (Nat0.Law.order.bottom (Nat0.Fast.convert.into.nat0 (count &a &x))).
Qed.

End inclusion. (* Multiset.Sorted.Law.inclusion *)

Module membership. (* Multiset.Sorted.Law.membership *)

(* Multiset.Sorted.Law.membership.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (a : K)
      (x : Sorted K),
      test.member a x = true <-> ~ (count a x = Nat0.Fast.Zero).
Proof.
  intros K E lt O a x.
  ipso (Support.Law.testing.reflection Nat0.Fast.Zero (count &a &x)).
Qed.

(* Multiset.Sorted.Law.membership.reflection *)
Theorem reflection
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (a : K)
      (x : Sorted K),
      Assert (test.member a x) <-> Contains a x.
Proof.
  intros K E lt O a x.
  ipso
    (Biconditional.Law.transitivity
      (Assert.Law.specification (test.member &a &x)) (membership.specification &a &x)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Multiset.Sorted.Law.membership.reflection) :: known ().

End membership. (* Multiset.Sorted.Law.membership *)

Module distinct. (* Multiset.Sorted.Law.distinct *)

(* Multiset.Sorted.Law.distinct.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (x : Sorted K)
      (u : K),
      count u (distinct x)
      = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (test.member u x).
Proof.
  intros K E lt O x u.
  ipso
    (Map.Sorted.Annotated.Law.mapping.specification Nat0.Fast.Zero Nat0.Fast.Zero
      (fun (n : Nat0.Fast) .
        Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
      &u &x (Identity.reflexivity Nat0.Fast.Zero)).
Qed.

(* Multiset.Sorted.Law.distinct.congruence *)
Theorem congruence
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (x : Sorted K)
      (x' : Sorted K),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (distinct x) (distinct x').
Proof.
  intros K E lt O x x' h.
  ipso
    (Map.Sorted.Annotated.Law.mapping.congruence Nat0.Fast.Zero Nat0.Fast.Zero
      (fun (n : Nat0.Fast) .
        Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Support.test Nat0.Fast.Zero n))
      &x &x' (Identity.reflexivity Nat0.Fast.Zero) &h).
Qed.

End distinct. (* Multiset.Sorted.Law.distinct *)

Module filtering. (* Multiset.Sorted.Law.filtering *)

(* Multiset.Sorted.Law.filtering.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (p : K -> Bool) (x : Sorted K) (u : K),
      count u (filter p x) = Support.iverson Nat0.Fast.Zero (count u x) (p u).
Proof.
  intros K E lt O p x u.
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
    match (Nat0.Fast.Law.multiplication.identity (count &u &x)) with | _ r end.
    ipso &r.
  - simpl Support.iverson in |- *.
    match (Nat0.Fast.Law.multiplication.annihilation (count &u &x)) with | _ r end.
    ipso &r.
Qed.

(* Multiset.Sorted.Law.filtering.congruence *)
Theorem congruence
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (p : K -> Bool) (x : Sorted K) (x' : Sorted K),
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero x x' ->
      Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (filter p x) (filter p x').
Proof.
  intros K E lt O p x x' h.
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

End filtering. (* Multiset.Sorted.Law.filtering *)

Module size. (* Multiset.Sorted.Law.size *)

(* Multiset.Sorted.Law.size.emptiness *)
Theorem emptiness
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop}
      {O : Ordered lt}, size empty = Nat0.Fast.Zero.
Proof.
  intros K E lt O.
  ipso (Map.Sorted.Annotated.Law.sum.emptiness Nat0.Fast.add Nat0.Fast.Zero).
Qed.

(* Multiset.Sorted.Law.size.additivity *)
Theorem additivity
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (y : Sorted K),
      size (union x y) = size x + size y.
Proof.
  intros K E lt O x y.
  ipso (@Map.Sorted.Annotated.Law.sum.additivity &K &E &lt &O Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _ &x &y).
Qed.

(* Multiset.Sorted.Law.size.insertion *)
Theorem insertion
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (a : K) (x : Sorted K),
      size (insert a x) = ++ size x.
Proof.
  intros K E lt O a x.
  (* [insert a x] and the union with [singleton a] differ as maps but
   * coincide as multisets, and coinciding multisets have one size.
   *)
  lemma k
    : Map.Sorted.Annotated.Coincident Nat0.Fast.Zero (insert &a &x) (union (singleton &a) &x).
  {
    simpl Map.Sorted.Annotated.Coincident in |- *.
    intro u.
    lemma g : count &u (insert &a &x) = count &u (union (singleton &a) &x).
    {
      leibniz
        (insertion.specification &a &x &u),
        (union.specification (singleton &a) &x &u),
        (singleton.specification &a &u)
        in |- *.
      ipso (Nat0.Fast.Law.addition.commutativity _ _).
    }
    ipso &g.
  }
  let proof s : size (insert &a &x) = size (union (singleton &a) &x)
    := @Map.Sorted.Annotated.Law.sum.congruence
        &K &E &lt &O Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _ _ _ &k.
  leibniz &s, (size.additivity (singleton &a) &x) in |- *.
  let proof o : size (singleton &a) = Nat0.Fast.Positive Nat.Fast.Unity
    := Identity.reflexivity _.
  leibniz &o in |- *.
  mutatis mutandis in |- *.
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
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (u : K) (l : List K) (x : Sorted K),
      count u (List.fold.left (fun (y : Sorted K) (a : K) . insert a y) x l)
      = count u x + List.count (fun (b : K) . Comparable.equal_to b u) l.
Proof.
  intros K E lt O u l.
  match &l with | | a l' by IH end per List.induction.
  - intro x.
    simpl List.fold.left, List.count in |- *.
    match (Nat0.Fast.Law.addition.identity (count &u &x)) with | _ r end.
    ipso &r.
  - intro x.
    let proof f
      : List.fold.left (fun (y : Sorted &K) (b : &K) . insert b y) &x (&a :: &l')
        = List.fold.left (fun (y : Sorted &K) (b : &K) . insert b y) (insert &a &x) &l'
      := Identity.reflexivity _.
    let proof e
      : List.count (fun (b : &K) . Comparable.equal_to b &u) (&a :: &l')
        = List.count (fun (b : &K) . Comparable.equal_to b &u) (&a :: [])
          + List.count (fun (b : &K) . Comparable.equal_to b &u) &l'
      := List.Law.counting.additivity.over.concatenation _ (&a :: []) &l'.
    let proof s
      : List.count (fun (b : &K) . Comparable.equal_to b &u) (&a :: [])
        = Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Comparable.equal_to &a &u)
      := List.Law.counting.replication _ (Nat0.Fast.Positive Nat.Fast.Unity) &a.
    leibniz &f, (&IH (insert &a &x)), (insertion.specification &a &x &u), &e, &s in |- *.
    ipso
      (Nat0.Fast.Law.addition.associativity
        (count &u &x)
        (Support.iverson Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) (Comparable.equal_to &a &u))
        (List.count (fun (b : &K) . Comparable.equal_to b &u) &l')).
Qed.

(* Multiset.Sorted.Law.conversion.from.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (l : List K) (u : K),
      count u (convert.from.list l) = List.count (fun (b : K) . Comparable.equal_to b u) l.
Proof.
  intros K E lt O l u.
  simpl convert.from.list in |- *.
  leibniz
    (conversion.from.accumulation &u &l empty), (emptiness.specification &u)
    in |- *.
  match (Nat0.Fast.Law.addition.identity (List.count (fun (b : &K) . Comparable.equal_to b &u) &l))
    with | z _ end.
  ipso &z.
Qed.

End from. (* Multiset.Sorted.Law.conversion.from *)

Module into. (* Multiset.Sorted.Law.conversion.into *)

(* Multiset.Sorted.Law.conversion.into.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt}
      (x : Sorted K) (u : K),
      List.count (fun (b : K) . Comparable.equal_to b u) (convert.into.list x) = count u x.
Proof.
  intros K E lt O x u.
  let proof e
    : count &u &x
      = List.summation Nat0.Fast.add Nat0.Fast.Zero
          (fun (p : Product &K Nat0.Fast) .
            Support.iverson Nat0.Fast.Zero (Product.second p)
              (Comparable.equal_to (Product.first p) &u))
          (Map.Sorted.convert.into.list &x)
    := @Map.Sorted.Annotated.Law.annotation.expansion &K &E &lt &O Nat0.Fast Nat0.Fast.add Nat0.Fast.Zero _ &u &x.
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
      (List.Law.counting.additivity.over.concatenation
        (fun (b : &K) . Comparable.equal_to b &u)
        (List.replicate (Product.second &q) (Product.first &q))
        (List.bind &ps'
          (fun (p : Product &K Nat0.Fast) . List.replicate (Product.second p) (Product.first p))))
      in |- *.
    leibniz &IH in |- *.
    let proof r
      : List.count (fun (b : &K) . Comparable.equal_to b &u)
          (List.replicate (Product.second &q) (Product.first &q))
        = Support.iverson Nat0.Fast.Zero (Product.second &q)
            (Comparable.equal_to (Product.first &q) &u)
      := List.Law.counting.replication _ (Product.second &q) (Product.first &q).
    leibniz &r in |- *.
    quod idem est.
Qed.

End into. (* Multiset.Sorted.Law.conversion.into *)

End conversion. (* Multiset.Sorted.Law.conversion *)

Module iteration. (* Multiset.Sorted.Law.iteration *)

(* Multiset.Sorted.Law.iteration.specification *)
Theorem specification
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt} (x : Sorted K),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros K E lt O x.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* Multiset.Sorted.Law.iteration *)

End Law. (* Multiset.Sorted.Law *)

End Sorted. (* Multiset.Sorted *)

Abbreviation Sorted := Sorted.T.

End Multiset. (* Multiset *)

(* Instance search does not unfold a multiset into the map it is, so that a multiset finds the instances
 * of a multiset and a map of counts those of a map.
 *)
#[export] Typeclasses Opaque Multiset.Sorted.

Existing Instance Multiset.Sorted.Multiset_Sorted_iterable.

(* The count is [Multiset.Sorted.size], every element counted as often as it occurs. *)
Instance Multiset_Sorted_sized
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop}
      {O : Ordered lt}, Sized (Multiset.Sorted K) :=
  fun (K : Type) (E : Comparable K) (lt : K -> K -> Prop) (O : Ordered lt) .
    ({| Sized.cardinality := @Multiset.Sorted.size K E lt O |}).

Instance Multiset_Sorted_container
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop}
      {O : Ordered lt}, Container (Multiset.Sorted K) K :=
  fun (K : Type) (E : Comparable K) (lt : K -> K -> Prop) (O : Ordered lt) .
    ({| Container.Contains := @Multiset.Sorted.Contains K E lt O |}).

(* Under [Included], [intersection] is the greatest lower bound and [supremum] the least upper
 * bound.
 *)
#[export] Instance Multiset_Sorted_intersection_supremum_lattice
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt},
      Lattice (@Multiset.Sorted.Included K E lt O) (@Multiset.Sorted.intersection K E lt O)
        (@Multiset.Sorted.supremum K E lt O) :=
  fun (K : Type) (E : Comparable K) (lt : K -> K -> Prop) (O : Ordered lt) .
    ({| Lattice.pre :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Multiset.Sorted.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Multiset.Sorted.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := @Multiset.Sorted.Law.intersection.infimum K E lt O
      ; Lattice.supremum := Multiset.Sorted.Law.supremum.characterization |}).

(* The empty multiset is included in every multiset. *)
#[export] Instance Multiset_Sorted_intersection_supremum_bounded_below_lattice
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt},
      Lattice.Bounded.Below (@Multiset.Sorted.Included K E lt O) (@Multiset.Sorted.intersection K E lt O)
        (@Multiset.Sorted.supremum K E lt O) Multiset.Sorted.empty :=
  fun (K : Type) (E : Comparable K) (lt : K -> K -> Prop) (O : Ordered lt) .
    ({| Lattice.Bounded.Below.lattice := Multiset_Sorted_intersection_supremum_lattice
      ; Lattice.Bounded.Below.bottom := Multiset.Sorted.Law.inclusion.bottom |}).

#[export] Instance Multiset_Sorted_intersection_supremum_distributive_lattice
  : forall {K : Type} {E : Comparable K} {lt : K -> K -> Prop} {O : Ordered lt},
      Lattice.Distributive (@Multiset.Sorted.Included K E lt O) (@Multiset.Sorted.intersection K E lt O)
        (@Multiset.Sorted.supremum K E lt O) :=
  fun (K : Type) (E : Comparable K) (lt : K -> K -> Prop) (O : Ordered lt) .
    ({| Lattice.Distributive.lattice := Multiset_Sorted_intersection_supremum_lattice
      ; Lattice.Distributive.distributivity :=
          @Multiset.Sorted.Law.supremum.left.distributivity.intersection K E lt O |}).
