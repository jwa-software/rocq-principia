(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Monoid.
From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Extended. (* Extended *)

(* A value of [A], or one of the two infinities: [-inf] below every value and
 * [+inf] above every value.
 *)
(* Extended.T *)
Inductive T (A : Type) : Type :=
  | NegativeInfinity : T A
  | Finite           : A -> T A
  | PositiveInfinity : T A.

Arguments Extended.NegativeInfinity {A}.
Arguments Extended.Finite           {A} a.
Arguments Extended.PositiveInfinity {A}.

Abbreviation Extended := T.

Notation "-inf" := Extended.NegativeInfinity.

Notation "+inf" := Extended.PositiveInfinity.

(* The eliminator that [match ... per] takes, written out. *)
(* Extended.induction *)
(* [forall (A : Type) (P : Extended A -> Prop),
 *    P -inf -> (forall (a : A), P (Finite a)) -> P +inf -> forall (e : Extended A), P e]
 *)
Definition induction
  : forall (A : Type) (P : Extended A -> Prop),
      P Extended.NegativeInfinity ->
      (forall (a : A), P (Extended.Finite a)) ->
      P Extended.PositiveInfinity ->
      forall (e : Extended A), P e
  := fun (A : Type) (P : Extended A -> Prop)
      (negative : P Extended.NegativeInfinity)
      (finite : forall (a : A), P (Extended.Finite a))
      (positive : P Extended.PositiveInfinity)
      (e : Extended A) .
      match e with
      | Extended.NegativeInfinity => negative
      | Extended.Finite a         => finite a
      | Extended.PositiveInfinity => positive
      end.

(* [-inf] is below every other value and [+inf] above every other value; two
 * finite values compare by [compare].
 *)
(* Extended.compare *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Extended A -> Extended A -> Comparison] *)
Definition compare := fun {A : Type} (compare : A -> A -> Comparison)
                      (p : Extended A) (q : Extended A) .
  match p, q with
  | -inf, -inf         => Comparison.Equal
  | -inf, _            => Comparison.Less
  | _, -inf            => Comparison.Greater
  | +inf, +inf         => Comparison.Equal
  | +inf, _            => Comparison.Greater
  | _, +inf            => Comparison.Less
  | Finite a, Finite b => compare a b
  end.

(* Extended.LessThan *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Extended A -> Extended A -> Prop] *)
Definition LessThan := fun {A : Type} (compare : A -> A -> Comparison)
                      (p : Extended A) (q : Extended A) .
  Extended.compare compare p q = Comparison.Less.

(* Extended.equal_to *)
(* [forall {A : Type}, (A -> A -> Bool) -> Extended A -> Extended A -> Bool] *)
Definition equal_to := fun {A : Type} (tester : A -> A -> Bool)
                      (p : Extended A) (q : Extended A) .
  match p, q with
  | -inf, -inf         => true
  | Finite a, Finite b => tester a b
  | +inf, +inf         => true
  | _, _               => false
  end.

(* [f] applied to a finite value; the two infinities stay as they are. *)
(* Extended.map *)
(* [forall {A : Type} {B : Type}, (A -> B) -> Extended A -> Extended B] *)
Definition map := fun {A : Type} {B : Type} (f : A -> B) (e : Extended A) .
  match e return Extended B with
  | -inf     => -inf
  | Finite a => Finite (f a)
  | +inf     => +inf
  end.

Module Law. (* Extended.Law *)

Module finite. (* Extended.Law.finite *)

(* Extended.Law.finite.injectivity *)
Theorem injectivity
  : forall {A : Type} {a : A} {b : A}, Finite a = Finite b -> a = b.
Proof.
  intros A a b e.
  exue &e |- facto.
  ipso facto.
Qed.

End finite. (* Extended.Law.finite *)

Module mapping. (* Extended.Law.mapping *)

(* Extended.Law.mapping.identity *)
Theorem identity
  : forall {A : Type} (e : Extended A), map (fun (a : A) . a) e = e.
Proof.
  intros A e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.mapping.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} (f : A -> B) (g : B -> C) (e : Extended A),
      map g (map f e) = map (fun (a : A) . g (f a)) e.
Proof.
  intros A B C f g e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End mapping. (* Extended.Law.mapping *)

Module equality. (* Extended.Law.equality *)

(* Extended.Law.equality.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (p : Extended A) (q : Extended A),
      equal_to Comparable.equal_to p q = true <-> p = q.
Proof.
  intros A C p q.
  match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
    match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
    simpl in |- *;
    try? [divide et impera; intro e; quod idem est | divide et impera; intro e; ex &e quodlibet].
  let proof r : Comparable.equal_to &a &b = true <-> &a = &b := Comparable.reflection &a &b.
  divide et impera.
  - intro e.
    leibniz (modus aequans &r, &e) in |- *.
    quod idem est.
  - intro e.
    ipso (modus aequans &r, (Extended.Law.finite.injectivity &e)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Extended.Law.equality.reflection) :: known ().

End equality. (* Extended.Law.equality *)

Module comparison. (* Extended.Law.comparison *)

(* Extended.Law.comparison.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (p : Extended A) (q : Extended A),
        (Extended.compare compare p q = Comparison.Less <-> LessThan compare p q)
        /\ (Extended.compare compare p q = Comparison.Equal <-> p = q).
Proof.
  intros A compare lt C p q.
  divide et impera.
  - simpl LessThan in |- *.
    divide et impera; intro e; ipso &e.
  - divide et impera.
    + intro e.
      match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
        match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
        simpl in &e;
        try? [quod idem est | ex &e quodlibet].
      let proof ab :=
        modus aequans (@Ordered.Law.comparison.equality.specification _ &compare lt &C &a &b), &e.
      ipso (congru Extended.Finite, &ab).
    + intro e.
      leibniz &e in |- *.
      match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
        simpl in |- *;
        try? [quod idem est].
      ipso (@Ordered.Law.comparison.reflexivity _ &compare lt &C &b).
Qed.

(* Extended.Law.comparison.antisymmetry *)
Theorem antisymmetry
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (p : Extended A) (q : Extended A),
        Extended.compare compare p q = Comparison.transpose (Extended.compare compare q p).
Proof.
  intros A compare lt C p q.
  match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
    match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
    simpl in |- *;
    try? [quod idem est].
  ipso (@Ordered.antisymmetry _ &compare lt &C &a &b).
Qed.

(* Extended.Law.comparison.transitivity *)
Theorem transitivity
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (p : Extended A) (q : Extended A) (r : Extended A),
        LessThan compare p q -> LessThan compare q r -> LessThan compare p r.
Proof.
  intros A compare lt C p q r h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
    match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
    match &r with | NegativeInfinity | Finite c | PositiveInfinity end;
    simpl in &h1, &h2 |- *;
    try? [quod idem est | ex &h1 quodlibet | ex &h2 quodlibet].
  let proof ab :=
    modus aequans (@Ordered.Law.comparison.strict.specification _ &compare lt &C &a &b), &h1.
  let proof bc :=
    modus aequans (@Ordered.Law.comparison.strict.specification _ &compare lt &C &b &c), &h2.
  let proof ac :=
    @Ordered.transitivity _ &compare lt &C &a &b &c &ab &bc.
  let proof facto :=
    modus aequans (@Ordered.Law.comparison.strict.specification _ &compare lt &C &a &c), &ac.
  ipso facto.
Qed.

End comparison. (* Extended.Law.comparison *)

Module order. (* Extended.Law.order *)

(* [Finite] keeps the order of [A] and brings no other. *)
(* Extended.Law.order.embedding *)
Theorem embedding
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (a : A) (b : A), LessThan compare (Finite a) (Finite b) <-> lt a b.
Proof.
  intros A compare lt C a b.
  simpl LessThan, Extended.compare in |- *.
  ipso (@Ordered.Law.comparison.strict.specification _ &compare lt &C &a &b).
Qed.

(* Extended.Law.order.bottom *)
Theorem bottom
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Closure.Reflexive (LessThan compare) -inf e.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end.
  - disj (refl -inf).
  - disj (Identity.reflexivity Comparison.Less).
  - disj (Identity.reflexivity Comparison.Less).
Qed.

(* Extended.Law.order.top *)
Theorem top
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Closure.Reflexive (LessThan compare) e +inf.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end.
  - disj (Identity.reflexivity Comparison.Less).
  - disj (Identity.reflexivity Comparison.Less).
  - disj (refl +inf).
Qed.

End order. (* Extended.Law.order *)

Module minimum. (* Extended.Law.minimum *)

Module left. (* Extended.Law.minimum.left *)

(* Extended.Law.minimum.left.identity *)
Theorem identity
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Ordered.min (Extended.compare compare) +inf e = e.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.minimum.left.absorption *)
Theorem absorption
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Ordered.min (Extended.compare compare) -inf e = -inf.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End left. (* Extended.Law.minimum.left *)

Module right. (* Extended.Law.minimum.right *)

(* Extended.Law.minimum.right.identity *)
Theorem identity
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Ordered.min (Extended.compare compare) e +inf = e.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.minimum.right.absorption *)
Theorem absorption
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Ordered.min (Extended.compare compare) e -inf = -inf.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End right. (* Extended.Law.minimum.right *)

End minimum. (* Extended.Law.minimum *)

Module maximum. (* Extended.Law.maximum *)

Module left. (* Extended.Law.maximum.left *)

(* Extended.Law.maximum.left.identity *)
Theorem identity
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Ordered.max (Extended.compare compare) -inf e = e.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.maximum.left.absorption *)
Theorem absorption
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Ordered.max (Extended.compare compare) +inf e = +inf.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End left. (* Extended.Law.maximum.left *)

Module right. (* Extended.Law.maximum.right *)

(* Extended.Law.maximum.right.identity *)
Theorem identity
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Ordered.max (Extended.compare compare) e -inf = e.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.maximum.right.absorption *)
Theorem absorption
  : forall {A : Type} (compare : A -> A -> Comparison) (e : Extended A),
      Ordered.max (Extended.compare compare) e +inf = +inf.
Proof.
  intros A compare e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End right. (* Extended.Law.maximum.right *)

End maximum. (* Extended.Law.maximum *)

End Law. (* Extended.Law *)

(* Extended values can be told apart when the values of [A] can. *)
Instance Extended_comparable
  : forall {A : Type} {C : Comparable A}, Comparable (Extended A) :=
  fun (A : Type) (C : Comparable A) .
    ({| Comparable.equal_to := equal_to Comparable.equal_to
      ; Comparable.reflection := Extended.Law.equality.reflection |}).

(* The order of [A] with [-inf] below it and [+inf] above it. *)
Instance Extended_ordered
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      Ordered (Extended.compare compare) (LessThan compare) :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Ordered.transitivity  := Extended.Law.comparison.transitivity C
      ; Ordered.specification := Extended.Law.comparison.specification C
      ; Ordered.antisymmetry  := Extended.Law.comparison.antisymmetry C |}).

(* [+inf] is the identity of [min]. *)
Instance Extended_min_monoid
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      Monoid (Ordered.min (Extended.compare compare)) +inf :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Monoid.semigroup := _
      ; Monoid.identity :=
          fun (e : Extended A) .
            conjoin (Extended.Law.minimum.left.identity compare e),
              (Extended.Law.minimum.right.identity compare e) |}).

(* [-inf] is the identity of [max]. *)
Instance Extended_max_monoid
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      Monoid (Ordered.max (Extended.compare compare)) -inf :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Monoid.semigroup := _
      ; Monoid.identity :=
          fun (e : Extended A) .
            conjoin (Extended.Law.maximum.left.identity compare e),
              (Extended.Law.maximum.right.identity compare e) |}).

Instance Extended_min_abelian_monoid
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      Monoid.Abelian (Ordered.min (Extended.compare compare)) +inf :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Monoid.Abelian.monoid := Extended_min_monoid
      ; Monoid.Abelian.commutative := _ |}).

Instance Extended_max_abelian_monoid
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      Monoid.Abelian (Ordered.max (Extended.compare compare)) -inf :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Monoid.Abelian.monoid := Extended_max_monoid
      ; Monoid.Abelian.commutative := _ |}).

(* Under the [<=] of the order, [-inf] is the bottom of the lattice of [min] and [max]. *)
Instance Extended_min_max_bounded_below_lattice
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      Lattice.Bounded.Below
        (Closure.Reflexive (LessThan compare))
        (Ordered.min (Extended.compare compare)) (Ordered.max (Extended.compare compare)) -inf :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Lattice.Bounded.Below.lattice := _
      ; Lattice.Bounded.Below.bottom := Extended.Law.order.bottom compare |}).

(* Under the [<=] of the order, [+inf] is the top of the lattice of [min] and [max]. *)
Instance Extended_min_max_bounded_above_lattice
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      Lattice.Bounded.Above
        (Closure.Reflexive (LessThan compare))
        (Ordered.min (Extended.compare compare)) (Ordered.max (Extended.compare compare)) +inf :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Lattice.Bounded.Above.lattice := _
      ; Lattice.Bounded.Above.top := Extended.Law.order.top compare |}).

Instance Extended_min_max_bounded_lattice
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Ordered compare lt},
      Lattice.Bounded
        (Closure.Reflexive (LessThan compare))
        (Ordered.min (Extended.compare compare)) (Ordered.max (Extended.compare compare))
        -inf +inf :=
  fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Ordered compare lt) .
    ({| Lattice.Bounded.below := Extended_min_max_bounded_below_lattice
      ; Lattice.Bounded.above := Extended_min_max_bounded_above_lattice |}).

End Extended. (* Extended *)

Abbreviation Extended := Extended.T.

Existing Instance Extended.Extended_comparable.

Existing Instance Extended.Extended_ordered.

Existing Instance Extended.Extended_min_monoid.

Existing Instance Extended.Extended_max_monoid.

Existing Instance Extended.Extended_min_abelian_monoid.

Existing Instance Extended.Extended_max_abelian_monoid.

Existing Instance Extended.Extended_min_max_bounded_below_lattice.

Existing Instance Extended.Extended_min_max_bounded_above_lattice.

Existing Instance Extended.Extended_min_max_bounded_lattice.

Export (notations) Extended.

Instance Extended_functor
  : Functor Extended :=
  {| Functor.map         := fun (A : Type) (B : Type) . Extended.map
   ; Functor.identity    := @Extended.Law.mapping.identity
   ; Functor.composition := @Extended.Law.mapping.composition |}.

(* [Finite] stays reachable unprefixed, as a pattern too. A later file declaring
 * its own [Finite] rebinds this one with no warning.
 *)
Abbreviation Finite := Extended.Finite.
