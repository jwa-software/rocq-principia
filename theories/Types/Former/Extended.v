(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Annihilative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Extended. (* Extended *)

(* A value of [A], or one of the two infinities: [-inf] below every value and
 * [+inf] above every value.
 *)
(* Extended.T *)
Inductive T (A : \Universe) : \Universe :=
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
(* [\forall (A : \Universe) (P : Extended A -> \Prop),
 *    P -inf -> (\forall (a : A), P (Finite a)) -> P +inf -> \forall (e : Extended A), P e]
 *)
Definition induction
  : \forall (A : \Universe) (P : Extended A -> \Prop),
      P Extended.NegativeInfinity ->
      (\forall (a : A), P (Extended.Finite a)) ->
      P Extended.PositiveInfinity ->
      \forall (e : Extended A), P e
  := fun (A : \Universe) (P : Extended A -> \Prop)
      (negative : P Extended.NegativeInfinity)
      (finite : \forall (a : A), P (Extended.Finite a))
      (positive : P Extended.PositiveInfinity)
      (e : Extended A) .
      match e with
      | Extended.NegativeInfinity => negative
      | Extended.Finite a         => finite a
      | Extended.PositiveInfinity => positive
      end.

(* [-inf] is below every other value and [+inf] above every other value; two
 * finite values are ordered as in [A].
 *)
(* Extended.less_than *)
(* [\forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop},
 *    Ordered lt -> Extended A -> Extended A -> Bool]
 *)
Definition less_than := fun {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
                        (p : Extended A) (q : Extended A) .
  match p, q with
  | -inf, -inf         => false
  | -inf, _            => true
  | _, -inf            => false
  | +inf, _            => false
  | _, +inf            => true
  | Finite a, Finite b => (a \less_than b)
  end.

(* Extended.LessThan *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> Extended A -> Extended A -> \Prop] *)
Definition LessThan := fun {A : \Universe} (lt : A -> A -> \Prop)
                      (p : Extended A) (q : Extended A) .
  match p, q with
  | -inf, -inf         => \Falsum
  | -inf, _            => \Verum
  | _, -inf            => \Falsum
  | +inf, _            => \Falsum
  | _, +inf            => \Verum
  | Finite a, Finite b => lt a b
  end.

(* Extended.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> Extended A -> Extended A -> Bool] *)
Definition equal_to := fun {A : \Universe} (tester : A -> A -> Bool)
                      (p : Extended A) (q : Extended A) .
  match p, q with
  | -inf, -inf         => true
  | Finite a, Finite b => tester a b
  | +inf, +inf         => true
  | _, _               => false
  end.

Module hash. (* Extended.hash *)

(* [p] read into a hasher: [-inf] as 00, [+inf] as 10, and a finite value
 * as 01, then the value by [absorber].
 *)
(* Extended.hash.absorb *)
(* [\forall {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> Extended A -> S -> S]
 *)
Definition absorb := fun {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) (p : Extended A) (s : S) .
  match p with
  | -inf     => Hasher.absorb false (Hasher.absorb false s)
  | Finite a => absorber a (Hasher.absorb true (Hasher.absorb false s))
  | +inf     => Hasher.absorb false (Hasher.absorb true s)
  end.

End hash. (* Extended.hash *)

(* [f] applied to a finite value; the two infinities stay as they are. *)
(* Extended.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> Extended A -> Extended B] *)
Definition map := fun {A : \Universe} {B : \Universe} (f : A -> B) (e : Extended A) .
  match e return Extended B with
  | -inf     => -inf
  | Finite a => Finite (f a)
  | +inf     => +inf
  end.

Module Law1. (* Extended.Law *)

Module finite. (* Extended.Law.finite *)

(* Extended.Law.finite.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {a : A} {b : A}, Finite a = Finite b -> a = b.
Proof.
  intros A a b e.
  exue &e |- facto.
  ipso facto.
Qed.

End finite. (* Extended.Law.finite *)

Module mapping. (* Extended.Law.mapping *)

(* Extended.Law.mapping.identity *)
Theorem identity
  : \forall {A : \Universe} (e : Extended A), map (fun (a : A) . a) e = e.
Proof.
  intros A e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.mapping.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B) (g : B -> C) (e : Extended A),
      map g (map f e) = map (fun (a : A) . g (f a)) e.
Proof.
  intros A B C f g e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End mapping. (* Extended.Law.mapping *)

Module equality. (* Extended.Law.equality *)

(* Extended.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (p : Extended A) (q : Extended A),
      equal_to (==) p q = true \Biconditional p = q.
Proof.
  intros A C p q.
  match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
    match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
    simpl in |- *;
    try? [divide et impera; intro e; quod idem est | divide et impera; intro e; ex &e quodlibet].
  let proof r
    : (&a == &b) = true \Biconditional &a = &b
    := Setoid.Decidable.reflection &a &b.
  divide et impera.
  - intro e.
    leibniz (modus aequans &r, &e) in |- *.
    quod idem est.
  - intro e.
    ipso (modus aequans &r, (finite.injectivity &e)).
Qed.

End equality. (* Extended.Law.equality *)

Module order. (* Extended.Law.order *)

Module strict. (* Extended.Law.order.strict *)

(* Extended.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (p : Extended A) (q : Extended A),
      less_than p q = true \Biconditional LessThan lt p q.
Proof.
  intros A E lt O p q.
  divide et impera.
  - intro c.
    match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
      match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
      simpl in &c |- *;
      try? [ipso I | ex &c quodlibet].
    ipso (modus aequans (Ordered.reflection &a &b), &c).
  - intro h.
    match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
      match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
      simpl in &h |- *;
      try? [quod idem est | ex &h quodlibet].
    ipso (modus aequans (Ordered.reflection &a &b), &h).
Qed.

(* Extended.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (p : Extended A),
      \neg (LessThan lt p p).
Proof.
  intros A E lt O p h.
  match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
    simpl in &h;
    try? [ex &h quodlibet].
  ex (Ordered.irreflexivity &a &h) quodlibet.
Qed.

(* Extended.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (p : Extended A) (q : Extended A) (r : Extended A),
      LessThan lt p q -> LessThan lt q r -> LessThan lt p r.
Proof.
  intros A E lt O p q r h1 h2.
  match &p with | NegativeInfinity | Finite a | PositiveInfinity end;
    match &q with | NegativeInfinity | Finite b | PositiveInfinity end;
    match &r with | NegativeInfinity | Finite c | PositiveInfinity end;
    simpl in &h1, &h2 |- *;
    try? [ipso I | quod est absurdum].
  ipso (Ordered.transitivity &a &b &c &h1 &h2).
Qed.

(* Extended.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (p : Extended A) (q : Extended A),
      LessThan lt p q \Disjunction p = q \Disjunction LessThan lt q p.
Proof.
  intros A E lt O p q.
  match &p with | NegativeInfinity | Finite a | PositiveInfinity end.
  - match &q with | NegativeInfinity | Finite b | PositiveInfinity end.
    + ipso (_ \disj ((refl -inf) \disj _)).
    + disj I, _.
    + disj I, _.
  - match &q with | NegativeInfinity | Finite b | PositiveInfinity end.
    + ipso (_ \disj (_ \disj I)).
    + match (Ordered.trichotomy &a &b) : Disjunction with
      | introduction_left l | introduction_right rest
      end.
      * disj &l, _.
      * match &rest : Disjunction with | introduction_left e | introduction_right g end.
        --
          leibniz &e in |- *.
          ipso (_ \disj ((refl (Finite &b)) \disj _)).
        -- ipso (_ \disj (_ \disj &g)).
    + disj I, _.
  - match &q with | NegativeInfinity | Finite b | PositiveInfinity end.
    + ipso (_ \disj (_ \disj I)).
    + ipso (_ \disj (_ \disj I)).
    + ipso (_ \disj ((refl +inf) \disj _)).
Qed.

End strict. (* Extended.Law.order.strict *)

(* [Finite] keeps the order of [A] and brings no other. *)
(* Extended.Law.order.embedding *)
Theorem embedding
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (a : A) (b : A),
      LessThan lt (Finite a) (Finite b) \Biconditional lt a b.
Proof.
  intros A lt a b.
  simpl LessThan in |- *.
  divide et impera; intro h; ipso &h.
Qed.

(* Extended.Law.order.bottom *)
Theorem bottom
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (e : Extended A),
      Closure.Reflexive (LessThan lt) -inf e.
Proof.
  intros A lt e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end.
  - disj (refl -inf).
  - disj I.
  - disj I.
Qed.

(* Extended.Law.order.top *)
Theorem top
  : \forall {A : \Universe} (lt : A -> A -> \Prop) (e : Extended A),
      Closure.Reflexive (LessThan lt) e +inf.
Proof.
  intros A lt e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end.
  - disj I.
  - disj I.
  - disj (refl +inf).
Qed.

End order. (* Extended.Law.order *)

End Law1. (* Extended.Law *)
Import Law1.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Extended.Law1.order.strict.reflection) :: known ().

(* Extended values can be told apart when the values of [A] can. *)
Instance Extended_comparable
  : \forall {A : \Universe} {C : Comparable A}, Comparable (Extended A) :=
  fun (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to   := equal_to (==)
      ; Setoid.Decidable.reflection := Extended.Law1.equality.reflection |}).

Instance Extended_hash
  : \forall {A : \Universe} {X : Hash A}, Hash (Extended A) :=
  fun (A : \Universe) (X : Hash A) .
    ({| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb Hash.absorb |}).

(* The order of [A] with [-inf] below it and [+inf] above it. *)
Instance Extended_ordered
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt},
      Ordered (LessThan lt) :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Ordered.less_than     := less_than
      ; Ordered.reflection    := Extended.Law1.order.strict.reflection
      ; Ordered.irreflexivity := Extended.Law1.order.strict.irreflexivity
      ; Ordered.transitivity  := Extended.Law1.order.strict.transitivity
      ; Ordered.trichotomy    := Extended.Law1.order.strict.trichotomy |}).

Module Law2. (* Extended.Law *)

Module minimum. (* Extended.Law.minimum *)

Module left. (* Extended.Law.minimum.left *)

(* Extended.Law.minimum.left.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\min) +inf e = e.
Proof.
  intros A E lt O e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.minimum.left.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\min) -inf e = -inf.
Proof.
  intros A E lt O e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End left. (* Extended.Law.minimum.left *)

Module right. (* Extended.Law.minimum.right *)

(* Extended.Law.minimum.right.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\min) e +inf = e.
Proof.
  intros A E lt O e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.minimum.right.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\min) e -inf = -inf.
Proof.
  intros A E lt O e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End right. (* Extended.Law.minimum.right *)

(* [-inf] annihilates under [min], from both sides. *)
(* Extended.Law.minimum.annihilativity *)
Theorem annihilativity
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\min) -inf e = -inf \Conjunction (\min) e -inf = -inf.
Proof.
  intros A E lt O e.
  divide et impera.
  - ipso (minimum.left.annihilation e).
  - ipso (minimum.right.annihilation e).
Qed.

End minimum. (* Extended.Law.minimum *)

Module maximum. (* Extended.Law.maximum *)

Module left. (* Extended.Law.maximum.left *)

(* Extended.Law.maximum.left.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\max) -inf e = e.
Proof.
  intros A E lt O e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.maximum.left.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\max) +inf e = +inf.
Proof.
  intros A E lt O e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End left. (* Extended.Law.maximum.left *)

Module right. (* Extended.Law.maximum.right *)

(* Extended.Law.maximum.right.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\max) e -inf = e.
Proof.
  intros A E lt O e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.maximum.right.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\max) e +inf = +inf.
Proof.
  intros A E lt O e.
  match &e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End right. (* Extended.Law.maximum.right *)

(* [+inf] annihilates under [max], from both sides. *)
(* Extended.Law.maximum.annihilativity *)
Theorem annihilativity
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop} {O : Ordered lt}
      (e : Extended A),
      (\max) +inf e = +inf \Conjunction (\max) e +inf = +inf.
Proof.
  intros A E lt O e.
  divide et impera.
  - ipso (maximum.left.annihilation e).
  - ipso (maximum.right.annihilation e).
Qed.

End maximum. (* Extended.Law.maximum *)

End Law2. (* Extended.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Extended.Law *)

(* [+inf] is the identity of [min]. *)
Instance Extended_min_monoid
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Monoid (Ordered.min (A := Extended A)) +inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Monoid.semi_group := Ordered_min_semigroup
      ; Monoid.identity :=
          fun (e : Extended A) .
            (Extended.Law.minimum.left.identity e) \conj
              (Extended.Law.minimum.right.identity e) |}).

(* [-inf] is the identity of [max]. *)
Instance Extended_max_monoid
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Monoid (Ordered.max (A := Extended A)) -inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Monoid.semi_group := Ordered_max_semigroup
      ; Monoid.identity :=
          fun (e : Extended A) .
            (Extended.Law.maximum.left.identity e) \conj
              (Extended.Law.maximum.right.identity e) |}).

(* [-inf] annihilates under [min]. *)
Instance Extended_min_annihilative
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Annihilative (Ordered.min (A := Extended A)) -inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Annihilative.annihilativity := Extended.Law.minimum.annihilativity |}).

(* [+inf] annihilates under [max]. *)
Instance Extended_max_annihilative
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Annihilative (Ordered.max (A := Extended A)) +inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Annihilative.annihilativity := Extended.Law.maximum.annihilativity |}).

Instance Extended_min_abelian_monoid
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Monoid.Abelian (Ordered.min (A := Extended A)) +inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Monoid.Abelian.monoid := Extended_min_monoid
      ; Monoid.Abelian.commutativity := Ordered_min_commutative |}).

Instance Extended_max_abelian_monoid
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Monoid.Abelian (Ordered.max (A := Extended A)) -inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Monoid.Abelian.monoid := Extended_max_monoid
      ; Monoid.Abelian.commutativity := Ordered_max_commutative |}).

(* Under the [<=] of the order, [-inf] is the bottom of the lattice of [min] and [max]. *)
Instance Extended_min_max_bounded_below_lattice
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Lattice.Bounded.Below
        (Closure.Reflexive (LessThan lt))
        (Ordered.min (A := Extended A)) (Ordered.max (A := Extended A)) -inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Lattice.Bounded.Below.lattice := Ordered_min_max_lattice
      ; Lattice.Bounded.Below.bottom := Extended.Law.order.bottom lt |}).

(* Under the [<=] of the order, [+inf] is the top of the lattice of [min] and [max]. *)
Instance Extended_min_max_bounded_above_lattice
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Lattice.Bounded.Above
        (Closure.Reflexive (LessThan lt))
        (Ordered.min (A := Extended A)) (Ordered.max (A := Extended A)) +inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Lattice.Bounded.Above.lattice := Ordered_min_max_lattice
      ; Lattice.Bounded.Above.top := Extended.Law.order.top lt |}).

Instance Extended_min_max_bounded_lattice
  : \forall {A : \Universe} {E : Comparable A} {lt : A -> A -> \Prop}
      {O : Ordered lt},
      Lattice.Bounded
        (Closure.Reflexive (LessThan lt))
        (Ordered.min (A := Extended A)) (Ordered.max (A := Extended A))
        -inf +inf :=
  fun (A : \Universe) (E : Comparable A) (lt : A -> A -> \Prop) (O : Ordered lt) .
    ({| Lattice.Bounded.bounded_below_lattice := Extended_min_max_bounded_below_lattice
      ; Lattice.Bounded.bounded_above_lattice := Extended_min_max_bounded_above_lattice |}).

End Extended. (* Extended *)

Abbreviation Extended := Extended.T.

Existing Instance Extended.Extended_comparable.
Existing Instance Extended.Extended_hash.

Existing Instance Extended.Extended_ordered.

Existing Instance Extended.Extended_min_monoid.

Existing Instance Extended.Extended_max_monoid.

Existing Instance Extended.Extended_min_annihilative.

Existing Instance Extended.Extended_max_annihilative.

Existing Instance Extended.Extended_min_abelian_monoid.

Existing Instance Extended.Extended_max_abelian_monoid.

Existing Instance Extended.Extended_min_max_bounded_below_lattice.

Existing Instance Extended.Extended_min_max_bounded_above_lattice.

Existing Instance Extended.Extended_min_max_bounded_lattice.

Export (notations) Extended.

Instance Extended_functor
  : Functor Extended :=
  {| Functor.map         := fun (A : \Universe) (B : \Universe) . Extended.map
   ; Functor.identity    := @Extended.Law.mapping.identity
   ; Functor.composition := @Extended.Law.mapping.composition |}.

(* [Finite] stays reachable unprefixed, as a pattern too. A later file declaring
 * its own [Finite] rebinds this one with no warning.
 *)
Abbreviation Finite := Extended.Finite.
