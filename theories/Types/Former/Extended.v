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

#[local]
Unset Elimination Schemes.

Module Extended. (* Extended *)

(* A value of [A], or one of the two infinities: [\ninf] below every value and
 * [\pinf] above every value.
 *)
(* Extended.T *)
Inductive T (A : \Universe) : \Universe :=
  | NegativeInfinity : T A
  | Finite           : A -> T A
  | PositiveInfinity : T A.

#[global]
Arguments Extended.NegativeInfinity {A}.
#[global]
Arguments Extended.Finite           {A} a.
#[global]
Arguments Extended.PositiveInfinity {A}.

#[export]
Abbreviation Extended := T.

#[global]
Notation "\ninf" := Extended.NegativeInfinity
  : principia_type_scope.

#[global]
Notation "\pinf" := Extended.PositiveInfinity
  : principia_type_scope.

#[global]
Notation "-inf" := Extended.NegativeInfinity (only parsing).

#[global]
Notation "+inf" := Extended.PositiveInfinity (only parsing).

(* The eliminator that [match ... by] takes, written out. *)
(* Extended.induction *)
(* [\forall (A : \Universe) (P : Extended A -> \Prop),
 *    P \ninf -> (\forall (a : A), P (Finite a)) -> P \pinf -> \forall (e : Extended A), P e]
 *)
Definition induction
  : \forall (A : \Universe) (P : Extended A -> \Prop),
      P Extended.NegativeInfinity ->
      (\forall (a : A), P (Extended.Finite a)) ->
      P Extended.PositiveInfinity ->
      \forall (e : Extended A), P e
  := \fun (A : \Universe) (P : Extended A -> \Prop)
      (negative : P Extended.NegativeInfinity)
      (finite : \forall (a : A), P (Extended.Finite a))
      (positive : P Extended.PositiveInfinity)
      (e : Extended A) .
      match e with
      | Extended.NegativeInfinity => negative
      | Extended.Finite a         => finite a
      | Extended.PositiveInfinity => positive
      end.

(* [\ninf] is below every other value and [\pinf] above every other value; two
 * finite values are ordered as in [A].
 *)
(* Extended.precedes *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> Extended A -> Extended A -> \Bool]
 *)
Definition precedes := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
                        (p : Extended A) (q : Extended A) .
  match p, q with
  | \ninf, \ninf       => false
  | \ninf, _           => true
  | _, \ninf           => false
  | \pinf, _           => false
  | _, \pinf           => true
  | Finite a, Finite b => (a \precedes b)
  end.

Module Proposition. (* Extended.Proposition *)

(* Extended.Proposition.Precedes *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> Extended A -> Extended A -> \Prop] *)
Definition Precedes := \fun {A : \Universe} (R : A -> A -> \Prop)
                      (p : Extended A) (q : Extended A) .
  match p, q with
  | \ninf, \ninf       => \Falsum
  | \ninf, _           => \Verum
  | _, \ninf           => \Falsum
  | \pinf, _           => \Falsum
  | _, \pinf           => \Verum
  | Finite a, Finite b => R a b
  end.

End Proposition. (* Extended.Proposition *)

(* Extended.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Extended A -> Extended A -> \Bool] *)
Definition equal_to := \fun {A : \Universe} (tester : A -> A -> \Bool)
                      (p : Extended A) (q : Extended A) .
  match p, q with
  | \ninf, \ninf       => true
  | Finite a, Finite b => tester a b
  | \pinf, \pinf       => true
  | _, _               => false
  end.

Module hash. (* Extended.hash *)

(* [p] read into a hasher: [\ninf] as 00, [\pinf] as 10, and a finite value
 * as 01, then the value by [absorber].
 *)
(* Extended.hash.absorb *)
(* [\forall {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> Extended A -> S -> S]
 *)
Definition absorb := \fun {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) (p : Extended A) (s : S) .
  match p with
  | \ninf    => Hasher.absorb false (Hasher.absorb false s)
  | Finite a => absorber a (Hasher.absorb true (Hasher.absorb false s))
  | \pinf    => Hasher.absorb false (Hasher.absorb true s)
  end.

End hash. (* Extended.hash *)

(* [f] applied to a finite value; the two infinities stay as they are. *)
(* Extended.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> Extended A -> Extended B] *)
Definition map := \fun {A : \Universe} {B : \Universe} (f : A -> B) (e : Extended A) .
  match e return Extended B with
  | \ninf    => \ninf
  | Finite a => Finite (f a)
  | \pinf    => \pinf
  end.

Module Law1. (* Extended.Law *)

Module finite. (* Extended.Law.finite *)

(* Extended.Law.finite.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {a : A} {b : A}, Finite a = Finite b -> a = b.
Proof.
  intros A a b e.
  exue e |- facto.
  ipso facto.
Qed.

End finite. (* Extended.Law.finite *)

Module mapping. (* Extended.Law.mapping *)

(* Extended.Law.mapping.identity *)
Theorem identity
  : \forall {A : \Universe} (e : Extended A), map (\identity) e = e.
Proof.
  intros A e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.mapping.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B) (g : B -> C)
    (e : Extended A),
      map g (map f e) = map (g \compose f) e.
Proof.
  intros A B C f g e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.mapping.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (g : A -> B) (e : Extended A),
      (\forall (a : A), f a = g a) -> map f e = map g e.
Proof.
  intros A B f g e h.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; try? [quod idem est].
  simpl.
  leibniz (h a) in |- *.
  quod idem est.
Qed.

End mapping. (* Extended.Law.mapping *)

Module equality. (* Extended.Law.equality *)

(* Extended.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (p : Extended A) (q : Extended A),
      equal_to (==) p q = true \Biconditional p = q.
Proof.
  intros A C p q.
  match p with | NegativeInfinity | Finite a | PositiveInfinity end;
    match q with | NegativeInfinity | Finite b | PositiveInfinity end;
    simpl;
    try? [divide et impera; intro e; quod idem est | divide et impera; intro e; ex e quodlibet].
  let proof r
    : (a == b) = true \Biconditional a = b
    := Setoid.Decidable.reflection a b.
  divide et impera.
  - intro e.
    leibniz (modus aequans r, e) in |- *.
    quod idem est.
  - intro e.
    ipso (modus aequans r, (finite.injectivity e)).
Qed.

End equality. (* Extended.Law.equality *)

Module order. (* Extended.Law.order *)

Module strict. (* Extended.Law.order.strict *)

(* Extended.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : Extended A) (q : Extended A),
      precedes p q = true \Biconditional Proposition.Precedes R p q.
Proof.
  intros A E R O p q.
  divide et impera.
  - intro c.
    match p with | NegativeInfinity | Finite a | PositiveInfinity end;
      match q with | NegativeInfinity | Finite b | PositiveInfinity end;
      simpl c |- *;
      try? [ipso \verum | ex c quodlibet].
    ipso (modus aequans (Ordered.reflection a b), c).
  - intro h.
    match p with | NegativeInfinity | Finite a | PositiveInfinity end;
      match q with | NegativeInfinity | Finite b | PositiveInfinity end;
      simpl h |- *;
      try? [quod idem est | ex h quodlibet].
    ipso (modus aequans (Ordered.reflection a b), h).
Qed.

(* Extended.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : Extended A),
      \neg (Proposition.Precedes R p p).
Proof.
  intros A E R O p h.
  match p with | NegativeInfinity | Finite a | PositiveInfinity end;
    simpl h;
    try? [ex h quodlibet].
  ex (Ordered.irreflexivity a h) quodlibet.
Qed.

(* Extended.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : Extended A) (q : Extended A) (r : Extended A),
      Proposition.Precedes R p q -> Proposition.Precedes R q r -> Proposition.Precedes R p r.
Proof.
  intros A E R O p q r h1 h2.
  match p with | NegativeInfinity | Finite a | PositiveInfinity end;
    match q with | NegativeInfinity | Finite b | PositiveInfinity end;
    match r with | NegativeInfinity | Finite c | PositiveInfinity end;
    simpl h1, h2 |- *;
    try? [ipso \verum | quod est absurdum].
  ipso (Ordered.transitivity a b c h1 h2).
Qed.

(* Extended.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (p : Extended A) (q : Extended A),
      Proposition.Precedes R p q \Disjunction p = q \Disjunction Proposition.Precedes R q p.
Proof.
  intros A E R O p q.
  match p with | NegativeInfinity | Finite a | PositiveInfinity end.
  - match q with | NegativeInfinity | Finite b | PositiveInfinity end.
    + ipso (_ \disj ((refl \ninf) \disj _)).
    + disj \verum, _.
    + disj \verum, _.
  - match q with | NegativeInfinity | Finite b | PositiveInfinity end.
    + ipso (_ \disj (_ \disj \verum)).
    + match (Ordered.trichotomy a b) : Disjunction with
      | introduction_left l | introduction_right rest
      end.
      * disj l, _.
      * match rest : Disjunction with | introduction_left e | introduction_right g end.
        --
          leibniz e in |- *.
          ipso (_ \disj ((refl (Finite b)) \disj _)).
        -- ipso (_ \disj (_ \disj g)).
    + disj \verum, _.
  - match q with | NegativeInfinity | Finite b | PositiveInfinity end.
    + ipso (_ \disj (_ \disj \verum)).
    + ipso (_ \disj (_ \disj \verum)).
    + ipso (_ \disj ((refl \pinf) \disj _)).
Qed.

End strict. (* Extended.Law.order.strict *)

(* [Finite] keeps the order of [A] and brings no other. *)
(* Extended.Law.order.embedding *)
Theorem embedding
  : \forall {A : \Universe} (R : A -> A -> \Prop) (a : A) (b : A),
      Proposition.Precedes R (Finite a) (Finite b) \Biconditional R a b.
Proof.
  intros A R a b.
  unfold Proposition.Precedes in |- *.
  divide et impera; intro h; ipso h.
Qed.

(* Extended.Law.order.bottom *)
Theorem bottom
  : \forall {A : \Universe} (R : A -> A -> \Prop) (e : Extended A),
      Closure.Reflexive (Proposition.Precedes R) \ninf e.
Proof.
  intros A R e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end.
  - ipso (Closure.Reflexive.Same (refl \ninf)).
  - ipso (Closure.Reflexive.Step \verum).
  - ipso (Closure.Reflexive.Step \verum).
Qed.

(* Extended.Law.order.top *)
Theorem top
  : \forall {A : \Universe} (R : A -> A -> \Prop) (e : Extended A),
      Closure.Reflexive (Proposition.Precedes R) e \pinf.
Proof.
  intros A R e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end.
  - ipso (Closure.Reflexive.Step \verum).
  - ipso (Closure.Reflexive.Step \verum).
  - ipso (Closure.Reflexive.Same (refl \pinf)).
Qed.

End order. (* Extended.Law.order *)

End Law1. (* Extended.Law *)
Import Law1.

(* Extended values can be told apart when the values of [A] can. *)
#[export]
Instance Extended_comparable
  : \forall {A : \Universe} {C : Comparable A}, Comparable (Extended A) :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to   := equal_to (==)
      ; Setoid.Decidable.reflection := Extended.Law1.equality.reflection |}).

#[export]
Instance Extended_hash
  : \forall {A : \Universe} {X : Hash A}, Hash (Extended A) :=
  \fun (A : \Universe) (X : Hash A) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb
      Hash.absorb |}).

(* The order of [A] with [\ninf] below it and [\pinf] above it. *)
#[export]
Instance Extended_ordered
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Ordered (Proposition.Precedes R) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Ordered.precedes      := precedes
      ; Ordered.reflection    := Extended.Law1.order.strict.reflection
      ; Ordered.irreflexivity := Extended.Law1.order.strict.irreflexivity
      ; Ordered.transitivity  := Extended.Law1.order.strict.transitivity
      ; Ordered.trichotomy    := Extended.Law1.order.strict.trichotomy |}).

Module Law2. (* Extended.Law *)

Module minimum. (* Extended.Law.minimum *)

Module left. (* Extended.Law.minimum.left *)

(* Extended.Law.minimum.left.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\min) \pinf e = e.
Proof.
  intros A E R O e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.minimum.left.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\min) \ninf e = \ninf.
Proof.
  intros A E R O e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End left. (* Extended.Law.minimum.left *)

Module right. (* Extended.Law.minimum.right *)

(* Extended.Law.minimum.right.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\min) e \pinf = e.
Proof.
  intros A E R O e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.minimum.right.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\min) e \ninf = \ninf.
Proof.
  intros A E R O e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End right. (* Extended.Law.minimum.right *)

(* [\ninf] annihilates under [min], from both sides. *)
(* Extended.Law.minimum.annihilativity *)
Theorem annihilativity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\min) \ninf e = \ninf \Conjunction (\min) e \ninf = \ninf.
Proof.
  intros A E R O e.
  divide et impera.
  - ipso (minimum.left.annihilation e).
  - ipso (minimum.right.annihilation e).
Qed.

End minimum. (* Extended.Law.minimum *)

Module maximum. (* Extended.Law.maximum *)

Module left. (* Extended.Law.maximum.left *)

(* Extended.Law.maximum.left.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\max) \ninf e = e.
Proof.
  intros A E R O e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.maximum.left.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\max) \pinf e = \pinf.
Proof.
  intros A E R O e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End left. (* Extended.Law.maximum.left *)

Module right. (* Extended.Law.maximum.right *)

(* Extended.Law.maximum.right.identity *)
Theorem identity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\max) e \ninf = e.
Proof.
  intros A E R O e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

(* Extended.Law.maximum.right.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\max) e \pinf = \pinf.
Proof.
  intros A E R O e.
  match e with | NegativeInfinity | Finite a | PositiveInfinity end; quod idem est.
Qed.

End right. (* Extended.Law.maximum.right *)

(* [\pinf] annihilates under [max], from both sides. *)
(* Extended.Law.maximum.annihilativity *)
Theorem annihilativity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (e : Extended A),
      (\max) \pinf e = \pinf \Conjunction (\max) e \pinf = \pinf.
Proof.
  intros A E R O e.
  divide et impera.
  - ipso (maximum.left.annihilation e).
  - ipso (maximum.right.annihilation e).
Qed.

End maximum. (* Extended.Law.maximum *)

End Law2. (* Extended.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Extended.Law *)

(* [\pinf] is the identity of [min]. *)
#[export]
Instance Extended_min_monoid
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Monoid (Ordered.min (A := Extended A)) \pinf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Monoid.semi_group := Ordered_min_semigroup
      ; Monoid.identity :=
          \fun (e : Extended A) .
            (Extended.Law.minimum.left.identity e) \conj
              (Extended.Law.minimum.right.identity e) |}).

(* [\ninf] is the identity of [max]. *)
#[export]
Instance Extended_max_monoid
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Monoid (Ordered.max (A := Extended A)) \ninf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Monoid.semi_group := Ordered_max_semigroup
      ; Monoid.identity :=
          \fun (e : Extended A) .
            (Extended.Law.maximum.left.identity e) \conj
              (Extended.Law.maximum.right.identity e) |}).

(* [\ninf] annihilates under [min]. *)
#[export]
Instance Extended_min_annihilative
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Annihilative (Ordered.min (A := Extended A)) \ninf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Annihilative.annihilativity := Extended.Law.minimum.annihilativity |}).

(* [\pinf] annihilates under [max]. *)
#[export]
Instance Extended_max_annihilative
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Annihilative (Ordered.max (A := Extended A)) \pinf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Annihilative.annihilativity := Extended.Law.maximum.annihilativity |}).

#[export]
Instance Extended_min_abelian_monoid
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Monoid.Abelian (Ordered.min (A := Extended A)) \pinf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Monoid.Abelian.monoid := Extended_min_monoid
      ; Monoid.Abelian.commutativity := Ordered_min_commutative |}).

#[export]
Instance Extended_max_abelian_monoid
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Monoid.Abelian (Ordered.max (A := Extended A)) \ninf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Monoid.Abelian.monoid := Extended_max_monoid
      ; Monoid.Abelian.commutativity := Ordered_max_commutative |}).

(* Under the [<=] of the order, [\ninf] is the bottom of the lattice of [min] and [max]. *)
#[export]
Instance Extended_min_max_bounded_below_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Lattice.Bounded.Below
        (Closure.Reflexive (Proposition.Precedes R))
        (Ordered.min (A := Extended A)) (Ordered.max (A := Extended A)) \ninf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Bounded.Below.lattice := Ordered.Law.lattice
      ; Lattice.Bounded.Below.bottom := Extended.Law.order.bottom R |}).

(* Under the [<=] of the order, [\pinf] is the top of the lattice of [min] and [max]. *)
#[export]
Instance Extended_min_max_bounded_above_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Lattice.Bounded.Above
        (Closure.Reflexive (Proposition.Precedes R))
        (Ordered.min (A := Extended A)) (Ordered.max (A := Extended A)) \pinf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Bounded.Above.lattice := Ordered.Law.lattice
      ; Lattice.Bounded.Above.top := Extended.Law.order.top R |}).

#[export]
Instance Extended_min_max_bounded_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Lattice.Bounded
        (Closure.Reflexive (Proposition.Precedes R))
        (Ordered.min (A := Extended A)) (Ordered.max (A := Extended A))
        \ninf \pinf :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    ({| Lattice.Bounded.bounded_below_lattice := Extended_min_max_bounded_below_lattice
      ; Lattice.Bounded.bounded_above_lattice := Extended_min_max_bounded_above_lattice |}).

#[export]
Instance Extended_min_max_distributive_lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}
      {O : Ordered R},
      Lattice.Distributive
        (Closure.Reflexive (Proposition.Precedes R))
        (Ordered.min (A := Extended A)) (Ordered.max (A := Extended A)) :=
  \fun (A : \Universe) (E : Comparable A) (R : A -> A -> \Prop) (O : Ordered R) .
    Ordered.Law.lattice.distributivity.

End Extended. (* Extended *)

#[export]
Abbreviation Extended := Extended.T.

#[export]
Existing Instance Extended.Extended_comparable.
#[export]
Existing Instance Extended.Extended_hash.

#[export]
Existing Instance Extended.Extended_ordered.

#[export]
Existing Instance Extended.Extended_min_monoid.

#[export]
Existing Instance Extended.Extended_max_monoid.

#[export]
Existing Instance Extended.Extended_min_annihilative.

#[export]
Existing Instance Extended.Extended_max_annihilative.

#[export]
Existing Instance Extended.Extended_min_abelian_monoid.

#[export]
Existing Instance Extended.Extended_max_abelian_monoid.

#[export]
Existing Instance Extended.Extended_min_max_bounded_below_lattice.

#[export]
Existing Instance Extended.Extended_min_max_bounded_above_lattice.

#[export]
Existing Instance Extended.Extended_min_max_bounded_lattice.
#[export]
Existing Instance Extended.Extended_min_max_distributive_lattice.

Export (notations) Extended.

#[export]
Instance Extended_functor
  : Functor Extended :=
  {| Functor.map            := \fun (A : \Universe) (B : \Universe) . Extended.map
   ; Functor.identity       := @Extended.Law.mapping.identity
   ; Functor.composition    := @Extended.Law.mapping.composition
   ; Functor.extensionality := @Extended.Law.mapping.extensionality |}.

(* [Finite] stays reachable unprefixed, as a pattern too. A later file declaring
 * its own [Finite] rebinds this one with no warning.
 *)
#[export]
Abbreviation Finite := Extended.Finite.
