(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Bifunctor.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

Module Product. (* Product *)

(* A product holds one [A] and one [B], in that order. Both are parameters:
 * the type of each component is fixed for the whole product.
 *)
(* Product.T *)
Inductive T (A : \Universe) (B : \Universe) : \Universe :=
  | introduction : A -> B -> T A B.

#[global]
Arguments Product.introduction {A} {B} a b.

#[export]
Abbreviation Product := T.

(* The pair of [a] and [b], and [(\product)], the constructor by itself. Both print as well as
 * parse: a pair reads the same in a goal as in the source that built it.
 *)
#[global]
Notation "( \product )" := Product.introduction.
#[global]
Notation "a \product b" := (Product.introduction a b).

(* The eliminator that [match ... by] takes, written out. *)
(* Product.induction *)
Definition induction
  : \forall (A : \Universe) (B : \Universe) (P : Product A B -> \Prop),
    (\forall (a : A) (b : B), P (a \product b)) ->
    (\forall (p : Product A B), P p)
  := \fun (A : \Universe) (B : \Universe) (P : Product A B -> \Prop)
      (step : \forall (a : A) (b : B),
      P (a \product b)) (p : Product A B) .
      match p with
      | (a \product b) => step a b
      end.

(* Product.first *)
(* [\forall {A : \Universe} {B : \Universe}, Product A B -> A] *)
Definition first := \fun {A : \Universe} {B : \Universe} (p : Product A B) .
  match p return A with
  | (a \product _) => a
  end.

(* Product.second *)
(* [\forall {A : \Universe} {B : \Universe}, Product A B -> B] *)
Definition second := \fun {A : \Universe} {B : \Universe} (p : Product A B) .
  match p return B with
  | (_ \product b) => b
  end.

(* Product.swap *)
(* [\forall {A : \Universe} {B : \Universe}, Product A B -> Product B A] *)
Definition swap := \fun {A : \Universe} {B : \Universe} (p : Product A B) .
  match p return Product B A with
  | (a \product b) => (b \product a)
  end.

(* Product.map *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe},
 *    (A -> C) -> (B -> D) -> Product A B -> Product C D]
 *)
Definition map := \fun {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
                    (f : A -> C) (g : B -> D)
                    (p : Product A B) .
  match p return Product C D with
  | (a \product b) => ((f a) \product (g b))
  end.

Module map. (* Product.map *)

(* Product.map.first *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (A -> C) -> Product A B -> Product C B]
 *)
Definition first := \fun {A : \Universe} {B : \Universe} {C : \Universe}
                      (f : A -> C) (p : Product A B) .
  match p return Product C B with
  | (a \product b) => ((f a) \product b)
  end.

(* Product.map.second *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (B -> C) -> Product A B -> Product A C]
 *)
Definition second := \fun {A : \Universe} {B : \Universe} {C : \Universe}
                      (f : B -> C) (p : Product A B) .
  match p return Product A C with
  | (a \product b) => (a \product (f b))
  end.

End map. (* Product.map *)

(* Product.curry *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe}, (Product A B -> C) -> A -> B -> C] *)
Definition curry := \fun {A : \Universe} {B : \Universe} {C : \Universe}
                      (f : Product A B -> C) (a : A) (b : B) .
  f (a \product b).

(* Product.uncurry *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe}, (A -> B -> C) -> Product A B -> C] *)
Definition uncurry := \fun {A : \Universe} {B : \Universe} {C : \Universe}
                        (f : A -> B -> C) (p : Product A B) .
  match p return C with
  | (a \product b) => f a b
  end.

(* Product.direct *)
(* [\forall {A : \Universe} {B : \Universe},
 *    (A -> A -> A) -> (B -> B -> B) -> Product A B -> Product A B -> Product A B]
 *)
Definition direct := \fun {A : \Universe} {B : \Universe}
                      (f1 : A -> A -> A) (f2 : B -> B -> B)
                      (p1 : Product A B) (p2 : Product A B) .
  match p1, p2 return Product A B with
  | (a1 \product b1), (a2 \product b2) => ((f1 a1 a2) \product (f2 b1 b2))
  end.

(* Each component passes its own tester, the first of [tester] for the first
 * components and the second for the second.
 *)
(* Product.equal_to *)
(* [\forall {A : \Universe} {B : \Universe},
 *    Product (A -> A -> \Bool) (B -> B -> \Bool) -> Product A B -> Product A B -> \Bool]
 *)
Definition equal_to := \fun {A : \Universe} {B : \Universe}
                    (tester : Product (A -> A -> \Bool) (B -> B -> \Bool))
                    (p : Product A B) (q : Product A B) .
  (first tester (first p) (first q) \and second tester (second p) (second q)).

Module hash. (* Product.hash *)

(* The first component by the first absorber, then the second component by
 * the second.
 *)
(* Product.hash.absorb *)
(* [\forall {A : \Universe} {B : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> Product (A -> S -> S) (B -> S -> S) -> Product A B -> S -> S]
 *)
Definition absorb
  := \fun {A : \Universe} {B : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : Product (A -> S -> S) (B -> S -> S))
                    (p : Product A B) (s : S) .
  second absorber (second p) (first absorber (first p) s).

End hash. (* Product.hash *)

(* Lexicographic: the first components by their order, the second components by
 * theirs only when the first are equal.
 *)
(* Product.precedes *)
(* [\forall {A : \Universe} {B : \Universe} {EA : Comparable A} {RA : A -> A -> \Prop},
 *    Ordered RA ->
 *    \forall {EB : Comparable B} {RB : B -> B -> \Prop},
 *    Ordered RB -> Product A B -> Product A B -> \Bool]
 *)
Definition precedes := \fun {A : \Universe} {B : \Universe}
                        {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
                        {EB : Comparable B} {RB : B -> B -> \Prop} {OB : Ordered RB}
                        (p : Product A B) (q : Product A B) .
  match p, q return \Bool with
  | (a1 \product b1), (a2 \product b2) =>
      match (a1 \precedes a2) with
      | true  => true
      | false =>
          match (a1 == a2) with
          | true  => (b1 \precedes b2)
          | false => false
          end
      end
  end.

Module Proposition. (* Product.Proposition *)

(* [p] is below [q] when its first component is below, or the first components are equal and
 * its second is below.
 *)
(* Product.Proposition.Precedes *)
(* [\forall {A : \Universe} {B : \Universe},
 *    (A -> A -> \Prop) -> (B -> B -> \Prop) -> Product A B -> Product A B -> \Prop]
 *)
Definition Precedes := \fun {A : \Universe} {B : \Universe}
                      (RA : A -> A -> \Prop) (RB : B -> B -> \Prop)
                      (p : Product A B) (q : Product A B) .
  RA (first p) (first q) \Disjunction (first p = first q \Conjunction RB (second p) (second q)).

End Proposition. (* Product.Proposition *)

Module Law. (* Product.Law *)

(* Product.Law.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {B : \Universe} {a1 : A} {b1 : B} {a2 : A} {b2 : B},
      ((a1 \product b1) = (a2 \product b2)) -> (a1 = a2) \Conjunction (b1 = b2).
Proof.
  intros A B a1 b1 a2 b2 e.
  congru first,  e |- a. simpl a.
  congru second, e |- b. simpl b.
  conj a, b.
Qed.

(* Product.Law.surjectivity *)
Theorem surjectivity
  : \forall {A : \Universe} {B : \Universe} (p : Product A B),
      p = ((first p) \product (second p)).
Proof.
  intros A B p.
  match p with | a b end.
  quod idem est.
Qed.

Module projection. (* Product.Law.projection *)

(* Product.Law.projection.first *)
Theorem first
  : \forall {A : \Universe} {B : \Universe} (a : A) (b : B), Product.first (a \product b) = a.
Proof.
  intros A B a b.
  quod idem est.
Qed.

(* Product.Law.projection.second *)
Theorem second
  : \forall {A : \Universe} {B : \Universe} (a : A) (b : B), Product.second (a \product b) = b.
Proof.
  intros A B a b.
  quod idem est.
Qed.

End projection. (* Product.Law.projection *)

Module swapping. (* Product.Law.swapping *)

(* Product.Law.swapping.involution *)
Theorem involution
  : \forall {A : \Universe} {B : \Universe} (p : Product A B), swap (swap p) = p.
Proof.
  intros A B p.
  match p with | a b end.
  quod idem est.
Qed.

End swapping. (* Product.Law.swapping *)

Module mapping. (* Product.Law.mapping *)

Module first. (* Product.Law.mapping.first *)

(* Product.Law.mapping.first.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (p : Product A B), map.first (\identity) p = p.
Proof.
  intros A B p.
  match p with | a b end.
  quod idem est.
Qed.

(* Product.Law.mapping.first.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe} (f : A -> C)
    (g : C -> D) (p : Product A B),
      map.first g (map.first f p) = map.first (g \compose f) p.
Proof.
  intros A B C D f g p.
  match p with | a b end.
  quod idem est.
Qed.

End first. (* Product.Law.mapping.first *)

Module second. (* Product.Law.mapping.second *)

(* Product.Law.mapping.second.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (p : Product A B), map.second (\identity) p = p.
Proof.
  intros A B p.
  match p with | a b end.
  quod idem est.
Qed.

(* Product.Law.mapping.second.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe} (f : B -> C)
    (g : C -> D) (p : Product A B),
      map.second g (map.second f p) = map.second (g \compose f) p.
Proof.
  intros A B C D f g p.
  match p with | a b end.
  quod idem est.
Qed.

End second. (* Product.Law.mapping.second *)

(* Product.Law.mapping.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe} (f : A -> C)
    (g : B -> D) (p : Product A B),
      map.first f (map.second g p) = map.second g (map.first f p).
Proof.
  intros A B C D f g p.
  match p with | a b end.
  quod idem est.
Qed.

(* Product.Law.mapping.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (p : Product A B),
      map (\identity) (\identity) p = p.
Proof.
  intros A B p.
  match p with | a b end.
  quod idem est.
Qed.

(* Product.Law.mapping.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe} {E : \Universe}
    {F : \Universe}
      (f1 : A -> C) (f2 : B -> D) (g1 : C -> E) (g2 : D -> F) (p : Product A B),
      map g1 g2 (map f1 f2 p) = map (g1 \compose f1) (g2 \compose f2) p.
Proof.
  intros A B C D E F f1 f2 g1 g2 p.
  match p with | a b end.
  quod idem est.
Qed.

(* Product.Law.mapping.decomposition *)
Theorem decomposition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
      (f : A -> C) (g : B -> D) (p : Product A B),
      map f g p = map.first f (map.second g p).
Proof.
  intros A B C D f g p.
  match p with | a b end.
  quod idem est.
Qed.

End mapping. (* Product.Law.mapping *)

Module currying. (* Product.Law.currying *)

Module inversion. (* Product.Law.currying.inversion *)

(* Product.Law.currying.inversion.uncurrying *)
Theorem uncurrying
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C) (a : A) (b : B),
      curry (uncurry f) a b = f a b.
Proof.
  intros A B C f a b.
  quod idem est.
Qed.

End inversion. (* Product.Law.currying.inversion *)

End currying. (* Product.Law.currying *)

Module uncurrying. (* Product.Law.uncurrying *)

Module inversion. (* Product.Law.uncurrying.inversion *)

(* Product.Law.uncurrying.inversion.currying *)
Theorem currying
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : Product A B -> C)
    (p : Product A B),
      uncurry (curry f) p = f p.
Proof.
  intros A B C f p.
  match p with | a b end.
  quod idem est.
Qed.

End inversion. (* Product.Law.uncurrying.inversion *)

End uncurrying. (* Product.Law.uncurrying *)

Module direct. (* Product.Law.direct *)

(* Product.Law.direct.associativity *)
Theorem associativity
  : \forall {A : \Universe} {B : \Universe}
      {f1 : A -> A -> A} {f2 : B -> B -> B},
      Semi.Group f1 ->
      Semi.Group f2 ->
      \forall (p1 : Product A B) (p2 : Product A B) (p3 : Product A B),
        direct f1 f2 (direct f1 f2 p1 p2) p3
      = direct f1 f2 p1 (direct f1 f2 p2 p3).
Proof.
  intros A B f1 f2 SA SB p1 p2 p3.
  match p1 with | a1 b1 end.
  match p2 with | a2 b2 end.
  match p3 with | a3 b3 end.
  simpl.
  leibniz (Associative.associativity a1 a2 a3) in |- *.
  leibniz (Associative.associativity b1 b2 b3) in |- *.
  quod idem est.
Qed.

Module left. (* Product.Law.direct.left *)

(* Product.Law.direct.left.identity *)
Lemma identity
  : \forall {A : \Universe} {B : \Universe}
      {f1 : A -> A -> A} {eA : A} {f2 : B -> B -> B} {eB : B},
      Monoid f1 eA ->
      Monoid f2 eB ->
      \forall (p : Product A B),
        direct f1 f2 (eA \product eB) p = p.
Proof.
  intros A B f1 eA f2 eB MA MB p.
  match p with | a b end.
  simpl.
  match (Monoid.identity a) with | la _ end.
  match (Monoid.identity b) with | lb _ end.
  leibniz la in |- *.
  leibniz lb in |- *.
  quod idem est.
Qed.

End left. (* Product.Law.direct.left *)

Module right. (* Product.Law.direct.right *)

(* Product.Law.direct.right.identity *)
Lemma identity
  : \forall {A : \Universe} {B : \Universe}
      {f1 : A -> A -> A} {eA : A} {f2 : B -> B -> B} {eB : B},
      Monoid f1 eA ->
      Monoid f2 eB ->
      \forall (p : Product A B),
      direct f1 f2 p (eA \product eB) = p.
Proof.
  intros A B f1 eA f2 eB MA MB p.
  match p with | a b end.
  simpl.
  match (Monoid.identity a) with | _ ra end.
  match (Monoid.identity b) with | _ rb end.
  leibniz ra in |- *.
  leibniz rb in |- *.
  quod idem est.
Qed.

End right. (* Product.Law.direct.right *)

(* Product.Law.direct.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe}
      {f1 : A -> A -> A} {eA : A} {f2 : B -> B -> B} {eB : B},
      Monoid f1 eA ->
      Monoid f2 eB ->
      \forall (p : Product A B),
        (direct f1 f2 (eA \product eB) p = p)
      \Conjunction (direct f1 f2 p (eA \product eB) = p).
Proof.
  intros A B f1 eA f2 eB MA MB p.
  divide et impera.
  - ipso (direct.left.identity  MA MB p).
  - ipso (direct.right.identity MA MB p).
Qed.

(* Product.Law.direct.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {B : \Universe} {f1 : A -> A -> A} {f2 : B -> B -> B},
      Commutative f1 ->
      Commutative f2 ->
      \forall (p1 : Product A B) (p2 : Product A B),
        direct f1 f2 p1 p2 = direct f1 f2 p2 p1.
Proof.
  intros A B f1 f2 CA CB p1 p2.
  match p1 with | a1 b1 end.
  match p2 with | a2 b2 end.
  simpl.
  leibniz (Commutative.commutativity a1 a2) in |- *.
  leibniz (Commutative.commutativity b1 b2) in |- *.
  quod idem est.
Qed.

End direct. (* Product.Law.direct *)

Module equality. (* Product.Law.equality *)

Module local. (* Product.Law.equality.local *)

(* Each tester has to decide equality only for the component of [p]. *)
(* Product.Law.equality.local.reflection *)
Theorem reflection
  : \forall {A : \Universe} {B : \Universe}
      (tester : Product (A -> A -> \Bool) (B -> B -> \Bool)) (p : Product A B),
      (\forall (a : A), first tester (first p) a = true \Biconditional first p = a) ->
      (\forall (b : B), second tester (second p) b = true \Biconditional second p = b) ->
      \forall (q : Product A B), equal_to tester p q = true \Biconditional p = q.
Proof.
  intros A B tester p.
  match tester with | first_tester second_tester end.
  match p with | a1 b1 end.
  simpl.
  intros ha hb q.
  match q with | a2 b2 end.
  unfold equal_to in |- *.
  simpl.
  let proof ra := ha a2.
  let proof rb := hb b2.
  match (first_tester a1 a2) with | | end.
  - unfold (_ \and _) in |- *.
    let proof ea := modus aequans ra, (Identity.reflexivity true).
    divide et impera.
    + intro e.
      let proof eb := modus aequans rb, e.
      leibniz
        -> ea,
        -> eb
        in |- *.
      quod idem est.
    + intro e.
      match (injectivity e) with | _ eb end.
      ipso (modus aequans rb, eb).
  - unfold (_ \and _) in |- *.
    divide et impera.
    + quod est absurdum.
    + intro e.
      match (injectivity e) with | ea _ end.
      let proof t := modus aequans ra, ea.
      ex t quodlibet.
Qed.

End local. (* Product.Law.equality.local *)

(* Product.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {B : \Universe} {CA : Comparable A} {CB : Comparable B}
      (p : Product A B) (q : Product A B),
      equal_to ((==) \product (==)) p q = true \Biconditional p = q.
Proof.
  intros A B CA CB p q.
  ipso
    (equality.local.reflection ((==) \product (==)) p
      (\fun (a : A) . Setoid.Decidable.reflection (first p) a)
      (\fun (b : B) . Setoid.Decidable.reflection (second p) b)
      q).
Qed.

End equality. (* Product.Law.equality *)

Module order. (* Product.Law.order *)

Module strict. (* Product.Law.order.strict *)

(* Product.Law.order.strict.specification *)
Theorem specification
  : \forall {A : \Universe} {B : \Universe} (RA : A -> A -> \Prop) (RB : B -> B -> \Prop)
      (p : Product A B) (q : Product A B),
      Proposition.Precedes RA RB p q
      = (RA (first p) (first q)
        \Disjunction (first p = first q \Conjunction RB (second p) (second q))).
Proof.
  intros A B RA RB p q.
  quod idem est.
Qed.

(* Product.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {B : \Universe}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {EB : Comparable B} {RB : B -> B -> \Prop} {OB : Ordered RB}
      (p : Product A B) (q : Product A B),
      precedes p q = true \Biconditional Proposition.Precedes RA RB p q.
Proof.
  intros A B EA RA OA EB RB OB p q.
  match p : Product with | introduction a1 b1 end.
  match q : Product with | introduction a2 b2 end.
  unfold precedes, Proposition.Precedes in |- *.
  unfold first, second in |- *.
  match (a1 \precedes a2) with | true | false end |- c.
  - divide et impera.
    + intro t.
      disj (modus aequans (Ordered.reflection a1 a2), c), _.
    + intro h.
      quod idem est.
  - match (a1 == a2) with | true | false end |- d.
    + let proof e := modus aequans (Setoid.Decidable.reflection a1 a2), d.
      divide et impera.
      * intro t.
        disj _, (e \conj (modus aequans (Ordered.reflection b1 b2), t)).
      * intro h.
        match h : Disjunction with | introduction_left l | introduction_right r end.
        --
          let proof t := modus aequans (Ordered.reflection a1 a2), l.
          leibniz c in t.
          ex t quodlibet.
        --
          match r : Conjunction with | introduction _ s end.
          ipso (modus aequans (Ordered.reflection b1 b2), s).
    + divide et impera.
      * quod est absurdum.
      * intro h.
        match h : Disjunction with | introduction_left l | introduction_right r end.
        --
          let proof t := modus aequans (Ordered.reflection a1 a2), l.
          leibniz c in t.
          ex t quodlibet.
        --
          match r : Conjunction with | introduction e _ end.
          let proof t := modus aequans (Setoid.Decidable.reflection a1 a2), e.
          leibniz d in t.
          ex t quodlibet.
Qed.

(* Product.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {B : \Universe}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {EB : Comparable B} {RB : B -> B -> \Prop} {OB : Ordered RB}
      (p : Product A B),
      \neg (Proposition.Precedes RA RB p p).
Proof.
  intros A B EA RA OA EB RB OB p h.
  unfold Proposition.Precedes in h.
  match h : Disjunction with | introduction_left l | introduction_right r end.
  - ex (Ordered.irreflexivity (first p) l) quodlibet.
  - match r : Conjunction with | introduction _ s end.
    ex (Ordered.irreflexivity (second p) s) quodlibet.
Qed.

(* Product.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {B : \Universe}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {EB : Comparable B} {RB : B -> B -> \Prop} {OB : Ordered RB}
      (p : Product A B) (q : Product A B) (r : Product A B),
      Proposition.Precedes RA RB p q -> Proposition.Precedes RA RB q r -> Proposition.Precedes RA RB p r.
Proof.
  intros A B EA RA OA EB RB OB p q r h1 h2.
  match p : Product with | introduction a1 b1 end.
  match q : Product with | introduction a2 b2 end.
  match r : Product with | introduction a3 b3 end.
  unfold Proposition.Precedes in h1, h2 |- *.
  unfold first, second in h1, h2 |- *.
  match h1 : Disjunction with | introduction_left l1 | introduction_right r1 end;
    match h2 : Disjunction with | introduction_left l2 | introduction_right r2 end.
  - disj (Ordered.transitivity a1 a2 a3 l1 l2), _.
  - match r2 : Conjunction with | introduction e23 _ end.
    leibniz e23 in l1.
    disj l1, _.
  - match r1 : Conjunction with | introduction e12 _ end.
    leibniz (symm e12) in l2.
    disj l2, _.
  - match r1 : Conjunction with | introduction e12 s12 end.
    match r2 : Conjunction with | introduction e23 s23 end.
    disj _, ((trans e12, e23) \conj (Ordered.transitivity b1 b2 b3 s12 s23)).
Qed.

(* Product.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {B : \Universe}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {EB : Comparable B} {RB : B -> B -> \Prop} {OB : Ordered RB}
      (p : Product A B) (q : Product A B),
      Proposition.Precedes RA RB p q \Disjunction p = q \Disjunction Proposition.Precedes RA RB q p.
Proof.
  intros A B EA RA OA EB RB OB p q.
  match p : Product with | introduction a1 b1 end.
  match q : Product with | introduction a2 b2 end.
  unfold Proposition.Precedes in |- *.
  unfold first, second in |- *.
  match (Ordered.trichotomy a1 a2) : Disjunction with
  | introduction_left l | introduction_right rest
  end.
  - disj (l \disj _), _.
  - match rest : Disjunction with | introduction_left e | introduction_right g end.
    + leibniz e in |- *.
      match (Ordered.trichotomy b1 b2) : Disjunction with
      | introduction_left l | introduction_right rest'
      end.
      * disj (_ \disj ((refl a2) \conj l)), _.
      * match rest' : Disjunction with | introduction_left e' | introduction_right g' end.
        --
          leibniz e' in |- *.
          ipso (_ \disj ((refl (a2 \product b2)) \disj _)).
        -- ipso (_ \disj (_ \disj (_ \disj ((refl a2) \conj g')))).
    + ipso (_ \disj (_ \disj (g \disj _))).
Qed.

(* Two pairs whose first components differ are ordered by those alone. *)
(* Product.Law.order.strict.precedence *)
Theorem precedence
  : \forall {A : \Universe} {B : \Universe}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {EB : Comparable B} {RB : B -> B -> \Prop} {OB : Ordered RB}
      (p : Product A B) (q : Product A B),
      ((first p) \precedes (first q)) = true -> precedes p q = true.
Proof.
  intros A B EA RA OA EB RB OB p q.
  match p with | introduction a x end.
  match q with | introduction b y end.
  simpl.
  intro h.
  leibniz h in |- *.
  quod idem est.
Qed.

End strict. (* Product.Law.order.strict *)

End order. (* Product.Law.order *)

End Law. (* Product.Law *)

(* A product tells its values apart when both components do. *)
#[export]
Instance Product_comparable
  : \forall {A : \Universe} {B : \Universe} {CA : Comparable A} {CB : Comparable B},
      Comparable (Product A B) :=
  \fun (A : \Universe) (B : \Universe) (CA : Comparable A) (CB : Comparable B) .
    ({| Setoid.Decidable.equal_to := equal_to ((==) \product (==))
      ; Setoid.Decidable.reflection := Product.Law.equality.reflection |}).

#[export]
Instance Product_hash
  : \forall {A : \Universe} {B : \Universe} {XA : Hash A} {XB : Hash B}, Hash (Product A B) :=
  \fun (A : \Universe) (B : \Universe) (XA : Hash A) (XB : Hash B) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
          hash.absorb (Hash.absorb \product Hash.absorb) |}).

(* A product is ordered lexicographically when both components are ordered. *)
#[export]
Instance Product_ordered
  : \forall {A : \Universe} {B : \Universe}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {EB : Comparable B} {RB : B -> B -> \Prop} {OB : Ordered RB},
      Ordered (Proposition.Precedes RA RB) :=
  \fun (A : \Universe) (B : \Universe)
    (EA : Comparable A) (RA : A -> A -> \Prop) (OA : Ordered RA)
    (EB : Comparable B) (RB : B -> B -> \Prop) (OB : Ordered RB) .
    ({| Ordered.precedes      := precedes
      ; Ordered.reflection    := Product.Law.order.strict.reflection
      ; Ordered.irreflexivity := Product.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := Product.Law.order.strict.transitivity
      ; Ordered.trichotomy    := Product.Law.order.strict.trichotomy |}).

End Product. (* Product *)

#[export]
Abbreviation Product := Product.T.

#[export]
Existing Instance Product.Product_comparable.
#[export]
Existing Instance Product.Product_hash.

#[export]
Existing Instance Product.Product_ordered.

Export (notations) Product.

(* The type of the pairs of an [A] and a [B]. *)
#[global]
Notation "A \Product B" := (Product A B).
#[global]
Notation "( \Product )" := Product (only parsing).

(* The projections under their textbook names. Each is a keyword standing
 * for the function itself, so [\pi_1 p] is ordinary application and
 * [\pi_1 (a \product b)] computes as [Product.first (a \product b)] does.
 *)
#[global]
Notation "'\pi_1'" := Product.first (only parsing).
#[global]
Notation "'\pi_2'" := Product.second (only parsing).

#[export]
Instance Product_bifunctor
  : Bifunctor Product :=
  {| Bifunctor.map         := @Product.map
   ; Bifunctor.identity    := @Product.Law.mapping.identity
   ; Bifunctor.composition := @Product.Law.mapping.composition |}.

#[export]
Instance Product_semigroup
  : \forall (A : \Universe) (opA : A -> A -> A)
      (B : \Universe) (opB : B -> B -> B),
      Semi.Group opA ->
      Semi.Group opB ->
      Semi.Group (Product.direct opA opB) :=
  \fun (A : \Universe) (opA : A -> A -> A)
    (B : \Universe) (opB : B -> B -> B)
    (SA : Semi.Group opA)
    (SB : Semi.Group opB) .
    ({| Semi.Group.associativity :=
        {| Associative.associativity := Product.Law.direct.associativity SA SB |} |}).

#[export]
Instance Product_monoid
  : \forall (A : \Universe) (opA : A -> A -> A) (eA : A)
      (B : \Universe) (opB : B -> B -> B) (eB : B),
      Monoid opA eA ->
      Monoid opB eB ->
      Monoid (Product.direct opA opB) (eA \product eB) :=
  \fun (A : \Universe) (opA : A -> A -> A) (eA : A)
    (B : \Universe) (opB : B -> B -> B) (eB : B)
    (MA : Monoid opA eA)
    (MB : Monoid opB eB) .
    ({| Monoid.semi_group := Product_semigroup A opA B opB _ _
      ; Monoid.identity  := Product.Law.direct.identity MA MB |}).

#[export]
Instance Product_commutative
  : \forall (A : \Universe) (opA : A -> A -> A)
      (B : \Universe) (opB : B -> B -> B),
      Commutative opA ->
      Commutative opB ->
      Commutative (Product.direct opA opB) :=
  \fun (A : \Universe) (opA : A -> A -> A)
    (B : \Universe) (opB : B -> B -> B)
    (CA : Commutative opA)
    (CB : Commutative opB) .
    ({| Commutative.commutativity :=
        Product.Law.direct.commutativity CA CB |}).
