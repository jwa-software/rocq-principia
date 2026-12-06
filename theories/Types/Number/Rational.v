(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Rational. (* Rational *)

(* A fraction in lowest terms, an [Integer] over a [Nat]: the denominator is
 * never zero by its type, and the two share no factor by the equation the
 * constructor demands. There is no unreduced inhabitant, so a law may speak of
 * every value and not only of what [make] returned.
 *)
(* Rational.T *)
Inductive T : Type :=
  | introduction
      : forall (n : Integer) (d : Nat),
          Nat0.gcd.nat (Integer.abs n) d = Nat.One -> T.

Abbreviation Rational := T.

(* Rational.make *)
(* [Integer -> Nat -> Rational] *)
Definition make := fun (n : Integer) (d : Nat) .
  let n' := Integer.abs n
  in
  let g  := Nat0.gcd.nat n' d
  in
  let numerator   := (n /. g)%z
  in
  let denominator := Nat0.divide.nat.exact d g (Nat0.gcd.nat.right.divisibility n' d)
  in
  Rational.introduction numerator denominator (Integer.division.exhaustiveness n d).

(* Rational.numerator *)
(* [Rational -> Integer] *)
Definition numerator := fun (x : Rational) .
match x with
  | Rational.introduction n _ _ => n
end.

(* Rational.denominator *)
(* [Rational -> Nat] *)
Definition denominator := fun (x : Rational) .
match x with
  | Rational.introduction _ d _ => d
end.

(* Rational.Zero *)
(* [Rational] *)
Definition Zero :=
  Rational.introduction Integer.Zero Nat.One
    (Nat0.gcd.nat.zero
      (Integer.abs Integer.Zero)
      (Nat.One)
      ((refl Nat0.Zero)
        : (Integer.abs Integer.Zero %. Nat.One)%n0 = Nat0.Zero)).

(* Rational.One *)
(* [Rational] *)
Definition One :=
  Rational.introduction Nat.One Nat.One
    (Nat0.gcd.nat.zero
      (Integer.abs Nat.One)
      (Nat.One)
      ((refl Nat0.Zero)
        : (Integer.abs Nat.One %. Nat.One)%n0 = Nat0.Zero)).

(* Rational.negate *)
(* [Rational -> Rational] *)
Definition negate := fun (x : Rational) .
  let n := Integer.negate (numerator x) in
  let d := denominator x in
  make n d.

Notation "- x" := (negate x) (at level 35, right associativity, only parsing)
  : principia_rational_scope.

(* Rational.add *)
(* [Rational -> Rational -> Rational] *)
Definition add := fun (x : Rational) (y : Rational) .
  let nx := numerator x in
  let ny := numerator y in
  let dx := denominator x in
  let dy := denominator y in
  let dx' : Integer := dx in
  let dy' : Integer := dy in
  let n := (nx * dy' + ny * dx')%z in
  let d := (dx * dy)%n in
  make n d.

Notation "x + y" := (add x y) (only parsing)
  : principia_rational_scope.

(* Rational.sub *)
(* [Rational -> Rational -> Rational] *)
Definition sub := fun (x : Rational) (y : Rational) . let y := negate y in add x y.

Notation "x - y" := (sub x y) (only parsing)
  : principia_rational_scope.

(* Rational.mul *)
(* [Rational -> Rational -> Rational] *)
Definition mul := fun (x : Rational) (y : Rational) .
  let n := (numerator x * numerator y)%z
  in
  let d := (denominator x *  denominator y)%n
  in
  make n d.

Notation "x * y" := (mul x y) (only parsing)
  : principia_rational_scope.

(* x/y -> y/x *)
(* Rational.inverse *)
(* [Rational -> Option Rational] *)
Definition inverse := fun (x : Rational) .
  let n := numerator   x in
  let d := denominator x in
  match n with
  | Integer.Negative n => let d := Integer.Negative d in Some (make d n)
  | Integer.Zero       => None
  | Integer.Positive n => let d : Integer := d in Some (make d n)
  end.

(* Rational.LessThan *)
(* [Rational -> Rational -> Prop] *)
Definition LessThan := fun (x : Rational) (y : Rational) .
  (numerator x * denominator y
    < numerator y * denominator x)%z.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_rational_scope.

(* Rational.LessThanOrEqualTo *)
(* [Rational -> Rational -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_rational_scope.
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_rational_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_rational_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_rational_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_rational_scope.

(* Rational.compare *)
(* [Rational -> Rational -> Comparison] *)
Definition compare := fun (x : Rational) (y : Rational) .
  Integer.compare
    (numerator x * denominator y)%z
    (numerator y * denominator x)%z.

(* [Rational -> Rational -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Rational -> Rational -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Rational -> Rational -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Rational -> Rational -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Rational -> Rational -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Rational -> Rational -> Rational] *)
Abbreviation min := (Ordered.min compare).

(* [Rational -> Rational -> Rational] *)
Abbreviation max := (Ordered.max compare).

(* [negate z] below zero, [z] otherwise. *)
(* Rational.abs *)
(* [Rational -> Rational] *)
Definition abs := fun (z : Rational) .
  match compare z Zero with
  | Comparison.Less    => negate z
  | Comparison.Equal   => z
  | Comparison.Greater => z
  end.

Module convert. (* Rational.convert *)

Module into. (* Rational.convert.into *)

(* The conversions down: an [Integer] only from a denominator of one, and
 * from there as [Integer.convert.into.nat0] and [Integer.convert.into.nat]
 * go on.
 *)
(* Rational.convert.into.integer *)
(* [Rational -> Option Integer] *)
Definition integer := fun (x : Rational) .
  match denominator x with
  | Nat.One         => Some (numerator x)
  | Nat.Successor _ => None
  end.

(* Rational.convert.into.nat0 *)
(* [Rational -> Option Nat0] *)
Definition nat0 := fun (x : Rational) .
  match convert.into.integer x with
  | None   => None
  | Some z => Integer.convert.into.nat0 z
  end.

(* Rational.convert.into.nat *)
(* [Rational -> Option Nat] *)
Definition nat := fun (x : Rational) .
  match convert.into.integer x with
  | None   => None
  | Some z => Integer.convert.into.nat z
  end.

End into. (* Rational.convert.into *)

Module from. (* Rational.convert.from *)

(* Rational.convert.from.integer *)
(* [Integer -> Rational] *)
Definition integer := fun (n : Integer) . make n Nat.One.

End from. (* Rational.convert.from *)

End convert. (* Rational.convert *)

Local Open Scope principia_rational_scope.

(* Rational.extensionality *)
Theorem extensionality
  : forall (x : Rational) (y : Rational),
      numerator x = numerator y
      -> denominator x = denominator y
      -> x = y.
Proof.
  intros x y.
  match x with | n1 d1 h1 end.
  match y with | n2 d2 h2 end.
  simpl numerator, denominator in |- *.
  intros e1 e2.
  match e1 with end.
  match e2 with end.
  leibniz (Nat.equality.uniqueness
            (Nat0.gcd.nat (Integer.abs n1) d1) Nat.One h1 h2) in |- *.
  quod idem est.
Qed.

(* Rational.irreducibility *)
Theorem irreducibility
  : forall (x : Rational),
      Nat0.gcd.nat (Integer.abs (numerator x)) (denominator x)
      = Nat.One.
Proof.
  intro x.
  match x with | n d h end.
  simpl numerator, denominator in |- *.
  ipso h.
Qed.


Module making. (* Rational.making *)

(* Rational.making.retraction *)
Theorem retraction
  : forall (x : Rational), make (numerator x) (denominator x) = x.
Proof.
  intro x.
  match x with | n d h end.
  simpl numerator, denominator in |- *.

  lemma whole : (n /. Nat.One)%z = n.
  {
    let proof e := Integer.division.exactness
                  n Nat.One
                  (Nat0.divisibility.bottom (Integer.abs n)).
    let proof i := Integer.multiplication.right.identity
                  (n /. Nat.One)%z.
    symm in i.
    ipso (trans i, e).
  }

  lemma undivided : (d /. (Nat.One))%n0
          = d.
  {
    let proof e := Nat0.division.exactness
                  d (Nat.One)
                  (Nat0.divisibility.bottom d).
    let proof i := Nat0.multiplication.right.identity
                  (d /. (Nat.One))%n0.
    symm in i.
    ipso (trans i, e).
  }

  lemma same : (d /. Nat0.gcd.nat (Integer.abs n) d)%n0
          = (d /. (Nat.One))%n0.
  {
    leibniz h in |- *.
    quod idem est.
  }

  lemma top : numerator (make &n &d) = numerator (Rational.introduction &n &d &h).
  {
    simpl make      in |- *.
    simpl numerator in |- *.
    leibniz h in |- *.
    ipso whole.
  }
  lemma bottom : denominator (make &n &d) = denominator (Rational.introduction &n &d &h).
  {
    simpl make        in |- *.
    simpl denominator in |- *.
    let proof c := Nat0.divide.nat.exact.congruence
                  d (Nat0.gcd.nat (Integer.abs n) d)
                  (Nat0.gcd.nat.right.divisibility (Integer.abs n) d)
                  d Nat.One
                  (Nat0.divisibility.bottom d)
                  same.
    let proof s := Nat0.divide.nat.exact.specification
                  d Nat.One
                  (Nat0.divisibility.bottom d).
    leibniz undivided in s.
    let proof inj := Nat0.positive.injectivity s.
    ipso (trans c, inj).
  }
  ipso (extensionality _ _ &top &bottom).
Qed.

(* Rational.making.invariance *)
Theorem invariance
  : forall (n : Integer) (d : Nat) (k : Nat),
      make (k * n)%z (k * d)%n = make n d.
Proof.
  intros n d k.

  lemma common : Nat0.gcd.nat
              (Integer.abs (k * n)%z)
              (k * d)%n
          = (k * Nat0.gcd.nat (Integer.abs n) d)%n.
  {
    let proof am := Integer.multiplication.magnitude k n.
    let proof am
      : Integer.abs (k * n)%z
        = (k * Integer.abs n)%n0
      := &am.
    leibniz am in |- *.
    let proof gd := Nat0.gcd.nat.left.distributivity.multiplication
                  k d (Integer.abs n).
    symm in gd.
    ipso gd.
  }

  simpl make in |- *.

  lemma top : (k * n /. Nat0.gcd.nat
                (Integer.abs (k * n))
                (k * d)%n)%z
          = (n /. Nat0.gcd.nat (Integer.abs n) d)%z.
  {
    leibniz common in |- *.
    ipso (Integer.division.invariance
            n (Nat0.gcd.nat (Integer.abs n) d) k).
  }

  lemma bottom : Nat0.divide.nat.exact
                (k * d)%n
                (Nat0.gcd.nat
                  (Integer.abs (k * n)%z)
                  (k * d)%n)
                (Nat0.gcd.nat.right.divisibility
                  (Integer.abs (k * n)%z)
                  (k * d)%n)
          = Nat0.divide.nat.exact
                d
                (Nat0.gcd.nat (Integer.abs n) d)
                (Nat0.gcd.nat.right.divisibility (Integer.abs n) d).
  {
    lemma quotients
      : ((&k * &d)%n
        /. Nat0.gcd.nat (Integer.abs (k * &n)%z) (&k * &d)%n)%n0
        = (d /. Nat0.gcd.nat (Integer.abs &n) &d)%n0.
    {
      leibniz common in |- *.
      let proof inv := Nat0.division.invariance
                    d
                    (Nat0.gcd.nat (Integer.abs n) d) k.
      let proof inv
        : ((k * d)%n
          /. (k * Nat0.gcd.nat (Integer.abs n) d)%n)%n0
          = (d /. Nat0.gcd.nat (Integer.abs n) d)%n0
        := &inv.
      ipso inv.
    }
    ipso (Nat0.divide.nat.exact.congruence _ _ _ _ _ _ &quotients).
  }

  ipso (extensionality
          (make (k * &n)%z (&k * &d)%n)
          (make &n &d)
          &top &bottom).
Qed.

(* Rational.making.proportionality *)
Theorem proportionality
  : forall (a : Integer) (b : Nat),
      (numerator (make a b) * b)%z
      = (a * denominator (make a b))%z.
Proof.
  intros a b.
  simpl make in |- *.
  simpl numerator, denominator in |- *.

  lemma bottom : (Nat0.divide.nat.exact
                b (Nat0.gcd.nat (Integer.abs a) b)
                (Nat0.gcd.nat.right.divisibility (Integer.abs a) b)
              * Nat0.gcd.nat (Integer.abs a) b)%n
          = b.
  {
    let proof s := Nat0.divide.nat.exact.specification
                  b (Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.gcd.nat.right.divisibility
                    (Integer.abs a) b).
    let proof e := Nat0.division.exactness
                  b
                  (Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.gcd.nat.right.divisibility
                    (Integer.abs a) b).
    symm in s.
    leibniz s in e.
    ipso (Nat0.positive.injectivity e).
  }

  lemma lifted : Integer.Positive b
          = (Nat0.divide.nat.exact
                    b (Nat0.gcd.nat (Integer.abs a) b)
                    (Nat0.gcd.nat.right.divisibility
                      (Integer.abs a) b) * Nat0.gcd.nat (Integer.abs a) b)%z.
  {
    congru Integer.Positive, bottom |- c.
    symm in c.
    leibniz c in |- *.
    simpl in |- *.
    quod idem est.
  }

  lemma whole : ((a /. Nat0.gcd.nat (Integer.abs a) b)
                * Nat0.gcd.nat (Integer.abs a) b)%z
          = a.
  {
    ipso (Integer.division.exactness
            a (Nat0.gcd.nat (Integer.abs a) b)
            (Nat0.gcd.nat.left.divisibility (Integer.abs a) b)).
  }

  leibniz lifted in |- *.
  leibniz (Integer.multiplication.commutativity
            (Nat0.divide.nat.exact
                b (Nat0.gcd.nat (Integer.abs a) b)
                (Nat0.gcd.nat.right.divisibility (Integer.abs a) b))
            (Nat0.gcd.nat (Integer.abs a) b))
    in |- *.
  let proof assoc := symm
                (Integer.multiplication.associativity
                  (a /. Nat0.gcd.nat (Integer.abs a) b)%z
                  (Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.divide.nat.exact
                      b (Nat0.gcd.nat (Integer.abs a) b)
                      (Nat0.gcd.nat.right.divisibility
                        (Integer.abs a) b))).
  leibniz assoc in |- *.
  leibniz whole in |- *.
  quod idem est.
Qed.

(* Rational.making.characterisation *)
Theorem characterisation
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      make a b = make c d
      <-> (a * d)%z
        = (c * b)%z.
Proof.
  intros a b c d.

  lemma swap : forall (x : Integer) (y : Integer) (z : Integer),
              (x * y * z)%z
              = (x * z * y)%z.
  {
    intros x y z.
    leibniz (Integer.multiplication.associativity x y z) in |- *.
    leibniz (Integer.multiplication.commutativity y z)   in |- *.
    let proof h := symm (Integer.multiplication.associativity x z y).
    leibniz h in |- *.
    quod idem est.
  }

  let proof P1 := making.proportionality a b.
  let proof P2 := making.proportionality c d.

  (* The third field is the irreducibility of each pair, handed over by the
   * case analysis rather than proved after it.
   *)
  match (make a b) with | p q I1 end |- E1.
  match (make c d) with | r s I2 end |- E2.
  simpl numerator, denominator in P1, P2.

  lemma nzq : ~ (Integer.Positive q = Integer.Zero).
  {
    simpl (~ _) in |- *.
    intro z.
    ex z quodlibet.
  }

  lemma nzs : ~ (Integer.Positive s = Integer.Zero).
  {
    simpl (~ _) in |- *.
    intro z.
    ex z quodlibet.
  }

  divide et impera.

  - intro e.
    congru numerator,   e |- hp.
    congru denominator, e |- hq.
    simpl numerator   in hp.
    simpl denominator in hq.
    leibniz hp in P1.
    leibniz hq in P1.

    lemma Q1 : (r * b * d)%z
                = (a * s * d)%z.
    {
      leibniz P1 in |- *.
      quod idem est.
    }

    lemma Q2 : (r * d * b)%z
                = (c * s * b)%z.
    {
      leibniz P2 in |- *.
      quod idem est.
    }

    leibniz (swap r b d) in Q1.
    symm in Q1.
    let proof Q := trans Q1, Q2.
    leibniz (swap a s d) in Q.
    leibniz (swap c s b) in Q.
    leibniz (Integer.multiplication.commutativity
              (a * d)%z
              s) in Q.
    leibniz (Integer.multiplication.commutativity
              (c * b)%z
              s) in Q.
    ipso (Integer.multiplication.cancellation
            s (a * d)%z
            (c * b)%z nzs Q).

  - intro e.

    lemma nzbd : ~ ((b * d)%z
            = Integer.Zero).
    {
      simpl (~ _) in |- *.
      intro z.
      simpl in z.
      ex z quodlibet.
    }

    lemma widened : (p * s * (b * d))%z
            = (r * q * (b * d))%z.
    {
      leibniz (Integer.multiplication.interchange
                p s b d) in |- *.
      leibniz P1 in |- *.
      leibniz (Integer.multiplication.commutativity s d) in |- *.
      leibniz (Integer.multiplication.interchange
                a q d s) in |- *.
      leibniz e in |- *.
      leibniz (Integer.multiplication.commutativity q s) in |- *.
      leibniz (Integer.multiplication.interchange
                c b s q) in |- *.
      let proof P2' := symm P2.
      leibniz P2' in |- *.
      leibniz (Integer.multiplication.commutativity b q) in |- *.
      leibniz (Integer.multiplication.interchange
                r d q b) in |- *.
      leibniz (Integer.multiplication.commutativity d b) in |- *.
      quod idem est.
    }

    leibniz (Integer.multiplication.commutativity
              (p * s)%z
              (b * d)%z) in widened.
    leibniz (Integer.multiplication.commutativity
              (r * q)%z
              (b * d)%z) in widened.
    let proof cross := Integer.multiplication.cancellation
                  (b * d)%z
                  (p * s)%z
                  (r * q)%z
                  nzbd widened.

    congru Integer.abs, cross |- m.
    leibniz (Integer.multiplication.magnitude p s) in m.
    leibniz (Integer.multiplication.magnitude r q) in m.
    let proof m
      : (Integer.abs p * s)%n0
        = (Integer.abs r * q)%n0
      := &m.

    lemma coprime1 : Nat0.gcd q (Integer.abs p)
            = Nat.One.
    {
      let proof g := Nat0.gcd.nat.specification q (Integer.abs p).
      leibniz I1 in g.
      leibniz (Nat0.gcd.commutativity
                (Integer.abs p) q) in g.
      ipso g.
    }

    lemma coprime2 : Nat0.gcd s (Integer.abs r)
            = Nat.One.
    {
      let proof g := Nat0.gcd.nat.specification s (Integer.abs r).
      leibniz I2 in g.
      leibniz (Nat0.gcd.commutativity (Integer.abs r)
                s) in g.
      ipso g.
    }

    lemma qs : Nat0.Divides q s.
    {
      let proof h := Nat0.divisibility.multiplication.closure
                    q q
                    (Integer.abs r)
                    (Nat0.divisibility.reflexivity q).
      leibniz (Nat0.multiplication.commutativity
                q (Integer.abs r)) in h.
      let proof m' := symm m.
      leibniz m' in h.
      ipso (Nat0.gcd.multiplication.cancellation
              q (Integer.abs p)
              s h coprime1).
    }

    lemma sq : Nat0.Divides s q.
    {
      let proof h := Nat0.divisibility.multiplication.closure
                    s s
                    (Integer.abs p)
                    (Nat0.divisibility.reflexivity s).
      leibniz (Nat0.multiplication.commutativity
                s (Integer.abs p)) in h.
      leibniz m in h.
      ipso (Nat0.gcd.multiplication.cancellation
              s (Integer.abs r)
              q h coprime2).
    }

    let proof hq := Nat0.positive.injectivity (Nat0.divisibility.antisymmetry qs sq).
    leibniz hq in cross.
    leibniz (Integer.multiplication.commutativity p s) in cross.
    leibniz (Integer.multiplication.commutativity r s) in cross.
    let proof hp := Integer.multiplication.cancellation s p r nzs cross.
    ipso (extensionality
            (Rational.introduction &p &q &I1) (Rational.introduction &r &s &I2)
            &hp &hq).
Qed.

(* Rational.making.annihilation *)
Theorem annihilation
  : forall (b : Nat), make Integer.Zero b = Zero.
Proof.
  intro b.

  lemma unit : make Integer.Zero Nat.One = Zero.
  {
    let proof r := making.retraction Zero.
    let proof r : make Integer.Zero Nat.One = Zero := &r.
    ipso r.
  }

  lemma cross : (Integer.Zero * Nat.One)%z
          = (Integer.Zero * b)%z.
  {
    leibniz (Integer.multiplication.left.annihilation Nat.One) in |- *.
    leibniz (Integer.multiplication.left.annihilation b)     in |- *.
    quod idem est.
  }

  let proof criterion := making.characterisation Integer.Zero b Integer.Zero Nat.One.
  modus aequans criterion, cross |- joined.
  ipso (trans joined, unit).
Qed.

Module addition. (* Rational.making.addition *)

(* Rational.making.addition.homomorphism *)
Theorem homomorphism
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      (make a b) + (make c d)
      = make (a * d + c * b)%z
            (b * d)%n.
Proof.
  intros a b c d.
  simpl add in |- *.

  let proof P1 := making.proportionality a b.
  let proof P2 := making.proportionality c d.

  match (make a b) with | p q I1 end |- E1.
  match (make c d) with | r s I2 end |- E2.
  simpl numerator, denominator in P1, P2.
  simpl numerator, denominator in |- *.

  let b' : Integer := b in *.
  let d' : Integer := d in *.
  let q' : Integer := q in *.
  let s' : Integer := s in *.

  lemma first : (p * s' * (b' * d'))%z
          = (a * d' * (q' * s'))%z.
  {
    leibniz (Integer.multiplication.interchange p s' b' d') in |- *.
    leibniz P1 in |- *.
    leibniz (Integer.multiplication.commutativity s' d') in |- *.
    leibniz (Integer.multiplication.interchange a q' d' s') in |- *.
    quod idem est.
  }

  lemma second : (r * q' * (b' * d'))%z
          = (c * b' * (q' * s'))%z.
  {
    leibniz (Integer.multiplication.commutativity b' d') in |- *.
    leibniz (Integer.multiplication.interchange r q' d' b') in |- *.
    leibniz P2 in |- *.
    leibniz (Integer.multiplication.commutativity q' b') in |- *.
    leibniz (Integer.multiplication.interchange c s' b' q') in |- *.
    leibniz (Integer.multiplication.commutativity s' q') in |- *.
    quod idem est.
  }

  lemma cross : ((p * s' + r * q') * (b * d)%n)%z
          = ((a * d' + c * b') * (q * s)%n)%z.
  {
    lemma facto
      : ((&p * &s' + &r * &q') * (&b' * &d'))%z
        = ((&a * &d' + &c * &b') * (&q' * &s'))%z.
    {
      leibniz (Integer.multiplication.right.distributivity.over.addition
                (b' * d')%z (p * s')%z (r * q')%z) in |- *.
      leibniz (Integer.multiplication.right.distributivity.over.addition
                (q' * s')%z (a * d')%z (c * b')%z) in |- *.
      leibniz first  in |- *.
      leibniz second in |- *.
      quod idem est.
    }
    ipso facto.
  }

  let proof criterion := making.characterisation
                (p * s' + r * q')%z
                (q * s)%n
                (a * d' + c * b')%z
                (b * d)%n.
  modus aequans criterion, cross |- joined.
  ipso joined.
Qed.

End addition. (* Rational.making.addition *)

Module multiplication. (* Rational.making.multiplication *)

(* Rational.making.multiplication.homomorphism *)
Theorem homomorphism
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
    (make a b) * (make c d) = make (a * c)%z (b * d)%n.
Proof.
  intros a b c d.
  simpl mul in |- *.

  let proof P1 := making.proportionality a b.
  let proof P2 := making.proportionality c d.

  match (make a b) with | p q I1 end |- E1.
  match (make c d) with | r s I2 end |- E2.
  simpl numerator, denominator in P1, P2.
  simpl numerator, denominator in |- *.

  lemma cross : (p * r * (b * d)%n)%z
          = (a * c * (q * s)%n)%z.
  {
    lemma facto
      : (&p * &r * (b * d))%z
        = (&a * &c * (q * s))%z.
    {
      leibniz (Integer.multiplication.interchange
                p r b d) in |- *.
      leibniz P1 in |- *.
      leibniz P2 in |- *.
      leibniz (Integer.multiplication.interchange
                a q c s) in |- *.
      quod idem est.
    }
    ipso facto.
  }

  let proof criterion := making.characterisation
                (p * r)%z (q * s)%n
                (a * c)%z (b * d)%n.
  modus aequans criterion, cross |- joined.
  ipso joined.
Qed.

End multiplication. (* Rational.making.multiplication *)

Module negation. (* Rational.making.negation *)

(* Rational.making.negation.homomorphism *)
Theorem homomorphism
  : forall (a : Integer) (b : Nat),
      negate (make a b) = make (Integer.negate a) b.
Proof.
  intros a b.
  simpl negate in |- *.

  let proof P1 := making.proportionality a b.

  match (make a b) with | p q I1 end |- E1.
  simpl numerator, denominator in P1.
  simpl numerator, denominator in |- *.

  lemma cross : (Integer.negate p * b)%z
          = (Integer.negate a * q)%z.
  {
    leibniz (Integer.multiplication.left.negation p b) in |- *.
    leibniz (Integer.multiplication.left.negation a q) in |- *.
    leibniz P1 in |- *.
    quod idem est.
  }

  let proof criterion := making.characterisation
                (Integer.negate p) q (Integer.negate a) b.
  modus aequans criterion, cross |- joined.
  ipso joined.
Qed.

End negation. (* Rational.making.negation *)

Module order. (* Rational.making.order *)

Module strict. (* Rational.making.order.strict *)

(* Rational.making.order.strict.characterisation *)
Theorem characterisation
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      LessThan (make a b) (make c d)
      <-> Integer.LessThan (a * d)%z (c * b)%z.
Proof.
  intros a b c d.
  let proof P1 := making.proportionality a b.
  let proof P2 := making.proportionality c d.
  simpl ( _ < _ ) in |- *.
  let p := numerator   (make &a &b) in *.
  let q := denominator (make &a &b) in *.
  let r := numerator   (make &c &d) in *.
  let s := denominator (make &c &d) in *.

  lemma scaling : forall (m : Integer) (n : Integer) (k : Nat),
              (m < n)%z
              <-> (m * k
                  < n * k)%z.
  {
    intros m n k.
    divide et impera.
    - intro h.
      let proof h' :=
        Integer.multiplication.left.order.strict.monotonicity
          k &m &n (Integer.order.sign.positivity &k) &h.
      leibniz (Integer.multiplication.commutativity k &m),
              (Integer.multiplication.commutativity k &n) in &h'.
      ipso &h'.
    - intro h.
      match (Ordered.order.strict.trichotomy &m &n) with | below | rest end.
      + ipso &below.
      + match &rest with | equal | above end.
        * leibniz &equal in &h.
          ex (Integer.order.strict.irreflexivity (&n * k)%z &h)
            quodlibet.
        * let proof back :=
            Integer.multiplication.left.order.strict.monotonicity
              k &n &m (Integer.order.sign.positivity &k) &above.
          leibniz (Integer.multiplication.commutativity k &n),
                  (Integer.multiplication.commutativity k &m) in &back.
          let proof loop := Integer.order.strict.transitivity &h &back.
          ex (Integer.order.strict.irreflexivity (&m * k)%z &loop)
            quodlibet.
  }

  lemma left_side
    : (&p * s * (&b * &d)%n)%z
      = (&a * d * (&q * &s)%n)%z.
  {
    leibniz <- (Integer.multiplication.positive.homomorphism &b &d),
            <- (Integer.multiplication.positive.homomorphism &q &s) in |- *.
    leibniz (Integer.multiplication.interchange
              &p s b d) in |- *.
    leibniz &P1 in |- *.
    leibniz (Integer.multiplication.commutativity s d)
      in |- *.
    leibniz (Integer.multiplication.interchange
              &a q d s) in |- *.
    quod idem est.
  }

  lemma right_side
    : (&r * q * (&b * &d)%n)%z
      = (&c * b * (&q * &s)%n)%z.
  {
    leibniz <- (Integer.multiplication.positive.homomorphism &b &d),
            <- (Integer.multiplication.positive.homomorphism &q &s) in |- *.
    leibniz (Integer.multiplication.commutativity b d)
      in |- *.
    leibniz (Integer.multiplication.interchange
              &r q d b) in |- *.
    leibniz &P2 in |- *.
    leibniz (Integer.multiplication.commutativity q b)
      in |- *.
    leibniz (Integer.multiplication.interchange
              &c s b q) in |- *.
    leibniz (Integer.multiplication.commutativity s q)
      in |- *.
    quod idem est.
  }

  divide et impera.
  - intro h.
    modus aequans
      (&scaling (&p * s)%z (&r * q)%z
                (&b * &d)%n),
      &h |- scaled.
    leibniz &left_side, &right_side in &scaled.
    modus aequans
      (&scaling (&a * d)%z (&c * b)%z
                (&q * &s)%n),
      &scaled |- facto.
    ipso facto.
  - intro h.
    modus aequans
      (&scaling (&a * d)%z (&c * b)%z
                (&q * &s)%n),
      &h |- scaled.
    leibniz <- &left_side, <- &right_side in &scaled.
    modus aequans
      (&scaling (&p * s)%z (&r * q)%z
                (&b * &d)%n),
      &scaled |- facto.
    ipso facto.
Qed.

End strict. (* Rational.making.order.strict *)

End order. (* Rational.making.order *)

End making. (* Rational.making *)

(* Rational.characterisation *)
Theorem characterisation
  : forall (x : Rational) (y : Rational),
      x = y
      <-> (numerator x * denominator y)%z
        = (numerator y * denominator x)%z.
Proof.
  intros x y.
  let proof c := making.characterisation
                (numerator x) (denominator x)
                (numerator y) (denominator y).
  leibniz (making.retraction x) in c.
  leibniz (making.retraction y) in c.
  ipso c.
Qed.

Module addition. (* Rational.addition *)

(* Rational.addition.associativity *)
Theorem associativity
  : forall (x : Rational) (y : Rational) (z : Rational),
      (x + y) + z = x + (y + z).
Proof.
  intros x y z.

  lemma general : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat) (e : Integer) (f : Nat),
              ((make a b) + (make c d)) + (make e f)
            = (make a b) + ((make c d) + (make e f)).
  {
    intros a b c d e f.
    leibniz (making.addition.homomorphism a b c d) in |- *.
    leibniz (making.addition.homomorphism c d e f) in |- *.
    leibniz (making.addition.homomorphism
              (a * d + c * b)%z
              (b * d)%n
              e f) in |- *.
    leibniz (making.addition.homomorphism
              a b
              (c * f + e * d)%z
              (d * f)%n) in |- *.

    let b' : Integer := b in *.
    let d' : Integer := d in *.
    let f' : Integer := f in *.

    lemma facto
      : make ((&a * &d' + &c * &b') * &f' + &e * (&b' * &d'))%z
            (&b * &d * &f)%n
        = make (&a * (&d' * &f') + (&c * &f' + &e * &d') * &b')%z
              (&b * (&d * &f))%n.
    {
      lemma tops : ((a * d' + c * b') * (f') + (e) * (b' * d'))%z
              = ((a) * (d' * f') + (c * f' + e * d') * (b'))%z.
      {
        leibniz (Integer.multiplication.right.distributivity.over.addition
                  f' (a * d')%z (c * b')%z) in |- *.
        leibniz (Integer.multiplication.right.distributivity.over.addition
                  b' (c * f')%z (e * d')%z) in |- *.
        leibniz (Integer.addition.associativity
                  (a * d' * f')%z
                  (c * b' * f')%z
                  (e * (b' * d'))%z) in |- *.
        leibniz (Integer.multiplication.associativity a d' f') in |- *.
        leibniz (Integer.multiplication.associativity c b' f') in |- *.
        leibniz (Integer.multiplication.associativity c f' b') in |- *.
        leibniz (Integer.multiplication.associativity e d' b') in |- *.
        leibniz (Integer.multiplication.commutativity b' f') in |- *.
        leibniz (Integer.multiplication.commutativity b' d') in |- *.
        quod idem est.
      }

      leibniz tops in |- *.
      leibniz (Nat.multiplication.associativity b d f) in |- *.
      quod idem est.
    }
    ipso facto.
  }

  let proof g := general
                (numerator x) (denominator x)
                (numerator y) (denominator y)
                (numerator z) (denominator z).
  leibniz (making.retraction x) in g.
  leibniz (making.retraction y) in g.
  leibniz (making.retraction z) in g.
  ipso g.
Qed.

(* Rational.addition.commutativity *)
Theorem commutativity
  : forall (x : Rational) (y : Rational), x + y = y + x.
Proof.
  intros x y.
  simpl add in |- *.
  leibniz (Integer.addition.commutativity
            (numerator x * denominator y)%z
            (numerator y * denominator x)%z) in |- *.
  leibniz (Nat.multiplication.commutativity (denominator x) (denominator y)) in |- *.
  quod idem est.
Qed.

Module left. (* Rational.addition.left *)

(* Rational.addition.left.identity *)
Theorem identity : forall (x : Rational), Zero + x = x.
Proof.
  intro x.
  simpl add in |- *.
  lemma facto
    : make (Integer.Zero * denominator &x + numerator &x * Nat.One)%z
          (denominator &x)
      = &x.
  {
    leibniz (Integer.multiplication.left.annihilation
              (denominator x)) in |- *.
    leibniz (Integer.addition.left.identity
              (numerator x * Nat.One)%z) in |- *.
    leibniz (Integer.multiplication.right.identity (numerator x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.addition.left.inverse *)
Theorem inverse : forall (x : Rational), (negate x) + x = Zero.
Proof.
  intro x.

  lemma general : forall (a : Integer) (b : Nat), (negate (make a b)) + (make a b) = Zero.
  {
    intros a b.
    leibniz (making.negation.homomorphism a b) in |- *.
    leibniz (making.addition.homomorphism (Integer.negate a) b a b) in |- *.
    leibniz (Integer.multiplication.left.negation (a) b) in |- *.
    leibniz (Integer.addition.left.inverse (a * b)%z) in |- *.
    ipso (making.annihilation (b * b)%n).
  }

  let proof g := general (numerator x) (denominator x).
  leibniz (making.retraction x) in g.
  ipso g.
Qed.

(* Rational.addition.left.cancellation *)
Theorem cancellation
  : forall (k : Rational) (m : Rational) (n : Rational),
      k + m = k + n -> m = n.
Proof.
  intros k m n e.

  let proof am := addition.associativity (negate k) k m.
  leibniz (addition.left.inverse k)  in am.
  leibniz (addition.left.identity m) in am.

  let proof an := addition.associativity (negate k) k n.
  leibniz (addition.left.inverse k)  in an.
  leibniz (addition.left.identity n) in an.

  congru (fun (t : Rational) . add (negate k) t), e |- h.
  simpl in h.

  symm in an.
  ipso (trans am, (trans h, an)).
Qed.

End left. (* Rational.addition.left *)

Module right. (* Rational.addition.right *)

(* Rational.addition.right.identity *)
Theorem identity : forall (x : Rational), x + Zero = x.
Proof.
  intro x.
  simpl add in |- *.
  lemma facto
    : make (numerator &x * Nat.One + Integer.Zero * denominator &x)%z
          (denominator &x * Nat.One)%n
      = &x.
  {
    leibniz (Integer.multiplication.right.identity (numerator x)) in |- *.
    leibniz (Integer.multiplication.left.annihilation (denominator x)) in |- *.
    leibniz (Integer.addition.right.identity (numerator x)) in |- *.
    leibniz (Nat.multiplication.right.identity (denominator x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.addition.right.inverse *)
Theorem inverse : forall (x : Rational), x + (negate x) = Zero.
Proof.
  intro x.

  lemma general : forall (a : Integer) (b : Nat),
              add (make a b) (negate (make a b)) = Zero.
  {
    intros a b.
    leibniz (making.negation.homomorphism a b) in |- *.
    leibniz (making.addition.homomorphism a b (Integer.negate a) b) in |- *.
    leibniz (Integer.multiplication.left.negation
              a b) in |- *.
    leibniz (Integer.addition.right.inverse
              (a * b)%z) in |- *.
    ipso (making.annihilation (b * b)%n).
  }

  let proof g := general (numerator x) (denominator x).
  leibniz (making.retraction x) in g.
  ipso g.
Qed.

(* Rational.addition.right.cancellation *)
Theorem cancellation
  : forall (k : Rational) (m : Rational) (n : Rational),
      add m k = add n k -> m = n.
Proof.
  intros k m n e.

  let proof am := addition.associativity m k (negate k).
  leibniz (addition.right.inverse k)  in am.
  leibniz (addition.right.identity m) in am.

  let proof an := addition.associativity n k (negate k).
  leibniz (addition.right.inverse k)  in an.
  leibniz (addition.right.identity n) in an.

  congru (fun (t : Rational) . add t (negate k)), e |- h.
  simpl in h.

  symm in am.
  ipso (trans am, (trans h, an)).
Qed.

End right. (* Rational.addition.right *)

(* Rational.addition.identity *)
Theorem identity
  : forall (x : Rational), (Zero + x = x) /\ (x + Zero = x).
Proof.
  intro x.
  divide et impera.
  - ipso (addition.left.identity  x).
  - ipso (addition.right.identity x).
Qed.

(* Rational.addition.inverse *)
Theorem inverse
  : forall (x : Rational),
      ((negate x) + x = Zero) /\ (x + (negate x) = Zero).
Proof.
  intro x.
  divide et impera.
  - ipso (addition.left.inverse  x).
  - ipso (addition.right.inverse x).
Qed.

(* Rational.addition.cancellativity *)
Theorem cancellativity
  : forall (m : Rational) (n : Rational) (k : Rational),
      (m + n = m + k -> n = k) /\ (m + n = k + n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (addition.left.cancellation  m n k).
  - ipso (addition.right.cancellation n m k).
Qed.

Module inversion. (* Rational.addition.inversion *)

(* Rational.addition.inversion.subtraction *)
Theorem subtraction
  : forall (x : Rational) (y : Rational), (x - y) + y = x.
Proof.
  intros x y.
  let proof s : &x - &y = &x + (negate &y) := refl _.
  leibniz &s in |- *.
  leibniz (addition.associativity &x (negate &y) &y) in |- *.
  leibniz (addition.left.inverse &y) in |- *.
  ipso (addition.right.identity &x).
Qed.

End inversion. (* Rational.addition.inversion *)

Module order. (* Rational.addition.order *)

Module strict. (* Rational.addition.order.strict *)

(* Rational.addition.order.strict.monotonicity *)
Theorem monotonicity
  : forall (z : Rational) (x : Rational) (y : Rational),
      x < y -> z + x < z + y.
Proof.
  intros z x y h.
  match &z with | e f hz end.
  match &x with | a b hx end.
  match &y with | c d hy end.
  simpl ( _ < _ ), numerator, denominator in &h.
  let proof rz := making.retraction (Rational.introduction &e &f &hz).
  let proof rx := making.retraction (Rational.introduction &a &b &hx).
  let proof ry := making.retraction (Rational.introduction &c &d &hy).
  simpl numerator, denominator in &rz, &rx, &ry.
  leibniz <- &rz, <- &rx, <- &ry in |- *.
  leibniz (making.addition.homomorphism &e &f &a &b),
          (making.addition.homomorphism &e &f &c &d) in |- *.

  lemma lower
    : ((&e * b + &a * f) * (&f * &d)%n)%z
      = (&e * b * (&f * &d)%n + (&f * &f)%n * (&a * d))%z.
  {
    leibniz (Integer.multiplication.right.distributivity.over.addition
              (&f * &d)%n
              (&e * b)%z
              (&a * f)%z) in |- *.
    leibniz <- (Integer.multiplication.positive.homomorphism &f &d),
            <- (Integer.multiplication.positive.homomorphism &f &f) in |- *.
    leibniz (Integer.multiplication.commutativity &a f) in |- *.
    leibniz (Integer.multiplication.interchange
              f &a f d) in |- *.
    quod idem est.
  }

  lemma upper
    : ((&e * d + &c * f) * (&f * &b)%n)%z
      = (&e * b * (&f * &d)%n + (&f * &f)%n * (&c * b))%z.
  {
    leibniz (Integer.multiplication.right.distributivity.over.addition
              (&f * &b)%n
              (&e * d)%z
              (&c * f)%z) in |- *.
    leibniz <- (Integer.multiplication.positive.homomorphism &f &b),
            <- (Integer.multiplication.positive.homomorphism &f &d),
            <- (Integer.multiplication.positive.homomorphism &f &f) in |- *.
    leibniz (Integer.multiplication.commutativity &c f) in |- *.
    leibniz (Integer.multiplication.interchange
              f &c f b) in |- *.
    leibniz (Integer.multiplication.commutativity f b)
      in |- *.
    leibniz (Integer.multiplication.interchange
              &e d b f) in |- *.
    leibniz (Integer.multiplication.commutativity d f)
      in |- *.
    quod idem est.
  }

  lemma cross
    : ((&e * b + &a * f) * (&f * &d)%n
      < (&e * d + &c * f) * (&f * &b)%n)%z.
  {
    let proof scaled := Integer.multiplication.left.order.strict.monotonicity
                          (&f * &f)%n
                          (&a * d)%z
                          (&c * b)%z
                          (Integer.order.sign.positivity (&f * &f)%n)
                          &h.
    let proof shifted := Integer.addition.order.strict.monotonicity
                          (&e * b * (&f * &d)%n)%z
                          _ _ &scaled.
    leibniz <- &lower, <- &upper in &shifted.
    ipso &shifted.
  }

  modus aequans (making.order.strict.characterisation _ _ _ _), &cross |- facto.
  ipso facto.
Qed.

End strict. (* Rational.addition.order.strict *)

End order. (* Rational.addition.order *)

End addition. (* Rational.addition *)

Module subtraction. (* Rational.subtraction *)

(* Rational.subtraction.specification *)
Theorem specification
  : forall (x : Rational) (y : Rational), x - y = x + (negate y).
Proof.
  intros x y.
  ipso (refl _).
Qed.

Module inversion. (* Rational.subtraction.inversion *)

(* Rational.subtraction.inversion.addition *)
Theorem addition
  : forall (x : Rational) (y : Rational), (x + y) - y = x.
Proof.
  intros x y.
  leibniz (subtraction.specification (&x + &y) &y) in |- *.
  leibniz (addition.associativity &x &y (negate &y)) in |- *.
  leibniz (addition.right.inverse &y) in |- *.
  ipso (addition.right.identity &x).
Qed.

End inversion. (* Rational.subtraction.inversion *)

Module right. (* Rational.subtraction.right *)

(* [x - Zero] is [x + negate Zero], and [negate Zero] reduces to a value
 * whose proof differs from [Zero]'s; reading it through
 * [addition.inversion] instead needs no fact about [negate Zero].
 *)
(* Rational.subtraction.right.identity *)
Theorem identity : forall (x : Rational), x - Zero = x.
Proof.
  intros x.
  leibniz <- (addition.right.identity (&x - Zero)) in |- *.
  ipso (addition.inversion.subtraction &x Zero).
Qed.

End right. (* Rational.subtraction.right *)

(* [b - a] and [a - b] sum to [Zero], so [a - b] is the inverse of [b - a]. *)
(* Rational.subtraction.anticommutativity *)
Theorem anticommutativity : forall (a : Rational) (b : Rational), negate (b - a) = a - b.
Proof.
  intros a b.
  lemma sum : (&b - &a) + (&a - &b) = Zero.
  {
    euclid (&b - &a) + (&a - &b)
      = (&b + negate &a) + (&a - &b)          per subtraction.specification &b &a
      = (&b + negate &a) + (&a + negate &b)   per subtraction.specification &a &b
      = &b + (negate &a + (&a + negate &b))
          per addition.associativity &b (negate &a) (&a + negate &b)
      = &b + ((negate &a + &a) + negate &b)   per addition.associativity (negate &a) &a (negate &b)
      = &b + (Zero + negate &b)               per addition.left.inverse &a
      = &b + negate &b                        per addition.left.identity (negate &b)
      = Zero                                  per addition.right.inverse &b.
  }
  let proof inverse := addition.right.inverse (&b - &a).
  leibniz <- &sum in &inverse.
  ipso (addition.left.cancellation (&b - &a) (negate (&b - &a)) (&a - &b) &inverse).
Qed.

End subtraction. (* Rational.subtraction *)

Module multiplication. (* Rational.multiplication *)

(* Rational.multiplication.commutativity *)
Theorem commutativity
  : forall (x : Rational) (y : Rational), x * y = y * x.
Proof.
  intros x y.
  simpl mul in |- *.
  leibniz (Integer.multiplication.commutativity (numerator   x) (numerator   y)) in |- *.
  leibniz (Nat.multiplication.commutativity (denominator x) (denominator y)) in |- *.
  quod idem est.
Qed.

(* Rational.multiplication.associativity *)
Theorem associativity
  : forall (x : Rational) (y : Rational) (z : Rational),
      (x * y) * z = x * (y * z).
Proof.
  intros x y z.

  lemma general : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat) (e : Integer) (f : Nat),
              ((make a b) * (make c d)) * (make e f)
            = (make a b) * ((make c d) * (make e f)).
  {
    intros a b c d e f.
    leibniz (making.multiplication.homomorphism a b c d) in |- *.
    leibniz (making.multiplication.homomorphism c d e f) in |- *.
    leibniz (making.multiplication.homomorphism
              (a * c)%z (b * d)%n e f) in |- *.
    leibniz (making.multiplication.homomorphism
              a b (c * e)%z (d * f)%n) in |- *.
    leibniz (Integer.multiplication.associativity a c e) in |- *.
    leibniz (Nat.multiplication.associativity b d f) in |- *.
    quod idem est.
  }

  let proof g := general
                (numerator x) (denominator x)
                (numerator y) (denominator y)
                (numerator z) (denominator z).
  leibniz (making.retraction x) in g.
  leibniz (making.retraction y) in g.
  leibniz (making.retraction z) in g.
  ipso g.
Qed.

Module left. (* Rational.multiplication.left *)

(* Rational.multiplication.left.identity *)
Theorem identity : forall (x : Rational), mul One x = x.
Proof.
  intro x.
  simpl mul in |- *.
  lemma facto
    : make (Nat.One * numerator &x)%z (denominator &x) = &x.
  {
    leibniz (Integer.multiplication.left.identity (numerator x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.multiplication.left.annihilation *)
Theorem annihilation : forall (x : Rational), Zero * x = Zero.
Proof.
  intro x.
  simpl mul in |- *.
  lemma facto
    : make (Integer.Zero * numerator &x)%z (denominator &x) = Zero.
  {
    leibniz (Integer.multiplication.left.annihilation (numerator x)) in |- *.
    ipso (making.annihilation (denominator x)).
  }
  ipso facto.
Qed.

Module distributivity. (* Rational.multiplication.left.distributivity *)

Module over. (* Rational.multiplication.left.distributivity.over *)

(* Rational.multiplication.left.distributivity.over.addition *)
Theorem addition
  : forall (x : Rational) (y : Rational) (z : Rational),
      x * (y + z) = (x * y) + (x * z).
Proof.
  intros x y z.

  lemma general : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat)
                    (e : Integer) (f : Nat),
              (make a b) * ((make c d) + (make e f))
            = ((make a b) * (make c d)) + ((make a b) * (make e f)).
  {
    intros a b c d e f.
    leibniz (making.addition.homomorphism c d e f) in |- *.
    leibniz (making.multiplication.homomorphism
              a b
              (c * f + e * d)%z
              (d * f)%n) in |- *.
    leibniz (making.multiplication.homomorphism a b c d) in |- *.
    leibniz (making.multiplication.homomorphism a b e f) in |- *.
    leibniz (making.addition.homomorphism
              (a * c)%z (b * d)%n
              (a * e)%z (b * f)%n) in |- *.

    let b' : Integer := b.
    let d' : Integer := d in *.
    let f' : Integer := f in *.

    lemma facto
      : make (&a * (&c * &f' + &e * &d'))%z
            (&b * (&d * &f))%n
        = make (&a * &c * (&b' * &f') + &a * &e * (&b' * &d'))%z
              (&b * &d * (&b * &f))%n.
    {
      lemma tops : (a * c * (b' * f') + a * e * (b' * d'))%z
              = (b' * ((a) * (c * f' + e * d')))%z.
      {
        leibniz (Integer.multiplication.left.distributivity.over.addition
                  a (c * f')%z (e * d')%z) in |- *.
        leibniz (Integer.multiplication.left.distributivity.over.addition
                  b'
                  (a * (c * f'))%z
                  (a * (e * d'))%z) in |- *.
        leibniz (Integer.multiplication.interchange a c b' f') in |- *.
        leibniz (Integer.multiplication.interchange a e b' d') in |- *.
        leibniz (Integer.multiplication.commutativity a b') in |- *.
        leibniz (Integer.multiplication.associativity
                  b' a (c * f')%z) in |- *.
        leibniz (Integer.multiplication.associativity
                  b' a (e * d')%z) in |- *.
        quod idem est.
      }

      lemma bots : (b * d * (b * f))%n
              = ((b) * (b * (d * f)))%n.
      {
        leibniz (Nat.multiplication.associativity b d (b * f)%n) in |- *.
        leibniz (Nat.multiplication.commutativity d (b * f)%n) in |- *.
        leibniz (Nat.multiplication.associativity b f d) in |- *.
        leibniz (Nat.multiplication.commutativity f d) in |- *.
        quod idem est.
      }

      leibniz tops in |- *.
      leibniz bots in |- *.
      symm in |- *.
      ipso (making.invariance
              ((a) * (c * f' + e * d'))%z
              ((b) * (d * f))%n
              (b)).
    }
    ipso facto.
  }

  let proof g := general
                (numerator x) (denominator x)
                (numerator y) (denominator y)
                (numerator z) (denominator z).
  leibniz (making.retraction x) in g.
  leibniz (making.retraction y) in g.
  leibniz (making.retraction z) in g.
  ipso g.
Qed.

End over. (* Rational.multiplication.left.distributivity.over *)

End distributivity. (* Rational.multiplication.left.distributivity *)

Module order. (* Rational.multiplication.left.order *)

Module strict. (* Rational.multiplication.left.order.strict *)

(* Rational.multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : forall (z : Rational) (x : Rational) (y : Rational),
      Zero < z -> x < y -> z * x < z * y.
Proof.
  intros z x y positive h.
  match &z with | e f hz end.
  match &x with | a b hx end.
  match &y with | c d hy end.
  simpl ( _ < _ ), numerator, denominator in &positive, &h.
  simpl Zero in &positive.
  simpl in &positive.
  match &e with | k | | k end.
  - simpl in &positive.
    match &positive with | j e end.
    leibniz (Integer.addition.left.identity j) in &e.
    ex &e quodlibet.
  - simpl in &positive.
    ex (Integer.order.strict.irreflexivity Integer.Zero &positive) quodlibet.
  - let proof rz := making.retraction (Rational.introduction k &f &hz).
    let proof rx := making.retraction (Rational.introduction &a &b &hx).
    let proof ry := making.retraction (Rational.introduction &c &d &hy).
    simpl numerator, denominator in &rz, &rx, &ry.
    leibniz <- &rz, <- &rx, <- &ry in |- *.
    leibniz (making.multiplication.homomorphism k &f &a &b),
            (making.multiplication.homomorphism k &f &c &d) in |- *.

    lemma lower
      : (k * &a * (&f * &d)%n)%z
        = ((&k * &f)%n * (&a * d))%z.
    {
      leibniz <- (Integer.multiplication.positive.homomorphism &f &d),
              <- (Integer.multiplication.positive.homomorphism &k &f) in |- *.
      leibniz (Integer.multiplication.interchange
                k &a f d) in |- *.
      quod idem est.
    }

    lemma upper
      : (k * &c * (&f * &b)%n)%z
        = ((&k * &f)%n * (&c * b))%z.
    {
      leibniz <- (Integer.multiplication.positive.homomorphism &f &b),
              <- (Integer.multiplication.positive.homomorphism &k &f) in |- *.
      leibniz (Integer.multiplication.interchange
                k &c f b) in |- *.
      quod idem est.
    }

    lemma cross
      : (k * &a * (&f * &d)%n
        < k * &c * (&f * &b)%n)%z.
    {
      let proof scaled := Integer.multiplication.left.order.strict.monotonicity
                            (&k * &f)%n
                            (&a * d)%z
                            (&c * b)%z
                            (Integer.order.sign.positivity (&k * &f)%n)
                            &h.
      leibniz <- &lower, <- &upper in &scaled.
      ipso &scaled.
    }

    modus aequans (making.order.strict.characterisation _ _ _ _), &cross |- facto.
    ipso facto.
Qed.

End strict. (* Rational.multiplication.left.order.strict *)

End order. (* Rational.multiplication.left.order *)

End left. (* Rational.multiplication.left *)

Module right. (* Rational.multiplication.right *)

(* Rational.multiplication.right.identity *)
Theorem identity : forall (x : Rational), x * One = x.
Proof.
  intro x.
  leibniz (multiplication.commutativity x One) in |- *.
  ipso (multiplication.left.identity x).
Qed.

(* Rational.multiplication.right.annihilation *)
Theorem annihilation : forall (x : Rational), x * Zero = Zero.
Proof.
  intro x.
  leibniz (multiplication.commutativity x Zero) in |- *.
  ipso (multiplication.left.annihilation x).
Qed.

Module distributivity. (* Rational.multiplication.right.distributivity *)

Module over. (* Rational.multiplication.right.distributivity.over *)

(* Rational.multiplication.right.distributivity.over.addition *)
Theorem addition
  : forall (x : Rational) (y : Rational) (z : Rational),
      (y + z) * x = (y * x) + (z * x).
Proof.
  intros x y z.
  leibniz (multiplication.commutativity (y + z) x) in |- *.
  leibniz (multiplication.left.distributivity.over.addition x y z) in |- *.
  leibniz (multiplication.commutativity x y) in |- *.
  leibniz (multiplication.commutativity x z) in |- *.
  quod idem est.
Qed.

End over. (* Rational.multiplication.right.distributivity.over *)

End distributivity. (* Rational.multiplication.right.distributivity *)

End right. (* Rational.multiplication.right *)

(* Rational.multiplication.identity *)
Theorem identity
  : forall (x : Rational), (One * x = x) /\ (x * One = x).
Proof.
  intro x.
  divide et impera.
  - ipso (multiplication.left.identity  x).
  - ipso (multiplication.right.identity x).
Qed.

Module distributivity. (* Rational.multiplication.distributivity *)

Module over. (* Rational.multiplication.distributivity.over *)

(* Rational.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Rational) (y : Rational) (z : Rational),
      (x * (y + z) = (x * y) + (x * z))
    /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (multiplication.left.distributivity.over.addition  x y z).
  - ipso (multiplication.right.distributivity.over.addition x y z).
Qed.

End over. (* Rational.multiplication.distributivity.over *)

End distributivity. (* Rational.multiplication.distributivity *)

End multiplication. (* Rational.multiplication *)

Module inverse. (* Rational.inverse *)

(* Rational.inverse.specification *)
Theorem specification
  : forall (x : Rational) (y : Rational),
      inverse x = Some y -> x * y = One.
Proof.
  intros x y e.

  lemma unit : make Nat.One Nat.One = One.
  {
    let proof r := making.retraction One.
    let proof r : make Nat.One Nat.One = One := &r.
    ipso r.
  }

  let proof r := making.retraction x.
  simpl inverse in e.
  match (numerator x) with | p | | p end |- E.

  - let proof hy := Option.some.injectivity e.
    symm in r.
    leibniz r in |- *.
    symm in hy.
    leibniz hy in |- *.
    let d := denominator x in *.
    leibniz (making.multiplication.homomorphism (Integer.Negative p) (d) (Integer.Negative d) (p)) in |- *.
    lemma facto : make (&p * &d)%n (&d * &p)%n = One.
    {
      lemma cross : ((p * d)%n * Nat.One)%z
              = (Nat.One * (d * p)%n)%z.
      {
        lemma facto
          : ((&p * &d)%n * Nat.One)%z
            = (Nat.One * (&d * &p)%n)%z.
        {
          leibniz (Integer.multiplication.right.identity
                    (p * d)%n) in |- *.
          leibniz (Integer.multiplication.left.identity
                    (d * p)%n) in |- *.
          leibniz (Nat.multiplication.commutativity p d) in |- *.
          quod idem est.
        }
        ipso facto.
      }

      let proof criterion := making.characterisation
                    (p * d)%n
                    (d * p)%n
                    Nat.One
                    (Nat.One).
      modus aequans criterion, cross |- joined.
      ipso (trans joined, unit).
    }
    ipso facto.

  - ex e quodlibet.

  - let proof hy := Option.some.injectivity e.
    symm in r.
    leibniz r in |- *.
    symm in hy.
    leibniz hy in |- *.
    let d := denominator x in *.
    leibniz (making.multiplication.homomorphism
              p (d)
              d (p)) in |- *.
    lemma facto : make (&p * &d)%n (&d * &p)%n = One.
    {
      lemma cross : ((p * d)%n * Nat.One)%z
              = (Nat.One * (d * p)%n)%z.
      {
        lemma facto
          : ((&p * &d)%n * Nat.One)%z
            = (Nat.One * (&d * &p)%n)%z.
        {
          leibniz (Integer.multiplication.right.identity (p * d)%n) in |- *.
          leibniz (Integer.multiplication.left.identity (d * p)%n) in |- *.
          leibniz (Nat.multiplication.commutativity p d) in |- *.
          quod idem est.
        }
        ipso facto.
      }

      let proof criterion := making.characterisation
                    (p * d)%n
                    (d * p)%n
                    Nat.One
                    (Nat.One).
      modus aequans criterion, cross |- joined.
      ipso (trans joined, unit).
    }
    ipso facto.
Qed.

End inverse. (* Rational.inverse *)

Module order. (* Rational.order *)

Module strict. (* Rational.order.strict *)

(* Rational.order.strict.transitivity *)
Theorem transitivity
  : forall (x : Rational) (y : Rational) (z : Rational),
      x < y -> y < z -> x < z.
Proof.
  intros x y z H1 H2.
  simpl ( _ < _ ) in H1, H2 |- *.

  let a := numerator   x in *.
  let b := denominator x in *.
  let c := numerator   y in *.
  let d := denominator y in *.
  let e := numerator   z in *.
  let f := denominator z in *.

  lemma bridge : (f * (c * b))%z
          = (b * (c * f))%z.
  {
    let proof h := symm
                  (Integer.multiplication.associativity
                    f c b).
    leibniz h in |- *.
    leibniz (Integer.multiplication.commutativity
              f c) in |- *.
    leibniz (Integer.multiplication.commutativity
              (c * f)%z
              b) in |- *.
    quod idem est.
  }

  lemma leftward : (f * (a * d))%z
          = (d * (a * f))%z.
  {
    let proof h := symm
                  (Integer.multiplication.associativity
                    f a d).
    leibniz h in |- *.
    leibniz (Integer.multiplication.commutativity
              f
              (a)) in |- *.
    leibniz (Integer.multiplication.commutativity
              (a * f)%z
              d) in |- *.
    quod idem est.
  }

  lemma rightward : (b * (e * d))%z
          = (d * (e * b))%z.
  {
    let proof h := symm
                  (Integer.multiplication.associativity
                    b
                    (e)
                    d).
    leibniz h in |- *.
    leibniz (Integer.multiplication.commutativity b e) in |- *.
    leibniz (Integer.multiplication.commutativity
              (e * b)%z
              d) in |- *.
    quod idem est.
  }

  let proof S1 := Integer.multiplication.left.order.strict.monotonicity
                f (a * d)%z
                  (c * b)%z (Integer.order.sign.positivity f) H1.
  let proof S2 := Integer.multiplication.left.order.strict.monotonicity
                b (c * f)%z
                  (e * d)%z (Integer.order.sign.positivity b) H2.

  leibniz bridge    in S1.
  leibniz leftward  in S1.
  leibniz rightward in S2.

  let proof chain := Integer.order.strict.transitivity S1 S2.

  match (Ordered.order.strict.trichotomy
          (a * f)%z
          (e * b)%z)
        with | lt | rest end.

  - ipso &lt.

  - match rest with | eq | gt end.

    + leibniz &eq in chain.
      let proof ir := Integer.order.strict.irreflexivity
                    (d * (e * b))%z.
      ex (ir chain) quodlibet.

    + let proof back := Integer.multiplication.left.order.strict.monotonicity
                    d (e * b)%z
                      (a * f)%z (Integer.order.sign.positivity d) &gt.
      let proof loop := Integer.order.strict.transitivity chain back.
      let proof ir := Integer.order.strict.irreflexivity
                    (d * (a * f))%z.
      ex (ir loop) quodlibet.
Qed.

End strict. (* Rational.order.strict *)

Module negation. (* Rational.order.negation *)

Module strict. (* Rational.order.negation.strict *)

(* Adding [negate x + negate y] to both sides of [x < y] gives
 * [negate y < negate x].
 *)
(* Rational.order.negation.strict.reversal *)
Theorem reversal : forall (x : Rational) (y : Rational), x < y -> negate y < negate x.
Proof.
  intros x y h.
  let proof g := addition.order.strict.monotonicity (negate &x + negate &y) &x &y &h.
  leibniz
    (addition.commutativity (negate &x) (negate &y)),
    (addition.associativity (negate &y) (negate &x) &x),
    (addition.left.inverse &x),
    (addition.right.identity (negate &y)),
    (addition.commutativity (negate &y) (negate &x)),
    (addition.associativity (negate &x) (negate &y) &y),
    (addition.left.inverse &y),
    (addition.right.identity (negate &x))
    in &g.
  ipso &g.
Qed.

End strict. (* Rational.order.negation.strict *)

End negation. (* Rational.order.negation *)

Module subtraction. (* Rational.order.subtraction *)

Module left. (* Rational.order.subtraction.left *)

(* Rational.order.subtraction.left.monotonicity *)
Theorem monotonicity
  : forall (x : Rational) (y : Rational) (z : Rational), x < y -> x - z < y - z.
Proof.
  intros x y z h.
  let proof g := addition.order.strict.monotonicity (negate &z) &x &y &h.
  leibniz
    (addition.commutativity (negate &z) &x),
    (addition.commutativity (negate &z) &y),
    <- (subtraction.specification &x &z),
    <- (subtraction.specification &y &z)
    in &g.
  ipso &g.
Qed.

End left. (* Rational.order.subtraction.left *)

Module right. (* Rational.order.subtraction.right *)

(* Rational.order.subtraction.right.antitonicity *)
Theorem antitonicity
  : forall (x : Rational) (y : Rational) (z : Rational), x < y -> z - y < z - x.
Proof.
  intros x y z h.
  let proof g
    := addition.order.strict.monotonicity &z _ _ (order.negation.strict.reversal &x &y &h).
  leibniz <- (subtraction.specification &z &y), <- (subtraction.specification &z &x) in &g.
  ipso &g.
Qed.

End right. (* Rational.order.subtraction.right *)

(* Rational.order.subtraction.positivity *)
Theorem positivity : forall (a : Rational) (b : Rational), a < b <-> Zero < b - a.
Proof.
  intros a b.
  leibniz (subtraction.specification &b &a) in |- *.
  divide et impera.
  - intro h.
    let proof g := addition.order.strict.monotonicity (negate &a) &a &b &h.
    leibniz (addition.left.inverse &a), (addition.commutativity (negate &a) &b) in &g.
    ipso &g.
  - intro h.
    let proof g := addition.order.strict.monotonicity &a Zero (&b + negate &a) &h.
    leibniz
      (addition.right.identity &a),
      (addition.commutativity &b (negate &a)),
      <- (addition.associativity &a (negate &a) &b),
      (addition.right.inverse &a),
      (addition.left.identity &b)
      in &g.
    ipso &g.
Qed.

End subtraction. (* Rational.order.subtraction *)

End order. (* Rational.order *)

Module comparison. (* Rational.comparison *)

(* Rational.comparison.specification *)
Theorem specification
  : forall (x : Rational) (y : Rational),
      (compare x y = Comparison.Less <-> x < y)
    /\ (compare x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.

  match (Integer.comparison.specification
              (numerator x * denominator y)%z
              (numerator y * denominator x)%z)
        with | below equal end.

  divide et impera.
  - ipso below.
  - divide et impera.
    + intro h.
      modus aequans &equal, h |- cross.
      modus aequans (characterisation x y), cross |- same.
      ipso same.
    + intro h.
      modus aequans (characterisation x y), h |- cross.
      modus aequans &equal, cross |- answer.
      ipso answer.
Qed.

(* Rational.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : Rational) (y : Rational),
      compare x y = Comparison.transpose (compare y x).
Proof.
  intros x y.
  ipso (Integer.comparison.antisymmetry
          (numerator x * denominator y)%z
          (numerator y * denominator x)%z).
Qed.

End comparison. (* Rational.comparison *)

(* Laws of [abs]. *)
Module magnitude. (* Rational.magnitude *)

(* Rational.magnitude.identity *)
Theorem identity : forall (c : Rational), Zero <= c -> abs c = c.
Proof.
  intros c h.
  simpl abs in |- *.
  match (compare &c Zero) with | | | end |- k; try? quod idem est.
  match (comparison.specification &c Zero) with | strict _ end.
  let proof l := modus aequans &strict, &k.
  lemma loop : &c < &c.
  {
    match &h with | same | above end.
    - leibniz &same in &l.
      ipso &l.
    - ipso (order.strict.transitivity &c Zero &c &l &above).
  }
  simpl ( _ < _ ) in &loop.
  ex (Integer.order.strict.irreflexivity _ &loop) quodlibet.
Qed.

(* Rational.magnitude.nonnegativity *)
Theorem nonnegativity : forall (w : Rational), Zero <= abs w.
Proof.
  intro w.
  simpl abs in |- *.
  match (compare &w Zero) with | | | end |- k.
  - match (comparison.specification &w Zero) with | strict _ end.
    let proof up
      := modus aequans (order.subtraction.positivity &w Zero), (modus aequans &strict, &k).
    leibniz (subtraction.specification Zero &w), (addition.left.identity (negate &w)) in &up.
    ipso (Closure.Reflexive.inclusion _ _ &up).
  - match (comparison.specification &w Zero) with | _ equality end.
    leibniz (modus aequans &equality, &k) in |- *.
    ipso (Closure.Reflexive.reflexivity Zero).
  - lemma less : compare Zero &w = Comparison.Less.
    {
      leibniz (comparison.antisymmetry Zero &w), &k in |- *.
      ipso (refl _).
    }
    match (comparison.specification Zero &w) with | strict _ end.
    ipso (Closure.Reflexive.inclusion _ _ (modus aequans &strict, &less)).
Qed.

End magnitude. (* Rational.magnitude *)

(* Laws of [negate]. *)
Module negation. (* Rational.negation *)

(* [negate (negate w)] is [w], and [negate Zero] is [Zero], each by
 * [addition.left.cancellation].
 *)
(* Rational.negation.magnitude *)
Theorem magnitude : forall (w : Rational), abs (negate w) = abs w.
Proof.
  intro w.
  lemma involution : negate (negate &w) = &w.
  {
    lemma both : negate &w + negate (negate &w) = negate &w + &w.
    {
      leibniz (addition.right.inverse (negate &w)), (addition.left.inverse &w) in |- *.
      quod idem est.
    }
    ipso (addition.left.cancellation (negate &w) (negate (negate &w)) &w &both).
  }
  lemma zero : negate Zero = Zero.
  {
    leibniz <- (addition.right.identity (negate Zero)) in |- *.
    ipso (addition.left.inverse Zero).
  }
  match (compare &w Zero) with | | | end |- k.
  - match (comparison.specification &w Zero) with | strict _ end.
    let proof up := order.negation.strict.reversal &w Zero (modus aequans &strict, &k).
    leibniz &zero in &up.
    leibniz (magnitude.identity (negate &w) (Closure.Reflexive.inclusion _ _ &up)) in |- *.
    simpl abs in |- *.
    leibniz &k in |- *.
    ipso (refl _).
  - match (comparison.specification &w Zero) with | _ equality end.
    leibniz (modus aequans &equality, &k), &zero in |- *.
    quod idem est.
  - lemma less : compare Zero &w = Comparison.Less.
    {
      leibniz (comparison.antisymmetry Zero &w), &k in |- *.
      ipso (refl _).
    }
    match (comparison.specification Zero &w) with | strict _ end.
    let proof above := modus aequans &strict, &less.
    let proof down := order.negation.strict.reversal Zero &w &above.
    leibniz &zero in &down.
    match (comparison.specification (negate &w) Zero) with | below _ end.
    leibniz (magnitude.identity &w (Closure.Reflexive.inclusion _ _ &above)) in |- *.
    simpl abs in |- *.
    leibniz (modus aequans &below, &down) in |- *.
    ipso &involution.
Qed.

End negation. (* Rational.negation *)

Module embedding. (* Rational.embedding *)

(* Rational.embedding.injectivity *)
Theorem injectivity
  : forall {m : Integer} {n : Integer},
      convert.from.integer m = convert.from.integer n -> m = n.
Proof.
  intros m n e.
  simpl convert.from.integer in e.
  modus aequans (making.characterisation m Nat.One n Nat.One), e |- cross.
  let proof cross
    : (m * Nat.One)%z = (n * Nat.One)%z
    := &cross.
  leibniz (Integer.multiplication.right.identity m) in cross.
  leibniz (Integer.multiplication.right.identity n) in cross.
  ipso cross.
Qed.

(* Rational.embedding.addition *)
Theorem addition
  : forall (m : Integer) (n : Integer),
      convert.from.integer (m + n)%z
    = (convert.from.integer m) + (convert.from.integer n).
Proof.
  intros m n.
  simpl convert.from.integer in |- *.
  leibniz (making.addition.homomorphism m Nat.One n Nat.One) in |- *.
  lemma facto
    : make (&m + &n)%z Nat.One
      = make (&m * Nat.One + &n * Nat.One)%z
            (Nat.One * Nat.One)%n.
  {
    leibniz (Integer.multiplication.right.identity m) in |- *.
    leibniz (Integer.multiplication.right.identity n) in |- *.
    lemma facto : make (&m + &n)%z Nat.One = make (&m + &n)%z Nat.One.
    {
      quod idem est.
    }
    ipso facto.
  }
  ipso facto.
Qed.

(* Rational.embedding.multiplication *)
Theorem multiplication
  : forall (m : Integer) (n : Integer),
      convert.from.integer (m * n)%z
    = (convert.from.integer m) * (convert.from.integer n).
Proof.
  intros m n.
  simpl convert.from.integer in |- *.
  leibniz (making.multiplication.homomorphism m Nat.One n Nat.One) in |- *.
  lemma facto : make (&m * &n)%z Nat.One = make (&m * &n)%z Nat.One.
  {
    quod idem est.
  }
  ipso facto.
Qed.

(* Rational.embedding.order *)
Theorem order
  : forall (m : Integer) (n : Integer),
      Integer.LessThan m n
      <-> LessThan (convert.from.integer m) (convert.from.integer n).
Proof.
  intros m n.
  simpl convert.from.integer in |- *.
  let proof c := making.order.strict.characterisation &m Nat.One &n Nat.One.
  leibniz (Integer.multiplication.right.identity &m),
          (Integer.multiplication.right.identity &n) in &c.
  ipso (Biconditional.symmetry &c).
Qed.

(* [make n Nat.One] has nothing to reduce, so the embedded [n] is the
 * rational whose parts are [n] and [Nat.One].
 *)
(* Rational.embedding.introduction *)
Lemma introduction
  : forall (n : Integer),
      convert.from.integer n
      = Rational.introduction n Nat.One
          (Nat0.gcd.nat.right.annihilation (Integer.abs n)).
Proof.
  intro n.
  simpl convert.from.integer in |- *.
  ipso (making.retraction
          (Rational.introduction n Nat.One
            (Nat0.gcd.nat.right.annihilation (Integer.abs n)))).
Qed.

End embedding. (* Rational.embedding *)

Module narrowing. (* Rational.narrowing *)

Module integer. (* Rational.narrowing.integer *)

(* Rational.narrowing.integer.retraction *)
Theorem retraction
  : forall (n : Integer), convert.into.integer (convert.from.integer n) = Some n.
Proof.
  intro n.
  leibniz (embedding.introduction n) in |- *.
  simpl convert.into.integer in |- *.
  simpl denominator in |- *.
  simpl numerator in |- *.
  quod idem est.
Qed.

(* Rational.narrowing.integer.specification *)
Theorem specification
  : forall (x : Rational) (n : Integer),
      convert.into.integer x = Some n <-> x = convert.from.integer n.
Proof.
  intros x n.
  divide et impera.
  - intro e.
    match x with | m d h end.
    simpl convert.into.integer in e.
    simpl denominator in e.
    match d with | One | Successor d' end.
    + simpl in e.
      let proof f := Option.some.injectivity e.
      leibniz (embedding.introduction n) in |- *.
      ipso (extensionality
              (Rational.introduction m Nat.One h)
              (Rational.introduction n Nat.One
                (Nat0.gcd.nat.right.annihilation (Integer.abs n)))
              f (refl Nat.One)).
    + ex e quodlibet.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.integer.retraction n).
Qed.

(* Rational.narrowing.integer.failure *)
Theorem failure
  : forall (x : Rational), convert.into.integer x = None <-> ~ (denominator x = Nat.One).
Proof.
  intro x.
  match x with | m d h end.
  simpl convert.into.integer in |- *.
  simpl denominator in |- *.
  divide et impera.
  - intro e.
    match d with | One | Successor d' end.
    + simpl in e.
      ex e quodlibet.
    + simpl (~ _) in |- *.
      intro c.
      ex c quodlibet.
  - intro ne.
    match d with | One | Successor d' end.
    + ex (ne (refl Nat.One)) quodlibet.
    + quod idem est.
Qed.

End integer. (* Rational.narrowing.integer *)

Module nat0. (* Rational.narrowing.nat0 *)

(* Rational.narrowing.nat0.retraction *)
Theorem retraction
  : forall (n : Nat0), convert.into.nat0 (convert.from.integer n) = Some n.
Proof.
  intro n.
  simpl convert.into.nat0 in |- *.
  leibniz (narrowing.integer.retraction n) in |- *.
  simpl in |- *.
  ipso (Integer.narrowing.nat0.retraction n).
Qed.

(* Rational.narrowing.nat0.specification *)
Theorem specification
  : forall (x : Rational) (n : Nat0),
      convert.into.nat0 x = Some n <-> x = convert.from.integer n.
Proof.
  intros x n.
  divide et impera.
  - intro e.
    simpl convert.into.nat0 in e.
    match (convert.into.integer x) with | None | Some z end |- t.
    + ex e quodlibet.
    + modus aequans (narrowing.integer.specification x z), t |- ex.
      modus aequans (Integer.narrowing.nat0.specification z n), e |- ez.
      leibniz ex, ez in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat0.retraction n).
Qed.

(* Rational.narrowing.nat0.failure *)
Theorem failure
  : forall (x : Rational),
      convert.into.nat0 x = None
      <-> ~ (denominator x = Nat.One) \/ (numerator x < Integer.Zero)%z.
Proof.
  intro x.
  simpl convert.into.nat0 in |- *.
  divide et impera.
  - intro e.
    match (convert.into.integer x) with | None | Some z end |- t.
    + modus aequans (narrowing.integer.failure x), t |- nd.
      ipso (disjoin nd, _).
    + modus aequans (Integer.narrowing.nat0.failure z), e |- neg.
      modus aequans (narrowing.integer.specification x z), t |- ex.
      leibniz ex, (embedding.introduction z) in |- *.
      simpl numerator in |- *.
      ipso (disjoin _, neg).
  - intro d.
    match d with | nd | neg end.
    + modus aequans (narrowing.integer.failure x), nd |- t.
      leibniz t in |- *.
      simpl in |- *.
      quod idem est.
    + match (convert.into.integer x) with | None | Some z end |- t.
      * quod idem est.
      * modus aequans (narrowing.integer.specification x z), t |- ex.
        leibniz ex, (embedding.introduction z) in neg.
        simpl numerator in neg.
        modus aequans (Integer.narrowing.nat0.failure z), neg |- f.
        ipso f.
Qed.

End nat0. (* Rational.narrowing.nat0 *)

Module nat. (* Rational.narrowing.nat *)

(* Rational.narrowing.nat.retraction *)
Theorem retraction
  : forall (p : Nat), convert.into.nat (convert.from.integer p) = Some p.
Proof.
  intro p.
  simpl convert.into.nat in |- *.
  leibniz (narrowing.integer.retraction p) in |- *.
  simpl in |- *.
  ipso (Integer.narrowing.nat.retraction p).
Qed.

(* Rational.narrowing.nat.specification *)
Theorem specification
  : forall (x : Rational) (p : Nat),
      convert.into.nat x = Some p <-> x = convert.from.integer p.
Proof.
  intros x p.
  divide et impera.
  - intro e.
    simpl convert.into.nat in e.
    match (convert.into.integer x) with | None | Some z end |- t.
    + ex e quodlibet.
    + modus aequans (narrowing.integer.specification x z), t |- ex.
      modus aequans (Integer.narrowing.nat.specification z p), e |- ez.
      leibniz ex, ez in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat.retraction p).
Qed.

(* Rational.narrowing.nat.failure *)
Theorem failure
  : forall (x : Rational),
      convert.into.nat x = None
      <-> ~ (denominator x = Nat.One) \/ (numerator x <= Integer.Zero)%z.
Proof.
  intro x.
  simpl convert.into.nat in |- *.
  divide et impera.
  - intro e.
    match (convert.into.integer x) with | None | Some z end |- t.
    + modus aequans (narrowing.integer.failure x), t |- nd.
      ipso (disjoin nd, _).
    + modus aequans (Integer.narrowing.nat.failure z), e |- nonpositive.
      modus aequans (narrowing.integer.specification x z), t |- ex.
      leibniz ex, (embedding.introduction z) in |- *.
      simpl numerator in |- *.
      ipso (disjoin _, nonpositive).
  - intro d.
    match d with | nd | nonpositive end.
    + modus aequans (narrowing.integer.failure x), nd |- t.
      leibniz t in |- *.
      simpl in |- *.
      quod idem est.
    + match (convert.into.integer x) with | None | Some z end |- t.
      * quod idem est.
      * modus aequans (narrowing.integer.specification x z), t |- ex.
        leibniz ex, (embedding.introduction z) in nonpositive.
        simpl numerator in nonpositive.
        modus aequans (Integer.narrowing.nat.failure z), nonpositive |- f.
        ipso f.
Qed.

End nat. (* Rational.narrowing.nat *)

End narrowing. (* Rational.narrowing *)

Local Close Scope principia_rational_scope.

Module Fast. (* Rational.Fast *)

(* A fraction in lowest terms on the binary numbers, a [Bin.Signed] over a [Nat.Fast]: the
 * shape of [Rational], made to compute. The proof is a [Bool] check under [Assert], whose
 * proofs are all equal, so two values with the same numerator and denominator are one value.
 *)
(* Rational.Fast.T *)
Inductive T : Type :=
  | introduction
      : forall (n : Bin.Signed) (d : Nat.Fast),
          Assert (Nat0.Fast.coprime (Bin.Signed.abs n) (Nat0.Fast.Positive d)) -> T.

Abbreviation Fast := T.

(* Rational.Fast.numerator *)
(* [Fast -> Bin.Signed] *)
Definition numerator := fun (x : Fast) .
  match x with
  | Rational.Fast.introduction n _ _ => n
  end.

(* Rational.Fast.denominator *)
(* [Fast -> Nat.Fast] *)
Definition denominator := fun (x : Fast) .
  match x with
  | Rational.Fast.introduction _ d _ => d
  end.

(* The check computes to [true] on zero and on one over one, so [Verum]'s proof [I] is the
 * proof.
 *)
(* Rational.Fast.Zero *)
(* [Fast] *)
Definition Zero := Rational.Fast.introduction Bin.Signed.Zero Nat.Fast.Unity I.

(* Rational.Fast.One *)
(* [Fast] *)
Definition One :=
  Rational.Fast.introduction (Bin.Signed.Positive Nat.Fast.Unity) Nat.Fast.Unity I.

Module making. (* Rational.Fast.making *)

(* What [make] builds is in lowest terms: [n] and [d] divided by their greatest common
 * divisor [g] share no divisor but one.
 *)
(* Rational.Fast.making.irreducibility *)
Theorem irreducibility
  : forall (n : Bin.Signed) (d : Nat.Fast) (g : Nat.Fast) (d' : Nat.Fast),
      Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = Nat0.Fast.Positive g ->
      (Nat0.Fast.Positive d /. g)%nat0_fast = Nat0.Fast.Positive d' ->
      Assert (Nat0.Fast.coprime (Bin.Signed.abs (n /. g)%b) (Nat0.Fast.Positive d')).
Proof.
  intros n d g d' eg ed.
  congru Nat0.Fast.convert.into.nat0, &eg |- cg.
  leibniz (Nat0.Fast.conversion.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
          (Bin.Signed.conversion.magnitude &n) in &cg.
  simpl Nat0.Fast.convert.into.nat0 in &cg.
  leibniz (Nat0.gcd.nat.specification
            (Nat.Fast.convert.into.nat &d) (Integer.abs (Bin.Signed.convert.into.integer &n)))
          in &cg.
  let proof common := Nat0.positive.injectivity &cg.
  congru Nat0.Fast.convert.into.nat0, &ed |- cd.
  leibniz (Nat0.Fast.conversion.division (Nat0.Fast.Positive &d) &g) in &cd.
  simpl Nat0.Fast.convert.into.nat0 in &cd.
  let proof exact
    := Nat0.divide.nat.exact.specification
         (Nat.Fast.convert.into.nat &d)
         (Nat0.gcd.nat (Integer.abs (Bin.Signed.convert.into.integer &n))
           (Nat.Fast.convert.into.nat &d))
         (Nat0.gcd.nat.right.divisibility
           (Integer.abs (Bin.Signed.convert.into.integer &n)) (Nat.Fast.convert.into.nat &d)).
  leibniz <- &common in &cd.
  leibniz &cd in &exact.
  let proof quotient := Nat0.positive.injectivity &exact.
  let proof lowest
    := Integer.division.exhaustiveness
         (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &d).
  leibniz &quotient in &lowest.
  leibniz &common in &lowest.
  lemma truth
    : Nat0.Fast.coprime (Bin.Signed.abs (&n /. &g)%b) (Nat0.Fast.Positive &d') = true.
  {
    leibniz (Nat0.Fast.conversion.coprime
              (Bin.Signed.abs (&n /. &g)%b) (Nat0.Fast.Positive &d')),
            (Bin.Signed.conversion.magnitude (&n /. &g)%b),
            (Bin.Signed.conversion.division &n &g) in |- *.
    simpl Nat0.Fast.convert.into.nat0 in |- *.
    lemma coprime
      : Nat0.Coprime
          (Integer.abs (Bin.Signed.convert.into.integer &n /. Nat.Fast.convert.into.nat &g)%z)
          (Nat0.Positive (Nat.Fast.convert.into.nat &d')).
    {
      simpl Nat0.Coprime in |- *.
      leibniz (Nat0.gcd.nat.specification
                (Nat.Fast.convert.into.nat &d')
                (Integer.abs
                  (Bin.Signed.convert.into.integer &n /. Nat.Fast.convert.into.nat &g)%z)),
              &lowest in |- *.
      quod idem est.
    }
    ipso (modus aequans (Nat0.coprimality.reflection _ _), &coprime).
  }
  ipso (modus aequans (Assert.specification _), &truth).
Qed.

End making. (* Rational.Fast.making *)

(* [n] over [d], both divided by their greatest common divisor [g]. Both [g] and [d] divided
 * by [g] are positive, as [d] is, so the two [Zero] branches are never taken. The proof is
 * matched on the check it proves, so that a closed value computes to [I] in its place: a
 * term of constructors alone, which a [Number Notation] prints and [Identity.reflexivity]
 * compares.
 *)
(* Rational.Fast.make *)
(* [Bin.Signed -> Nat.Fast -> Fast] *)
Definition make := fun (n : Bin.Signed) (d : Nat.Fast) .
  match Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) as c
    return Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = c -> Fast
  with
  | Nat0.Fast.Zero       =>
      fun (_ : Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = Nat0.Fast.Zero) .
        Zero
  | Nat0.Fast.Positive g =>
      fun (eg : Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = Nat0.Fast.Positive g) .
        match (Nat0.Fast.Positive d /. g)%nat0_fast as c
          return (Nat0.Fast.Positive d /. g)%nat0_fast = c -> Fast
        with
        | Nat0.Fast.Zero        =>
            fun (_ : (Nat0.Fast.Positive d /. g)%nat0_fast = Nat0.Fast.Zero) . Zero
        | Nat0.Fast.Positive d' =>
            fun (ed : (Nat0.Fast.Positive d /. g)%nat0_fast = Nat0.Fast.Positive d') .
              Rational.Fast.introduction (n /. g)%b d'
                (match Nat0.Fast.coprime (Bin.Signed.abs (n /. g)%b) (Nat0.Fast.Positive d')
                   as b return Assert b -> Assert b
                 with
                 | true  => fun (_ : Assert true) . I
                 | false => fun (p : Assert false) . p
                 end (making.irreducibility n d g d' eg ed))
        end (Identity.reflexivity (Nat0.Fast.Positive d /. g)%nat0_fast)
  end (Identity.reflexivity (Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d))).

(* Rational.Fast.negate *)
(* [Fast -> Fast] *)
Definition negate := fun (x : Fast) . make (Bin.Signed.negate (numerator x)) (denominator x).

Notation "- x" := (negate x) (at level 35, right associativity, only parsing)
  : principia_rational_fast_scope.

(* Rational.Fast.add *)
(* [Fast -> Fast -> Fast] *)
Definition add := fun (x : Fast) (y : Fast) .
  make
    (numerator x * Bin.Signed.Positive (denominator y)
      + numerator y * Bin.Signed.Positive (denominator x))%b
    (Nat.Fast.mul (denominator x) (denominator y)).

Notation "x + y" := (add x y) (only parsing)
  : principia_rational_fast_scope.

(* Rational.Fast.sub *)
(* [Fast -> Fast -> Fast] *)
Definition sub := fun (x : Fast) (y : Fast) . add x (negate y).

Notation "x - y" := (sub x y) (only parsing)
  : principia_rational_fast_scope.

(* Rational.Fast.mul *)
(* [Fast -> Fast -> Fast] *)
Definition mul := fun (x : Fast) (y : Fast) .
  make (numerator x * numerator y)%b (Nat.Fast.mul (denominator x) (denominator y)).

Notation "x * y" := (mul x y) (only parsing)
  : principia_rational_fast_scope.

(* The numerator and the denominator change places, the sign staying on the numerator; zero
 * has no inverse.
 *)
(* Rational.Fast.inverse *)
(* [Fast -> Option Fast] *)
Definition inverse := fun (x : Fast) .
  match numerator x with
  | Bin.Signed.Negative p => Some (make (Bin.Signed.Negative (denominator x)) p)
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive p => Some (make (Bin.Signed.Positive (denominator x)) p)
  end.

(* Rational.Fast.LessThan *)
(* [Fast -> Fast -> Prop] *)
Definition LessThan := fun (x : Fast) (y : Fast) .
  (numerator x * Bin.Signed.Positive (denominator y)
    < numerator y * Bin.Signed.Positive (denominator x))%b.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_rational_fast_scope.

(* Rational.Fast.LessThanOrEqualTo *)
(* [Fast -> Fast -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_rational_fast_scope.

Notation "x > y" := (LessThan y x) (only parsing)
  : principia_rational_fast_scope.

Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_rational_fast_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_rational_fast_scope.

Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_rational_fast_scope.

(* Rational.Fast.compare *)
(* [Fast -> Fast -> Comparison] *)
Definition compare := fun (x : Fast) (y : Fast) .
  Bin.Signed.compare
    (numerator x * Bin.Signed.Positive (denominator y))%b
    (numerator y * Bin.Signed.Positive (denominator x))%b.

(* [Fast -> Fast -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Fast -> Fast -> Fast] *)
Abbreviation min := (Ordered.min compare).

(* [Fast -> Fast -> Fast] *)
Abbreviation max := (Ordered.max compare).

Module convert. (* Rational.Fast.convert *)

Module into. (* Rational.Fast.convert.into *)

(* The same fraction as a [Rational]. [Rational.make] leaves a pair in lowest terms as it is,
 * so no proof has to be carried over.
 *)
(* Rational.Fast.convert.into.rational *)
(* [Fast -> Rational] *)
Definition rational := fun (x : Fast) .
  Rational.make
    (Bin.Signed.convert.into.integer (numerator x)) (Nat.Fast.convert.into.nat (denominator x)).

Module bin. (* Rational.Fast.convert.into.bin *)

(* The numerator, when the denominator is one. *)
(* Rational.Fast.convert.into.bin.signed *)
(* [Fast -> Option Bin.Signed] *)
Definition signed := fun (x : Fast) .
  match denominator x with
  | Nat.Fast.Unity        => Some (numerator x)
  | Nat.Fast.AppendZero _ => None
  | Nat.Fast.AppendOne _  => None
  end.

End bin. (* Rational.Fast.convert.into.bin *)

(* The value as a decimal literal, when it is one. The denominator [d] divides ten to the
 * number [k] of its bits exactly when its prime factors are two and five, and the value is
 * then [n * (10^k / d)] over [10^k]: the digits after the point are those of [10^k] plus the
 * remainder with the leading one dropped, so that their leading zeros stay, and their
 * trailing zeros are dropped.
 *)
(* Rational.Fast.convert.into.numeral *)
(* [Fast -> Option Literal.Fractional] *)
Definition numeral := fun (x : Fast) .
  let power
    := (fix tens (b : Nat.Fast) : Nat.Fast :=
          match b with
          | Nat.Fast.Unity         => 1010%nat_fast
          | Nat.Fast.AppendZero b' => (1010 * tens b')%nat_fast
          | Nat.Fast.AppendOne b'  => (1010 * tens b')%nat_fast
          end) (denominator x)
  in
  let strip
    := fix strip (u : Literal.DEC.Unsigned) : Literal.DEC.Unsigned :=
         match u with
         | Literal.DEC.Unsigned.End      => Literal.DEC.Unsigned.End
         | Literal.DEC.Unsigned.Zero u'  =>
             match strip u' with
             | Literal.DEC.Unsigned.End => Literal.DEC.Unsigned.End
             | v                        => Literal.DEC.Unsigned.Zero v
             end
         | Literal.DEC.Unsigned.One u'   => Literal.DEC.Unsigned.One (strip u')
         | Literal.DEC.Unsigned.Two u'   => Literal.DEC.Unsigned.Two (strip u')
         | Literal.DEC.Unsigned.Three u' => Literal.DEC.Unsigned.Three (strip u')
         | Literal.DEC.Unsigned.Four u'  => Literal.DEC.Unsigned.Four (strip u')
         | Literal.DEC.Unsigned.Five u'  => Literal.DEC.Unsigned.Five (strip u')
         | Literal.DEC.Unsigned.Six u'   => Literal.DEC.Unsigned.Six (strip u')
         | Literal.DEC.Unsigned.Seven u' => Literal.DEC.Unsigned.Seven (strip u')
         | Literal.DEC.Unsigned.Eight u' => Literal.DEC.Unsigned.Eight (strip u')
         | Literal.DEC.Unsigned.Nine u'  => Literal.DEC.Unsigned.Nine (strip u')
         end
  in
  match (Nat0.Fast.Positive power %. denominator x)%nat0_fast with
  | Nat0.Fast.Positive _ => None
  | Nat0.Fast.Zero       =>
      let scaled
        := (Bin.Signed.abs (numerator x) * (Nat0.Fast.Positive power /. denominator x))%nat0_fast
      in
      let integer := Nat0.Fast.convert.into.dec (scaled /. power)%nat0_fast in
      let fraction
        := match Nat0.Fast.convert.into.dec (Nat0.Fast.Positive power + scaled %. power)%nat0_fast
           with
           | Literal.DEC.Unsigned.One u => strip u
           | _                          => Literal.DEC.Unsigned.End
           end
      in
      let sign
        := match numerator x with
           | Bin.Signed.Negative _ => Literal.DEC.Signed.Negative integer
           | Bin.Signed.Zero       => Literal.DEC.Signed.Positive integer
           | Bin.Signed.Positive _ => Literal.DEC.Signed.Positive integer
           end
      in
      Some (Literal.Fractional.DEC (Literal.DEC.Fractional.Point sign fraction))
  end.

End into. (* Rational.Fast.convert.into *)

Module from. (* Rational.Fast.convert.from *)

Module bin. (* Rational.Fast.convert.from.bin *)

(* Rational.Fast.convert.from.bin.signed *)
(* [Bin.Signed -> Fast] *)
Definition signed := fun (n : Bin.Signed) . make n Nat.Fast.Unity.

End bin. (* Rational.Fast.convert.from.bin *)

(* [m] times ten to the [e], exactly: a positive [e] scales the numerator, a negative one the
 * denominator.
 *)
(* Rational.Fast.convert.from.scientific *)
(* [Bin.Signed -> Bin.Signed -> Fast] *)
Definition scientific := fun (m : Bin.Signed) (e : Bin.Signed) .
  match e with
  | Bin.Signed.Negative p => make m (1010 ^ p)%nat_fast
  | Bin.Signed.Zero       => convert.from.bin.signed m
  | Bin.Signed.Positive p =>
      convert.from.bin.signed (m * Bin.Signed.Positive (1010 ^ p)%nat_fast)%b
  end.

(* A decimal literal read exactly; hexadecimal is refused. The digits after the point divide
 * by ten to their number, which is [convert.from.dec 1 f - convert.from.dec 0 f] for the
 * digits [f], and an exponent multiplies by [convert.from.scientific 1 e].
 *)
(* Rational.Fast.convert.from.numeral *)
(* [Literal.Fractional -> Option Fast] *)
Definition numeral := fun (l : Literal.Fractional) .
  let magnitude := fun (u : Literal.DEC.Unsigned) (f : Literal.DEC.Unsigned) .
    Bin.Signed.convert.from.nat0.fast
      (Nat0.Fast.convert.from.dec (Nat0.Fast.convert.from.dec Nat0.Fast.Zero u) f)
  in
  let signed := fun (s : Literal.DEC.Signed) (f : Literal.DEC.Unsigned) .
    match s with
    | Literal.DEC.Signed.Positive u => magnitude u f
    | Literal.DEC.Signed.Negative u => Bin.Signed.negate (magnitude u f)
    end
  in
  let scale := fun (f : Literal.DEC.Unsigned) .
    match Nat0.Fast.sub.saturating
            (Nat0.Fast.convert.from.dec (Nat0.Fast.Positive Nat.Fast.Unity) f)
            (Nat0.Fast.convert.from.dec Nat0.Fast.Zero f) with
    | Nat0.Fast.Zero       => Nat.Fast.Unity
    | Nat0.Fast.Positive q => q
    end
  in
  match l with
  | Literal.Fractional.DEC (Literal.DEC.Fractional.Point s f) => Some (make (signed s f) (scale f))
  | Literal.Fractional.DEC (Literal.DEC.Fractional.PointExponent s f e) =>
      Some
        (mul (make (signed s f) (scale f))
          (scientific (Bin.Signed.Positive Nat.Fast.Unity) (signed e Literal.DEC.Unsigned.End)))
  | Literal.Fractional.HEX _ => None
  end.

End from. (* Rational.Fast.convert.from *)

End convert. (* Rational.Fast.convert *)

(* The laws state this type against [Rational] through [convert.into.rational]. *)
Module conversion. (* Rational.Fast.conversion *)

(* Rational.Fast.conversion.numerator *)
Theorem numerator
  : forall (x : Fast),
      Bin.Signed.convert.into.integer (numerator x)
      = Rational.numerator (convert.into.rational x).
Proof.
  intro x.
  match &x with | n d p end.
  simpl convert.into.rational in |- *.
  simpl Fast.numerator, Fast.denominator in |- *.
  modus aequans (Assert.specification _), &p |- truth.
  leibniz (Nat0.Fast.conversion.coprime (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
          (Bin.Signed.conversion.magnitude &n) in &truth.
  simpl Nat0.Fast.convert.into.nat0 in &truth.
  modus aequans (Nat0.coprimality.reflection _ _), &truth |- coprime.
  simpl Nat0.Coprime in &coprime.
  leibniz (Nat0.gcd.nat.specification
            (Nat.Fast.convert.into.nat &d) (Integer.abs (Bin.Signed.convert.into.integer &n)))
          in &coprime.
  let proof lowest := Nat0.positive.injectivity &coprime.
  let proof retraction
    := Rational.making.retraction
         (Rational.introduction
           (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &d) &lowest).
  simpl Rational.numerator, Rational.denominator in &retraction.
  leibniz &retraction in |- *.
  simpl Rational.numerator in |- *.
  quod idem est.
Qed.

(* Rational.Fast.conversion.denominator *)
Theorem denominator
  : forall (x : Fast),
      Nat.Fast.convert.into.nat (denominator x)
      = Rational.denominator (convert.into.rational x).
Proof.
  intro x.
  match &x with | n d p end.
  simpl convert.into.rational in |- *.
  simpl Fast.numerator, Fast.denominator in |- *.
  modus aequans (Assert.specification _), &p |- truth.
  leibniz (Nat0.Fast.conversion.coprime (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
          (Bin.Signed.conversion.magnitude &n) in &truth.
  simpl Nat0.Fast.convert.into.nat0 in &truth.
  modus aequans (Nat0.coprimality.reflection _ _), &truth |- coprime.
  simpl Nat0.Coprime in &coprime.
  leibniz (Nat0.gcd.nat.specification
            (Nat.Fast.convert.into.nat &d) (Integer.abs (Bin.Signed.convert.into.integer &n)))
          in &coprime.
  let proof lowest := Nat0.positive.injectivity &coprime.
  let proof retraction
    := Rational.making.retraction
         (Rational.introduction
           (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &d) &lowest).
  simpl Rational.numerator, Rational.denominator in &retraction.
  leibniz &retraction in |- *.
  simpl Rational.denominator in |- *.
  quod idem est.
Qed.

(* Rational.Fast.conversion.injectivity *)
Theorem injectivity
  : forall {x : Fast} {y : Fast}, convert.into.rational x = convert.into.rational y -> x = y.
Proof.
  intros x y e.
  congru Rational.numerator, &e |- en.
  congru Rational.denominator, &e |- ed.
  leibniz <- (conversion.numerator &x), <- (conversion.numerator &y) in &en.
  leibniz <- (conversion.denominator &x), <- (conversion.denominator &y) in &ed.
  let proof sn := Bin.Signed.conversion.injectivity &en.
  let proof sd := Nat.Fast.conversion.injectivity &ed.
  match &x with | n1 d1 p1 end.
  match &y with | n2 d2 p2 end.
  simpl Fast.numerator in &sn.
  simpl Fast.denominator in &sd.
  match &sn with end.
  match &sd with end.
  leibniz (Assert.uniqueness _ &p1 &p2) in |- *.
  quod idem est.
Qed.

(* Rational.Fast.conversion.making *)
Theorem making
  : forall (n : Bin.Signed) (d : Nat.Fast),
      convert.into.rational (make n d)
      = Rational.make (Bin.Signed.convert.into.integer n) (Nat.Fast.convert.into.nat d).
Proof.
  intros n d.
  (* [make] matches on the greatest common divisor and on the quotient with each equation
   * kept for the proof, so the case split is over a variable standing for each.
   *)
  lemma outer
    : forall (c : Nat0.Fast)
        (eg : Nat0.Fast.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d) = c),
        convert.into.rational
          (match c as c'
             return Nat0.Fast.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d) = c' -> Fast
           with
           | Nat0.Fast.Zero       =>
               fun (_ : Nat0.Fast.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)
                        = Nat0.Fast.Zero) .
                 Zero
           | Nat0.Fast.Positive g =>
               fun (eg' : Nat0.Fast.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)
                          = Nat0.Fast.Positive g) .
                 match (Nat0.Fast.Positive &d /. g)%nat0_fast as c'
                   return (Nat0.Fast.Positive &d /. g)%nat0_fast = c' -> Fast
                 with
                 | Nat0.Fast.Zero        =>
                     fun (_ : (Nat0.Fast.Positive &d /. g)%nat0_fast = Nat0.Fast.Zero) . Zero
                 | Nat0.Fast.Positive d' =>
                     fun (ed : (Nat0.Fast.Positive &d /. g)%nat0_fast = Nat0.Fast.Positive d') .
                       Rational.Fast.introduction (&n /. g)%b d'
                         (match Nat0.Fast.coprime
                                  (Bin.Signed.abs (&n /. g)%b) (Nat0.Fast.Positive d')
                            as b return Assert b -> Assert b
                          with
                          | true  => fun (_ : Assert true) . I
                          | false => fun (p : Assert false) . p
                          end (Rational.Fast.making.irreducibility &n &d g d' eg' ed))
                 end (Identity.reflexivity (Nat0.Fast.Positive &d /. g)%nat0_fast)
           end eg)
        = Rational.make (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &d).
  {
  intro c.
  match &c with | | g end; intro eg.
  - congru Nat0.Fast.convert.into.nat0, &eg |- cg.
    leibniz (Nat0.Fast.conversion.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
            (Bin.Signed.conversion.magnitude &n) in &cg.
    simpl Nat0.Fast.convert.into.nat0 in &cg.
    leibniz (Nat0.gcd.nat.specification
              (Nat.Fast.convert.into.nat &d) (Integer.abs (Bin.Signed.convert.into.integer &n)))
            in &cg.
    ex &cg quodlibet.
  - congru Nat0.Fast.convert.into.nat0, &eg |- cg.
    leibniz (Nat0.Fast.conversion.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
            (Bin.Signed.conversion.magnitude &n) in &cg.
    simpl Nat0.Fast.convert.into.nat0 in &cg.
    let proof below
      := Nat0.gcd.right.divisibility
           (Integer.abs (Bin.Signed.convert.into.integer &n))
           (Nat0.Positive (Nat.Fast.convert.into.nat &d)).
    leibniz &cg in &below.
    let proof above
      := Nat0.gcd.left.divisibility
           (Integer.abs (Bin.Signed.convert.into.integer &n))
           (Nat0.Positive (Nat.Fast.convert.into.nat &d)).
    leibniz &cg in &above.
    lemma inner
      : forall (c : Nat0.Fast) (ed : (Nat0.Fast.Positive &d /. &g)%nat0_fast = c),
          convert.into.rational
            (match c as c'
               return (Nat0.Fast.Positive &d /. &g)%nat0_fast = c' -> Fast
             with
             | Nat0.Fast.Zero        =>
                 fun (_ : (Nat0.Fast.Positive &d /. &g)%nat0_fast = Nat0.Fast.Zero) . Zero
             | Nat0.Fast.Positive d' =>
                 fun (ed' : (Nat0.Fast.Positive &d /. &g)%nat0_fast = Nat0.Fast.Positive d') .
                   Rational.Fast.introduction (&n /. &g)%b d'
                     (match Nat0.Fast.coprime
                              (Bin.Signed.abs (&n /. &g)%b) (Nat0.Fast.Positive d')
                        as b return Assert b -> Assert b
                      with
                      | true  => fun (_ : Assert true) . I
                      | false => fun (p : Assert false) . p
                      end (Rational.Fast.making.irreducibility &n &d &g d' &eg ed'))
             end ed)
          = Rational.make (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &d).
    {
    intro c.
    match &c with | | d' end; intro ed.
    + congru Nat0.Fast.convert.into.nat0, &ed |- cd.
      leibniz (Nat0.Fast.conversion.division (Nat0.Fast.Positive &d) &g) in &cd.
      simpl Nat0.Fast.convert.into.nat0 in &cd.
      let proof f
        := Nat0.division.nat.quotient.positivity
             (Nat.Fast.convert.into.nat &d) (Nat.Fast.convert.into.nat &g) &below &cd.
      ex &f quodlibet.
    + congru Nat0.Fast.convert.into.nat0, &ed |- cd.
      leibniz (Nat0.Fast.conversion.division (Nat0.Fast.Positive &d) &g) in &cd.
      simpl Nat0.Fast.convert.into.nat0 in &cd.
      simpl convert.into.rational in |- *.
      simpl Fast.numerator, Fast.denominator in |- *.
      leibniz (Bin.Signed.conversion.division &n &g) in |- *.
      let proof whole
        := Nat0.division.exactness
             (Nat0.Positive (Nat.Fast.convert.into.nat &d)) (Nat.Fast.convert.into.nat &g)
             &below.
      leibniz &cd in &whole.
      simpl Nat0.mul in &whole.
      let proof product := Nat0.positive.injectivity &whole.
      leibniz (Nat.multiplication.commutativity
                (Nat.Fast.convert.into.nat &d') (Nat.Fast.convert.into.nat &g)) in &product.
      let proof part
        := Integer.division.exactness
             (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &g) &above.
      leibniz (Integer.multiplication.commutativity
                (Bin.Signed.convert.into.integer &n /. Nat.Fast.convert.into.nat &g)%z
                (Integer.Positive (Nat.Fast.convert.into.nat &g))) in &part.
      let proof scaling
        := Rational.making.invariance
             (Bin.Signed.convert.into.integer &n /. Nat.Fast.convert.into.nat &g)%z
             (Nat.Fast.convert.into.nat &d')
             (Nat.Fast.convert.into.nat &g).
      leibniz &part, &product in &scaling.
      ipso (symm &scaling).
    }
    ipso (&inner _ (Identity.reflexivity _)).
  }
  ipso (&outer _ (Identity.reflexivity _)).
Qed.

(* Rational.Fast.conversion.embedding *)
Theorem embedding
  : forall (n : Bin.Signed),
      convert.into.rational (convert.from.bin.signed n)
      = Rational.convert.from.integer (Bin.Signed.convert.into.integer n).
Proof.
  intro n.
  simpl convert.from.bin.signed, Rational.convert.from.integer in |- *.
  ipso (conversion.making &n Nat.Fast.Unity).
Qed.

(* Rational.Fast.conversion.zero *)
Theorem zero : convert.into.rational Zero = Rational.Zero.
Proof.
  ipso (Rational.making.retraction Rational.Zero).
Qed.

(* Rational.Fast.conversion.one *)
Theorem one : convert.into.rational One = Rational.One.
Proof.
  ipso (Rational.making.retraction Rational.One).
Qed.

(* Rational.Fast.conversion.negation *)
Theorem negation
  : forall (x : Fast),
      convert.into.rational (negate x) = Rational.negate (convert.into.rational x).
Proof.
  intro x.
  simpl negate in |- *.
  leibniz (conversion.making (Bin.Signed.negate (Fast.numerator &x)) (Fast.denominator &x)),
          (Bin.Signed.conversion.negation (Fast.numerator &x)) in |- *.
  simpl convert.into.rational in |- *.
  leibniz (Rational.making.negation.homomorphism
            (Bin.Signed.convert.into.integer (Fast.numerator &x))
            (Nat.Fast.convert.into.nat (Fast.denominator &x))) in |- *.
  quod idem est.
Qed.

(* Rational.Fast.conversion.addition *)
Theorem addition
  : forall (x : Fast) (y : Fast),
      convert.into.rational (add x y)
      = Rational.add (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl add in |- *.
  leibniz (conversion.making
            (Fast.numerator &x * Bin.Signed.Positive (Fast.denominator &y)
              + Fast.numerator &y * Bin.Signed.Positive (Fast.denominator &x))%b
            (Nat.Fast.mul (Fast.denominator &x) (Fast.denominator &y))),
          (Bin.Signed.conversion.addition
            (Fast.numerator &x * Bin.Signed.Positive (Fast.denominator &y))%b
            (Fast.numerator &y * Bin.Signed.Positive (Fast.denominator &x))%b),
          (Bin.Signed.conversion.multiplication
            (Fast.numerator &x) (Bin.Signed.Positive (Fast.denominator &y))),
          (Bin.Signed.conversion.multiplication
            (Fast.numerator &y) (Bin.Signed.Positive (Fast.denominator &x))),
          (Nat.Fast.conversion.multiplication (Fast.denominator &x) (Fast.denominator &y))
          in |- *.
  simpl convert.into.rational in |- *.
  leibniz (Rational.making.addition.homomorphism
            (Bin.Signed.convert.into.integer (Fast.numerator &x))
            (Nat.Fast.convert.into.nat (Fast.denominator &x))
            (Bin.Signed.convert.into.integer (Fast.numerator &y))
            (Nat.Fast.convert.into.nat (Fast.denominator &y))) in |- *.
  (* A positive [Bin.Signed] converts to the positive [Integer] of its magnitude by
   * computation, which [quod idem est] does not do.
   *)
  ipso (Identity.reflexivity _).
Qed.

(* Rational.Fast.conversion.subtraction *)
Theorem subtraction
  : forall (x : Fast) (y : Fast),
      convert.into.rational (sub x y)
      = Rational.sub (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl sub, Rational.sub in |- *.
  leibniz (conversion.addition &x (negate &y)), (conversion.negation &y) in |- *.
  quod idem est.
Qed.

(* Rational.Fast.conversion.multiplication *)
Theorem multiplication
  : forall (x : Fast) (y : Fast),
      convert.into.rational (mul x y)
      = Rational.mul (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl mul in |- *.
  leibniz (conversion.making
            (Fast.numerator &x * Fast.numerator &y)%b
            (Nat.Fast.mul (Fast.denominator &x) (Fast.denominator &y))),
          (Bin.Signed.conversion.multiplication (Fast.numerator &x) (Fast.numerator &y)),
          (Nat.Fast.conversion.multiplication (Fast.denominator &x) (Fast.denominator &y))
          in |- *.
  simpl convert.into.rational in |- *.
  leibniz (Rational.making.multiplication.homomorphism
            (Bin.Signed.convert.into.integer (Fast.numerator &x))
            (Nat.Fast.convert.into.nat (Fast.denominator &x))
            (Bin.Signed.convert.into.integer (Fast.numerator &y))
            (Nat.Fast.convert.into.nat (Fast.denominator &y))) in |- *.
  quod idem est.
Qed.

(* Rational.Fast.conversion.inverse *)
Theorem inverse
  : forall (x : Fast),
      Option.map convert.into.rational (inverse x) = Rational.inverse (convert.into.rational x).
Proof.
  intro x.
  simpl Rational.inverse in |- *.
  leibniz <- (conversion.numerator &x), <- (conversion.denominator &x) in |- *.
  simpl inverse in |- *.
  match (Fast.numerator &x) with | p | | p end; simpl Bin.Signed.convert.into.integer in |- *.
  - simpl Option.map in |- *.
    leibniz (conversion.making (Bin.Signed.Negative (Fast.denominator &x)) &p) in |- *.
    ipso (Identity.reflexivity _).
  - simpl Option.map in |- *.
    quod idem est.
  - simpl Option.map in |- *.
    leibniz (conversion.making (Bin.Signed.Positive (Fast.denominator &x)) &p) in |- *.
    ipso (Identity.reflexivity _).
Qed.

(* Rational.Fast.conversion.comparison *)
Theorem comparison
  : forall (x : Fast) (y : Fast),
      compare x y = Rational.compare (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl compare, Rational.compare in |- *.
  leibniz <- (conversion.numerator &x), <- (conversion.numerator &y),
          <- (conversion.denominator &x), <- (conversion.denominator &y) in |- *.
  leibniz (Bin.Signed.conversion.comparison
            (Fast.numerator &x * Bin.Signed.Positive (Fast.denominator &y))%b
            (Fast.numerator &y * Bin.Signed.Positive (Fast.denominator &x))%b),
          (Bin.Signed.conversion.multiplication
            (Fast.numerator &x) (Bin.Signed.Positive (Fast.denominator &y))),
          (Bin.Signed.conversion.multiplication
            (Fast.numerator &y) (Bin.Signed.Positive (Fast.denominator &x))) in |- *.
  ipso (Identity.reflexivity _).
Qed.

Module comparison. (* Rational.Fast.conversion.comparison *)

(* Rational.Fast.conversion.comparison.equality *)
Theorem equality
  : forall (x : Fast) (y : Fast),
      equal_to x y
      = Rational.equal_to (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl Ordered.equal_to in |- *.
  leibniz (conversion.comparison &x &y) in |- *.
  quod idem est.
Qed.

End comparison. (* Rational.Fast.conversion.comparison *)

(* Rational.Fast.conversion.minimum *)
Theorem minimum
  : forall (x : Fast) (y : Fast),
      convert.into.rational (min x y)
      = Rational.min (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl Ordered.min in |- *.
  leibniz (conversion.comparison &x &y) in |- *.
  match (Rational.compare (convert.into.rational &x) (convert.into.rational &y)) with | | | end;
    quod idem est.
Qed.

(* Rational.Fast.conversion.maximum *)
Theorem maximum
  : forall (x : Fast) (y : Fast),
      convert.into.rational (max x y)
      = Rational.max (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl Ordered.max in |- *.
  leibniz (conversion.comparison &x &y) in |- *.
  match (Rational.compare (convert.into.rational &x) (convert.into.rational &y)) with | | | end;
    quod idem est.
Qed.

(* Rational.Fast.conversion.order *)
Theorem order
  : forall (x : Fast) (y : Fast),
      LessThan x y <-> Rational.LessThan (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl LessThan, Rational.LessThan in |- *.
  leibniz <- (conversion.numerator &x), <- (conversion.numerator &y),
          <- (conversion.denominator &x), <- (conversion.denominator &y) in |- *.
  let proof b
    := Bin.Signed.conversion.order
         (Fast.numerator &x * Bin.Signed.Positive (Fast.denominator &y))%b
         (Fast.numerator &y * Bin.Signed.Positive (Fast.denominator &x))%b.
  leibniz (Bin.Signed.conversion.multiplication
            (Fast.numerator &x) (Bin.Signed.Positive (Fast.denominator &y))),
          (Bin.Signed.conversion.multiplication
            (Fast.numerator &y) (Bin.Signed.Positive (Fast.denominator &x))) in &b.
  ipso &b.
Qed.

Module reflexive. (* Rational.Fast.conversion.reflexive *)

(* Rational.Fast.conversion.reflexive.order *)
Theorem order
  : forall (x : Fast) (y : Fast),
      LessThanOrEqualTo x y
      <-> Rational.LessThanOrEqualTo (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  simpl LessThanOrEqualTo, Rational.LessThanOrEqualTo in |- *.
  divide et impera.
  -
    intro h.
    match &h with | e | l end.
    + ipso (disjoin (congru convert.into.rational, &e), _).
    + ipso (disjoin _, (modus aequans (conversion.order &x &y), &l)).
  -
    intro h.
    match &h with | e | l end.
    + ipso (disjoin (conversion.injectivity &e), _).
    + ipso (disjoin _, (modus aequans (conversion.order &x &y), &l)).
Qed.

End reflexive. (* Rational.Fast.conversion.reflexive *)

(* The laws [mutatis mutandis] reads: from here on a statement of this type is moved into
 * [Rational] and proved by [Rational]'s laws.
 *)
#[global] Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Rational.Fast.convert.into.rational), constr:(@Rational.Fast.conversion.injectivity))
    :: known ().

#[global] Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Rational.Fast.conversion.numerator)
    :: constr:(@Rational.Fast.conversion.denominator)
    :: constr:(@Rational.Fast.conversion.making)
    :: constr:(@Rational.Fast.conversion.embedding)
    :: constr:(@Rational.Fast.conversion.zero)
    :: constr:(@Rational.Fast.conversion.one)
    :: constr:(@Rational.Fast.conversion.negation)
    :: constr:(@Rational.Fast.conversion.addition)
    :: constr:(@Rational.Fast.conversion.subtraction)
    :: constr:(@Rational.Fast.conversion.multiplication)
    :: constr:(@Rational.Fast.conversion.inverse)
    :: constr:(@Rational.Fast.conversion.comparison)
    :: constr:(@Rational.Fast.conversion.comparison.equality)
    :: constr:(@Rational.Fast.conversion.minimum)
    :: constr:(@Rational.Fast.conversion.maximum)
    :: constr:(@Rational.Fast.conversion.order)
    :: constr:(@Rational.Fast.conversion.reflexive.order)
    :: known ().

End conversion. (* Rational.Fast.conversion *)

Local Open Scope principia_rational_fast_scope.

(* The laws below are the fields of this type's instances, each moved into [Rational] by
 * [mutatis mutandis] and proved there.
 *)

Module addition. (* Rational.Fast.addition *)

(* Rational.Fast.addition.associativity *)
Theorem associativity
  : forall (x : Fast) (y : Fast) (z : Fast), (x + y) + z = x + (y + z).
Proof.
  intros x y z.
  mutatis mutandis in |- *.
  ipso (Rational.addition.associativity _ _ _).
Qed.

(* Rational.Fast.addition.commutativity *)
Theorem commutativity
  : forall (x : Fast) (y : Fast), x + y = y + x.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Rational.addition.commutativity _ _).
Qed.

(* Rational.Fast.addition.identity *)
Theorem identity
  : forall (x : Fast), (Zero + x = x) /\ (x + Zero = x).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Rational.addition.left.identity _).
  - mutatis mutandis in |- *.
    ipso (Rational.addition.right.identity _).
Qed.

(* Rational.Fast.addition.inverse *)
Theorem inverse
  : forall (x : Fast), ((- x) + x = Zero) /\ (x + (- x) = Zero).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Rational.addition.left.inverse _).
  - mutatis mutandis in |- *.
    ipso (Rational.addition.right.inverse _).
Qed.

End addition. (* Rational.Fast.addition *)

Module multiplication. (* Rational.Fast.multiplication *)

(* Rational.Fast.multiplication.associativity *)
Theorem associativity
  : forall (x : Fast) (y : Fast) (z : Fast), (x * y) * z = x * (y * z).
Proof.
  intros x y z.
  mutatis mutandis in |- *.
  ipso (Rational.multiplication.associativity _ _ _).
Qed.

(* Rational.Fast.multiplication.commutativity *)
Theorem commutativity
  : forall (x : Fast) (y : Fast), x * y = y * x.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Rational.multiplication.commutativity _ _).
Qed.

(* Rational.Fast.multiplication.identity *)
Theorem identity
  : forall (x : Fast), (One * x = x) /\ (x * One = x).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Rational.multiplication.left.identity _).
  - mutatis mutandis in |- *.
    ipso (Rational.multiplication.right.identity _).
Qed.

Module distributivity. (* Rational.Fast.multiplication.distributivity *)

Module over. (* Rational.Fast.multiplication.distributivity.over *)

(* Rational.Fast.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Fast) (y : Fast) (z : Fast),
      (x * (y + z) = (x * y) + (x * z)) /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Rational.multiplication.left.distributivity.over.addition _ _ _).
  - mutatis mutandis in |- *.
    ipso (Rational.multiplication.right.distributivity.over.addition _ _ _).
Qed.

End over. (* Rational.Fast.multiplication.distributivity.over *)

End distributivity. (* Rational.Fast.multiplication.distributivity *)

End multiplication. (* Rational.Fast.multiplication *)

Module order. (* Rational.Fast.order *)

Module strict. (* Rational.Fast.order.strict *)

(* Rational.Fast.order.strict.transitivity *)
Theorem transitivity
  : forall (x : Fast) (y : Fast) (z : Fast), x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  mutatis mutandis in &h1, &h2 |- *.
  ipso (Rational.order.strict.transitivity _ _ _ &h1 &h2).
Qed.

End strict. (* Rational.Fast.order.strict *)

End order. (* Rational.Fast.order *)

Module comparison. (* Rational.Fast.comparison *)

(* Rational.Fast.comparison.specification *)
Theorem specification
  : forall (x : Fast) (y : Fast),
      (compare x y = Comparison.Less <-> x < y) /\ (compare x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.
  let proof s
    := Rational.comparison.specification (convert.into.rational &x) (convert.into.rational &y).
  match &s with | strict equality end.
  divide et impera.
  - divide et impera.
    + intro c.
      mutatis mutandis in &c |- *.
      ipso (modus aequans &strict, &c).
    + intro h.
      mutatis mutandis in &h |- *.
      ipso (modus aequans &strict, &h).
  - divide et impera.
    + intro c.
      mutatis mutandis in &c |- *.
      ipso (modus aequans &equality, &c).
    + intro e.
      mutatis mutandis in &e |- *.
      ipso (modus aequans &equality, &e).
Qed.

(* Rational.Fast.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : Fast) (y : Fast), compare x y = Comparison.transpose (compare y x).
Proof.
  intros x y.
  leibniz (conversion.comparison &x &y), (conversion.comparison &y &x) in |- *.
  ipso (Rational.comparison.antisymmetry _ _).
Qed.

End comparison. (* Rational.Fast.comparison *)

Local Close Scope principia_rational_fast_scope.

End Fast. (* Rational.Fast *)

Abbreviation Fast := Fast.T.

End Rational. (* Rational *)

Abbreviation Rational := Rational.T.

Export (notations) Rational.

(* An [Integer] stands wherever a [Rational] is expected, and through it a
 * [Nat] or a [Nat0]; the conversion is printed where it happened.
 *)
Coercion Rational.convert.from.integer : Integer >-> Rational.
Add Printing Coercion Rational.convert.from.integer.

Instance Rational_ordered
  : Ordered Rational.compare (<)%q :=
  {| Ordered.transitivity  := Rational.order.strict.transitivity
   ; Ordered.specification := Rational.comparison.specification
   ; Ordered.antisymmetry  := Rational.comparison.antisymmetry |}.

Instance Rational_add_monoid : Monoid Rational.add Rational.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Rational.addition.associativity |}
   ; Monoid.identity := Rational.addition.identity |}.

Instance Rational_add_commutative : Commutative Rational.add :=
  {| Commutative.commutativity := Rational.addition.commutativity |}.

Instance Rational_mul_monoid : Monoid Rational.mul Rational.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Rational.multiplication.associativity |}
   ; Monoid.identity := Rational.multiplication.identity |}.

Instance Rational_mul_commutative : Commutative Rational.mul :=
  {| Commutative.commutativity := Rational.multiplication.commutativity |}.

Instance Rational_add_group
  : Group Rational.add Rational.Zero Rational.negate :=
  {| Group.monoid  := Rational_add_monoid
   ; Group.inverse := Rational.addition.inverse |}.

Instance Rational_add_abelian_group
  : Group.Abelian Rational.add Rational.Zero Rational.negate :=
  {| Group.Abelian.group       := Rational_add_group
   ; Group.Abelian.commutative := Rational_add_commutative |}.

Instance Rational_ring
  : Ring Rational.add Rational.Zero Rational.negate
      Rational.mul Rational.One :=
  {| Ring.abelian_group  := Rational_add_abelian_group
   ; Ring.monoid         := Rational_mul_monoid
   ; Ring.distributivity :=
      Rational.multiplication.distributivity.over.addition |}.

Export (notations) Rational.Fast.

(* A value is written as a decimal literal under its key, [1.5%q_fast], [(-0.25)%q_fast] or
 * [15e-1%q_fast], in decimal digits; a closed value prints back so when it is a decimal.
 *)
Number Notation Rational.Fast.T Rational.Fast.convert.from.numeral
  Rational.Fast.convert.into.numeral
  : principia_rational_fast_scope.

Instance Rational_Fast_ordered
  : Ordered Rational.Fast.compare (<)%q_fast :=
  {| Ordered.transitivity  := Rational.Fast.order.strict.transitivity
   ; Ordered.specification := Rational.Fast.comparison.specification
   ; Ordered.antisymmetry  := Rational.Fast.comparison.antisymmetry |}.

Instance Rational_Fast_add_monoid : Monoid Rational.Fast.add Rational.Fast.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Rational.Fast.addition.associativity |}
   ; Monoid.identity := Rational.Fast.addition.identity |}.

Instance Rational_Fast_add_commutative : Commutative Rational.Fast.add :=
  {| Commutative.commutativity := Rational.Fast.addition.commutativity |}.

Instance Rational_Fast_mul_monoid : Monoid Rational.Fast.mul Rational.Fast.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Rational.Fast.multiplication.associativity |}
   ; Monoid.identity := Rational.Fast.multiplication.identity |}.

Instance Rational_Fast_mul_commutative : Commutative Rational.Fast.mul :=
  {| Commutative.commutativity := Rational.Fast.multiplication.commutativity |}.

Instance Rational_Fast_add_group
  : Group Rational.Fast.add Rational.Fast.Zero Rational.Fast.negate :=
  {| Group.monoid  := Rational_Fast_add_monoid
   ; Group.inverse := Rational.Fast.addition.inverse |}.

Instance Rational_Fast_add_abelian_group
  : Group.Abelian Rational.Fast.add Rational.Fast.Zero Rational.Fast.negate :=
  {| Group.Abelian.group       := Rational_Fast_add_group
   ; Group.Abelian.commutative := Rational_Fast_add_commutative |}.

Instance Rational_Fast_ring
  : Ring Rational.Fast.add Rational.Fast.Zero Rational.Fast.negate
      Rational.Fast.mul Rational.Fast.One :=
  {| Ring.abelian_group  := Rational_Fast_add_abelian_group
   ; Ring.monoid         := Rational_Fast_mul_monoid
   ; Ring.distributivity :=
      Rational.Fast.multiplication.distributivity.over.addition |}.
