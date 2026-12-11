(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Field.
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
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Rational. (* Rational *)

(* A fraction in lowest terms, an [Integer] over a [Nat]: the denominator is
 * never zero by its type, and the two share no factor by the equation the
 * constructor demands. There is no unreduced inhabitant, so a law may speak of
 * every value and not only of what [make] returned.
 *)
(* Rational.T *)
Inductive T : \Universe :=
  | introduction
      : \forall (n : Integer) (d : Nat),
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
  let denominator := Nat0.divide.nat.exact d g (Nat0.Law.gcd.nat.right.divisibility n' d)
  in
  Rational.introduction numerator denominator (Integer.Law.division.exhaustiveness n d).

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
    (Nat0.Law.gcd.nat.zero
      (Integer.abs Integer.Zero)
      (Nat.One)
      ((refl Nat0.Zero)
        : (Integer.abs Integer.Zero %. Nat.One)%n0 = Nat0.Zero)).

(* Rational.One *)
(* [Rational] *)
Definition One :=
  Rational.introduction Nat.One Nat.One
    (Nat0.Law.gcd.nat.zero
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

(* [inverse] made total, for [Field]: [Zero], which has no inverse, is sent
 * to [Zero].
 *)
(* Rational.reciprocal *)
(* [Rational -> Rational] *)
Definition reciprocal := fun (x : Rational) .
  match inverse x with
  | Some y => y
  | None   => Zero
  end.

(* Rational.LessThan *)
(* [Rational -> Rational -> \Prop] *)
Definition LessThan := fun (x : Rational) (y : Rational) .
  (numerator x * denominator y
    < numerator y * denominator x)%z.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_rational_scope.

(* Rational.LessThanOrEqualTo *)
(* [Rational -> Rational -> \Prop] *)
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

(* Rational.equal_to *)
(* [Rational -> Rational -> Bool] *)
Definition equal_to := fun (x : Rational) (y : Rational) .
  ((numerator x * denominator y)%z == (numerator y * denominator x)%z).

Module hash. (* Rational.hash *)

(* [x] read into a hasher: its numerator, then its denominator. A value is
 * in lowest terms, so equal values give the same bits.
 *)
(* Rational.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Rational -> S -> S] *)
Definition absorb := fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : Rational) (s : S) .
  Nat.hash.absorb (denominator x) (Integer.hash.absorb (numerator x) s).

End hash. (* Rational.hash *)

(* Rational.less_than *)
(* [Rational -> Rational -> Bool] *)
Definition less_than := fun (x : Rational) (y : Rational) .
  ((numerator x * denominator y)%z \less_than (numerator y * denominator x)%z).

(* [negate z] below zero, [z] otherwise. *)
(* Rational.abs *)
(* [Rational -> Rational] *)
Definition abs := fun (z : Rational) .
  match less_than z Zero with
  | true  => negate z
  | false => z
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

Module Law. (* Rational.Law *)

(* Rational.Law.extensionality *)
Theorem extensionality
  : \forall (x : Rational) (y : Rational),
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
  leibniz (Nat.Law.equality.uniqueness
            (Nat0.gcd.nat (Integer.abs n1) d1) Nat.One h1 h2) in |- *.
  quod idem est.
Qed.

(* Rational.Law.irreducibility *)
Theorem irreducibility
  : \forall (x : Rational),
      Nat0.gcd.nat (Integer.abs (numerator x)) (denominator x)
      = Nat.One.
Proof.
  intro x.
  match x with | n d h end.
  simpl numerator, denominator in |- *.
  ipso h.
Qed.


Module making. (* Rational.Law.making *)

(* Rational.Law.making.retraction *)
Theorem retraction
  : \forall (x : Rational), make (numerator x) (denominator x) = x.
Proof.
  intro x.
  match x with | n d h end.
  simpl numerator, denominator in |- *.

  lemma whole : (n /. Nat.One)%z = n.
  {
    let proof e := Integer.Law.division.exactness
                  n Nat.One
                  (Nat0.Law.divisibility.bottom (Integer.abs n)).
    let proof i := Integer.Law.multiplication.right.identity
                  (n /. Nat.One)%z.
    symm in i.
    ipso (trans i, e).
  }

  lemma undivided : (d /. (Nat.One))%n0
          = d.
  {
    let proof e := Nat0.Law.division.exactness
                  d (Nat.One)
                  (Nat0.Law.divisibility.bottom d).
    let proof i := Nat0.Law.multiplication.right.identity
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
    let proof c := Nat0.Law.divide.nat.exact.congruence
                  d (Nat0.gcd.nat (Integer.abs n) d)
                  (Nat0.Law.gcd.nat.right.divisibility (Integer.abs n) d)
                  d Nat.One
                  (Nat0.Law.divisibility.bottom d)
                  same.
    let proof s := Nat0.Law.divide.nat.exact.specification
                  d Nat.One
                  (Nat0.Law.divisibility.bottom d).
    leibniz undivided in s.
    let proof inj := Nat0.Law.positive.injectivity s.
    ipso (trans c, inj).
  }
  ipso (extensionality _ _ &top &bottom).
Qed.

(* Rational.Law.making.invariance *)
Theorem invariance
  : \forall (n : Integer) (d : Nat) (k : Nat),
      make (k * n)%z (k * d)%n = make n d.
Proof.
  intros n d k.

  lemma common : Nat0.gcd.nat
              (Integer.abs (k * n)%z)
              (k * d)%n
          = (k * Nat0.gcd.nat (Integer.abs n) d)%n.
  {
    let proof am := Integer.Law.multiplication.magnitude k n.
    let proof am
      : Integer.abs (k * n)%z
        = (k * Integer.abs n)%n0
      := &am.
    leibniz am in |- *.
    let proof gd := Nat0.Law.gcd.nat.left.distributivity.multiplication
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
    let proof facto := Integer.Law.division.invariance
      n (Nat0.gcd.nat (Integer.abs n) d) k.
    ipso facto.
  }

  lemma bottom : Nat0.divide.nat.exact
                (k * d)%n
                (Nat0.gcd.nat
                  (Integer.abs (k * n)%z)
                  (k * d)%n)
                (Nat0.Law.gcd.nat.right.divisibility
                  (Integer.abs (k * n)%z)
                  (k * d)%n)
          = Nat0.divide.nat.exact
                d
                (Nat0.gcd.nat (Integer.abs n) d)
                (Nat0.Law.gcd.nat.right.divisibility (Integer.abs n) d).
  {
    lemma quotients
      : ((&k * &d)%n
        /. Nat0.gcd.nat (Integer.abs (k * &n)%z) (&k * &d)%n)%n0
        = (d /. Nat0.gcd.nat (Integer.abs &n) &d)%n0.
    {
      leibniz common in |- *.
      let proof inv := Nat0.Law.division.invariance
                    d
                    (Nat0.gcd.nat (Integer.abs n) d) k.
      let proof inv
        : ((k * d)%n
          /. (k * Nat0.gcd.nat (Integer.abs n) d)%n)%n0
          = (d /. Nat0.gcd.nat (Integer.abs n) d)%n0
        := &inv.
      ipso inv.
    }
    ipso (Nat0.Law.divide.nat.exact.congruence _ _ _ _ _ _ &quotients).
  }

  let proof facto := extensionality
    (make (k * &n)%z (&k * &d)%n)
    (make &n &d)
    &top &bottom.
  ipso facto.
Qed.

(* Rational.Law.making.proportionality *)
Theorem proportionality
  : \forall (a : Integer) (b : Nat),
      (numerator (make a b) * b)%z
      = (a * denominator (make a b))%z.
Proof.
  intros a b.
  simpl make in |- *.
  simpl numerator, denominator in |- *.

  lemma bottom : (Nat0.divide.nat.exact
                b (Nat0.gcd.nat (Integer.abs a) b)
                (Nat0.Law.gcd.nat.right.divisibility (Integer.abs a) b)
              * Nat0.gcd.nat (Integer.abs a) b)%n
          = b.
  {
    let proof s := Nat0.Law.divide.nat.exact.specification
                  b (Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.Law.gcd.nat.right.divisibility
                    (Integer.abs a) b).
    let proof e := Nat0.Law.division.exactness
                  b
                  (Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.Law.gcd.nat.right.divisibility
                    (Integer.abs a) b).
    symm in s.
    leibniz s in e.
    ipso (Nat0.Law.positive.injectivity e).
  }

  lemma lifted : Integer.Positive b
          = (Nat0.divide.nat.exact
                    b (Nat0.gcd.nat (Integer.abs a) b)
                    (Nat0.Law.gcd.nat.right.divisibility
                      (Integer.abs a) b) * Nat0.gcd.nat (Integer.abs a) b)%z.
  {
    congru Integer.Positive, bottom |- c.
    symm in c.
    leibniz c in |- *.
    quod idem est.
  }

  lemma whole : ((a /. Nat0.gcd.nat (Integer.abs a) b)
                * Nat0.gcd.nat (Integer.abs a) b)%z
          = a.
  {
    let proof facto := Integer.Law.division.exactness
      a (Nat0.gcd.nat (Integer.abs a) b)
      (Nat0.Law.gcd.nat.left.divisibility (Integer.abs a) b).
    ipso facto.
  }

  leibniz lifted in |- *.
  leibniz (Integer.Law.multiplication.commutativity
            (Nat0.divide.nat.exact
                b (Nat0.gcd.nat (Integer.abs a) b)
                (Nat0.Law.gcd.nat.right.divisibility (Integer.abs a) b))
            (Nat0.gcd.nat (Integer.abs a) b))
    in |- *.
  let proof assoc := symm
                (Integer.Law.multiplication.associativity
                  (a /. Nat0.gcd.nat (Integer.abs a) b)%z
                  (Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.divide.nat.exact
                      b (Nat0.gcd.nat (Integer.abs a) b)
                      (Nat0.Law.gcd.nat.right.divisibility
                        (Integer.abs a) b))).
  leibniz assoc in |- *.
  leibniz whole in |- *.
  quod idem est.
Qed.

(* Rational.Law.making.characterisation *)
Theorem characterisation
  : \forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      make a b = make c d
      \Biconditional (a * d)%z
        = (c * b)%z.
Proof.
  intros a b c d.

  lemma swap : \forall (x : Integer) (y : Integer) (z : Integer),
              (x * y * z)%z
              = (x * z * y)%z.
  {
    intros x y z.
    leibniz (Integer.Law.multiplication.associativity x y z) in |- *.
    leibniz (Integer.Law.multiplication.commutativity y z)   in |- *.
    let proof h := symm (Integer.Law.multiplication.associativity x z y).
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

  lemma nzq : \neg (Integer.Positive q = Integer.Zero).
  {
    quod est absurdum.
  }

  lemma nzs : \neg (Integer.Positive s = Integer.Zero).
  {
    quod est absurdum.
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
    leibniz (Integer.Law.multiplication.commutativity
              (a * d)%z
              s) in Q.
    leibniz (Integer.Law.multiplication.commutativity
              (c * b)%z
              s) in Q.
    let proof facto := Integer.Law.multiplication.cancellation
      s (a * d)%z
      (c * b)%z nzs Q.
    ipso facto.

  - intro e.

    lemma nzbd : \neg ((b * d)%z
            = Integer.Zero).
    {
      quod est absurdum.
    }

    lemma widened : (p * s * (b * d))%z
            = (r * q * (b * d))%z.
    {
      leibniz (Integer.Law.multiplication.interchange
                p s b d) in |- *.
      leibniz P1 in |- *.
      leibniz (Integer.Law.multiplication.commutativity s d) in |- *.
      leibniz (Integer.Law.multiplication.interchange
                a q d s) in |- *.
      leibniz e in |- *.
      leibniz (Integer.Law.multiplication.commutativity q s) in |- *.
      leibniz (Integer.Law.multiplication.interchange
                c b s q) in |- *.
      let proof P2' := symm P2.
      leibniz P2' in |- *.
      leibniz (Integer.Law.multiplication.commutativity b q) in |- *.
      leibniz (Integer.Law.multiplication.interchange
                r d q b) in |- *.
      leibniz (Integer.Law.multiplication.commutativity d b) in |- *.
      quod idem est.
    }

    leibniz (Integer.Law.multiplication.commutativity
              (p * s)%z
              (b * d)%z) in widened.
    leibniz (Integer.Law.multiplication.commutativity
              (r * q)%z
              (b * d)%z) in widened.
    let proof cross := Integer.Law.multiplication.cancellation
                  (b * d)%z
                  (p * s)%z
                  (r * q)%z
                  nzbd widened.

    congru Integer.abs, cross |- m.
    leibniz (Integer.Law.multiplication.magnitude p s) in m.
    leibniz (Integer.Law.multiplication.magnitude r q) in m.
    let proof m
      : (Integer.abs p * s)%n0
        = (Integer.abs r * q)%n0
      := &m.

    lemma coprime1 : Nat0.gcd q (Integer.abs p)
            = Nat.One.
    {
      let proof g := Nat0.Law.gcd.nat.specification q (Integer.abs p).
      leibniz I1 in g.
      leibniz (Nat0.Law.gcd.commutativity
                (Integer.abs p) q) in g.
      ipso g.
    }

    lemma coprime2 : Nat0.gcd s (Integer.abs r)
            = Nat.One.
    {
      let proof g := Nat0.Law.gcd.nat.specification s (Integer.abs r).
      leibniz I2 in g.
      leibniz (Nat0.Law.gcd.commutativity (Integer.abs r)
                s) in g.
      ipso g.
    }

    lemma qs : Nat0.Divides q s.
    {
      let proof h := Nat0.Law.divisibility.multiplication.closure
                    q q
                    (Integer.abs r)
                    (Nat0.Law.divisibility.reflexivity q).
      leibniz (Nat0.Law.multiplication.commutativity
                q (Integer.abs r)) in h.
      let proof m' := symm m.
      leibniz m' in h.
      let proof facto := Nat0.Law.gcd.multiplication.cancellation
        q (Integer.abs p)
        s h coprime1.
      ipso facto.
    }

    lemma sq : Nat0.Divides s q.
    {
      let proof h := Nat0.Law.divisibility.multiplication.closure
                    s s
                    (Integer.abs p)
                    (Nat0.Law.divisibility.reflexivity s).
      leibniz (Nat0.Law.multiplication.commutativity
                s (Integer.abs p)) in h.
      leibniz m in h.
      let proof facto := Nat0.Law.gcd.multiplication.cancellation
        s (Integer.abs r)
        q h coprime2.
      ipso facto.
    }

    let proof hq := Nat0.Law.positive.injectivity (Nat0.Law.divisibility.antisymmetry qs sq).
    leibniz hq in cross.
    leibniz (Integer.Law.multiplication.commutativity p s) in cross.
    leibniz (Integer.Law.multiplication.commutativity r s) in cross.
    let proof hp := Integer.Law.multiplication.cancellation s p r nzs cross.
    let proof facto := extensionality
      (Rational.introduction &p &q &I1) (Rational.introduction &r &s &I2)
      &hp &hq.
    ipso facto.
Qed.

(* Rational.Law.making.annihilation *)
Theorem annihilation
  : \forall (b : Nat), make Integer.Zero b = Zero.
Proof.
  intro b.

  lemma unit : make Integer.Zero Nat.One = Zero.
  {
    let proof r := making.retraction Zero.
    let proof r
      : make Integer.Zero Nat.One = Zero
      := &r.
    ipso r.
  }

  lemma cross : (Integer.Zero * Nat.One)%z
          = (Integer.Zero * b)%z.
  {
    leibniz (Integer.Law.multiplication.left.annihilation Nat.One) in |- *.
    leibniz (Integer.Law.multiplication.left.annihilation b)     in |- *.
    quod idem est.
  }

  let proof criterion := making.characterisation Integer.Zero b Integer.Zero Nat.One.
  modus aequans criterion, cross |- joined.
  ipso (trans joined, unit).
Qed.

Module addition. (* Rational.Law.making.addition *)

(* Rational.Law.making.addition.homomorphism *)
Theorem homomorphism
  : \forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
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
    leibniz (Integer.Law.multiplication.interchange p s' b' d') in |- *.
    leibniz P1 in |- *.
    leibniz (Integer.Law.multiplication.commutativity s' d') in |- *.
    leibniz (Integer.Law.multiplication.interchange a q' d' s') in |- *.
    quod idem est.
  }

  lemma second : (r * q' * (b' * d'))%z
          = (c * b' * (q' * s'))%z.
  {
    leibniz (Integer.Law.multiplication.commutativity b' d') in |- *.
    leibniz (Integer.Law.multiplication.interchange r q' d' b') in |- *.
    leibniz P2 in |- *.
    leibniz (Integer.Law.multiplication.commutativity q' b') in |- *.
    leibniz (Integer.Law.multiplication.interchange c s' b' q') in |- *.
    leibniz (Integer.Law.multiplication.commutativity s' q') in |- *.
    quod idem est.
  }

  lemma cross : ((p * s' + r * q') * (b * d)%n)%z
          = ((a * d' + c * b') * (q * s)%n)%z.
  {
    lemma facto
      : ((&p * &s' + &r * &q') * (&b' * &d'))%z
        = ((&a * &d' + &c * &b') * (&q' * &s'))%z.
    {
      leibniz (Integer.Law.multiplication.right.distributivity.over.addition
                (b' * d')%z (p * s')%z (r * q')%z) in |- *.
      leibniz (Integer.Law.multiplication.right.distributivity.over.addition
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

End addition. (* Rational.Law.making.addition *)

Module multiplication. (* Rational.Law.making.multiplication *)

(* Rational.Law.making.multiplication.homomorphism *)
Theorem homomorphism
  : \forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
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
      leibniz (Integer.Law.multiplication.interchange
                p r b d) in |- *.
      leibniz P1 in |- *.
      leibniz P2 in |- *.
      leibniz (Integer.Law.multiplication.interchange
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

End multiplication. (* Rational.Law.making.multiplication *)

Module negation. (* Rational.Law.making.negation *)

(* Rational.Law.making.negation.homomorphism *)
Theorem homomorphism
  : \forall (a : Integer) (b : Nat),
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
    leibniz (Integer.Law.multiplication.left.negation p b) in |- *.
    leibniz (Integer.Law.multiplication.left.negation a q) in |- *.
    leibniz P1 in |- *.
    quod idem est.
  }

  let proof criterion := making.characterisation
                (Integer.negate p) q (Integer.negate a) b.
  modus aequans criterion, cross |- joined.
  ipso joined.
Qed.

End negation. (* Rational.Law.making.negation *)

Module order. (* Rational.Law.making.order *)

Module strict. (* Rational.Law.making.order.strict *)

(* Rational.Law.making.order.strict.characterisation *)
Theorem characterisation
  : \forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      LessThan (make a b) (make c d)
      \Biconditional Integer.LessThan (a * d)%z (c * b)%z.
Proof.
  intros a b c d.
  let proof P1 := making.proportionality a b.
  let proof P2 := making.proportionality c d.
  simpl ( _ < _ ) in |- *.
  let p := numerator   (make &a &b) in *.
  let q := denominator (make &a &b) in *.
  let r := numerator   (make &c &d) in *.
  let s := denominator (make &c &d) in *.

  lemma scaling : \forall (m : Integer) (n : Integer) (k : Nat),
              (m < n)%z
              \Biconditional (m * k
                  < n * k)%z.
  {
    intros m n k.
    divide et impera.
    - intro h.
      let proof h'
        := Integer.Law.multiplication.left.order.strict.monotonicity
          k &m &n (Integer.Law.order.sign.positivity &k) &h.
      leibniz (Integer.Law.multiplication.commutativity k &m),
              (Integer.Law.multiplication.commutativity k &n) in &h'.
      ipso &h'.
    - intro h.
      match (Ordered.trichotomy &m &n) with | below | rest end.
      + ipso &below.
      + match &rest with | equal | above end.
        * leibniz &equal in &h.
          ex (Integer.Law.order.strict.irreflexivity (&n * k)%z &h)
            quodlibet.
        * let proof back
            := Integer.Law.multiplication.left.order.strict.monotonicity
              k &n &m (Integer.Law.order.sign.positivity &k) &above.
          leibniz (Integer.Law.multiplication.commutativity k &n),
                  (Integer.Law.multiplication.commutativity k &m) in &back.
          let proof loop := Integer.Law.order.strict.transitivity &h &back.
          ex (Integer.Law.order.strict.irreflexivity (&m * k)%z &loop)
            quodlibet.
  }

  lemma left_side
    : (&p * s * (&b * &d)%n)%z
      = (&a * d * (&q * &s)%n)%z.
  {
    leibniz <- (Integer.Law.multiplication.positive.homomorphism &b &d),
            <- (Integer.Law.multiplication.positive.homomorphism &q &s) in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &p s b d) in |- *.
    leibniz &P1 in |- *.
    leibniz (Integer.Law.multiplication.commutativity s d)
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &a q d s) in |- *.
    quod idem est.
  }

  lemma right_side
    : (&r * q * (&b * &d)%n)%z
      = (&c * b * (&q * &s)%n)%z.
  {
    leibniz <- (Integer.Law.multiplication.positive.homomorphism &b &d),
            <- (Integer.Law.multiplication.positive.homomorphism &q &s) in |- *.
    leibniz (Integer.Law.multiplication.commutativity b d)
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &r q d b) in |- *.
    leibniz &P2 in |- *.
    leibniz (Integer.Law.multiplication.commutativity q b)
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &c s b q) in |- *.
    leibniz (Integer.Law.multiplication.commutativity s q)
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

End strict. (* Rational.Law.making.order.strict *)

End order. (* Rational.Law.making.order *)

End making. (* Rational.Law.making *)

(* Rational.Law.characterisation *)
Theorem characterisation
  : \forall (x : Rational) (y : Rational),
      x = y
      \Biconditional (numerator x * denominator y)%z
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

Module addition. (* Rational.Law.addition *)

(* Rational.Law.addition.associativity *)
Theorem associativity
  : \forall (x : Rational) (y : Rational) (z : Rational),
      (x + y) + z = x + (y + z).
Proof.
  intros x y z.

  lemma general : \forall (a : Integer) (b : Nat) (c : Integer) (d : Nat) (e : Integer) (f : Nat),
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
        leibniz (Integer.Law.multiplication.right.distributivity.over.addition
                  f' (a * d')%z (c * b')%z) in |- *.
        leibniz (Integer.Law.multiplication.right.distributivity.over.addition
                  b' (c * f')%z (e * d')%z) in |- *.
        leibniz (Integer.Law.addition.associativity
                  (a * d' * f')%z
                  (c * b' * f')%z
                  (e * (b' * d'))%z) in |- *.
        leibniz (Integer.Law.multiplication.associativity a d' f') in |- *.
        leibniz (Integer.Law.multiplication.associativity c b' f') in |- *.
        leibniz (Integer.Law.multiplication.associativity c f' b') in |- *.
        leibniz (Integer.Law.multiplication.associativity e d' b') in |- *.
        leibniz (Integer.Law.multiplication.commutativity b' f') in |- *.
        leibniz (Integer.Law.multiplication.commutativity b' d') in |- *.
        quod idem est.
      }

      leibniz tops in |- *.
      leibniz (Nat.Law.multiplication.associativity b d f) in |- *.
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

(* Rational.Law.addition.commutativity *)
Theorem commutativity
  : \forall (x : Rational) (y : Rational), x + y = y + x.
Proof.
  intros x y.
  simpl add in |- *.
  leibniz (Integer.Law.addition.commutativity
            (numerator x * denominator y)%z
            (numerator y * denominator x)%z) in |- *.
  leibniz (Nat.Law.multiplication.commutativity (denominator x) (denominator y)) in |- *.
  quod idem est.
Qed.

Module left. (* Rational.Law.addition.left *)

(* Rational.Law.addition.left.identity *)
Theorem identity : \forall (x : Rational), Zero + x = x.
Proof.
  intro x.
  simpl add in |- *.
  lemma facto
    : make (Integer.Zero * denominator &x + numerator &x * Nat.One)%z
          (denominator &x)
      = &x.
  {
    leibniz (Integer.Law.multiplication.left.annihilation
              (denominator x)) in |- *.
    leibniz (Integer.Law.addition.left.identity
              (numerator x * Nat.One)%z) in |- *.
    leibniz (Integer.Law.multiplication.right.identity (numerator x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.Law.addition.left.inverse *)
Theorem inverse : \forall (x : Rational), (negate x) + x = Zero.
Proof.
  intro x.

  lemma general : \forall (a : Integer) (b : Nat), (negate (make a b)) + (make a b) = Zero.
  {
    intros a b.
    leibniz (making.negation.homomorphism a b) in |- *.
    leibniz (making.addition.homomorphism (Integer.negate a) b a b) in |- *.
    leibniz (Integer.Law.multiplication.left.negation (a) b) in |- *.
    leibniz (Integer.Law.addition.left.inverse (a * b)%z) in |- *.
    ipso (making.annihilation (b * b)%n).
  }

  let proof g := general (numerator x) (denominator x).
  leibniz (making.retraction x) in g.
  ipso g.
Qed.

(* Rational.Law.addition.left.cancellation *)
Theorem cancellation
  : \forall (k : Rational) (m : Rational) (n : Rational),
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

End left. (* Rational.Law.addition.left *)

Module right. (* Rational.Law.addition.right *)

(* Rational.Law.addition.right.identity *)
Theorem identity : \forall (x : Rational), x + Zero = x.
Proof.
  intro x.
  simpl add in |- *.
  lemma facto
    : make (numerator &x * Nat.One + Integer.Zero * denominator &x)%z
          (denominator &x * Nat.One)%n
      = &x.
  {
    leibniz (Integer.Law.multiplication.right.identity (numerator x)) in |- *.
    leibniz (Integer.Law.multiplication.left.annihilation (denominator x)) in |- *.
    leibniz (Integer.Law.addition.right.identity (numerator x)) in |- *.
    leibniz (Nat.Law.multiplication.right.identity (denominator x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.Law.addition.right.inverse *)
Theorem inverse : \forall (x : Rational), x + (negate x) = Zero.
Proof.
  intro x.

  lemma general : \forall (a : Integer) (b : Nat),
              add (make a b) (negate (make a b)) = Zero.
  {
    intros a b.
    leibniz (making.negation.homomorphism a b) in |- *.
    leibniz (making.addition.homomorphism a b (Integer.negate a) b) in |- *.
    leibniz (Integer.Law.multiplication.left.negation
              a b) in |- *.
    leibniz (Integer.Law.addition.right.inverse
              (a * b)%z) in |- *.
    ipso (making.annihilation (b * b)%n).
  }

  let proof g := general (numerator x) (denominator x).
  leibniz (making.retraction x) in g.
  ipso g.
Qed.

(* Rational.Law.addition.right.cancellation *)
Theorem cancellation
  : \forall (k : Rational) (m : Rational) (n : Rational),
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

End right. (* Rational.Law.addition.right *)

(* Rational.Law.addition.identity *)
Theorem identity
  : \forall (x : Rational), (Zero + x = x) \Conjunction (x + Zero = x).
Proof.
  intro x.
  divide et impera.
  - ipso (addition.left.identity  x).
  - ipso (addition.right.identity x).
Qed.

(* Rational.Law.addition.inverse *)
Theorem inverse
  : \forall (x : Rational),
      ((negate x) + x = Zero) \Conjunction (x + (negate x) = Zero).
Proof.
  intro x.
  divide et impera.
  - ipso (addition.left.inverse  x).
  - ipso (addition.right.inverse x).
Qed.

(* Rational.Law.addition.cancellativity *)
Theorem cancellativity
  : \forall (m : Rational) (n : Rational) (k : Rational),
      (m + n = m + k -> n = k) \Conjunction (m + n = k + n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (addition.left.cancellation  m n k).
  - ipso (addition.right.cancellation n m k).
Qed.

Module inversion. (* Rational.Law.addition.inversion *)

(* Rational.Law.addition.inversion.subtraction *)
Theorem subtraction
  : \forall (x : Rational) (y : Rational), (x - y) + y = x.
Proof.
  intros x y.
  let proof s
    : &x - &y = &x + (negate &y)
    := refl _.
  leibniz &s in |- *.
  leibniz (addition.associativity &x (negate &y) &y) in |- *.
  leibniz (addition.left.inverse &y) in |- *.
  ipso (addition.right.identity &x).
Qed.

End inversion. (* Rational.Law.addition.inversion *)

Module order. (* Rational.Law.addition.order *)

Module strict. (* Rational.Law.addition.order.strict *)

(* Rational.Law.addition.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (z : Rational) (x : Rational) (y : Rational),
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
    leibniz (Integer.Law.multiplication.right.distributivity.over.addition
              (&f * &d)%n
              (&e * b)%z
              (&a * f)%z) in |- *.
    leibniz <- (Integer.Law.multiplication.positive.homomorphism &f &d),
            <- (Integer.Law.multiplication.positive.homomorphism &f &f) in |- *.
    leibniz (Integer.Law.multiplication.commutativity &a f) in |- *.
    leibniz (Integer.Law.multiplication.interchange
              f &a f d) in |- *.
    quod idem est.
  }

  lemma upper
    : ((&e * d + &c * f) * (&f * &b)%n)%z
      = (&e * b * (&f * &d)%n + (&f * &f)%n * (&c * b))%z.
  {
    leibniz (Integer.Law.multiplication.right.distributivity.over.addition
              (&f * &b)%n
              (&e * d)%z
              (&c * f)%z) in |- *.
    leibniz <- (Integer.Law.multiplication.positive.homomorphism &f &b),
            <- (Integer.Law.multiplication.positive.homomorphism &f &d),
            <- (Integer.Law.multiplication.positive.homomorphism &f &f) in |- *.
    leibniz (Integer.Law.multiplication.commutativity &c f) in |- *.
    leibniz (Integer.Law.multiplication.interchange
              f &c f b) in |- *.
    leibniz (Integer.Law.multiplication.commutativity f b)
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &e d b f) in |- *.
    leibniz (Integer.Law.multiplication.commutativity d f)
      in |- *.
    quod idem est.
  }

  lemma cross
    : ((&e * b + &a * f) * (&f * &d)%n
      < (&e * d + &c * f) * (&f * &b)%n)%z.
  {
    let proof scaled := Integer.Law.multiplication.left.order.strict.monotonicity
                          (&f * &f)%n
                          (&a * d)%z
                          (&c * b)%z
                          (Integer.Law.order.sign.positivity (&f * &f)%n)
                          &h.
    let proof shifted := Integer.Law.addition.order.strict.monotonicity
                          (&e * b * (&f * &d)%n)%z
                          _ _ &scaled.
    leibniz <- &lower, <- &upper in &shifted.
    ipso &shifted.
  }

  modus aequans (making.order.strict.characterisation _ _ _ _), &cross |- facto.
  ipso facto.
Qed.

End strict. (* Rational.Law.addition.order.strict *)

End order. (* Rational.Law.addition.order *)

End addition. (* Rational.Law.addition *)

Module subtraction. (* Rational.Law.subtraction *)

(* Rational.Law.subtraction.specification *)
Theorem specification
  : \forall (x : Rational) (y : Rational), x - y = x + (negate y).
Proof.
  intros x y.
  quod idem est.
Qed.

Module inversion. (* Rational.Law.subtraction.inversion *)

(* Rational.Law.subtraction.inversion.addition *)
Theorem addition
  : \forall (x : Rational) (y : Rational), (x + y) - y = x.
Proof.
  intros x y.
  leibniz (subtraction.specification (&x + &y) &y) in |- *.
  leibniz (addition.associativity &x &y (negate &y)) in |- *.
  leibniz (addition.right.inverse &y) in |- *.
  ipso (addition.right.identity &x).
Qed.

End inversion. (* Rational.Law.subtraction.inversion *)

Module right. (* Rational.Law.subtraction.right *)

(* [x - Zero] is [x + negate Zero], and [negate Zero] reduces to a value
 * whose proof differs from [Zero]'s; reading it through
 * [addition.inversion] instead needs no fact about [negate Zero].
 *)
(* Rational.Law.subtraction.right.identity *)
Theorem identity : \forall (x : Rational), x - Zero = x.
Proof.
  intros x.
  leibniz <- (addition.right.identity (&x - Zero)) in |- *.
  ipso (addition.inversion.subtraction &x Zero).
Qed.

End right. (* Rational.Law.subtraction.right *)

(* [b - a] and [a - b] sum to [Zero], so [a - b] is the inverse of [b - a]. *)
(* Rational.Law.subtraction.anticommutativity *)
Theorem anticommutativity : \forall (a : Rational) (b : Rational), negate (b - a) = a - b.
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
  let proof facto := addition.left.cancellation (&b - &a) (negate (&b - &a)) (&a - &b) &inverse.
  ipso facto.
Qed.

End subtraction. (* Rational.Law.subtraction *)

Module multiplication. (* Rational.Law.multiplication *)

(* Rational.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall (x : Rational) (y : Rational), x * y = y * x.
Proof.
  intros x y.
  simpl mul in |- *.
  leibniz (Integer.Law.multiplication.commutativity (numerator   x) (numerator   y)) in |- *.
  leibniz (Nat.Law.multiplication.commutativity (denominator x) (denominator y)) in |- *.
  quod idem est.
Qed.

(* Rational.Law.multiplication.associativity *)
Theorem associativity
  : \forall (x : Rational) (y : Rational) (z : Rational),
      (x * y) * z = x * (y * z).
Proof.
  intros x y z.

  lemma general : \forall (a : Integer) (b : Nat) (c : Integer) (d : Nat) (e : Integer) (f : Nat),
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
    leibniz (Integer.Law.multiplication.associativity a c e) in |- *.
    leibniz (Nat.Law.multiplication.associativity b d f) in |- *.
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

Module left. (* Rational.Law.multiplication.left *)

(* Rational.Law.multiplication.left.identity *)
Theorem identity : \forall (x : Rational), mul One x = x.
Proof.
  intro x.
  simpl mul in |- *.
  lemma facto
    : make (Nat.One * numerator &x)%z (denominator &x) = &x.
  {
    leibniz (Integer.Law.multiplication.left.identity (numerator x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.Law.multiplication.left.annihilation *)
Theorem annihilation : \forall (x : Rational), Zero * x = Zero.
Proof.
  intro x.
  simpl mul in |- *.
  lemma facto
    : make (Integer.Zero * numerator &x)%z (denominator &x) = Zero.
  {
    leibniz (Integer.Law.multiplication.left.annihilation (numerator x)) in |- *.
    ipso (making.annihilation (denominator x)).
  }
  ipso facto.
Qed.

Module distributivity. (* Rational.Law.multiplication.left.distributivity *)

Module over. (* Rational.Law.multiplication.left.distributivity.over *)

(* Rational.Law.multiplication.left.distributivity.over.addition *)
Theorem addition
  : \forall (x : Rational) (y : Rational) (z : Rational),
      x * (y + z) = (x * y) + (x * z).
Proof.
  intros x y z.

  lemma general : \forall (a : Integer) (b : Nat) (c : Integer) (d : Nat)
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
        leibniz (Integer.Law.multiplication.left.distributivity.over.addition
                  a (c * f')%z (e * d')%z) in |- *.
        leibniz (Integer.Law.multiplication.left.distributivity.over.addition
                  b'
                  (a * (c * f'))%z
                  (a * (e * d'))%z) in |- *.
        leibniz (Integer.Law.multiplication.interchange a c b' f') in |- *.
        leibniz (Integer.Law.multiplication.interchange a e b' d') in |- *.
        leibniz (Integer.Law.multiplication.commutativity a b') in |- *.
        leibniz (Integer.Law.multiplication.associativity
                  b' a (c * f')%z) in |- *.
        leibniz (Integer.Law.multiplication.associativity
                  b' a (e * d')%z) in |- *.
        quod idem est.
      }

      lemma bots : (b * d * (b * f))%n
              = ((b) * (b * (d * f)))%n.
      {
        leibniz (Nat.Law.multiplication.associativity b d (b * f)%n) in |- *.
        leibniz (Nat.Law.multiplication.commutativity d (b * f)%n) in |- *.
        leibniz (Nat.Law.multiplication.associativity b f d) in |- *.
        leibniz (Nat.Law.multiplication.commutativity f d) in |- *.
        quod idem est.
      }

      leibniz tops in |- *.
      leibniz bots in |- *.
      symm in |- *.
      let proof facto := making.invariance
        ((a) * (c * f' + e * d'))%z
        ((b) * (d * f))%n
        (b).
      ipso facto.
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

End over. (* Rational.Law.multiplication.left.distributivity.over *)

End distributivity. (* Rational.Law.multiplication.left.distributivity *)

Module order. (* Rational.Law.multiplication.left.order *)

Module strict. (* Rational.Law.multiplication.left.order.strict *)

(* Rational.Law.multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (z : Rational) (x : Rational) (y : Rational),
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
    leibniz (Integer.Law.addition.left.identity j) in &e.
    ex &e quodlibet.
  - ex (Integer.Law.order.strict.irreflexivity Integer.Zero &positive) quodlibet.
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
      leibniz <- (Integer.Law.multiplication.positive.homomorphism &f &d),
              <- (Integer.Law.multiplication.positive.homomorphism &k &f) in |- *.
      leibniz (Integer.Law.multiplication.interchange
                k &a f d) in |- *.
      quod idem est.
    }

    lemma upper
      : (k * &c * (&f * &b)%n)%z
        = ((&k * &f)%n * (&c * b))%z.
    {
      leibniz <- (Integer.Law.multiplication.positive.homomorphism &f &b),
              <- (Integer.Law.multiplication.positive.homomorphism &k &f) in |- *.
      leibniz (Integer.Law.multiplication.interchange
                k &c f b) in |- *.
      quod idem est.
    }

    lemma cross
      : (k * &a * (&f * &d)%n
        < k * &c * (&f * &b)%n)%z.
    {
      let proof scaled := Integer.Law.multiplication.left.order.strict.monotonicity
                            (&k * &f)%n
                            (&a * d)%z
                            (&c * b)%z
                            (Integer.Law.order.sign.positivity (&k * &f)%n)
                            &h.
      leibniz <- &lower, <- &upper in &scaled.
      ipso &scaled.
    }

    modus aequans (making.order.strict.characterisation _ _ _ _), &cross |- facto.
    ipso facto.
Qed.

End strict. (* Rational.Law.multiplication.left.order.strict *)

End order. (* Rational.Law.multiplication.left.order *)

End left. (* Rational.Law.multiplication.left *)

Module right. (* Rational.Law.multiplication.right *)

(* Rational.Law.multiplication.right.identity *)
Theorem identity : \forall (x : Rational), x * One = x.
Proof.
  intro x.
  leibniz (multiplication.commutativity x One) in |- *.
  ipso (multiplication.left.identity x).
Qed.

(* Rational.Law.multiplication.right.annihilation *)
Theorem annihilation : \forall (x : Rational), x * Zero = Zero.
Proof.
  intro x.
  leibniz (multiplication.commutativity x Zero) in |- *.
  ipso (multiplication.left.annihilation x).
Qed.

Module distributivity. (* Rational.Law.multiplication.right.distributivity *)

Module over. (* Rational.Law.multiplication.right.distributivity.over *)

(* Rational.Law.multiplication.right.distributivity.over.addition *)
Theorem addition
  : \forall (x : Rational) (y : Rational) (z : Rational),
      (y + z) * x = (y * x) + (z * x).
Proof.
  intros x y z.
  leibniz (multiplication.commutativity (y + z) x) in |- *.
  leibniz (multiplication.left.distributivity.over.addition x y z) in |- *.
  leibniz (multiplication.commutativity x y) in |- *.
  leibniz (multiplication.commutativity x z) in |- *.
  quod idem est.
Qed.

End over. (* Rational.Law.multiplication.right.distributivity.over *)

End distributivity. (* Rational.Law.multiplication.right.distributivity *)

End right. (* Rational.Law.multiplication.right *)

(* Rational.Law.multiplication.identity *)
Theorem identity
  : \forall (x : Rational), (One * x = x) \Conjunction (x * One = x).
Proof.
  intro x.
  divide et impera.
  - ipso (multiplication.left.identity  x).
  - ipso (multiplication.right.identity x).
Qed.

Module distributivity. (* Rational.Law.multiplication.distributivity *)

Module over. (* Rational.Law.multiplication.distributivity.over *)

(* Rational.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : Rational) (y : Rational) (z : Rational),
      (x * (y + z) = (x * y) + (x * z))
    \Conjunction ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (multiplication.left.distributivity.over.addition  x y z).
  - ipso (multiplication.right.distributivity.over.addition x y z).
Qed.

End over. (* Rational.Law.multiplication.distributivity.over *)

End distributivity. (* Rational.Law.multiplication.distributivity *)

End multiplication. (* Rational.Law.multiplication *)

Module inverse. (* Rational.Law.inverse *)

(* Rational.Law.inverse.specification *)
Theorem specification
  : \forall (x : Rational) (y : Rational),
      inverse x = Some y -> x * y = One.
Proof.
  intros x y e.

  lemma unit : make Nat.One Nat.One = One.
  {
    let proof r := making.retraction One.
    let proof r
      : make Nat.One Nat.One = One
      := &r.
    ipso r.
  }

  let proof r := making.retraction x.
  simpl inverse in e.
  match (numerator x) with | p | | p end |- E.

  - let proof hy := Option.Law.some.injectivity e.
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
          leibniz (Integer.Law.multiplication.right.identity
                    (p * d)%n) in |- *.
          leibniz (Integer.Law.multiplication.left.identity
                    (d * p)%n) in |- *.
          leibniz (Nat.Law.multiplication.commutativity p d) in |- *.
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

  - let proof hy := Option.Law.some.injectivity e.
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
          leibniz (Integer.Law.multiplication.right.identity (p * d)%n) in |- *.
          leibniz (Integer.Law.multiplication.left.identity (d * p)%n) in |- *.
          leibniz (Nat.Law.multiplication.commutativity p d) in |- *.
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

(* Only [Zero] has no inverse: a value with numerator [Integer.Zero] is
 * [make Integer.Zero d], which is [Zero].
 *)
(* Rational.Law.inverse.definedness *)
Theorem definedness
  : \forall (x : Rational), inverse x = None \Biconditional x = Zero.
Proof.
  intros x.
  divide et impera.
  - intros e.
    simpl inverse in e.
    match (numerator x) with | p | | p end |- E.
    + ex e quodlibet.
    + let proof r := making.retraction x.
      leibniz E, (making.annihilation (denominator x)) in r.
      symm in r.
      ipso r.
    + ex e quodlibet.
  - intros e.
    leibniz e in |- *.
    quod idem est.
Qed.

End inverse. (* Rational.Law.inverse *)

Module reciprocal. (* Rational.Law.reciprocal *)

(* Rational.Law.reciprocal.inversion *)
Theorem inversion
  : \forall (x : Rational), \neg (x = Zero) -> x * reciprocal x = One.
Proof.
  intros x n.
  simpl reciprocal in |- *.
  match (inverse x) with | | y end |- e.
  - modus aequans (inverse.definedness x), e |- z.
    ex (n z) quodlibet.
  - ipso (inverse.specification x y e).
Qed.

End reciprocal. (* Rational.Law.reciprocal *)

(* The zero of [Rational] is not its one: their numerators differ. *)
(* Rational.Law.nontriviality *)
Theorem nontriviality : \neg (Zero = One).
Proof.
  intros e.
  congru numerator, e |- f.
  ex f quodlibet.
Qed.

Module order. (* Rational.Law.order *)

Module strict. (* Rational.Law.order.strict *)

(* Rational.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall (x : Rational) (y : Rational) (z : Rational),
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
                  (Integer.Law.multiplication.associativity
                    f c b).
    leibniz h in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              f c) in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              (c * f)%z
              b) in |- *.
    quod idem est.
  }

  lemma leftward : (f * (a * d))%z
          = (d * (a * f))%z.
  {
    let proof h := symm
                  (Integer.Law.multiplication.associativity
                    f a d).
    leibniz h in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              f
              (a)) in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              (a * f)%z
              d) in |- *.
    quod idem est.
  }

  lemma rightward : (b * (e * d))%z
          = (d * (e * b))%z.
  {
    let proof h := symm
                  (Integer.Law.multiplication.associativity
                    b
                    (e)
                    d).
    leibniz h in |- *.
    leibniz (Integer.Law.multiplication.commutativity b e) in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              (e * b)%z
              d) in |- *.
    quod idem est.
  }

  let proof S1 := Integer.Law.multiplication.left.order.strict.monotonicity
                f (a * d)%z
                  (c * b)%z (Integer.Law.order.sign.positivity f) H1.
  let proof S2 := Integer.Law.multiplication.left.order.strict.monotonicity
                b (c * f)%z
                  (e * d)%z (Integer.Law.order.sign.positivity b) H2.

  leibniz bridge    in S1.
  leibniz leftward  in S1.
  leibniz rightward in S2.

  let proof chain := Integer.Law.order.strict.transitivity S1 S2.

  match (Ordered.trichotomy
          (a * f)%z
          (e * b)%z)
        with | lt | rest end.

  - ipso &lt.

  - match rest with | eq | gt end.

    + leibniz &eq in chain.
      let proof ir := Integer.Law.order.strict.irreflexivity
                    (d * (e * b))%z.
      ex (ir chain) quodlibet.

    + let proof back := Integer.Law.multiplication.left.order.strict.monotonicity
                    d (e * b)%z
                      (a * f)%z (Integer.Law.order.sign.positivity d) &gt.
      let proof loop := Integer.Law.order.strict.transitivity chain back.
      let proof ir := Integer.Law.order.strict.irreflexivity
                    (d * (a * f))%z.
      ex (ir loop) quodlibet.
Qed.

(* Rational.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : Rational), \neg (x < x).
Proof.
  intro x.
  simpl ( _ < _ ) in |- *.
  ipso (Integer.Law.order.strict.irreflexivity (numerator &x * denominator &x)%z).
Qed.

(* Rational.Law.order.strict.reflection *)
Theorem reflection
  : \forall (x : Rational) (y : Rational), less_than x y = true \Biconditional x < y.
Proof.
  intros x y.
  simpl less_than, ( _ < _ ) in |- *.
  ipso (Ordered.reflection (numerator &x * denominator &y)%z (numerator &y * denominator &x)%z).
Qed.

(* Rational.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (x : Rational) (y : Rational), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Integer.Law.order.strict.trichotomy
        (numerator &x * denominator &y)%z (numerator &y * denominator &x)%z.
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj &less, _.
  - match &rest : Disjunction with | introduction_left cross | introduction_right greater end.
    + ipso (_ \disj ((modus aequans (characterisation &x &y), &cross) \disj _)).
    + ipso (_ \disj (_ \disj &greater)).
Qed.

End strict. (* Rational.Law.order.strict *)

Module negation. (* Rational.Law.order.negation *)

Module strict. (* Rational.Law.order.negation.strict *)

(* Adding [negate x + negate y] to both sides of [x < y] gives
 * [negate y < negate x].
 *)
(* Rational.Law.order.negation.strict.reversal *)
Theorem reversal : \forall (x : Rational) (y : Rational), x < y -> negate y < negate x.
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

End strict. (* Rational.Law.order.negation.strict *)

End negation. (* Rational.Law.order.negation *)

Module subtraction. (* Rational.Law.order.subtraction *)

Module left. (* Rational.Law.order.subtraction.left *)

(* Rational.Law.order.subtraction.left.monotonicity *)
Theorem monotonicity
  : \forall (x : Rational) (y : Rational) (z : Rational), x < y -> x - z < y - z.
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

End left. (* Rational.Law.order.subtraction.left *)

Module right. (* Rational.Law.order.subtraction.right *)

(* Rational.Law.order.subtraction.right.antitonicity *)
Theorem antitonicity
  : \forall (x : Rational) (y : Rational) (z : Rational), x < y -> z - y < z - x.
Proof.
  intros x y z h.
  let proof g
    := addition.order.strict.monotonicity &z _ _ (order.negation.strict.reversal &x &y &h).
  leibniz <- (subtraction.specification &z &y), <- (subtraction.specification &z &x) in &g.
  ipso &g.
Qed.

End right. (* Rational.Law.order.subtraction.right *)

(* Rational.Law.order.subtraction.positivity *)
Theorem positivity : \forall (a : Rational) (b : Rational), a < b \Biconditional Zero < b - a.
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

End subtraction. (* Rational.Law.order.subtraction *)

End order. (* Rational.Law.order *)

Module equality. (* Rational.Law.equality *)

(* Rational.Law.equality.reflection *)
Theorem reflection
  : \forall (x : Rational) (y : Rational), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  simpl equal_to in |- *.
  let proof r
    := Setoid.Decidable.reflection (numerator &x * denominator &y)%z (numerator &y * denominator &x)%z.
  divide et impera.
  - intro c.
    ipso (modus aequans (characterisation &x &y), (modus aequans &r, &c)).
  - intro e.
    ipso (modus aequans &r, (modus aequans (characterisation &x &y), &e)).
Qed.

End equality. (* Rational.Law.equality *)

(* Laws of [abs]. *)
Module magnitude. (* Rational.Law.magnitude *)

(* Rational.Law.magnitude.identity *)
Theorem identity : \forall (c : Rational), Zero <= c -> abs c = c.
Proof.
  intros c h.
  simpl abs in |- *.
  match (less_than &c Zero) with | true | false end |- k; try? [quod idem est].
  let proof l := modus aequans (order.strict.reflection &c Zero), &k.
  lemma loop : &c < &c.
  {
    match &h : Disjunction with | introduction_left same | introduction_right above end.
    - leibniz &same in &l.
      ipso &l.
    - ipso (order.strict.transitivity &c Zero &c &l &above).
  }
  ex (Integer.Law.order.strict.irreflexivity _ &loop) quodlibet.
Qed.

(* Rational.Law.magnitude.nonnegativity *)
Theorem nonnegativity : \forall (w : Rational), Zero <= abs w.
Proof.
  intro w.
  simpl abs in |- *.
  match (less_than &w Zero) with | true | false end |- k.
  - let proof l := modus aequans (order.strict.reflection &w Zero), &k.
    let proof up := modus aequans (order.subtraction.positivity &w Zero), &l.
    leibniz (subtraction.specification Zero &w), (addition.left.identity (negate &w)) in &up.
    ipso (Closure.Reflexive.Law.inclusion _ _ &up).
  - match (order.strict.trichotomy &w Zero) : Disjunction with
    | introduction_left l | introduction_right rest
    end.
    + let proof t := modus aequans (order.strict.reflection &w Zero), &l.
      leibniz &k in &t.
      ex &t quodlibet.
    + match &rest : Disjunction with | introduction_left same | introduction_right above end.
      * leibniz &same in |- *.
        ipso (Closure.Reflexive.Law.reflexivity Zero).
      * ipso (Closure.Reflexive.Law.inclusion _ _ &above).
Qed.

End magnitude. (* Rational.Law.magnitude *)

(* Laws of [negate]. *)
Module negation. (* Rational.Law.negation *)

(* [negate (negate w)] is [w], and [negate Zero] is [Zero], each by
 * [addition.left.cancellation].
 *)
(* Rational.Law.negation.magnitude *)
Theorem magnitude : \forall (w : Rational), abs (negate w) = abs w.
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
  match (order.strict.trichotomy &w Zero) : Disjunction with
  | introduction_left l | introduction_right rest
  end.
  - let proof up := order.negation.strict.reversal &w Zero &l.
    leibniz &zero in &up.
    leibniz (magnitude.identity (negate &w) (Closure.Reflexive.Law.inclusion _ _ &up)) in |- *.
    simpl abs in |- *.
    leibniz (modus aequans (order.strict.reflection &w Zero), &l) in |- *.
    quod idem est.
  - match &rest : Disjunction with | introduction_left same | introduction_right above end.
    + leibniz &same, &zero in |- *.
      quod idem est.
    + let proof down := order.negation.strict.reversal Zero &w &above.
      leibniz &zero in &down.
      leibniz (magnitude.identity &w (Closure.Reflexive.Law.inclusion _ _ &above)) in |- *.
      simpl abs in |- *.
      leibniz (modus aequans (order.strict.reflection (negate &w) Zero), &down) in |- *.
      ipso &involution.
Qed.

End negation. (* Rational.Law.negation *)

Module embedding. (* Rational.Law.embedding *)

(* Rational.Law.embedding.injectivity *)
Theorem injectivity
  : \forall {m : Integer} {n : Integer},
      convert.from.integer m = convert.from.integer n -> m = n.
Proof.
  intros m n e.
  simpl convert.from.integer in e.
  modus aequans (making.characterisation m Nat.One n Nat.One), e |- cross.
  let proof cross
    : (m * Nat.One)%z = (n * Nat.One)%z
    := &cross.
  leibniz (Integer.Law.multiplication.right.identity m) in cross.
  leibniz (Integer.Law.multiplication.right.identity n) in cross.
  ipso cross.
Qed.

(* Rational.Law.embedding.addition *)
Theorem addition
  : \forall (m : Integer) (n : Integer),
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
    leibniz (Integer.Law.multiplication.right.identity m) in |- *.
    leibniz (Integer.Law.multiplication.right.identity n) in |- *.
    lemma facto : make (&m + &n)%z Nat.One = make (&m + &n)%z Nat.One.
    {
      quod idem est.
    }
    ipso facto.
  }
  ipso facto.
Qed.

(* Rational.Law.embedding.multiplication *)
Theorem multiplication
  : \forall (m : Integer) (n : Integer),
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

(* Rational.Law.embedding.order *)
Theorem order
  : \forall (m : Integer) (n : Integer),
      Integer.LessThan m n
      \Biconditional LessThan (convert.from.integer m) (convert.from.integer n).
Proof.
  intros m n.
  simpl convert.from.integer in |- *.
  let proof c := making.order.strict.characterisation &m Nat.One &n Nat.One.
  leibniz (Integer.Law.multiplication.right.identity &m),
          (Integer.Law.multiplication.right.identity &n) in &c.
  ipso (Biconditional.Law.symmetry &c).
Qed.

(* [make n Nat.One] has nothing to reduce, so the embedded [n] is the
 * rational whose parts are [n] and [Nat.One].
 *)
(* Rational.Law.embedding.introduction *)
Lemma introduction
  : \forall (n : Integer),
      convert.from.integer n
      = Rational.introduction n Nat.One
          (Nat0.Law.gcd.nat.right.annihilation (Integer.abs n)).
Proof.
  intro n.
  simpl convert.from.integer in |- *.
  let proof facto := making.retraction
    (Rational.introduction n Nat.One
      (Nat0.Law.gcd.nat.right.annihilation (Integer.abs n))).
  ipso facto.
Qed.

End embedding. (* Rational.Law.embedding *)

Module narrowing. (* Rational.Law.narrowing *)

Module integer. (* Rational.Law.narrowing.integer *)

(* Rational.Law.narrowing.integer.retraction *)
Theorem retraction
  : \forall (n : Integer), convert.into.integer (convert.from.integer n) = Some n.
Proof.
  intro n.
  leibniz (embedding.introduction n) in |- *.
  quod idem est.
Qed.

(* Rational.Law.narrowing.integer.specification *)
Theorem specification
  : \forall (x : Rational) (n : Integer),
      convert.into.integer x = Some n \Biconditional x = convert.from.integer n.
Proof.
  intros x n.
  divide et impera.
  - intro e.
    match x with | m d h end.
    simpl convert.into.integer in e.
    simpl denominator in e.
    match d with | One | Successor d' end; try? [quod est absurdum].
    simpl in e.
    let proof f := Option.Law.some.injectivity e.
    leibniz (embedding.introduction n) in |- *.
    let proof facto := extensionality
      (Rational.introduction m Nat.One h)
      (Rational.introduction n Nat.One
        (Nat0.Law.gcd.nat.right.annihilation (Integer.abs n)))
      f (refl Nat.One).
    ipso facto.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.integer.retraction n).
Qed.

(* Rational.Law.narrowing.integer.failure *)
Theorem failure
  : \forall (x : Rational), convert.into.integer x = None \Biconditional \neg (denominator x = Nat.One).
Proof.
  intro x.
  match x with | m d h end.
  simpl convert.into.integer in |- *.
  simpl denominator in |- *.
  divide et impera.
  - match d with | One | Successor d' end; quod est absurdum.
  - intro ne.
    match d with | One | Successor d' end; try? [quod idem est].
    ex (ne (refl Nat.One)) quodlibet.
Qed.

End integer. (* Rational.Law.narrowing.integer *)

Module nat0. (* Rational.Law.narrowing.nat0 *)

(* Rational.Law.narrowing.nat0.retraction *)
Theorem retraction
  : \forall (n : Nat0), convert.into.nat0 (convert.from.integer n) = Some n.
Proof.
  intro n.
  simpl convert.into.nat0 in |- *.
  leibniz (narrowing.integer.retraction n) in |- *.
  simpl in |- *.
  ipso (Integer.Law.narrowing.nat0.retraction n).
Qed.

(* Rational.Law.narrowing.nat0.specification *)
Theorem specification
  : \forall (x : Rational) (n : Nat0),
      convert.into.nat0 x = Some n \Biconditional x = convert.from.integer n.
Proof.
  intros x n.
  divide et impera.
  - intro e.
    simpl convert.into.nat0 in e.
    match (convert.into.integer x) with | None | Some z end |- t; try? [quod est absurdum].
    modus aequans (narrowing.integer.specification x z), t |- ex.
    modus aequans (Integer.Law.narrowing.nat0.specification z n), e |- ez.
    leibniz ex, ez in |- *.
    quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat0.retraction n).
Qed.

(* Rational.Law.narrowing.nat0.failure *)
Theorem failure
  : \forall (x : Rational),
      convert.into.nat0 x = None
      \Biconditional (\neg (denominator x = Nat.One)) \Disjunction (numerator x < Integer.Zero)%z.
Proof.
  intro x.
  simpl convert.into.nat0 in |- *.
  divide et impera.
  - intro e.
    match (convert.into.integer x) with | None | Some z end |- t.
    + modus aequans (narrowing.integer.failure x), t |- nd.
      ipso (nd \disj _).
    + modus aequans (Integer.Law.narrowing.nat0.failure z), e |- neg.
      modus aequans (narrowing.integer.specification x z), t |- ex.
      leibniz ex, (embedding.introduction z) in |- *.
      simpl numerator in |- *.
      ipso (_ \disj neg).
  - intro d.
    match d with | nd | neg end.
    + modus aequans (narrowing.integer.failure x), nd |- t.
      leibniz t in |- *.
      quod idem est.
    + match (convert.into.integer x) with | None | Some z end |- t; try? [quod idem est].
      modus aequans (narrowing.integer.specification x z), t |- ex.
      leibniz ex, (embedding.introduction z) in neg.
      simpl numerator in neg.
      modus aequans (Integer.Law.narrowing.nat0.failure z), neg |- f.
      ipso f.
Qed.

End nat0. (* Rational.Law.narrowing.nat0 *)

Module nat. (* Rational.Law.narrowing.nat *)

(* Rational.Law.narrowing.nat.retraction *)
Theorem retraction
  : \forall (p : Nat), convert.into.nat (convert.from.integer p) = Some p.
Proof.
  intro p.
  simpl convert.into.nat in |- *.
  leibniz (narrowing.integer.retraction p) in |- *.
  simpl in |- *.
  ipso (Integer.Law.narrowing.nat.retraction p).
Qed.

(* Rational.Law.narrowing.nat.specification *)
Theorem specification
  : \forall (x : Rational) (p : Nat),
      convert.into.nat x = Some p \Biconditional x = convert.from.integer p.
Proof.
  intros x p.
  divide et impera.
  - intro e.
    simpl convert.into.nat in e.
    match (convert.into.integer x) with
    | None
    | Some z
    end |- t; try? [quod est absurdum].
    modus aequans (narrowing.integer.specification x z),   t |- ex.
    modus aequans (Integer.Law.narrowing.nat.specification z p), e |- ez.
    leibniz ex, ez in |- *.
    quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat.retraction p).
Qed.

(* Rational.Law.narrowing.nat.failure *)
Theorem failure
  : \forall (x : Rational),
      convert.into.nat x = None
      \Biconditional (\neg (denominator x = Nat.One)) \Disjunction (numerator x <= Integer.Zero)%z.
Proof.
  intro x.
  simpl convert.into.nat in |- *.
  divide et impera.
  - intro e.
    match (convert.into.integer x) with
    | None
    | Some z
    end |- t.
    + modus aequans (narrowing.integer.failure x), t |- nd.
      ipso (nd \disj _).
    + modus aequans (Integer.Law.narrowing.nat.failure z), e |- nonpositive.
      modus aequans (narrowing.integer.specification x z), t |- ex.
      leibniz ex, (embedding.introduction z) in |- *.
      simpl numerator in |- *.
      ipso (_ \disj nonpositive).
  - intro d.
    match d with | nd | nonpositive end.
    + modus aequans (narrowing.integer.failure x), nd |- t.
      leibniz t in |- *.
      quod idem est.
    + match (convert.into.integer x) with | None | Some z end |- t; try? [quod idem est].
      modus aequans (narrowing.integer.specification x z), t |- ex.
      leibniz ex, (embedding.introduction z) in nonpositive.
      simpl numerator in nonpositive.
      modus aequans (Integer.Law.narrowing.nat.failure z), nonpositive |- f.
      ipso f.
Qed.

End nat. (* Rational.Law.narrowing.nat *)

End narrowing. (* Rational.Law.narrowing *)

End Law. (* Rational.Law *)

End Rational. (* Rational *)

Abbreviation Rational := Rational.T.

Export (notations) Rational.

(* An [Integer] stands wherever a [Rational] is expected, and through it a
 * [Nat] or a [Nat0]; the conversion is printed where it happened.
 *)
Coercion Rational.convert.from.integer : Integer >-> Rational.
Add Printing Coercion Rational.convert.from.integer.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Rational.Law.order.strict.reflection) :: known ().

Instance Rational_comparable
  : Comparable Rational :=
  {| Setoid.Decidable.equal_to   := Rational.equal_to
   ; Setoid.Decidable.reflection := Rational.Law.equality.reflection |}.

Instance Rational_hash
  : Hash Rational :=
  {| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . Rational.hash.absorb |}.

Instance Rational_ordered
  : Ordered (<)%q :=
  {| Ordered.less_than     := Rational.less_than
   ; Ordered.reflection    := Rational.Law.order.strict.reflection
   ; Ordered.irreflexivity := Rational.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := Rational.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Rational.Law.order.strict.trichotomy |}.

Instance Rational_add_monoid : Monoid Rational.add Rational.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Rational.Law.addition.associativity |} |}
   ; Monoid.identity := Rational.Law.addition.identity |}.

Instance Rational_add_commutative : Commutative Rational.add :=
  {| Commutative.commutativity := Rational.Law.addition.commutativity |}.

Instance Rational_mul_monoid : Monoid Rational.mul Rational.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Rational.Law.multiplication.associativity |} |}
   ; Monoid.identity := Rational.Law.multiplication.identity |}.

Instance Rational_mul_commutative : Commutative Rational.mul :=
  {| Commutative.commutativity := Rational.Law.multiplication.commutativity |}.

Instance Rational_add_group
  : Group Rational.add Rational.Zero Rational.negate :=
  {| Group.monoid  := Rational_add_monoid
   ; Group.inverse := Rational.Law.addition.inverse |}.

Instance Rational_add_abelian_group
  : Group.Abelian Rational.add Rational.Zero Rational.negate :=
  {| Group.Abelian.group       := Rational_add_group
   ; Group.Abelian.commutativity := Rational_add_commutative |}.

Instance Rational_ring
  : Ring Rational.add Rational.Zero Rational.negate
      Rational.mul Rational.One :=
  {| Ring.abelian_group  := Rational_add_abelian_group
   ; Ring.monoid         := Rational_mul_monoid
   ; Ring.distributivity :=
      {| Distributive.distributivity := Rational.Law.multiplication.distributivity.over.addition |} |}.

Instance Rational_field
  : Field Rational.add Rational.Zero Rational.negate
      Rational.mul Rational.One Rational.reciprocal :=
  {| Field.ring          := Rational_ring
   ; Field.commutativity := Rational_mul_commutative
   ; Field.inversion     := Rational.Law.reciprocal.inversion
   ; Field.nontriviality := Rational.Law.nontriviality |}.
