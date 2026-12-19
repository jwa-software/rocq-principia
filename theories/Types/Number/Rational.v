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
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Tactic.UNFOLD.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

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

#[export]
Abbreviation Rational := T.

(* The type written as a word. *)
#[global]
Notation "\Rational" := T (only parsing)
  : principia_type_scope.

(* Rational.make *)
(* [\Integer -> \Nat -> \Rational] *)
Definition make := \fun (n : \Integer) (d : \Nat) .
  let n' := Integer.abs n
  in
  let g  := Nat0.gcd.nat n' d
  in
  let numerator   := (n \div g)
  in
  let denominator := Nat0.quotient.nat.exact d g (Nat0.Law.gcd.nat.right.divisibility n' d)
  in
  Rational.introduction numerator denominator (Integer.Law.division.exhaustiveness n d).

(* Rational.numerator *)
(* [\Rational -> \Integer] *)
Definition numerator := \fun (x : \Rational) .
match x with
| Rational.introduction n _ _ => n
end.

(* Rational.denominator *)
(* [\Rational -> \Nat] *)
Definition denominator := \fun (x : \Rational) .
match x with
| Rational.introduction _ d _ => d
end.

(* Rational.Zero *)
(* [\Rational] *)
Definition Zero :=
  Rational.introduction Integer.Zero Nat.One
    (Nat0.Law.gcd.nat.zero
      (Integer.abs Integer.Zero)
      (Nat.One)
      ((refl Nat0.Zero)
        : (Integer.abs Integer.Zero \modulo Nat.One) = Nat0.Zero)).

(* Rational.One *)
(* [\Rational] *)
Definition One :=
  Rational.introduction 1%z Nat.One
    (Nat0.Law.gcd.nat.zero
      (Integer.abs 1%z)
      (Nat.One)
      ((refl Nat0.Zero)
        : (Integer.abs 1%z \modulo Nat.One) = Nat0.Zero)).

(* Rational.negate *)
(* [\Rational -> \Rational] *)
Definition negate := \fun (x : \Rational) .
  let n := \negate (numerator x) in
  let d := denominator x in
  make n d.

#[export]
Instance Rational_negate
  : Negate \Rational \Rational :=
  {| Negate.negate := negate |}.

(* Rational.add *)
(* [\Rational -> \Rational -> \Rational] *)
Definition add := \fun (x : \Rational) (y : \Rational) .
  let nx := numerator x in
  let ny := numerator y in
  let dx := denominator x in
  let dy := denominator y in
  let dx' := (dx \into \Integer) in
  let dy' := (dy \into \Integer) in
  let n := (nx \mul dy' \add ny \mul dx') in
  let d := (dx \mul dy) in
  make n d.

#[export]
Instance Rational_add
  : Add \Rational \Rational \Rational :=
  {| Add.add := add |}.

(* Rational.sub *)
(* [\Rational -> \Rational -> \Rational] *)
Definition sub := \fun (x : \Rational) (y : \Rational) . let y := \negate y in x \add y.

#[export]
Instance Rational_sub
  : Sub \Rational \Rational \Rational :=
  {| Sub.sub := sub |}.

(* Rational.mul *)
(* [\Rational -> \Rational -> \Rational] *)
Definition mul := \fun (x : \Rational) (y : \Rational) .
  let n := (numerator x \mul numerator y)
  in
  let d := (denominator x \mul  denominator y)
  in
  make n d.

#[export]
Instance Rational_mul
  : Mul \Rational \Rational \Rational :=
  {| Mul.mul := mul |}.

(* x/y -> y/x *)
(* Rational.inverse *)
(* [\Rational -> Option \Rational] *)
Definition inverse := \fun (x : \Rational) .
  let n := numerator   x in
  let d := denominator x in
  match n with
  | Integer.Negative n => let d := Integer.Negative d in Some (make d n)
  | Integer.Zero       => None
  | Integer.Positive n => let d := (d \into \Integer) in Some (make d n)
  end.

(* [inverse] made total, for [Field]: [Zero], which has no inverse, is sent
 * to [Zero].
 *)
(* Rational.reciprocal *)
(* [\Rational -> \Rational] *)
Definition reciprocal := \fun (x : \Rational) .
  match inverse x with
  | Some y => y
  | None   => Zero
  end.

(* Rational.LessThan *)
(* [\Rational -> \Rational -> \Prop] *)
Definition LessThan := \fun (x : \Rational) (y : \Rational) .
  (numerator x \mul (denominator y \into \Integer)
    < numerator y \mul (denominator x \into \Integer))%z.

#[global]
Notation "x < y" := (LessThan x y) (only parsing)
  : principia_rational_scope.

(* Rational.LessThanOrEqualTo *)
(* [\Rational -> \Rational -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

#[global]
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_rational_scope.
#[global]
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_rational_scope.
#[global]
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_rational_scope.

#[global]
Notation "'(<)'" := LessThan (only parsing)
  : principia_rational_scope.
#[global]
Notation "'(>)'" := (\swap LessThan) (only parsing)
  : principia_rational_scope.
#[global]
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_rational_scope.
#[global]
Notation "'(>=)'" := (\swap LessThanOrEqualTo) (only parsing)
  : principia_rational_scope.

(* Rational.equal_to *)
(* [\Rational -> \Rational -> \Bool] *)
Definition equal_to := \fun (x : \Rational) (y : \Rational) .
  ((numerator x \mul (denominator y \into \Integer))
    == (numerator y \mul (denominator x \into \Integer))).

Module hash. (* Rational.hash *)

(* [x] read into a hasher: its numerator, then its denominator. A value is
 * in lowest terms, so equal values give the same bits.
 *)
(* Rational.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> \Rational -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : \Rational) (s : S) .
  Nat.hash.absorb (denominator x) (Integer.hash.absorb (numerator x) s).

End hash. (* Rational.hash *)

(* Rational.less_than *)
(* [\Rational -> \Rational -> \Bool] *)
Definition less_than := \fun (x : \Rational) (y : \Rational) .
  ((numerator x \mul (denominator y \into \Integer))
    \precedes (numerator y \mul (denominator x \into \Integer))).

(* [\negate z] below zero, [z] otherwise. *)
(* Rational.abs *)
(* [\Rational -> \Rational] *)
Definition abs := \fun (z : \Rational) .
  match less_than z Zero with
  | true  => \negate z
  | false => z
  end.

(* The conversions down: an [Integer] only from a denominator of one, and from there on as the
 * conversions of [Integer] go.
 *)
#[export]
Instance Rational_into_option_integer
  : \Rational \Into Option \Integer :=
  {| Into.into :=
      \fun (x : \Rational) .
        match denominator x with
        | Nat.One         => Some (numerator x)
        | Nat.Successor _ => None
        end |}.

#[export]
Instance Rational_into_option_nat0
  : \Rational \Into Option \Nat0 :=
  {| Into.into :=
      \fun (x : \Rational) .
        match x \into Option \Integer with
        | None   => None
        | Some z => z \into Option \Nat0
        end |}.

#[export]
Instance Rational_into_option_nat
  : \Rational \Into Option \Nat :=
  {| Into.into :=
      \fun (x : \Rational) .
        match x \into Option \Integer with
        | None   => None
        | Some z => z \into Option \Nat
        end |}.

#[export]
Instance Integer_into_rational
  : \Integer \Into \Rational :=
  {| Into.into := \fun (n : \Integer) . make n Nat.One |}.

#[local]
Open Scope principia_rational_scope.

Module Law. (* Rational.Law *)

(* Rational.Law.extensionality *)
Theorem extensionality
  : \forall (x : \Rational) (y : \Rational),
      numerator x = numerator y
      -> denominator x = denominator y
      -> x = y.
Proof.
  intros x y.
  match x with | n1 d1 h1 end.
  match y with | n2 d2 h2 end.
  unfold numerator, denominator in |- *.
  intros e1 e2.
  match e1 with end.
  match e2 with end.
  leibniz (Nat.Law.equality.uniqueness
            (Nat0.gcd.nat (Integer.abs n1) d1) Nat.One h1 h2) in |- *.
  quod idem est.
Qed.

(* Rational.Law.irreducibility *)
Theorem irreducibility
  : \forall (x : \Rational),
      Nat0.gcd.nat (Integer.abs (numerator x)) (denominator x)
      = Nat.One.
Proof.
  intro x.
  match x with | n d h end.
  unfold numerator, denominator in |- *.
  ipso h.
Qed.


Module making. (* Rational.Law.making *)

(* Rational.Law.making.retraction *)
Theorem retraction
  : \forall (x : \Rational), make (numerator x) (denominator x) = x.
Proof.
  intro x.
  match x with | n d h end.
  unfold numerator, denominator in |- *.

  lemma whole : (n \div Nat.One) = n.
  {
    let proof e := Integer.Law.division.exactness
                  n Nat.One
                  (Nat0.Law.divisibility.bottom (Integer.abs n)).
    let proof i := Integer.Law.multiplication.right.identity
                  (n \div Nat.One).
    symm in i.
    ipso (trans i, e).
  }

  lemma undivided : ((d \into \Nat0) \div (Nat.One))
          = (d \into \Nat0).
  {
    let proof e := Nat0.Law.division.exactness
                  (d \into \Nat0) (Nat.One)
                  (Nat0.Law.divisibility.bottom (d \into \Nat0)).
    let proof i := Nat0.Law.multiplication.right.identity
                  ((d \into \Nat0) \div (Nat.One)).
    symm in i.
    ipso (trans i, e).
  }

  lemma same : ((d \into \Nat0) \div Nat0.gcd.nat (Integer.abs n) d)
          = ((d \into \Nat0) \div (Nat.One)).
  {
    leibniz h in |- *.
    quod idem est.
  }

  lemma top : numerator (make &n &d) = numerator (Rational.introduction &n &d &h).
  {
    unfold make      in |- *.
    unfold numerator in |- *.
    leibniz h in |- *.
    ipso whole.
  }
  lemma bottom : denominator (make &n &d) = denominator (Rational.introduction &n &d &h).
  {
    unfold make        in |- *.
    unfold denominator in |- *.
    let proof c := Nat0.Law.quotient.nat.exact.congruence
                  d (Nat0.gcd.nat (Integer.abs n) d)
                  (Nat0.Law.gcd.nat.right.divisibility (Integer.abs n) d)
                  d Nat.One
                  (Nat0.Law.divisibility.bottom (d \into \Nat0))
                  same.
    let proof s := Nat0.Law.quotient.nat.exact.specification
                  d Nat.One
                  (Nat0.Law.divisibility.bottom (d \into \Nat0)).
    leibniz (Nat0.Law.conversion.from.nat.computation &d) in &undivided.
    leibniz undivided in s.
    let proof inj := Nat0.Law.positive.injectivity s.
    ipso (trans c, inj).
  }
  ipso (extensionality _ _ &top &bottom).
Qed.

(* Rational.Law.making.invariance *)
Theorem invariance
  : \forall (n : \Integer) (d : \Nat) (k : \Nat),
      make ((k \into \Integer) \mul n) (k \mul d) = make n d.
Proof.
  intros n d k.

  lemma common : Nat0.gcd.nat
              (Integer.abs ((k \into \Integer) \mul n))
              (k \mul d)
          = (k \mul Nat0.gcd.nat (Integer.abs n) d).
  {
    let proof am := Integer.Law.multiplication.magnitude (k \into \Integer) n.
    leibniz am in |- *.
    let proof gd := Nat0.Law.gcd.nat.left.distributivity.multiplication
                  k d (Integer.abs n).
    symm in gd.
    ipso gd.
  }

  unfold make in |- *.

  lemma top : ((k \into \Integer) \mul n \div Nat0.gcd.nat
                (Integer.abs ((k \into \Integer) \mul n))
                (k \mul d))%z
          = (n \div Nat0.gcd.nat (Integer.abs n) d).
  {
    leibniz common in |- *.
    let proof facto := Integer.Law.division.invariance
      n (Nat0.gcd.nat (Integer.abs n) d) k.
    ipso facto.
  }

  lemma bottom : Nat0.quotient.nat.exact
                (k \mul d)
                (Nat0.gcd.nat
                  (Integer.abs ((k \into \Integer) \mul n))
                  (k \mul d))
                (Nat0.Law.gcd.nat.right.divisibility
                  (Integer.abs ((k \into \Integer) \mul n))
                  (k \mul d))
          = Nat0.quotient.nat.exact
                d
                (Nat0.gcd.nat (Integer.abs n) d)
                (Nat0.Law.gcd.nat.right.divisibility (Integer.abs n) d).
  {
    lemma quotients
      : (((&k \mul &d : \Nat) \into \Nat0)
        \div Nat0.gcd.nat (Integer.abs ((k \into \Integer) \mul &n)) (&k \mul &d))%n0
        = ((d \into \Nat0) \div Nat0.gcd.nat (Integer.abs &n) &d).
    {
      leibniz common in |- *.
      let proof inv := Nat0.Law.division.invariance
                    (d \into \Nat0)
                    (Nat0.gcd.nat (Integer.abs n) d) k.
      ipso inv.
    }
    ipso (Nat0.Law.quotient.nat.exact.congruence _ _ _ _ _ _ &quotients).
  }

  let proof facto := extensionality
    (make ((k \into \Integer) \mul &n) (&k \mul &d))
    (make &n &d)
    &top &bottom.
  ipso facto.
Qed.

(* Rational.Law.making.proportionality *)
Theorem proportionality
  : \forall (a : \Integer) (b : \Nat),
      (numerator (make a b) \mul (b \into \Integer))
      = (a \mul (denominator (make a b) \into \Integer)).
Proof.
  intros a b.
  unfold make in |- *.
  unfold numerator, denominator in |- *.

  lemma bottom : (Nat0.quotient.nat.exact
                b (Nat0.gcd.nat (Integer.abs a) b)
                (Nat0.Law.gcd.nat.right.divisibility (Integer.abs a) b)
              \mul Nat0.gcd.nat (Integer.abs a) b)
          = b.
  {
    let proof s := Nat0.Law.quotient.nat.exact.specification
                  b (Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.Law.gcd.nat.right.divisibility
                    (Integer.abs a) b).
    let proof e := Nat0.Law.division.exactness
                  (b \into \Nat0)
                  (Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.Law.gcd.nat.right.divisibility
                    (Integer.abs a) b).
    symm in s.
    leibniz (Nat0.Law.conversion.from.nat.computation &b) in &e.
    leibniz s in e.
    ipso (Nat0.Law.positive.injectivity e).
  }

  lemma lifted : (b \into \Integer)
          = ((Nat0.quotient.nat.exact
                    b (Nat0.gcd.nat (Integer.abs a) b)
                    (Nat0.Law.gcd.nat.right.divisibility
                      (Integer.abs a) b) \into \Integer)
                        \mul (Nat0.gcd.nat (Integer.abs a) b \into \Integer)).
  {
    congru (\into \Integer), &bottom |- c.
    symm in c.
    ipso c.
  }

  lemma whole : ((a \div Nat0.gcd.nat (Integer.abs a) b)
                \mul (Nat0.gcd.nat (Integer.abs a) b \into \Integer))
          = a.
  {
    let proof facto := Integer.Law.division.exactness
      a (Nat0.gcd.nat (Integer.abs a) b)
      (Nat0.Law.gcd.nat.left.divisibility (Integer.abs a) b).
    ipso facto.
  }

  leibniz lifted in |- *.
  leibniz (Integer.Law.multiplication.commutativity
            (Nat0.quotient.nat.exact
                b (Nat0.gcd.nat (Integer.abs a) b)
                (Nat0.Law.gcd.nat.right.divisibility (Integer.abs a) b) \into \Integer)
            (Nat0.gcd.nat (Integer.abs a) b \into \Integer))
    in |- *.
  let proof assoc := symm
                (Integer.Law.multiplication.associativity
                  (a \div Nat0.gcd.nat (Integer.abs a) b)
                  (Nat0.gcd.nat (Integer.abs a) b \into \Integer)
                  (Nat0.quotient.nat.exact
                      b (Nat0.gcd.nat (Integer.abs a) b)
                      (Nat0.Law.gcd.nat.right.divisibility
                        (Integer.abs a) b) \into \Integer)).
  leibniz assoc in |- *.
  leibniz whole in |- *.
  quod idem est.
Qed.

(* Rational.Law.making.characterisation *)
Theorem characterisation
  : \forall (a : \Integer) (b : \Nat) (c : \Integer) (d : \Nat),
      make a b = make c d
      \Biconditional (a \mul (d \into \Integer))
        = (c \mul (b \into \Integer)).
Proof.
  intros a b c d.

  lemma swap : \forall (x : \Integer) (y : \Integer) (z : \Integer),
              (x \mul y \mul z)
              = (x \mul z \mul y).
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
  unfold numerator, denominator in P1, P2.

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
    unfold numerator   in hp.
    unfold denominator in hq.
    leibniz hp in P1.
    leibniz hq in P1.

    lemma Q1 : (r \mul (b \into \Integer) \mul (d \into \Integer))
                = (a \mul (s \into \Integer) \mul (d \into \Integer)).
    {
      leibniz P1 in |- *.
      quod idem est.
    }

    lemma Q2 : (r \mul (d \into \Integer) \mul (b \into \Integer))
                = (c \mul (s \into \Integer) \mul (b \into \Integer)).
    {
      leibniz P2 in |- *.
      quod idem est.
    }

    leibniz (swap r (b \into \Integer) (d \into \Integer)) in Q1.
    symm in Q1.
    let proof Q := trans Q1, Q2.
    leibniz (swap a (s \into \Integer) (d \into \Integer)) in Q.
    leibniz (swap c (s \into \Integer) (b \into \Integer)) in Q.
    leibniz (Integer.Law.multiplication.commutativity
              (a \mul (d \into \Integer))
              (s \into \Integer)) in Q.
    leibniz (Integer.Law.multiplication.commutativity
              (c \mul (b \into \Integer))
              (s \into \Integer)) in Q.
    let proof facto := Integer.Law.multiplication.cancellation
      (s \into \Integer) (a \mul (d \into \Integer))
      (c \mul (b \into \Integer)) nzs Q.
    ipso facto.

  - intro e.

    lemma nzbd : \neg (((b \into \Integer) \mul (d \into \Integer))
            = Integer.Zero).
    {
      quod est absurdum.
    }

    lemma widened : (p \mul (s \into \Integer) \mul ((b \into \Integer) \mul (d \into \Integer)))
            = (r \mul (q \into \Integer) \mul ((b \into \Integer) \mul (d \into \Integer))).
    {
      leibniz (Integer.Law.multiplication.interchange
                p (s \into \Integer) (b \into \Integer) (d \into \Integer)) in |- *.
      leibniz P1 in |- *.
      leibniz (Integer.Law.multiplication.commutativity
                (s \into \Integer) (d \into \Integer)) in |- *.
      leibniz (Integer.Law.multiplication.interchange
                a (q \into \Integer) (d \into \Integer) (s \into \Integer)) in |- *.
      leibniz e in |- *.
      leibniz (Integer.Law.multiplication.commutativity
                (q \into \Integer) (s \into \Integer)) in |- *.
      leibniz (Integer.Law.multiplication.interchange
                c (b \into \Integer) (s \into \Integer) (q \into \Integer)) in |- *.
      let proof P2' := symm P2.
      leibniz P2' in |- *.
      leibniz (Integer.Law.multiplication.commutativity
                (b \into \Integer) (q \into \Integer)) in |- *.
      leibniz (Integer.Law.multiplication.interchange
                r (d \into \Integer) (q \into \Integer) (b \into \Integer)) in |- *.
      leibniz (Integer.Law.multiplication.commutativity
                (d \into \Integer) (b \into \Integer)) in |- *.
      quod idem est.
    }

    leibniz (Integer.Law.multiplication.commutativity
              (p \mul (s \into \Integer))
              ((b \into \Integer) \mul (d \into \Integer))) in widened.
    leibniz (Integer.Law.multiplication.commutativity
              (r \mul (q \into \Integer))
              ((b \into \Integer) \mul (d \into \Integer))) in widened.
    let proof cross := Integer.Law.multiplication.cancellation
                  ((b \into \Integer) \mul (d \into \Integer))
                  (p \mul (s \into \Integer))
                  (r \mul (q \into \Integer))
                  nzbd widened.

    euclid Integer.abs &p \mul (&s \into \Nat0)
      = Integer.abs &p \mul Integer.abs (&s \into \Integer)
          per definitionem
      = Integer.abs (&p \mul (&s \into \Integer))
          per Integer.Law.multiplication.magnitude &p (&s \into \Integer)
      = Integer.abs (&r \mul (&q \into \Integer))
          per &cross
      = Integer.abs &r \mul Integer.abs (&q \into \Integer)
          per Integer.Law.multiplication.magnitude &r (&q \into \Integer)
      = Integer.abs &r \mul (&q \into \Nat0)
          per definitionem
      |- m.

    lemma coprime1 : Nat0.gcd (q \into \Nat0) (Integer.abs p)
            = 1%n0.
    {
      let proof g := Nat0.Law.gcd.nat.specification q (Integer.abs p).
      leibniz I1 in g.
      leibniz (symm (Nat0.Law.conversion.from.nat.computation &q)) in &g.
      leibniz (Nat0.Law.gcd.commutativity
                (Integer.abs p) (q \into \Nat0)) in g.
      ipso g.
    }

    lemma coprime2 : Nat0.gcd (s \into \Nat0) (Integer.abs r)
            = 1%n0.
    {
      let proof g := Nat0.Law.gcd.nat.specification s (Integer.abs r).
      leibniz I2 in g.
      leibniz (symm (Nat0.Law.conversion.from.nat.computation &s)) in &g.
      leibniz (Nat0.Law.gcd.commutativity (Integer.abs r)
                (s \into \Nat0)) in g.
      ipso g.
    }

    lemma qs : Nat0.Divides (q \into \Nat0) (s \into \Nat0).
    {
      let proof h := Nat0.Law.divisibility.multiplication.closure
                    (q \into \Nat0) (q \into \Nat0)
                    (Integer.abs r)
                    (Nat0.Law.divisibility.reflexivity (q \into \Nat0)).
      leibniz (Nat0.Law.multiplication.commutativity
                (q \into \Nat0) (Integer.abs r)) in h.
      let proof m' := symm m.
      leibniz m' in h.
      let proof facto := Nat0.Law.gcd.multiplication.cancellation
        (q \into \Nat0) (Integer.abs p)
        (s \into \Nat0) h coprime1.
      ipso facto.
    }

    lemma sq : Nat0.Divides (s \into \Nat0) (q \into \Nat0).
    {
      let proof h := Nat0.Law.divisibility.multiplication.closure
                    (s \into \Nat0) (s \into \Nat0)
                    (Integer.abs p)
                    (Nat0.Law.divisibility.reflexivity (s \into \Nat0)).
      leibniz (Nat0.Law.multiplication.commutativity
                (s \into \Nat0) (Integer.abs p)) in h.
      leibniz m in h.
      let proof facto := Nat0.Law.gcd.multiplication.cancellation
        (s \into \Nat0) (Integer.abs r)
        (q \into \Nat0) h coprime2.
      ipso facto.
    }

    let proof hq := Nat0.Law.positive.injectivity (Nat0.Law.divisibility.antisymmetry qs sq).
    leibniz hq in cross.
    leibniz (Integer.Law.multiplication.commutativity p (s \into \Integer)) in cross.
    leibniz (Integer.Law.multiplication.commutativity r (s \into \Integer)) in cross.
    let proof hp := Integer.Law.multiplication.cancellation (s \into \Integer) p r nzs cross.
    let proof facto := extensionality
      (Rational.introduction &p &q &I1) (Rational.introduction &r &s &I2)
      &hp &hq.
    ipso facto.
Qed.

(* Rational.Law.making.annihilation *)
Theorem annihilation
  : \forall (b : \Nat), make Integer.Zero b = Zero.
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

  lemma cross : (Integer.Zero \mul 1%z)
          = (Integer.Zero \mul (b \into \Integer)).
  {
    leibniz (Integer.Law.multiplication.left.annihilation 1%z)                in |- *.
    leibniz (Integer.Law.multiplication.left.annihilation (b \into \Integer)) in |- *.
    quod idem est.
  }

  let proof criterion := making.characterisation Integer.Zero b Integer.Zero Nat.One.
  modus aequans criterion, cross |- joined.
  ipso (trans joined, unit).
Qed.

Module addition. (* Rational.Law.making.addition *)

(* Rational.Law.making.addition.homomorphism *)
Theorem homomorphism
  : \forall (a : \Integer) (b : \Nat) (c : \Integer) (d : \Nat),
      (make a b) \add (make c d)
      = make (a \mul (d \into \Integer) \add c \mul (b \into \Integer))
            (b \mul d).
Proof.
  intros a b c d.

  let proof P1 := making.proportionality a b.
  let proof P2 := making.proportionality c d.

  match (make a b) with | p q I1 end |- E1.
  match (make c d) with | r s I2 end |- E2.
  unfold numerator, denominator in P1, P2.

  let b' := (&b \into \Integer) in *.
  let d' := (&d \into \Integer) in *.
  let q' := (&q \into \Integer) in *.
  let s' := (&s \into \Integer) in *.

  lemma first : (p \mul s' \mul (b' \mul d'))
          = (a \mul d' \mul (q' \mul s')).
  {
    euclid (p \mul s') \mul (b' \mul d')
      = (p \mul b') \mul (s' \mul d') per Integer.Law.multiplication.interchange p s' b' d'
      = (a \mul q') \mul (s' \mul d') per P1
      = (a \mul q') \mul (d' \mul s') per Integer.Law.multiplication.commutativity s' d'
      = (a \mul d') \mul (q' \mul s') per Integer.Law.multiplication.interchange a q' d' s'.
  }

  lemma second : (r \mul q' \mul (b' \mul d'))
          = (c \mul b' \mul (q' \mul s')).
  {
    euclid (r \mul q') \mul (b' \mul d')
      = (r \mul q') \mul (d' \mul b') per Integer.Law.multiplication.commutativity b' d'
      = (r \mul d') \mul (q' \mul b') per Integer.Law.multiplication.interchange r q' d' b'
      = (c \mul s') \mul (q' \mul b') per P2
      = (c \mul s') \mul (b' \mul q') per Integer.Law.multiplication.commutativity q' b'
      = (c \mul b') \mul (s' \mul q') per Integer.Law.multiplication.interchange c s' b' q'
      = (c \mul b') \mul (q' \mul s') per Integer.Law.multiplication.commutativity s' q'.
  }

  lemma cross : ((p \mul s' \add r \mul q') \mul ((b \mul d : \Nat) \into \Integer))
          = ((a \mul d' \add c \mul b') \mul ((q \mul s : \Nat) \into \Integer)).
  {
    lemma facto
      : ((&p \mul &s' \add &r \mul &q') \mul (&b' \mul &d'))
        = ((&a \mul &d' \add &c \mul &b') \mul (&q' \mul &s')).
    {
      leibniz (Integer.Law.multiplication.right.distributivity.over.addition
                (b' \mul d') (p \mul s') (r \mul q')) in |- *.
      leibniz (Integer.Law.multiplication.right.distributivity.over.addition
                (q' \mul s') (a \mul d') (c \mul b')) in |- *.
      leibniz first  in |- *.
      leibniz second in |- *.
      quod idem est.
    }
    ipso facto.
  }

  let proof criterion := making.characterisation
                (p \mul s' \add r \mul q')
                (q \mul s)
                (a \mul d' \add c \mul b')
                (b \mul d).
  modus aequans criterion, cross |- joined.
  ipso joined.
Qed.

End addition. (* Rational.Law.making.addition *)

Module multiplication. (* Rational.Law.making.multiplication *)

(* Rational.Law.making.multiplication.homomorphism *)
Theorem homomorphism
  : \forall (a : \Integer) (b : \Nat) (c : \Integer) (d : \Nat),
    (make a b) \mul (make c d) = make (a \mul c) (b \mul d).
Proof.
  intros a b c d.

  let proof P1 := making.proportionality a b.
  let proof P2 := making.proportionality c d.

  match (make a b) with | p q I1 end |- E1.
  match (make c d) with | r s I2 end |- E2.
  unfold numerator, denominator in P1, P2.

  lemma cross : (p \mul r \mul ((b \mul d : \Nat) \into \Integer))
          = (a \mul c \mul ((q \mul s : \Nat) \into \Integer)).
  {
    lemma facto
      : (&p \mul &r \mul ((b \into \Integer) \mul (d \into \Integer)))
        = (&a \mul &c \mul ((q \into \Integer) \mul (s \into \Integer))).
    {
      leibniz (Integer.Law.multiplication.interchange
                p r (b \into \Integer) (d \into \Integer)) in |- *.
      leibniz P1 in |- *.
      leibniz P2 in |- *.
      leibniz (Integer.Law.multiplication.interchange
                a (q \into \Integer) c (s \into \Integer)) in |- *.
      quod idem est.
    }
    ipso facto.
  }

  let proof criterion := making.characterisation
                (p \mul r) (q \mul s)
                (a \mul c) (b \mul d).
  modus aequans criterion, cross |- joined.
  ipso joined.
Qed.

End multiplication. (* Rational.Law.making.multiplication *)

Module negation. (* Rational.Law.making.negation *)

(* Rational.Law.making.negation.homomorphism *)
Theorem homomorphism
  : \forall (a : \Integer) (b : \Nat),
      \negate (make a b) = make (\negate a) b.
Proof.
  intros a b.

  let proof P1 := making.proportionality a b.

  match (make a b) with | p q I1 end |- E1.
  unfold numerator, denominator in P1.

  lemma cross : ((\negate p) \mul (b \into \Integer))
          = ((\negate a) \mul (q \into \Integer)).
  {
    euclid (\negate p) \mul (b \into \Integer)
      = \negate (p \mul (b \into \Integer)) per Integer.Law.multiplication.left.negation p (b \into \Integer)
      = \negate (a \mul (q \into \Integer)) per P1
      = (\negate a) \mul (q \into \Integer)
        per Integer.Law.multiplication.left.negation a (q \into \Integer).
  }

  let proof criterion := making.characterisation
                (\negate p) q (\negate a) b.
  modus aequans criterion, cross |- joined.
  ipso joined.
Qed.

End negation. (* Rational.Law.making.negation *)

Module order. (* Rational.Law.making.order *)

Module strict. (* Rational.Law.making.order.strict *)

(* Rational.Law.making.order.strict.characterisation *)
Theorem characterisation
  : \forall (a : \Integer) (b : \Nat) (c : \Integer) (d : \Nat),
      LessThan (make a b) (make c d)
      \Biconditional Integer.LessThan (a \mul (d \into \Integer)) (c \mul (b \into \Integer)).
Proof.
  intros a b c d.
  let proof P1 := making.proportionality a b.
  let proof P2 := making.proportionality c d.
  unfold ( _ < _ ) in |- *.
  let p := numerator   (make &a &b) in *.
  let q := denominator (make &a &b) in *.
  let r := numerator   (make &c &d) in *.
  let s := denominator (make &c &d) in *.

  lemma scaling : \forall (m : \Integer) (n : \Integer) (k : \Nat),
              (m < n)%z
              \Biconditional (m \mul (k \into \Integer)
                  < n \mul (k \into \Integer))%z.
  {
    intros m n k.
    divide et impera.
    - intro h.
      let proof h'
        := Integer.Law.multiplication.left.order.strict.monotonicity
          (&k \into \Integer) &m &n (Integer.Law.order.sign.positivity &k) &h.
      leibniz
        -> (Integer.Law.multiplication.commutativity (&k \into \Integer) &m),
        -> (Integer.Law.multiplication.commutativity (&k \into \Integer) &n)
        in &h'.
      ipso &h'.
    - intro h.
      match (Ordered.trichotomy &m &n) with | below | rest end.
      + ipso &below.
      + match &rest with | equal | above end.
        * leibniz &equal in &h.
          ex (Integer.Law.order.strict.irreflexivity (&n \mul (k \into \Integer)) &h)
            quodlibet.
        * let proof back
            := Integer.Law.multiplication.left.order.strict.monotonicity
              (&k \into \Integer) &n &m (Integer.Law.order.sign.positivity &k) &above.
          leibniz
            -> (Integer.Law.multiplication.commutativity (&k \into \Integer) &n),
            -> (Integer.Law.multiplication.commutativity (&k \into \Integer) &m)
            in &back.
          let proof loop := Integer.Law.order.strict.transitivity &h &back.
          ex (Integer.Law.order.strict.irreflexivity (&m \mul (k \into \Integer)) &loop)
            quodlibet.
  }

  lemma left_side
    : (&p \mul (s \into \Integer) \mul ((&b \mul &d : \Nat) \into \Integer))
      = (&a \mul (d \into \Integer) \mul ((&q \mul &s : \Nat) \into \Integer)).
  {
    leibniz
      -> (Integer.Law.conversion.from.nat.computation (&b \mul &d)),
      -> (Integer.Law.conversion.from.nat.computation (&q \mul &s))
      in |- *.
    leibniz
      <- (Integer.Law.multiplication.positive.homomorphism &b &d),
      <- (Integer.Law.multiplication.positive.homomorphism &q &s)
      in |- *.
    leibniz
      <- (Integer.Law.conversion.from.nat.computation &b),
      <- (Integer.Law.conversion.from.nat.computation &d),
      <- (Integer.Law.conversion.from.nat.computation &q),
      <- (Integer.Law.conversion.from.nat.computation &s)
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &p (&s \into \Integer) (&b \into \Integer) (&d \into \Integer)) in |- *.
    leibniz &P1 in |- *.
    leibniz (Integer.Law.multiplication.commutativity (&s \into \Integer) (&d \into \Integer))
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &a (&q \into \Integer) (&d \into \Integer) (&s \into \Integer)) in |- *.
    quod idem est.
  }

  lemma right_side
    : (&r \mul (q \into \Integer) \mul ((&b \mul &d : \Nat) \into \Integer))
      = (&c \mul (b \into \Integer) \mul ((&q \mul &s : \Nat) \into \Integer)).
  {
    leibniz
      -> (Integer.Law.conversion.from.nat.computation (&b \mul &d)),
      -> (Integer.Law.conversion.from.nat.computation (&q \mul &s))
      in |- *.
    leibniz
      <- (Integer.Law.multiplication.positive.homomorphism &b &d),
      <- (Integer.Law.multiplication.positive.homomorphism &q &s)
      in |- *.
    leibniz
      <- (Integer.Law.conversion.from.nat.computation &b),
      <- (Integer.Law.conversion.from.nat.computation &d),
      <- (Integer.Law.conversion.from.nat.computation &q),
      <- (Integer.Law.conversion.from.nat.computation &s)
      in |- *.
    leibniz (Integer.Law.multiplication.commutativity (&b \into \Integer) (&d \into \Integer))
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &r (&q \into \Integer) (&d \into \Integer) (&b \into \Integer)) in |- *.
    leibniz &P2 in |- *.
    leibniz (Integer.Law.multiplication.commutativity (&q \into \Integer) (&b \into \Integer))
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &c (&s \into \Integer) (&b \into \Integer) (&q \into \Integer)) in |- *.
    leibniz (Integer.Law.multiplication.commutativity (&s \into \Integer) (&q \into \Integer))
      in |- *.
    quod idem est.
  }

  divide et impera.
  - intro h.
    modus aequans
      (&scaling (&p \mul (s \into \Integer)) (&r \mul (q \into \Integer))
                (&b \mul &d)),
      &h |- scaled.
    leibniz
      -> &left_side,
      -> &right_side
      in &scaled.
    modus aequans
      (&scaling (&a \mul (d \into \Integer)) (&c \mul (b \into \Integer))
                (&q \mul &s)),
      &scaled |- facto.
    ipso facto.
  - intro h.
    modus aequans
      (&scaling (&a \mul (d \into \Integer)) (&c \mul (b \into \Integer))
                (&q \mul &s)),
      &h |- scaled.
    leibniz
      <- &left_side,
      <- &right_side
      in &scaled.
    modus aequans
      (&scaling (&p \mul (s \into \Integer)) (&r \mul (q \into \Integer))
                (&b \mul &d)),
      &scaled |- facto.
    ipso facto.
Qed.

End strict. (* Rational.Law.making.order.strict *)

End order. (* Rational.Law.making.order *)

End making. (* Rational.Law.making *)

(* Rational.Law.characterisation *)
Theorem characterisation
  : \forall (x : \Rational) (y : \Rational),
      x = y
      \Biconditional (numerator x \mul (denominator y \into \Integer))
        = (numerator y \mul (denominator x \into \Integer)).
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
  : \forall (x : \Rational) (y : \Rational) (z : \Rational),
      (x \add y) \add z = x \add (y \add z).
Proof.
  intros x y z.

  lemma general : \forall (a : \Integer) (b : \Nat) (c : \Integer) (d : \Nat) (e : \Integer)
    (f : \Nat),
              ((make a b) \add (make c d)) \add (make e f)
            = (make a b) \add ((make c d) \add (make e f)).
  {
    intros a b c d e f.
    leibniz (making.addition.homomorphism a b c d) in |- *.
    leibniz (making.addition.homomorphism c d e f) in |- *.
    leibniz (making.addition.homomorphism
              (a \mul (d \into \Integer) \add c \mul (b \into \Integer))
              (b \mul d)
              e f) in |- *.
    leibniz (making.addition.homomorphism
              a b
              (c \mul (f \into \Integer) \add e \mul (d \into \Integer))
              (d \mul f)) in |- *.

    let b' := (&b \into \Integer) in *.
    let d' := (&d \into \Integer) in *.
    let f' := (&f \into \Integer) in *.

    lemma facto
      : make ((&a \mul &d' \add &c \mul &b') \mul &f' \add &e \mul (&b' \mul &d'))
            (&b \mul &d \mul &f)
        = make (&a \mul (&d' \mul &f') \add (&c \mul &f' \add &e \mul &d') \mul &b')
              (&b \mul (&d \mul &f)).
    {
      lemma tops : ((a \mul d' \add c \mul b') \mul (f') \add (e) \mul (b' \mul d'))
              = ((a) \mul (d' \mul f') \add (c \mul f' \add e \mul d') \mul (b')).
      {
        euclid (((a \mul d') \add (c \mul b')) \mul f') \add (e \mul (b' \mul d'))
          = (((a \mul d') \mul f') \add ((c \mul b') \mul f')) \add (e \mul (b' \mul d'))
              per Integer.Law.multiplication.right.distributivity.over.addition
                f' (a \mul d') (c \mul b')
          = ((a \mul d') \mul f') \add (((c \mul b') \mul f') \add (e \mul (b' \mul d')))
              per Integer.Law.addition.associativity
                (a \mul d' \mul f') (c \mul b' \mul f') (e \mul (b' \mul d'))
          = (a \mul (d' \mul f')) \add (((c \mul b') \mul f') \add (e \mul (b' \mul d')))
              per Integer.Law.multiplication.associativity a d' f'
          = (a \mul (d' \mul f')) \add ((c \mul (b' \mul f')) \add (e \mul (b' \mul d')))
              per Integer.Law.multiplication.associativity c b' f'
          = (a \mul (d' \mul f')) \add ((c \mul (f' \mul b')) \add (e \mul (b' \mul d')))
              per Integer.Law.multiplication.commutativity b' f'
          = (a \mul (d' \mul f')) \add ((c \mul (f' \mul b')) \add (e \mul (d' \mul b')))
              per Integer.Law.multiplication.commutativity b' d'
          = (a \mul (d' \mul f')) \add ((c \mul (f' \mul b')) \add ((e \mul d') \mul b'))
              per Integer.Law.multiplication.associativity e d' b'
          = (a \mul (d' \mul f')) \add (((c \mul f') \mul b') \add ((e \mul d') \mul b'))
              per Integer.Law.multiplication.associativity c f' b'
          = (a \mul (d' \mul f')) \add (((c \mul f') \add (e \mul d')) \mul b')
              per Integer.Law.multiplication.right.distributivity.over.addition
                b' (c \mul f') (e \mul d').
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
  : \forall (x : \Rational) (y : \Rational), x \add y = y \add x.
Proof.
  intros x y.
  unfold (_ \add _) in |- *.
  simpl.
  unfold add in |- *.
  leibniz (Integer.Law.addition.commutativity
            (numerator x \mul (denominator y \into \Integer))
            (numerator y \mul (denominator x \into \Integer))) in |- *.
  leibniz (Nat.Law.multiplication.commutativity (denominator x) (denominator y)) in |- *.
  quod idem est.
Qed.

Module left. (* Rational.Law.addition.left *)

(* Rational.Law.addition.left.identity *)
Theorem identity : \forall (x : \Rational), Zero \add x = x.
Proof.
  intro x.
  lemma facto
    : make
      (Integer.Zero \mul (denominator &x \into \Integer) \add numerator &x \mul 1%z)
          (denominator &x)
      = &x.
  {
    leibniz (Integer.Law.multiplication.left.annihilation
              (denominator x \into \Integer)) in |- *.
    leibniz (Integer.Law.addition.left.identity
              (numerator x \mul 1%z)) in |- *.
    leibniz (Integer.Law.multiplication.right.identity (numerator &x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.Law.addition.left.inverse *)
Theorem inverse : \forall (x : \Rational), (\negate x) \add x = Zero.
Proof.
  intro x.

  lemma general : \forall (a : \Integer) (b : \Nat), (\negate (make a b)) \add (make a b) = Zero.
  {
    intros a b.
    euclid (\negate (make a b)) \add (make a b)
      = (make (\negate a) b) \add (make a b) per making.negation.homomorphism a b
      = make (((\negate a) \mul (b \into \Integer)) \add (a \mul (b \into \Integer))) (b \mul b)
          per making.addition.homomorphism (\negate a) b a b
      = make ((\negate (a \mul (b \into \Integer))) \add (a \mul (b \into \Integer))) (b \mul b)
          per Integer.Law.multiplication.left.negation (a) (b \into \Integer)
      = make Integer.Zero (b \mul b)
          per Integer.Law.addition.left.inverse (a \mul (b \into \Integer))
      = Zero per making.annihilation (b \mul b).
  }

  let proof g := general (numerator x) (denominator x).
  leibniz (making.retraction x) in g.
  ipso g.
Qed.

(* Rational.Law.addition.left.cancellation *)
Theorem cancellation
  : \forall (k : \Rational) (m : \Rational) (n : \Rational),
      k \add m = k \add n -> m = n.
Proof.
  intros k m n e.

  let proof am := addition.associativity (\negate k) k m.
  leibniz (addition.left.inverse k)  in am.
  leibniz (addition.left.identity m) in am.

  let proof an := addition.associativity (\negate k) k n.
  leibniz (addition.left.inverse k)  in an.
  leibniz (addition.left.identity n) in an.

  congru (\fun (t : \Rational) . add (\negate k) t), e |- h.
  simpl h.

  symm in an.
  ipso (trans am, (trans h, an)).
Qed.

End left. (* Rational.Law.addition.left *)

Module right. (* Rational.Law.addition.right *)

(* Rational.Law.addition.right.identity *)
Theorem identity : \forall (x : \Rational), x \add Zero = x.
Proof.
  intro x.
  lemma facto
    : make
      (numerator &x \mul 1%z \add Integer.Zero \mul (denominator &x \into \Integer))
          (denominator &x \mul Nat.One)
      = &x.
  {
    leibniz (Integer.Law.multiplication.right.identity (numerator &x)) in |- *.
    leibniz (Integer.Law.multiplication.left.annihilation (denominator x \into \Integer)) in |- *.
    leibniz (Integer.Law.addition.right.identity (numerator x)) in |- *.
    leibniz (Nat.Law.multiplication.right.identity (denominator x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.Law.addition.right.inverse *)
Theorem inverse : \forall (x : \Rational), x \add (\negate x) = Zero.
Proof.
  intro x.

  lemma general : \forall (a : \Integer) (b : \Nat),
              (make a b) \add (\negate (make a b)) = Zero.
  {
    intros a b.
    leibniz (making.negation.homomorphism a b) in |- *.
    leibniz (making.addition.homomorphism a b (\negate a) b) in |- *.
    leibniz (Integer.Law.multiplication.left.negation
              a (b \into \Integer)) in |- *.
    leibniz (Integer.Law.addition.right.inverse
              (a \mul (b \into \Integer))) in |- *.
    ipso (making.annihilation (b \mul b)).
  }

  let proof g := general (numerator x) (denominator x).
  leibniz (making.retraction x) in g.
  ipso g.
Qed.

(* Rational.Law.addition.right.cancellation *)
Theorem cancellation
  : \forall (k : \Rational) (m : \Rational) (n : \Rational),
      m \add k = n \add k -> m = n.
Proof.
  intros k m n e.

  let proof am := addition.associativity m k (\negate k).
  leibniz (addition.right.inverse k)  in am.
  leibniz (addition.right.identity m) in am.

  let proof an := addition.associativity n k (\negate k).
  leibniz (addition.right.inverse k)  in an.
  leibniz (addition.right.identity n) in an.

  congru (\fun (t : \Rational) . t \add (\negate k)), e |- h.
  simpl h.

  symm in am.
  ipso (trans am, (trans h, an)).
Qed.

End right. (* Rational.Law.addition.right *)

(* Rational.Law.addition.identity *)
Theorem identity
  : \forall (x : \Rational), (Zero \add x = x) \Conjunction (x \add Zero = x).
Proof.
  intro x.
  divide et impera.
  - ipso (addition.left.identity  x).
  - ipso (addition.right.identity x).
Qed.

(* Rational.Law.addition.inverse *)
Theorem inverse
  : \forall (x : \Rational),
      ((\negate x) \add x = Zero) \Conjunction (x \add (\negate x) = Zero).
Proof.
  intro x.
  divide et impera.
  - ipso (addition.left.inverse  x).
  - ipso (addition.right.inverse x).
Qed.

(* Rational.Law.addition.cancellativity *)
Theorem cancellativity
  : \forall (m : \Rational) (n : \Rational) (k : \Rational),
      (m \add n = m \add k -> n = k) \Conjunction (m \add n = k \add n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (addition.left.cancellation  m n k).
  - ipso (addition.right.cancellation n m k).
Qed.

Module inversion. (* Rational.Law.addition.inversion *)

(* Rational.Law.addition.inversion.subtraction *)
Theorem subtraction
  : \forall (x : \Rational) (y : \Rational), (x \sub y) \add y = x.
Proof.
  intros x y.
  let proof s
    : &x \sub &y = &x \add (\negate &y)
    := refl _.
  euclid (&x \sub &y) \add &y
    = (&x \add (\negate &y)) \add &y per &s
    = &x \add ((\negate &y) \add &y) per addition.associativity &x (\negate &y) &y
    = &x \add Zero                   per addition.left.inverse &y
    = &x                             per addition.right.identity &x.
Qed.

End inversion. (* Rational.Law.addition.inversion *)

Module order. (* Rational.Law.addition.order *)

Module strict. (* Rational.Law.addition.order.strict *)

(* Rational.Law.addition.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (z : \Rational) (x : \Rational) (y : \Rational),
      x < y -> z \add x < z \add y.
Proof.
  intros z x y h.
  match &z with | e f hz end.
  match &x with | a b hx end.
  match &y with | c d hy end.
  unfold ( _ < _ ), numerator, denominator in &h.
  let proof rz := making.retraction (Rational.introduction &e &f &hz).
  let proof rx := making.retraction (Rational.introduction &a &b &hx).
  let proof ry := making.retraction (Rational.introduction &c &d &hy).
  unfold numerator, denominator in &rz, &rx, &ry.
  leibniz
    <- &rz,
    <- &rx,
    <- &ry
    in |- *.
  leibniz
    -> (making.addition.homomorphism &e &f &a &b),
    -> (making.addition.homomorphism &e &f &c &d)
    in |- *.

  lemma lower
    : ((&e \mul (b \into \Integer) \add &a \mul (f \into \Integer)) \mul ((&f \mul &d : \Nat) \into \Integer))
      = (&e \mul (b \into \Integer) \mul ((&f \mul &d : \Nat) \into \Integer)
        \add ((&f \mul &f : \Nat) \into \Integer) \mul (&a \mul (d \into \Integer))).
  {
    leibniz (Integer.Law.multiplication.right.distributivity.over.addition
              ((&f \mul &d : \Nat) \into \Integer)
              (&e \mul (b \into \Integer))
              (&a \mul (f \into \Integer))) in |- *.
    leibniz
      -> (Integer.Law.conversion.from.nat.computation (&f \mul &d)),
      -> (Integer.Law.conversion.from.nat.computation (&f \mul &f))
      in |- *.
    leibniz
      <- (Integer.Law.multiplication.positive.homomorphism &f &d),
      <- (Integer.Law.multiplication.positive.homomorphism &f &f)
      in |- *.
    leibniz
      <- (Integer.Law.conversion.from.nat.computation &f),
      <- (Integer.Law.conversion.from.nat.computation &d)
      in |- *.
    leibniz (Integer.Law.multiplication.commutativity &a (&f \into \Integer)) in |- *.
    leibniz (Integer.Law.multiplication.interchange
              (&f \into \Integer) &a (&f \into \Integer) (&d \into \Integer)) in |- *.
    quod idem est.
  }

  lemma upper
    : ((&e \mul (d \into \Integer) \add &c \mul (f \into \Integer)) \mul ((&f \mul &b : \Nat) \into \Integer))
      = (&e \mul (b \into \Integer) \mul ((&f \mul &d : \Nat) \into \Integer)
        \add ((&f \mul &f : \Nat) \into \Integer) \mul (&c \mul (b \into \Integer))).
  {
    leibniz (Integer.Law.multiplication.right.distributivity.over.addition
              ((&f \mul &b : \Nat) \into \Integer)
              (&e \mul (d \into \Integer))
              (&c \mul (f \into \Integer))) in |- *.
    leibniz
      -> (Integer.Law.conversion.from.nat.computation (&f \mul &b)),
      -> (Integer.Law.conversion.from.nat.computation (&f \mul &d)),
      -> (Integer.Law.conversion.from.nat.computation (&f \mul &f))
      in |- *.
    leibniz
      <- (Integer.Law.multiplication.positive.homomorphism &f &b),
      <- (Integer.Law.multiplication.positive.homomorphism &f &d),
      <- (Integer.Law.multiplication.positive.homomorphism &f &f)
      in |- *.
    leibniz
      <- (Integer.Law.conversion.from.nat.computation &f),
      <- (Integer.Law.conversion.from.nat.computation &b),
      <- (Integer.Law.conversion.from.nat.computation &d)
      in |- *.
    leibniz (Integer.Law.multiplication.commutativity &c (&f \into \Integer)) in |- *.
    leibniz (Integer.Law.multiplication.interchange
              (&f \into \Integer) &c (&f \into \Integer) (&b \into \Integer)) in |- *.
    leibniz (Integer.Law.multiplication.commutativity (&f \into \Integer) (&b \into \Integer))
      in |- *.
    leibniz (Integer.Law.multiplication.interchange
              &e (&d \into \Integer) (&b \into \Integer) (&f \into \Integer)) in |- *.
    leibniz (Integer.Law.multiplication.commutativity (&d \into \Integer) (&f \into \Integer))
      in |- *.
    quod idem est.
  }

  lemma cross
    : ((&e \mul (b \into \Integer) \add &a \mul (f \into \Integer)) \mul ((&f \mul &d : \Nat) \into \Integer)
      < (&e \mul (d \into \Integer) \add &c \mul (f \into \Integer))
        \mul ((&f \mul &b : \Nat) \into \Integer))%z.
  {
    let proof scaled := Integer.Law.multiplication.left.order.strict.monotonicity
                          ((&f \mul &f : \Nat) \into \Integer)
                          (&a \mul (d \into \Integer))
                          (&c \mul (b \into \Integer))
                          (Integer.Law.order.sign.positivity (&f \mul &f))
                          &h.
    let proof shifted := Integer.Law.addition.order.strict.monotonicity
                          (&e \mul (b \into \Integer) \mul ((&f \mul &d : \Nat) \into \Integer))
                          _ _ &scaled.
    leibniz
      <- &lower,
      <- &upper
      in &shifted.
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
  : \forall (x : \Rational) (y : \Rational), x \sub y = x \add (\negate y).
Proof.
  intros x y.
  quod idem est.
Qed.

Module inversion. (* Rational.Law.subtraction.inversion *)

(* Rational.Law.subtraction.inversion.addition *)
Theorem addition
  : \forall (x : \Rational) (y : \Rational), (x \add y) \sub y = x.
Proof.
  intros x y.
  euclid (&x \add &y) \sub &y
    = (&x \add &y) \add (\negate &y) per subtraction.specification (&x \add &y) &y
    = &x \add (&y \add (\negate &y)) per addition.associativity &x &y (\negate &y)
    = &x \add Zero                   per addition.right.inverse &y
    = &x                             per addition.right.identity &x.
Qed.

End inversion. (* Rational.Law.subtraction.inversion *)

Module right. (* Rational.Law.subtraction.right *)

(* [x \sub Zero] is [x \add (\negate Zero)], and [\negate Zero] reduces to a value
* whose proof differs from [Zero]'s; reading it through
* [addition.inversion] instead needs no fact about [\negate Zero].
*)
(* Rational.Law.subtraction.right.identity *)
Theorem identity : \forall (x : \Rational), x \sub Zero = x.
Proof.
  intros x.
  leibniz (symm (addition.right.identity (&x \sub Zero))) in |- *.
  ipso (addition.inversion.subtraction &x Zero).
Qed.

End right. (* Rational.Law.subtraction.right *)

(* [b \sub a] and [a \sub b] sum to [Zero], so [a \sub b] is the inverse of [b \sub a]. *)
(* Rational.Law.subtraction.anticommutativity *)
Theorem anticommutativity : \forall (a : \Rational) (b : \Rational), \negate (b \sub a) = a \sub b.
Proof.
  intros a b.
  lemma sum : (&b \sub &a) \add (&a \sub &b) = Zero.
  {
    euclid (&b \sub &a) \add (&a \sub &b)
      = (&b \add (\negate &a)) \add (&a \sub &b)          per subtraction.specification &b &a
      = (&b \add (\negate &a)) \add (&a \add (\negate &b))   per subtraction.specification &a &b
      = &b \add ((\negate &a) \add (&a \add (\negate &b)))
          per addition.associativity &b (\negate &a) (&a \add (\negate &b))
      = &b
        \add (((\negate &a) \add &a) \add (\negate &b))   per addition.associativity (\negate &a) &a
          (\negate &b)
      = &b \add (Zero \add (\negate &b))               per addition.left.inverse &a
      = &b \add (\negate &b)                        per addition.left.identity (\negate &b)
      = Zero                                  per addition.right.inverse &b.
  }
  let proof inverse := addition.right.inverse (&b \sub &a).
  leibniz (symm &sum) in &inverse.
  let proof facto
    := addition.left.cancellation (&b \sub &a) (\negate (&b \sub &a)) (&a \sub &b) &inverse.
  ipso facto.
Qed.

End subtraction. (* Rational.Law.subtraction *)

Module multiplication. (* Rational.Law.multiplication *)

(* Rational.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall (x : \Rational) (y : \Rational), x \mul y = y \mul x.
Proof.
  intros x y.
  unfold (_ \mul _) in |- *.
  simpl.
  unfold mul in |- *.
  leibniz (Integer.Law.multiplication.commutativity (numerator   x) (numerator   y)) in |- *.
  leibniz (Nat.Law.multiplication.commutativity (denominator x) (denominator y)) in |- *.
  quod idem est.
Qed.

(* Rational.Law.multiplication.associativity *)
Theorem associativity
  : \forall (x : \Rational) (y : \Rational) (z : \Rational),
      (x \mul y) \mul z = x \mul (y \mul z).
Proof.
  intros x y z.

  lemma general : \forall (a : \Integer) (b : \Nat) (c : \Integer) (d : \Nat) (e : \Integer)
    (f : \Nat),
              ((make a b) \mul (make c d)) \mul (make e f)
            = (make a b) \mul ((make c d) \mul (make e f)).
  {
    intros a b c d e f.
    leibniz (making.multiplication.homomorphism a b c d) in |- *.
    leibniz (making.multiplication.homomorphism c d e f) in |- *.
    leibniz (making.multiplication.homomorphism
              (a \mul c) (b \mul d) e f) in |- *.
    leibniz (making.multiplication.homomorphism
              a b (c \mul e) (d \mul f)) in |- *.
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
Theorem identity : \forall (x : \Rational), One \mul x = x.
Proof.
  intro x.
  lemma facto
    : make (1%z \mul numerator &x) (denominator &x) = &x.
  {
    leibniz (Integer.Law.multiplication.left.identity (numerator &x)) in |- *.
    ipso (making.retraction x).
  }
  ipso facto.
Qed.

(* Rational.Law.multiplication.left.annihilation *)
Theorem annihilation : \forall (x : \Rational), Zero \mul x = Zero.
Proof.
  intro x.
  lemma facto
    : make (Integer.Zero \mul numerator &x) (denominator &x) = Zero.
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
  : \forall (x : \Rational) (y : \Rational) (z : \Rational),
      x \mul (y \add z) = (x \mul y) \add (x \mul z).
Proof.
  intros x y z.

  lemma general : \forall (a : \Integer) (b : \Nat) (c : \Integer) (d : \Nat)
                    (e : \Integer) (f : \Nat),
              (make a b) \mul ((make c d) \add (make e f))
            = ((make a b) \mul (make c d)) \add ((make a b) \mul (make e f)).
  {
    intros a b c d e f.
    leibniz (making.addition.homomorphism c d e f) in |- *.
    leibniz (making.multiplication.homomorphism
              a b
              (c \mul (f \into \Integer) \add e \mul (d \into \Integer))
              (d \mul f)) in |- *.
    leibniz (making.multiplication.homomorphism a b c d) in |- *.
    leibniz (making.multiplication.homomorphism a b e f) in |- *.
    leibniz (making.addition.homomorphism
              (a \mul c) (b \mul d)
              (a \mul e) (b \mul f)) in |- *.

    let b' := (&b \into \Integer).
    let d' := (&d \into \Integer) in *.
    let f' := (&f \into \Integer) in *.

    lemma facto
      : make (&a \mul (&c \mul &f' \add &e \mul &d'))
            (&b \mul (&d \mul &f))
        = make (&a \mul &c \mul (&b' \mul &f') \add &a \mul &e \mul (&b' \mul &d'))
              (&b \mul &d \mul (&b \mul &f)).
    {
      lemma tops : (a \mul c \mul (b' \mul f') \add a \mul e \mul (b' \mul d'))
              = (b' \mul ((a) \mul (c \mul f' \add e \mul d'))).
      {
        leibniz (Integer.Law.multiplication.left.distributivity.over.addition
                  a (c \mul f') (e \mul d')) in |- *.
        leibniz (Integer.Law.multiplication.left.distributivity.over.addition
                  b'
                  (a \mul (c \mul f'))
                  (a \mul (e \mul d'))) in |- *.
        leibniz (Integer.Law.multiplication.interchange a c b' f') in |- *.
        leibniz (Integer.Law.multiplication.interchange a e b' d') in |- *.
        leibniz (Integer.Law.multiplication.commutativity a b') in |- *.
        leibniz (Integer.Law.multiplication.associativity
                  b' a (c \mul f')) in |- *.
        leibniz (Integer.Law.multiplication.associativity
                  b' a (e \mul d')) in |- *.
        quod idem est.
      }

      lemma bots : (b \mul d \mul (b \mul f))
              = ((b) \mul (b \mul (d \mul f))).
      {
        euclid (b \mul d) \mul (b \mul f)
          = b \mul (d \mul (b \mul f)) per Nat.Law.multiplication.associativity b d (b \mul f)
          = b \mul ((b \mul f) \mul d) per Nat.Law.multiplication.commutativity d (b \mul f)
          = b \mul (b \mul (f \mul d)) per Nat.Law.multiplication.associativity b f d
          = b \mul (b \mul (d \mul f)) per Nat.Law.multiplication.commutativity f d.
      }

      leibniz tops in |- *.
      leibniz bots in |- *.
      symm in |- *.
      let proof facto := making.invariance
        ((a) \mul (c \mul f' \add e \mul d'))
        ((b) \mul (d \mul f))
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
  : \forall (z : \Rational) (x : \Rational) (y : \Rational),
      Zero < z -> x < y -> z \mul x < z \mul y.
Proof.
  intros z x y positive h.
  match &z with | e f hz end.
  match &x with | a b hx end.
  match &y with | c d hy end.
  unfold ( _ < _ ), numerator, denominator in &positive, &h.
  unfold Zero in &positive.
  leibniz (Integer.Law.multiplication.left.annihilation (&f \into \Integer)) in &positive.
  match &e with | k | | k end.
  - match &positive with | j e end.
    leibniz (Integer.Law.addition.left.identity (Integer.Positive j)) in &e.
    ex &e quodlibet.
  - ex (Integer.Law.order.strict.irreflexivity Integer.Zero &positive) quodlibet.
  - let proof rz := making.retraction (Rational.introduction (Integer.Positive k) &f &hz).
    let proof rx := making.retraction (Rational.introduction &a &b &hx).
    let proof ry := making.retraction (Rational.introduction &c &d &hy).
    unfold numerator, denominator in &rz, &rx, &ry.
    leibniz
      <- &rz,
      <- &rx,
      <- &ry
      in |- *.
    leibniz
      -> (making.multiplication.homomorphism (Integer.Positive k) &f &a &b),
      -> (making.multiplication.homomorphism (Integer.Positive k) &f &c &d)
      in |- *.

    lemma lower
      : ((k \into \Integer) \mul &a \mul ((&f \mul &d : \Nat) \into \Integer))
        = (((&k \mul &f : \Nat) \into \Integer) \mul (&a \mul (d \into \Integer))).
    {
      leibniz
        -> (Integer.Law.conversion.from.nat.computation (&f \mul &d)),
        -> (Integer.Law.conversion.from.nat.computation (&k \mul &f))
        in |- *.
      leibniz
        <- (Integer.Law.multiplication.positive.homomorphism &f &d),
        <- (Integer.Law.multiplication.positive.homomorphism &k &f)
        in |- *.
      leibniz
        <- (Integer.Law.conversion.from.nat.computation &k),
        <- (Integer.Law.conversion.from.nat.computation &f),
        <- (Integer.Law.conversion.from.nat.computation &d)
        in |- *.
      leibniz (Integer.Law.multiplication.interchange
                (&k \into \Integer) &a (&f \into \Integer) (&d \into \Integer)) in |- *.
      quod idem est.
    }

    lemma upper
      : ((k \into \Integer) \mul &c \mul ((&f \mul &b : \Nat) \into \Integer))
        = (((&k \mul &f : \Nat) \into \Integer) \mul (&c \mul (b \into \Integer))).
    {
      leibniz
        -> (Integer.Law.conversion.from.nat.computation (&f \mul &b)),
        -> (Integer.Law.conversion.from.nat.computation (&k \mul &f))
        in |- *.
      leibniz
        <- (Integer.Law.multiplication.positive.homomorphism &f &b),
        <- (Integer.Law.multiplication.positive.homomorphism &k &f)
        in |- *.
      leibniz
        <- (Integer.Law.conversion.from.nat.computation &k),
        <- (Integer.Law.conversion.from.nat.computation &f),
        <- (Integer.Law.conversion.from.nat.computation &b)
        in |- *.
      leibniz (Integer.Law.multiplication.interchange
                (&k \into \Integer) &c (&f \into \Integer) (&b \into \Integer)) in |- *.
      quod idem est.
    }

    lemma cross
      : ((k \into \Integer) \mul &a \mul ((&f \mul &d : \Nat) \into \Integer)
        < (k \into \Integer) \mul &c \mul ((&f \mul &b : \Nat) \into \Integer))%z.
    {
      let proof scaled := Integer.Law.multiplication.left.order.strict.monotonicity
                            ((&k \mul &f : \Nat) \into \Integer)
                            (&a \mul (d \into \Integer))
                            (&c \mul (b \into \Integer))
                            (Integer.Law.order.sign.positivity (&k \mul &f))
                            &h.
      leibniz
        <- &lower,
        <- &upper
        in &scaled.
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
Theorem identity : \forall (x : \Rational), x \mul One = x.
Proof.
  intro x.
  leibniz (multiplication.commutativity x One) in |- *.
  ipso (multiplication.left.identity x).
Qed.

(* Rational.Law.multiplication.right.annihilation *)
Theorem annihilation : \forall (x : \Rational), x \mul Zero = Zero.
Proof.
  intro x.
  leibniz (multiplication.commutativity x Zero) in |- *.
  ipso (multiplication.left.annihilation x).
Qed.

Module distributivity. (* Rational.Law.multiplication.right.distributivity *)

Module over. (* Rational.Law.multiplication.right.distributivity.over *)

(* Rational.Law.multiplication.right.distributivity.over.addition *)
Theorem addition
  : \forall (x : \Rational) (y : \Rational) (z : \Rational),
      (y \add z) \mul x = (y \mul x) \add (z \mul x).
Proof.
  intros x y z.
  euclid (y \add z) \mul x
    = x \mul (y \add z)          per multiplication.commutativity (y \add z) x
    = (x \mul y) \add (x \mul z) per multiplication.left.distributivity.over.addition x y z
    = (y \mul x) \add (x \mul z) per multiplication.commutativity x y
    = (y \mul x) \add (z \mul x) per multiplication.commutativity x z.
Qed.

End over. (* Rational.Law.multiplication.right.distributivity.over *)

End distributivity. (* Rational.Law.multiplication.right.distributivity *)

End right. (* Rational.Law.multiplication.right *)

(* Rational.Law.multiplication.identity *)
Theorem identity
  : \forall (x : \Rational), (One \mul x = x) \Conjunction (x \mul One = x).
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
  : \forall (x : \Rational) (y : \Rational) (z : \Rational),
      (x \mul (y \add z) = (x \mul y) \add (x \mul z))
    \Conjunction ((y \add z) \mul x = (y \mul x) \add (z \mul x)).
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
  : \forall (x : \Rational) (y : \Rational),
      inverse x = Some y -> x \mul y = One.
Proof.
  intros x y e.

  lemma unit : make 1%z Nat.One = One.
  {
    ipso (making.retraction One).
  }

  let proof r := making.retraction x.
  unfold inverse in e.
  match (numerator x) with | p | | p end |- E.

  - let proof hy := Option.Law.some.injectivity e.
    symm in r.
    leibniz r in |- *.
    symm in hy.
    leibniz hy in |- *.
    let d := denominator x in *.
    leibniz (making.multiplication.homomorphism (Integer.Negative p) (d) (Integer.Negative d) (p))
      in |- *.
    lemma facto : make ((&p \mul &d : \Nat) \into \Integer) (&d \mul &p) = One.
    {
      lemma cross : (((p \mul d : \Nat) \into \Integer) \mul 1%z)
              = (1%z \mul ((d \mul p : \Nat) \into \Integer)).
      {
        lemma facto
          : (((&p \mul &d : \Nat) \into \Integer) \mul 1%z)
            = (1%z \mul ((&d \mul &p : \Nat) \into \Integer)).
        {
          leibniz
            -> (Integer.Law.multiplication.right.identity ((&p \mul &d : \Nat) \into \Integer)),
            -> (Integer.Law.multiplication.left.identity ((&d \mul &p : \Nat) \into \Integer))
            in |- *.
          leibniz (Nat.Law.multiplication.commutativity p d) in |- *.
          quod idem est.
        }
        ipso facto.
      }

      let proof criterion := making.characterisation
                    ((p \mul d : \Nat) \into \Integer)
                    (d \mul p)
                    1%z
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
              (Integer.Positive p) (d)
              (d \into \Integer) (p)) in |- *.
    lemma facto : make ((&p \mul &d : \Nat) \into \Integer) (&d \mul &p) = One.
    {
      lemma cross : (((p \mul d : \Nat) \into \Integer) \mul 1%z)
              = (1%z \mul ((d \mul p : \Nat) \into \Integer)).
      {
        lemma facto
          : (((&p \mul &d : \Nat) \into \Integer) \mul 1%z)
            = (1%z \mul ((&d \mul &p : \Nat) \into \Integer)).
        {
          leibniz
            -> (Integer.Law.multiplication.right.identity ((&p \mul &d : \Nat) \into \Integer)),
            -> (Integer.Law.multiplication.left.identity ((&d \mul &p : \Nat) \into \Integer))
            in |- *.
          leibniz (Nat.Law.multiplication.commutativity p d) in |- *.
          quod idem est.
        }
        ipso facto.
      }

      let proof criterion := making.characterisation
                    ((p \mul d : \Nat) \into \Integer)
                    (d \mul p)
                    1%z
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
  : \forall (x : \Rational), inverse x = None \Biconditional x = Zero.
Proof.
  intros x.
  divide et impera.
  - intros e.
    unfold inverse in e.
    match (numerator x) with | p | | p end |- E.
    + ex e quodlibet.
    + let proof r := making.retraction x.
      leibniz
        -> E,
        -> (making.annihilation (denominator x))
        in r.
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
  : \forall (x : \Rational), \neg (x = Zero) -> x \mul reciprocal x = One.
Proof.
  intros x n.
  unfold reciprocal in |- *.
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
  : \forall (x : \Rational) (y : \Rational) (z : \Rational),
      x < y -> y < z -> x < z.
Proof.
  intros x y z H1 H2.
  unfold ( _ < _ ) in H1, H2 |- *.

  let a := numerator   x in *.
  let b := denominator x in *.
  let c := numerator   y in *.
  let d := denominator y in *.
  let e := numerator   z in *.
  let f := denominator z in *.

  lemma bridge : ((f \into \Integer) \mul (c \mul (b \into \Integer)))
          = ((b \into \Integer) \mul (c \mul (f \into \Integer))).
  {
    let proof h := symm
                  (Integer.Law.multiplication.associativity
                    (f \into \Integer) c (b \into \Integer)).
    leibniz h in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              (f \into \Integer) c) in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              (c \mul (f \into \Integer))
              (b \into \Integer)) in |- *.
    quod idem est.
  }

  lemma leftward : ((f \into \Integer) \mul (a \mul (d \into \Integer)))
          = ((d \into \Integer) \mul (a \mul (f \into \Integer))).
  {
    let proof h := symm
                  (Integer.Law.multiplication.associativity
                    (f \into \Integer) a (d \into \Integer)).
    leibniz h in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              (f \into \Integer)
              (a)) in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              (a \mul (f \into \Integer))
              (d \into \Integer)) in |- *.
    quod idem est.
  }

  lemma rightward : ((b \into \Integer) \mul (e \mul (d \into \Integer)))
          = ((d \into \Integer) \mul (e \mul (b \into \Integer))).
  {
    let proof h := symm
                  (Integer.Law.multiplication.associativity
                    (b \into \Integer)
                    (e)
                    (d \into \Integer)).
    leibniz h in |- *.
    leibniz (Integer.Law.multiplication.commutativity (b \into \Integer) e) in |- *.
    leibniz (Integer.Law.multiplication.commutativity
              (e \mul (b \into \Integer))
              (d \into \Integer)) in |- *.
    quod idem est.
  }

  let proof S1 := Integer.Law.multiplication.left.order.strict.monotonicity
                (f \into \Integer) (a \mul (d \into \Integer))
                  (c \mul (b \into \Integer)) (Integer.Law.order.sign.positivity f) H1.
  let proof S2 := Integer.Law.multiplication.left.order.strict.monotonicity
                (b \into \Integer) (c \mul (f \into \Integer))
                  (e \mul (d \into \Integer)) (Integer.Law.order.sign.positivity b) H2.

  leibniz bridge    in S1.
  leibniz leftward  in S1.
  leibniz rightward in S2.

  let proof chain := Integer.Law.order.strict.transitivity S1 S2.

  match (Ordered.trichotomy
          (a \mul (f \into \Integer))
          (e \mul (b \into \Integer)))
        with | lt | rest end.

  - ipso &lt.

  - match rest with | eq | gt end.

    + leibniz &eq in chain.
      let proof ir := Integer.Law.order.strict.irreflexivity
                    ((d \into \Integer) \mul (e \mul (b \into \Integer))).
      ex (ir chain) quodlibet.

    + let proof back := Integer.Law.multiplication.left.order.strict.monotonicity
                    (d \into \Integer) (e \mul (b \into \Integer))
                      (a \mul (f \into \Integer)) (Integer.Law.order.sign.positivity d) &gt.
      let proof loop := Integer.Law.order.strict.transitivity chain back.
      let proof ir := Integer.Law.order.strict.irreflexivity
                    ((d \into \Integer) \mul (a \mul (f \into \Integer))).
      ex (ir loop) quodlibet.
Qed.

(* Rational.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : \Rational), \neg (x < x).
Proof.
  intro x.
  unfold ( _ < _ ) in |- *.
  ipso (Integer.Law.order.strict.irreflexivity (numerator &x \mul (denominator &x \into \Integer))).
Qed.

(* Rational.Law.order.strict.reflection *)
Theorem reflection
  : \forall (x : \Rational) (y : \Rational), less_than x y = true \Biconditional x < y.
Proof.
  intros x y.
  unfold less_than, ( _ < _ ) in |- *.
  ipso
    (Ordered.reflection (numerator &x \mul (denominator &y \into \Integer))
      (numerator &y \mul (denominator &x \into \Integer))).
Qed.

(* Rational.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (x : \Rational) (y : \Rational), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Integer.Law.order.strict.trichotomy
        (numerator &x \mul (denominator &y \into \Integer))
          (numerator &y \mul (denominator &x \into \Integer)).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj &less, _.
  - match &rest : Disjunction with | introduction_left cross | introduction_right greater end.
    + ipso (_ \disj ((modus aequans (characterisation &x &y), &cross) \disj _)).
    + ipso (_ \disj (_ \disj &greater)).
Qed.

End strict. (* Rational.Law.order.strict *)

Module negation. (* Rational.Law.order.negation *)

Module strict. (* Rational.Law.order.negation.strict *)

(* Adding [(\negate x) \add (\negate y)] to both sides of [x < y] gives
* [(\negate y) < (\negate x)].
*)
(* Rational.Law.order.negation.strict.reversal *)
Theorem reversal : \forall (x : \Rational) (y : \Rational), x < y -> \negate y < \negate x.
Proof.
  intros x y h.
  let proof g := addition.order.strict.monotonicity ((\negate &x) \add (\negate &y)) &x &y &h.
  leibniz
    -> (addition.commutativity (\negate &x) (\negate &y)),
    -> (addition.associativity (\negate &y) (\negate &x) &x),
    -> (addition.left.inverse &x),
    -> (addition.right.identity (\negate &y)),
    -> (addition.commutativity (\negate &y) (\negate &x)),
    -> (addition.associativity (\negate &x) (\negate &y) &y),
    -> (addition.left.inverse &y),
    -> (addition.right.identity (\negate &x))
    in &g.
  ipso &g.
Qed.

End strict. (* Rational.Law.order.negation.strict *)

End negation. (* Rational.Law.order.negation *)

Module subtraction. (* Rational.Law.order.subtraction *)

Module left. (* Rational.Law.order.subtraction.left *)

(* Rational.Law.order.subtraction.left.monotonicity *)
Theorem monotonicity
  : \forall (x : \Rational) (y : \Rational) (z : \Rational), x < y -> x \sub z < y \sub z.
Proof.
  intros x y z h.
  let proof g := addition.order.strict.monotonicity (\negate &z) &x &y &h.
  leibniz?
    (addition.commutativity (\negate &z) &x),
    (addition.commutativity (\negate &z) &y),
    (subtraction.specification &x &z),
    (subtraction.specification &y &z)
    in &g.
  ipso &g.
Qed.

End left. (* Rational.Law.order.subtraction.left *)

Module right. (* Rational.Law.order.subtraction.right *)

(* Rational.Law.order.subtraction.right.antitonicity *)
Theorem antitonicity
  : \forall (x : \Rational) (y : \Rational) (z : \Rational), x < y -> z \sub y < z \sub x.
Proof.
  intros x y z h.
  let proof g
    := addition.order.strict.monotonicity &z _ _ (order.negation.strict.reversal &x &y &h).
  leibniz
    <- (subtraction.specification &z &y),
    <- (subtraction.specification &z &x)
    in &g.
  ipso &g.
Qed.

End right. (* Rational.Law.order.subtraction.right *)

(* Rational.Law.order.subtraction.positivity *)
Theorem positivity : \forall (a : \Rational) (b : \Rational), a < b \Biconditional Zero < b \sub a.
Proof.
  intros a b.
  leibniz (subtraction.specification &b &a) in |- *.
  divide et impera.
  - intro h.
    let proof g := addition.order.strict.monotonicity (\negate &a) &a &b &h.
    leibniz
      -> (addition.left.inverse &a),
      -> (addition.commutativity (\negate &a) &b)
      in &g.
    ipso &g.
  - intro h.
    let proof g := addition.order.strict.monotonicity &a Zero (&b \add (\negate &a)) &h.
    leibniz?
      (addition.right.identity &a),
      (addition.commutativity &b (\negate &a)),
      (addition.associativity &a (\negate &a) &b),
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
  : \forall (x : \Rational) (y : \Rational), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  unfold equal_to in |- *.
  let proof r
    := Setoid.Decidable.reflection (numerator &x \mul (denominator &y \into \Integer))
      (numerator &y \mul (denominator &x \into \Integer)).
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
Theorem identity : \forall (c : \Rational), Zero <= c -> abs c = c.
Proof.
  intros c h.
  unfold abs in |- *.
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
Theorem nonnegativity : \forall (w : \Rational), Zero <= abs w.
Proof.
  intro w.
  unfold abs in |- *.
  match (less_than &w Zero) with | true | false end |- k.
  - let proof l := modus aequans (order.strict.reflection &w Zero), &k.
    let proof up := modus aequans (order.subtraction.positivity &w Zero), &l.
    leibniz
      -> (subtraction.specification Zero &w),
      -> (addition.left.identity (\negate &w))
      in &up.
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

(* [\negate (\negate w)] is [w], and [\negate Zero] is [Zero], each by
* [addition.left.cancellation].
*)
(* Rational.Law.negation.magnitude *)
Theorem magnitude : \forall (w : \Rational), abs (\negate w) = abs w.
Proof.
  intro w.
  lemma involution : \negate (\negate &w) = &w.
  {
    lemma both : (\negate &w) \add (\negate (\negate &w)) = (\negate &w) \add &w.
    {
      leibniz
        -> (addition.right.inverse (\negate &w)),
        -> (addition.left.inverse &w)
        in |- *.
      quod idem est.
    }
    ipso (addition.left.cancellation (\negate &w) (\negate (\negate &w)) &w &both).
  }
  lemma zero : \negate Zero = Zero.
  {
    leibniz (symm (addition.right.identity (\negate Zero))) in |- *.
    ipso (addition.left.inverse Zero).
  }
  match (order.strict.trichotomy &w Zero) : Disjunction with
  | introduction_left l | introduction_right rest
  end.
  - let proof up := order.negation.strict.reversal &w Zero &l.
    leibniz &zero in &up.
    leibniz (magnitude.identity (\negate &w) (Closure.Reflexive.Law.inclusion _ _ &up)) in |- *.
    unfold abs in |- *.
    leibniz (modus aequans (order.strict.reflection &w Zero), &l) in |- *.
    quod idem est.
  - match &rest : Disjunction with | introduction_left same | introduction_right above end.
    + leibniz
        -> &same,
        -> &zero
        in |- *.
      quod idem est.
    + let proof down := order.negation.strict.reversal Zero &w &above.
      leibniz &zero in &down.
      leibniz (magnitude.identity &w (Closure.Reflexive.Law.inclusion _ _ &above)) in |- *.
      unfold abs in |- *.
      leibniz (modus aequans (order.strict.reflection (\negate &w) Zero), &down) in |- *.
      ipso &involution.
Qed.

End negation. (* Rational.Law.negation *)

Module embedding. (* Rational.Law.embedding *)

(* Rational.Law.embedding.injectivity *)
Theorem injectivity
  : \forall {m : \Integer} {n : \Integer},
      (m \into \Rational) = (n \into \Rational) -> m = n.
Proof.
  intros m n e.
  modus aequans (making.characterisation m Nat.One n Nat.One), e |- cross.
  leibniz (Integer.Law.conversion.from.nat.computation Nat.One) in &cross.
  leibniz
    -> (Integer.Law.multiplication.right.identity &m),
    -> (Integer.Law.multiplication.right.identity &n)
    in &cross.
  ipso cross.
Qed.

(* Rational.Law.embedding.addition *)
Theorem addition
  : \forall (m : \Integer) (n : \Integer),
      ((m \add n) \into \Rational)
    = (m \into \Rational) \add (n \into \Rational).
Proof.
  intros m n.
  euclid (&m \add &n) \into \Rational
    = make (&m \add &n) Nat.One
        per definitionem
    = make (&m \mul 1%z \add &n \mul 1%z) Nat.One
        per Integer.Law.multiplication.right.identity &m,
            Integer.Law.multiplication.right.identity &n
    = make (&m \mul 1%z \add &n \mul 1%z) (Nat.One \mul Nat.One)
        per definitionem
    = (make &m Nat.One) \add (make &n Nat.One)
        per making.addition.homomorphism &m Nat.One &n Nat.One
    = (&m \into \Rational) \add (&n \into \Rational)
        per definitionem.
Qed.

(* Rational.Law.embedding.multiplication *)
Theorem multiplication
  : \forall (m : \Integer) (n : \Integer),
      ((m \mul n) \into \Rational)
    = (m \into \Rational) \mul (n \into \Rational).
Proof.
  intros m n.
  euclid (&m \mul &n) \into \Rational
    = make (&m \mul &n) (Nat.One \mul Nat.One)
        per definitionem
    = (make &m Nat.One) \mul (make &n Nat.One)
        per making.multiplication.homomorphism &m Nat.One &n Nat.One
    = (&m \into \Rational) \mul (&n \into \Rational)
        per definitionem.
Qed.

(* Rational.Law.embedding.order *)
Theorem order
  : \forall (m : \Integer) (n : \Integer),
      Integer.LessThan m n
      \Biconditional LessThan (m \into \Rational) (n \into \Rational).
Proof.
  intros m n.
  let proof c := making.order.strict.characterisation &m Nat.One &n Nat.One.
  leibniz (Integer.Law.conversion.from.nat.computation Nat.One) in &c.
  leibniz
    -> (Integer.Law.multiplication.right.identity &m),
    -> (Integer.Law.multiplication.right.identity &n)
    in &c.
  ipso (Biconditional.Law.symmetry &c).
Qed.

(* [make n Nat.One] has nothing to reduce, so the embedded [n] is the
* rational whose parts are [n] and [Nat.One].
*)
(* Rational.Law.embedding.introduction *)
Lemma introduction
  : \forall (n : \Integer),
      (n \into \Rational)
      = Rational.introduction n Nat.One
          (Nat0.Law.gcd.nat.right.annihilation (Integer.abs n)).
Proof.
  intro n.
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
  : \forall (n : \Integer), (n \into \Rational \into Option \Integer) = Some n.
Proof.
  intro n.
  leibniz (embedding.introduction n) in |- *.
  quod idem est.
Qed.

(* Rational.Law.narrowing.integer.specification *)
Theorem specification
  : \forall (x : \Rational) (n : \Integer),
      (x \into Option \Integer) = Some n \Biconditional x = (n \into \Rational).
Proof.
  intros x n.
  divide et impera.
  - intro e.
    match x with | m d h end.
    match d with | One | Successor d' end; try? [quod est absurdum].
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
  : \forall (x : \Rational),
      (x \into Option \Integer) = None \Biconditional \neg (denominator x = Nat.One).
Proof.
  intro x.
  match x with | m d h end.
  unfold denominator in |- *.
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
  : \forall (n : \Nat0), (n \into \Integer \into \Rational \into Option \Nat0) = Some n.
Proof.
  intro n.
  leibniz (embedding.introduction (n \into \Integer)) in |- *.
  match n with | Zero | Positive p end; quod idem est.
Qed.

(* Rational.Law.narrowing.nat0.specification *)
Theorem specification
  : \forall (x : \Rational) (n : \Nat0),
      (x \into Option \Nat0) = Some n \Biconditional x = (n \into \Integer \into \Rational).
Proof.
  intros x n.
  divide et impera.
  - intro e.
    match &x with | m q h end.
    match &q with | One | Successor q' end; try? [quod est absurdum].
    modus aequans (Integer.Law.narrowing.nat0.specification &m &n), &e |- ez.
    leibniz (embedding.introduction (&n \into \Integer)) in |- *.
    let proof facto := extensionality
      (Rational.introduction &m Nat.One &h)
      (Rational.introduction (&n \into \Integer) Nat.One
        (Nat0.Law.gcd.nat.right.annihilation (Integer.abs (&n \into \Integer))))
      &ez (refl Nat.One).
    ipso facto.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat0.retraction n).
Qed.

(* Rational.Law.narrowing.nat0.failure *)
Theorem failure
  : \forall (x : \Rational),
      (x \into Option \Nat0) = None
      \Biconditional (\neg (denominator x = Nat.One)) \Disjunction (numerator x < Integer.Zero)%z.
Proof.
  intro x.
  divide et impera.
  - intro e.
    match (x \into Option \Integer) with | None | Some z end |- t.
    + modus aequans (narrowing.integer.failure x), t |- nd.
      ipso (nd \disj _).
    + modus aequans (narrowing.integer.specification x z), t |- ex.
      leibniz
        -> &ex,
        -> (embedding.introduction &z)
        in &e |- *.
      modus aequans (Integer.Law.narrowing.nat0.failure &z), &e |- neg.
      unfold numerator in |- *.
      ipso (_ \disj neg).
  - intro d.
    match &x with | m q h end.
    match &q with | One | Successor q' end; try? [quod idem est].
    match &d with | nd | neg end.
    + ex (&nd (refl Nat.One)) quodlibet.
    + modus aequans (Integer.Law.narrowing.nat0.failure &m), &neg |- f.
      ipso &f.
Qed.

End nat0. (* Rational.Law.narrowing.nat0 *)

Module nat. (* Rational.Law.narrowing.nat *)

(* Rational.Law.narrowing.nat.retraction *)
Theorem retraction
  : \forall (p : \Nat), (p \into \Integer \into \Rational \into Option \Nat) = Some p.
Proof.
  intro p.
  leibniz (embedding.introduction (p \into \Integer)) in |- *.
  quod idem est.
Qed.

(* Rational.Law.narrowing.nat.specification *)
Theorem specification
  : \forall (x : \Rational) (p : \Nat),
      (x \into Option \Nat) = Some p \Biconditional x = (p \into \Integer \into \Rational).
Proof.
  intros x p.
  divide et impera.
  - intro e.
    match &x with | m q h end.
    match &q with | One | Successor q' end; try? [quod est absurdum].
    modus aequans (Integer.Law.narrowing.nat.specification &m &p), &e |- ez.
    leibniz (symm (Integer.Law.conversion.from.nat.computation &p)) in &ez.
    leibniz (embedding.introduction (&p \into \Integer)) in |- *.
    let proof facto := extensionality
      (Rational.introduction &m Nat.One &h)
      (Rational.introduction (&p \into \Integer) Nat.One
        (Nat0.Law.gcd.nat.right.annihilation (Integer.abs (&p \into \Integer))))
      &ez (refl Nat.One).
    ipso facto.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat.retraction p).
Qed.

(* Rational.Law.narrowing.nat.failure *)
Theorem failure
  : \forall (x : \Rational),
      (x \into Option \Nat) = None
      \Biconditional (\neg (denominator x = Nat.One)) \Disjunction (numerator x <= Integer.Zero)%z.
Proof.
  intro x.
  divide et impera.
  - intro e.
    match (x \into Option \Integer) with
    | None
    | Some z
    end |- t.
    + modus aequans (narrowing.integer.failure x), t |- nd.
      ipso (nd \disj _).
    + modus aequans (narrowing.integer.specification x z), t |- ex.
      leibniz
        -> &ex,
        -> (embedding.introduction &z)
        in &e |- *.
      modus aequans (Integer.Law.narrowing.nat.failure &z), &e |- nonpositive.
      unfold numerator in |- *.
      ipso (_ \disj nonpositive).
  - intro d.
    match &x with | m q h end.
    match &q with | One | Successor q' end; try? [quod idem est].
    match &d with | nd | nonpositive end.
    + ex (&nd (refl Nat.One)) quodlibet.
    + modus aequans (Integer.Law.narrowing.nat.failure &m), &nonpositive |- f.
      ipso &f.
Qed.

End nat. (* Rational.Law.narrowing.nat *)

End narrowing. (* Rational.Law.narrowing *)

End Law. (* Rational.Law *)

End Rational. (* Rational *)

#[export]
Abbreviation Rational := Rational.T.

Export (notations) Rational.

#[export]
Existing Instance Rational.Rational_add.
#[export]
Existing Instance Rational.Rational_mul.
#[export]
Existing Instance Rational.Rational_negate.
#[export]
Existing Instance Rational.Rational_sub.

#[export]
Existing Instance Rational.Rational_into_option_integer.
#[export]
Existing Instance Rational.Rational_into_option_nat0.
#[export]
Existing Instance Rational.Rational_into_option_nat.
#[export]
Existing Instance Rational.Integer_into_rational.

#[export]
Instance Rational_comparable
  : Comparable \Rational :=
  {| Setoid.Decidable.equal_to   := Rational.equal_to
  ; Setoid.Decidable.reflection := Rational.Law.equality.reflection |}.

#[export]
Instance Rational_hash
  : Hash \Rational :=
  {| Hash.absorb
    := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . Rational.hash.absorb |}.

#[export]
Instance Rational_ordered
  : Ordered (<)%q :=
  {| Ordered.precedes      := Rational.less_than
   ; Ordered.reflection    := Rational.Law.order.strict.reflection
   ; Ordered.irreflexivity := Rational.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := Rational.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Rational.Law.order.strict.trichotomy |}.

#[export]
Instance Rational_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Rational.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance Rational_add_monoid : Monoid (\add) Rational.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Rational.Law.addition.associativity |} |}
   ; Monoid.identity := Rational.Law.addition.identity |}.

#[export]
Instance Rational_add_commutative : Commutative (A := \Rational) (\add) :=
  {| Commutative.commutativity := Rational.Law.addition.commutativity |}.

#[export]
Instance Rational_mul_monoid : Monoid (\mul) Rational.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Rational.Law.multiplication.associativity |} |}
   ; Monoid.identity := Rational.Law.multiplication.identity |}.

#[export]
Instance Rational_mul_commutative : Commutative (A := \Rational) (\mul) :=
  {| Commutative.commutativity := Rational.Law.multiplication.commutativity |}.

#[export]
Instance Rational_add_group
  : Group (\add) Rational.Zero (\negate) :=
  {| Group.monoid  := Rational_add_monoid
   ; Group.inverse := Rational.Law.addition.inverse |}.

#[export]
Instance Rational_add_abelian_group
  : Group.Abelian (\add) Rational.Zero (\negate) :=
  {| Group.Abelian.group       := Rational_add_group
   ; Group.Abelian.commutativity := Rational_add_commutative |}.

#[export]
Instance Rational_ring
  : Ring (\add) Rational.Zero (\negate)
      (\mul) Rational.One :=
  {| Ring.abelian_group  := Rational_add_abelian_group
   ; Ring.monoid         := Rational_mul_monoid
   ; Ring.distributivity :=
      {| Distributive.distributivity := Rational.Law.multiplication.distributivity.over.addition |}
        |}.

#[export]
Instance Rational_field
  : Field (\add) Rational.Zero (\negate)
      (\mul) Rational.One Rational.reciprocal :=
  {| Field.ring          := Rational_ring
   ; Field.commutativity := Rational_mul_commutative
   ; Field.inversion     := Rational.Law.reciprocal.inversion
   ; Field.nontriviality := Rational.Law.nontriviality |}.
