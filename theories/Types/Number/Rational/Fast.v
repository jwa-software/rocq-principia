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
From Principia Require Import Tactic.UNFOLD.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Number.Rational.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

Module Rational. (* Rational *)

Module Fast. (* Rational.Fast *)

(* A fraction in lowest terms on the binary numbers, a [Bin.Signed] over a [Nat.Fast]: the
 * shape of [Rational], made to compute. The proof is a [Bool] check under [Assert], whose
 * proofs are all equal, so two values with the same numerator and denominator are one value.
 *)
(* Rational.Fast.T *)
Inductive T : \Universe :=
  | introduction
      : \forall (n : Bin.Signed) (d : Nat.Fast),
          Assert (Nat0.Fast.coprime (Bin.Signed.abs n) (Nat0.Fast.Positive d)) -> T.

#[export]
Abbreviation Fast := T.

(* The type written as a word. *)
#[global]
Notation "\Rational.Fast" := T (only parsing)
  : principia_type_scope.

(* Rational.Fast.numerator *)
(* [Fast -> Bin.Signed] *)
Definition numerator := \fun (x : Fast) .
  match x with
  | Rational.Fast.introduction n _ _ => n
  end.

(* Rational.Fast.denominator *)
(* [Fast -> \Nat.Fast] *)
Definition denominator := \fun (x : Fast) .
  match x with
  | Rational.Fast.introduction _ d _ => d
  end.

(* The check computes to [true] on zero and on one over one, so [\Verum]'s proof [\verum] is the
 * proof.
 *)
(* Rational.Fast.Zero *)
(* [Fast] *)
Definition Zero := Rational.Fast.introduction Bin.Signed.Zero Nat.Fast.Unity \verum.

(* Rational.Fast.One *)
(* [Fast] *)
Definition One :=
  Rational.Fast.introduction (Bin.Signed.Positive Nat.Fast.Unity) Nat.Fast.Unity \verum.

Module Law1. (* Rational.Fast.Law *)

Module making. (* Rational.Fast.Law.making *)

(* What [make] builds is in lowest terms: [n] and [d] divided by their greatest common
 * divisor [g] share no divisor but one.
 *)
(* Rational.Fast.Law.making.irreducibility *)
Theorem irreducibility
  : \forall (n : Bin.Signed) (d : \Nat.Fast) (g : \Nat.Fast) (d' : \Nat.Fast),
      Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = Nat0.Fast.Positive g ->
      (Nat0.Fast.Positive d \div g) = Nat0.Fast.Positive d' ->
      Assert (Nat0.Fast.coprime (Bin.Signed.abs (n \div g)) (Nat0.Fast.Positive d')).
Proof.
  intros n d g d' eg ed.
  congru Nat0.Fast.convert.into.nat0, &eg |- cg.
  leibniz
    -> (Nat0.Fast.Law.conversion.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
    -> (Bin.Signed.Law.conversion.magnitude &n)
    in &cg.
  unfold Nat0.Fast.convert.into.nat0 in &cg.
  leibniz (Nat0.Law.gcd.nat.specification
            (Nat.Fast.convert.into.nat &d) (Integer.abs (Bin.Signed.convert.into.integer &n)))
          in &cg.
  let proof common := Nat0.Law.positive.injectivity &cg.
  congru Nat0.Fast.convert.into.nat0, &ed |- cd.
  leibniz (Nat0.Fast.Law.conversion.division (Nat0.Fast.Positive &d) &g) in &cd.
  unfold Nat0.Fast.convert.into.nat0 in &cd.
  let proof exact
    := Nat0.Law.quotient.nat.exact.specification
        (Nat.Fast.convert.into.nat &d)
        (Nat0.gcd.nat (Integer.abs (Bin.Signed.convert.into.integer &n))
          (Nat.Fast.convert.into.nat &d))
        (Nat0.Law.gcd.nat.right.divisibility
          (Integer.abs (Bin.Signed.convert.into.integer &n)) (Nat.Fast.convert.into.nat &d)).
  leibniz (symm &common) in &cd.
  leibniz &cd in &exact.
  let proof quotient := Nat0.Law.positive.injectivity &exact.
  let proof lowest
    := Integer.Law.division.exhaustiveness
        (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &d).
  leibniz &quotient in &lowest.
  leibniz &common in &lowest.
  lemma truth
    : Nat0.Fast.coprime (Bin.Signed.abs (&n \div &g)) (Nat0.Fast.Positive &d') = true.
  {
    leibniz
      -> (Nat0.Fast.Law.conversion.coprime
              (Bin.Signed.abs (&n \div &g)) (Nat0.Fast.Positive &d')),
      -> (Bin.Signed.Law.conversion.magnitude (&n \div &g)),
      -> (Bin.Signed.Law.conversion.division &n &g)
      in |- *.
    unfold Nat0.Fast.convert.into.nat0 in |- *.
    lemma coprime
      : Nat0.Coprime
          (Integer.abs (Bin.Signed.convert.into.integer &n \div Nat.Fast.convert.into.nat &g))
          (Nat0.Positive (Nat.Fast.convert.into.nat &d')).
    {
      unfold Nat0.Coprime in |- *.
      leibniz
        -> (Nat0.Law.gcd.nat.specification
                (Nat.Fast.convert.into.nat &d')
                (Integer.abs
                  (Bin.Signed.convert.into.integer &n \div Nat.Fast.convert.into.nat &g))),
        -> &lowest
        in |- *.
      quod idem est.
    }
    ipso (modus aequans (Nat0.Law.coprimality.reflection _ _), &coprime).
  }
  ipso (modus aequans (Assert.Law.specification _), &truth).
Qed.

End making. (* Rational.Fast.Law.making *)

End Law1. (* Rational.Fast.Law *)
Import Law1.


(* [n] over [d], both divided by their greatest common divisor [g]. Both [g] and [d] divided
 * by [g] are positive, as [d] is, so the two [Zero] branches are never taken. The proof is
 * matched on the check it proves, so that a closed value computes to [\verum] in its place: a
 * term of constructors alone, which a [Number Notation] prints and [Identity.reflexivity]
 * compares.
 *)
(* Rational.Fast.make *)
(* [Bin.Signed -> \Nat.Fast -> Fast] *)
Definition make := \fun (n : Bin.Signed) (d : \Nat.Fast) .
  match Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) as c
    return Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = c -> Fast
  with
  | Nat0.Fast.Zero       =>
      \fun (_ : Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = Nat0.Fast.Zero) .
        Zero
  | Nat0.Fast.Positive g =>
      \fun (eg : Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = Nat0.Fast.Positive g) .
        match (Nat0.Fast.Positive d \div g) as c
          return (Nat0.Fast.Positive d \div g) = c -> Fast
        with
        | Nat0.Fast.Zero        =>
            \fun (_ : (Nat0.Fast.Positive d \div g) = Nat0.Fast.Zero) . Zero
        | Nat0.Fast.Positive d' =>
            \fun (ed : (Nat0.Fast.Positive d \div g) = Nat0.Fast.Positive d') .
              Rational.Fast.introduction (n \div g) d'
                (match Nat0.Fast.coprime (Bin.Signed.abs (n \div g)) (Nat0.Fast.Positive d')
                  as b return Assert b -> Assert b
                with
                 | true  => \fun (_ : Assert true) . \verum
                 | false => \fun (p : Assert false) . p
                 end (making.irreducibility n d g d' eg ed))
        end (Identity.reflexivity (Nat0.Fast.Positive d \div g))
  end (Identity.reflexivity (Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d))).

(* Rational.Fast.negate *)
(* [Fast -> Fast] *)
Definition negate := \fun (x : Fast) . make (\negate (numerator x)) (denominator x).

#[export]
Instance Rational_Fast_negate
  : Negate Fast Fast :=
  {| Negate.negate := negate |}.

(* Rational.Fast.add *)
(* [Fast -> Fast -> Fast] *)
Definition add := \fun (x : Fast) (y : Fast) .
  make
    (numerator x \mul Bin.Signed.Positive (denominator y)
      \add numerator y \mul Bin.Signed.Positive (denominator x))
    ((denominator x) \mul (denominator y)).

#[export]
Instance Rational_Fast_add
  : Add Fast Fast Fast :=
  {| Add.add := add |}.

(* Rational.Fast.sub *)
(* [Fast -> Fast -> Fast] *)
Definition sub := \fun (x : Fast) (y : Fast) . x \add (\negate y).

#[export]
Instance Rational_Fast_sub
  : Sub Fast Fast Fast :=
  {| Sub.sub := sub |}.

(* Rational.Fast.mul *)
(* [Fast -> Fast -> Fast] *)
Definition mul := \fun (x : Fast) (y : Fast) .
  make (numerator x \mul numerator y) ((denominator x) \mul (denominator y)).

#[export]
Instance Rational_Fast_mul
  : Mul Fast Fast Fast :=
  {| Mul.mul := mul |}.

(* The numerator and the denominator change places, the sign staying on the numerator; zero
 * has no inverse.
 *)
(* Rational.Fast.inverse *)
(* [Fast -> Option Fast] *)
Definition inverse := \fun (x : Fast) .
  match numerator x with
  | Bin.Signed.Negative p => Some (make (Bin.Signed.Negative (denominator x)) p)
  | Bin.Signed.Zero       => None
  | Bin.Signed.Positive p => Some (make (Bin.Signed.Positive (denominator x)) p)
  end.

(* [inverse] made total, for [Field]: [Zero], which has no inverse, is sent
 * to [Zero].
 *)
(* Rational.Fast.reciprocal *)
(* [Fast -> Fast] *)
Definition reciprocal := \fun (x : Fast) .
  match inverse x with
  | Some y => y
  | None   => Zero
  end.

(* Rational.Fast.LessThan *)
(* [Fast -> Fast -> \Prop] *)
Definition LessThan := \fun (x : Fast) (y : Fast) .
  (numerator x \mul Bin.Signed.Positive (denominator y)
    < numerator y \mul Bin.Signed.Positive (denominator x))%b.

#[global]
Notation "x < y" := (LessThan x y) (only parsing)
  : principia_rational_fast_scope.

(* Rational.Fast.LessThanOrEqualTo *)
(* [Fast -> Fast -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

#[global]
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "'(<)'" := LessThan (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_rational_fast_scope.

(* Rational.Fast.equal_to *)
(* [Fast -> Fast -> \Bool] *)
Definition equal_to := \fun (x : Fast) (y : Fast) .
  ((numerator x \mul Bin.Signed.Positive (denominator y)) ==
    (numerator y \mul Bin.Signed.Positive (denominator x))).

Module hash. (* Rational.Fast.hash *)

(* [x] read into a hasher: its numerator, then its denominator. A value is
 * in lowest terms, so equal values give the same bits.
 *)
(* Rational.Fast.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Fast -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : Fast) (s : S) .
  Nat.Fast.hash.absorb (denominator x) (Bin.Signed.hash.absorb (numerator x) s).

End hash. (* Rational.Fast.hash *)

(* Rational.Fast.less_than *)
(* [Fast -> Fast -> \Bool] *)
Definition less_than := \fun (x : Fast) (y : Fast) .
  ((numerator x \mul Bin.Signed.Positive (denominator y)) \precedes
    (numerator y \mul Bin.Signed.Positive (denominator x))).


Module convert. (* Rational.Fast.convert *)

Module into. (* Rational.Fast.convert.into *)

(* The same fraction as a [Rational]. [Rational.make] leaves a pair in lowest terms as it is,
 * so no proof has to be carried over.
 *)
(* Rational.Fast.convert.into.rational *)
(* [Fast -> \Rational] *)
Definition rational := \fun (x : Fast) .
  Rational.make
    (Bin.Signed.convert.into.integer (numerator x)) (Nat.Fast.convert.into.nat (denominator x)).

Module bin. (* Rational.Fast.convert.into.bin *)

(* The numerator, when the denominator is one. *)
(* Rational.Fast.convert.into.bin.signed *)
(* [Fast -> Option Bin.Signed] *)
Definition signed := \fun (x : Fast) .
  match denominator x with
  | Nat.Fast.Unity        => Some (numerator x)
  | Nat.Fast.AppendZero _ => None
  | Nat.Fast.AppendOne _  => None
  end.

End bin. (* Rational.Fast.convert.into.bin *)

(* The value as a decimal literal, when it is one. The denominator [d] divides ten to the
 * number [k] of its bits exactly when its prime factors are two and five, and the value is
 * then [n \mul (10^k / d)] over [10^k]: the digits after the point are those of [10^k] plus the
 * remainder with the leading one dropped, so that their leading zeros stay, and their
 * trailing zeros are dropped.
 *)
(* Rational.Fast.convert.into.numeral *)
(* [Fast -> Option Literal.Fractional] *)
Definition numeral := \fun (x : Fast) .
  let power
    := (fix tens (b : \Nat.Fast) : \Nat.Fast :=
          match b with
          | Nat.Fast.Unity         => 1010%nat_fast
          | Nat.Fast.AppendZero b' => (1010 \mul tens b')%nat_fast
          | Nat.Fast.AppendOne b'  => (1010 \mul tens b')%nat_fast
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
  match (Nat0.Fast.Positive power \modulo denominator x) with
  | Nat0.Fast.Positive _ => None
  | Nat0.Fast.Zero       =>
      let scaled
        := (Bin.Signed.abs (numerator x) \mul (Nat0.Fast.Positive power \div denominator x))
      in
      let integer := Nat0.Fast.convert.into.dec (scaled \div power) in
      let fraction
        := match Nat0.Fast.convert.into.dec (Nat0.Fast.Positive power \add scaled \modulo power)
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
Definition signed := \fun (n : Bin.Signed) . make n Nat.Fast.Unity.

End bin. (* Rational.Fast.convert.from.bin *)

(* [m] times ten to the [e], exactly: a positive [e] scales the numerator, a negative one the
 * denominator.
 *)
(* Rational.Fast.convert.from.scientific *)
(* [Bin.Signed -> Bin.Signed -> Fast] *)
Definition scientific := \fun (m : Bin.Signed) (e : Bin.Signed) .
  match e with
  | Bin.Signed.Negative p => make m (1010 \pow p)%nat_fast
  | Bin.Signed.Zero       => convert.from.bin.signed m
  | Bin.Signed.Positive p =>
      convert.from.bin.signed (m \mul Bin.Signed.Positive (1010 \pow p)%nat_fast)%b
  end.

(* A decimal literal read exactly; hexadecimal is refused. The digits after the point divide
 * by ten to their number, which is [convert.from.dec 1 f \sub convert.from.dec 0 f] for the
 * digits [f], and an exponent multiplies by [convert.from.scientific 1 e].
 *)
(* Rational.Fast.convert.from.numeral *)
(* [Literal.Fractional -> Option Fast] *)
Definition numeral := \fun (l : Literal.Fractional) .
  let magnitude := \fun (u : Literal.DEC.Unsigned) (f : Literal.DEC.Unsigned) .
    Bin.Signed.convert.from.nat0.fast
      (Nat0.Fast.convert.from.dec (Nat0.Fast.convert.from.dec Nat0.Fast.Zero u) f)
  in
  let signed := \fun (s : Literal.DEC.Signed) (f : Literal.DEC.Unsigned) .
    match s with
    | Literal.DEC.Signed.Positive u => magnitude u f
    | Literal.DEC.Signed.Negative u => \negate (magnitude u f)
    end
  in
  let scale := \fun (f : Literal.DEC.Unsigned) .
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
        (make (signed s f) (scale f)
          \mul scientific (Bin.Signed.Positive Nat.Fast.Unity) (signed e Literal.DEC.Unsigned.End))
  | Literal.Fractional.HEX _ => None
  end.

End from. (* Rational.Fast.convert.from *)

End convert. (* Rational.Fast.convert *)

Module Law2. (* Rational.Fast.Law *)

(* The laws state this type against [Rational] through [convert.into.rational]. *)
Module conversion. (* Rational.Fast.Law.conversion *)

(* The numerator and the denominator of [x], converted, are in lowest terms. *)
(* Rational.Fast.Law.conversion.lowest *)
#[local]
Lemma lowest
  : \forall (x : Fast),
      Nat0.gcd.nat (Integer.abs (Bin.Signed.convert.into.integer (Fast.numerator x)))
        (Nat.Fast.convert.into.nat (Fast.denominator x))
      = Nat.One.
Proof.
  intro x.
  match &x with | n d p end.
  unfold Fast.numerator, Fast.denominator in |- *.
  modus aequans (Assert.Law.specification _), &p |- truth.
  leibniz
    -> (Nat0.Fast.Law.conversion.coprime (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
    -> (Bin.Signed.Law.conversion.magnitude &n)
    in &truth.
  unfold Nat0.Fast.convert.into.nat0 in &truth.
  modus aequans (Nat0.Law.coprimality.reflection _ _), &truth |- coprime.
  unfold Nat0.Coprime in &coprime.
  leibniz (Nat0.Law.gcd.nat.specification
            (Nat.Fast.convert.into.nat &d) (Integer.abs (Bin.Signed.convert.into.integer &n)))
          in &coprime.
  ipso (Nat0.Law.positive.injectivity &coprime).
Qed.

(* Rational.Fast.Law.conversion.numerator *)
Theorem numerator
  : \forall (x : Fast),
      Bin.Signed.convert.into.integer (numerator x)
      = Rational.numerator (convert.into.rational x).
Proof.
  intro x.
  let proof retraction
    := Rational.Law.making.retraction
        (Rational.introduction
          (Bin.Signed.convert.into.integer (Fast.numerator &x))
          (Nat.Fast.convert.into.nat (Fast.denominator &x)) (conversion.lowest &x)).
  unfold Rational.numerator, Rational.denominator in &retraction.
  unfold convert.into.rational in |- *.
  leibniz &retraction in |- *.
  quod idem est.
Qed.

(* Rational.Fast.Law.conversion.denominator *)
Theorem denominator
  : \forall (x : Fast),
      Nat.Fast.convert.into.nat (denominator x)
      = Rational.denominator (convert.into.rational x).
Proof.
  intro x.
  let proof retraction
    := Rational.Law.making.retraction
        (Rational.introduction
          (Bin.Signed.convert.into.integer (Fast.numerator &x))
          (Nat.Fast.convert.into.nat (Fast.denominator &x)) (conversion.lowest &x)).
  unfold Rational.numerator, Rational.denominator in &retraction.
  unfold convert.into.rational in |- *.
  leibniz &retraction in |- *.
  quod idem est.
Qed.

(* Rational.Fast.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {x : Fast} {y : Fast}, convert.into.rational x = convert.into.rational y -> x = y.
Proof.
  intros x y e.
  congru Rational.numerator, &e |- en.
  congru Rational.denominator, &e |- ed.
  leibniz
    <- (conversion.numerator &x),
    <- (conversion.numerator &y)
    in &en.
  leibniz
    <- (conversion.denominator &x),
    <- (conversion.denominator &y)
    in &ed.
  let proof sn := Bin.Signed.Law.conversion.injectivity &en.
  let proof sd := Nat.Fast.Law.conversion.injectivity &ed.
  match &x with | n1 d1 p1 end.
  match &y with | n2 d2 p2 end.
  unfold Fast.numerator in &sn.
  unfold Fast.denominator in &sd.
  match &sn with end.
  match &sd with end.
  leibniz (Assert.Law.uniqueness _ &p1 &p2) in |- *.
  quod idem est.
Qed.

(* Rational.Fast.Law.conversion.making *)
Theorem making
  : \forall (n : Bin.Signed) (d : \Nat.Fast),
      convert.into.rational (make n d)
      = Rational.make (Bin.Signed.convert.into.integer n) (Nat.Fast.convert.into.nat d).
Proof.
  intros n d.
  (* [make] matches on the greatest common divisor and on the quotient with each equation
   * kept for the proof, so the case split is over a variable standing for each.
   *)
  lemma outer
    : \forall (c : \Nat0.Fast)
        (eg : Nat0.Fast.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d) = c),
        convert.into.rational
          (match c as c'
            return Nat0.Fast.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d) = c' -> Fast
          with
           | Nat0.Fast.Zero       =>
              \fun (_ : Nat0.Fast.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)
                      = Nat0.Fast.Zero) .
                Zero
           | Nat0.Fast.Positive g =>
              \fun (eg' : Nat0.Fast.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)
                        = Nat0.Fast.Positive g) .
                match (Nat0.Fast.Positive &d \div g) as c'
                  return (Nat0.Fast.Positive &d \div g) = c' -> Fast
                with
                | Nat0.Fast.Zero        =>
                    \fun (_ : (Nat0.Fast.Positive &d \div g) = Nat0.Fast.Zero) . Zero
                | Nat0.Fast.Positive d' =>
                    \fun (ed : (Nat0.Fast.Positive &d \div g) = Nat0.Fast.Positive d') .
                      Rational.Fast.introduction (&n \div g) d'
                        (match Nat0.Fast.coprime
                                (Bin.Signed.abs (&n \div g)) (Nat0.Fast.Positive d')
                          as b return Assert b -> Assert b
                        with
                         | true  => \fun (_ : Assert true) . \verum
                         | false => \fun (p : Assert false) . p
                         end (making.irreducibility &n &d g d' eg' ed))
                end (Identity.reflexivity (Nat0.Fast.Positive &d \div g))
           end eg)
        = Rational.make (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &d).
  {
  intro c.
  match &c with | | g end; intro eg.
  - congru Nat0.Fast.convert.into.nat0, &eg |- cg.
    leibniz
      -> (Nat0.Fast.Law.conversion.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
      -> (Bin.Signed.Law.conversion.magnitude &n)
      in &cg.
    unfold Nat0.Fast.convert.into.nat0 in &cg.
    leibniz (Nat0.Law.gcd.nat.specification
              (Nat.Fast.convert.into.nat &d) (Integer.abs (Bin.Signed.convert.into.integer &n)))
            in &cg.
    ex &cg quodlibet.
  - congru Nat0.Fast.convert.into.nat0, &eg |- cg.
    leibniz
      -> (Nat0.Fast.Law.conversion.gcd (Bin.Signed.abs &n) (Nat0.Fast.Positive &d)),
      -> (Bin.Signed.Law.conversion.magnitude &n)
      in &cg.
    unfold Nat0.Fast.convert.into.nat0 in &cg.
    let proof below
      := Nat0.Law.gcd.right.divisibility
          (Integer.abs (Bin.Signed.convert.into.integer &n))
          (Nat0.Positive (Nat.Fast.convert.into.nat &d)).
    leibniz &cg in &below.
    let proof above
      := Nat0.Law.gcd.left.divisibility
          (Integer.abs (Bin.Signed.convert.into.integer &n))
          (Nat0.Positive (Nat.Fast.convert.into.nat &d)).
    leibniz &cg in &above.
    lemma inner
      : \forall (c : \Nat0.Fast) (ed : (Nat0.Fast.Positive &d \div &g) = c),
          convert.into.rational
            (match c as c'
              return (Nat0.Fast.Positive &d \div &g) = c' -> Fast
            with
             | Nat0.Fast.Zero        =>
                \fun (_ : (Nat0.Fast.Positive &d \div &g) = Nat0.Fast.Zero) . Zero
             | Nat0.Fast.Positive d' =>
                \fun (ed' : (Nat0.Fast.Positive &d \div &g) = Nat0.Fast.Positive d') .
                  Rational.Fast.introduction (&n \div &g) d'
                    (match Nat0.Fast.coprime
                            (Bin.Signed.abs (&n \div &g)) (Nat0.Fast.Positive d')
                      as b return Assert b -> Assert b
                    with
                     | true  => \fun (_ : Assert true) . \verum
                     | false => \fun (p : Assert false) . p
                     end (making.irreducibility &n &d &g d' &eg ed'))
             end ed)
          = Rational.make (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &d).
    {
    intro c.
    match &c with | | d' end; intro ed.
    + congru Nat0.Fast.convert.into.nat0, &ed |- cd.
      leibniz (Nat0.Fast.Law.conversion.division (Nat0.Fast.Positive &d) &g) in &cd.
      unfold Nat0.Fast.convert.into.nat0 in &cd.
      let proof f
        := Nat0.Law.division.nat.quotient.positivity
            (Nat.Fast.convert.into.nat &d) (Nat.Fast.convert.into.nat &g) &below &cd.
      ex &f quodlibet.
    + congru Nat0.Fast.convert.into.nat0, &ed |- cd.
      leibniz (Nat0.Fast.Law.conversion.division (Nat0.Fast.Positive &d) &g) in &cd.
      unfold Nat0.Fast.convert.into.nat0 in &cd.
      unfold convert.into.rational in |- *.
      unfold Fast.numerator, Fast.denominator in |- *.
      leibniz (Bin.Signed.Law.conversion.division &n &g) in |- *.
      let proof whole
        := Nat0.Law.division.exactness
            (Nat0.Positive (Nat.Fast.convert.into.nat &d)) (Nat.Fast.convert.into.nat &g)
            &below.
      leibniz &cd in &whole.
      let proof product := Nat0.Law.positive.injectivity &whole.
      leibniz (Nat.Law.multiplication.commutativity
                (Nat.Fast.convert.into.nat &d') (Nat.Fast.convert.into.nat &g)) in &product.
      let proof part
        := Integer.Law.division.exactness
            (Bin.Signed.convert.into.integer &n) (Nat.Fast.convert.into.nat &g) &above.
      leibniz (Integer.Law.multiplication.commutativity
                (Bin.Signed.convert.into.integer &n \div Nat.Fast.convert.into.nat &g)
                (Integer.Positive (Nat.Fast.convert.into.nat &g))) in &part.
      let proof scaling
        := Rational.Law.making.invariance
            (Bin.Signed.convert.into.integer &n \div Nat.Fast.convert.into.nat &g)
            (Nat.Fast.convert.into.nat &d')
            (Nat.Fast.convert.into.nat &g).
      leibniz
        -> &part,
        -> &product
        in &scaling.
      ipso (symm &scaling).
    }
    ipso (&inner _ (Identity.reflexivity _)).
  }
  ipso (&outer _ (Identity.reflexivity _)).
Qed.

(* Rational.Fast.Law.conversion.embedding *)
Theorem embedding
  : \forall (n : Bin.Signed),
      convert.into.rational (convert.from.bin.signed n)
      = Rational.convert.from.integer (Bin.Signed.convert.into.integer n).
Proof.
  intro n.
  unfold convert.from.bin.signed, Rational.convert.from.integer in |- *.
  ipso (conversion.making &n Nat.Fast.Unity).
Qed.

(* Rational.Fast.Law.conversion.zero *)
Theorem zero : convert.into.rational Zero = Rational.Zero.
Proof.
  ipso (Rational.Law.making.retraction Rational.Zero).
Qed.

(* Rational.Fast.Law.conversion.one *)
Theorem one : convert.into.rational One = Rational.One.
Proof.
  ipso (Rational.Law.making.retraction Rational.One).
Qed.

(* Rational.Fast.Law.conversion.negation *)
Theorem negation
  : \forall (x : Fast),
      convert.into.rational (\negate x) = \negate (convert.into.rational x).
Proof.
  intro x.
  lemma facto
    : convert.into.rational (make (\negate (Fast.numerator &x)) (Fast.denominator &x))
      = \negate (convert.into.rational &x).
  {
    leibniz
      -> (conversion.making (\negate (Fast.numerator &x)) (Fast.denominator &x)),
      -> (Bin.Signed.Law.conversion.negation (Fast.numerator &x))
      in |- *.
    unfold convert.into.rational in |- *.
    leibniz (Rational.Law.making.negation.homomorphism
              (Bin.Signed.convert.into.integer (Fast.numerator &x))
              (Nat.Fast.convert.into.nat (Fast.denominator &x))) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Rational.Fast.Law.conversion.addition *)
Theorem addition
  : \forall (x : Fast) (y : Fast),
      convert.into.rational (x \add y)
      = ((convert.into.rational x) \add (convert.into.rational y)).
Proof.
  intros x y.
  lemma facto
    : convert.into.rational (add &x &y)
      = ((convert.into.rational &x) \add (convert.into.rational &y)).
  {
    unfold add in |- *.
    leibniz
      -> (conversion.making
              (Fast.numerator &x \mul Bin.Signed.Positive (Fast.denominator &y)
                \add Fast.numerator &y \mul Bin.Signed.Positive (Fast.denominator &x))
              ((Fast.denominator &x) \mul (Fast.denominator &y))),
      -> (Bin.Signed.Law.conversion.addition
              (Fast.numerator &x \mul Bin.Signed.Positive (Fast.denominator &y))
              (Fast.numerator &y \mul Bin.Signed.Positive (Fast.denominator &x))),
      -> (Bin.Signed.Law.conversion.multiplication
              (Fast.numerator &x) (Bin.Signed.Positive (Fast.denominator &y))),
      -> (Bin.Signed.Law.conversion.multiplication
              (Fast.numerator &y) (Bin.Signed.Positive (Fast.denominator &x))),
      -> (Nat.Fast.Law.conversion.multiplication (Fast.denominator &x) (Fast.denominator &y))
      in |- *.
    unfold convert.into.rational in |- *.
    leibniz (Rational.Law.making.addition.homomorphism
              (Bin.Signed.convert.into.integer (Fast.numerator &x))
              (Nat.Fast.convert.into.nat (Fast.denominator &x))
              (Bin.Signed.convert.into.integer (Fast.numerator &y))
              (Nat.Fast.convert.into.nat (Fast.denominator &y))) in |- *.
    (* A positive [Bin.Signed] converts to the positive [Integer] of its magnitude by
     * computation, which [quod idem est] does not do.
     *)
    quod idem est.
  }
  ipso facto.
Qed.

(* Rational.Fast.Law.conversion.subtraction *)
Theorem subtraction
  : \forall (x : Fast) (y : Fast),
      convert.into.rational (x \sub y)
      = ((convert.into.rational x) \sub (convert.into.rational y)).
Proof.
  intros x y.
  lemma facto
    : convert.into.rational (&x \add (\negate &y))
      = ((convert.into.rational &x) \add (\negate (convert.into.rational &y))).
  {
    leibniz
      -> (conversion.addition &x (\negate &y)),
      -> (conversion.negation &y)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Rational.Fast.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (x : Fast) (y : Fast),
      convert.into.rational (x \mul y)
      = ((convert.into.rational x) \mul (convert.into.rational y)).
Proof.
  intros x y.
  lemma facto
    : convert.into.rational (mul &x &y)
      = ((convert.into.rational &x) \mul (convert.into.rational &y)).
  {
    unfold mul in |- *.
    leibniz
      -> (conversion.making
              (Fast.numerator &x \mul Fast.numerator &y)
              ((Fast.denominator &x) \mul (Fast.denominator &y))),
      -> (Bin.Signed.Law.conversion.multiplication (Fast.numerator &x) (Fast.numerator &y)),
      -> (Nat.Fast.Law.conversion.multiplication (Fast.denominator &x) (Fast.denominator &y))
      in |- *.
    unfold convert.into.rational in |- *.
    leibniz (Rational.Law.making.multiplication.homomorphism
              (Bin.Signed.convert.into.integer (Fast.numerator &x))
              (Nat.Fast.convert.into.nat (Fast.denominator &x))
              (Bin.Signed.convert.into.integer (Fast.numerator &y))
              (Nat.Fast.convert.into.nat (Fast.denominator &y))) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Rational.Fast.Law.conversion.inverse *)
Theorem inverse
  : \forall (x : Fast),
      convert.into.rational \map (inverse x) = Rational.inverse (convert.into.rational x).
Proof.
  intro x.
  unfold Rational.inverse in |- *.
  leibniz
    <- (conversion.numerator &x),
    <- (conversion.denominator &x)
    in |- *.
  unfold inverse in |- *.
  match (Fast.numerator &x) with | p | | p end; unfold Bin.Signed.convert.into.integer in |- *.
  - unfold (_ \map _), Option_functor, Option.map in |- *.
    leibniz (conversion.making (Bin.Signed.Negative (Fast.denominator &x)) &p) in |- *.
    quod idem est.
  - quod idem est.
  - unfold (_ \map _), Option_functor, Option.map in |- *.
    leibniz (conversion.making (Bin.Signed.Positive (Fast.denominator &x)) &p) in |- *.
    quod idem est.
Qed.

Module comparison. (* Rational.Fast.Law.conversion.comparison *)

(* Rational.Fast.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (x : Fast) (y : Fast),
      equal_to x y = ((convert.into.rational x) == (convert.into.rational y)).
Proof.
  intros x y.
  lemma unfolded
    : ((convert.into.rational &x) == (convert.into.rational &y))
      = ((Rational.numerator (convert.into.rational &x)
            \mul (Rational.denominator (convert.into.rational &y) : \Integer)) ==
          (Rational.numerator (convert.into.rational &y)
            \mul (Rational.denominator (convert.into.rational &x) : \Integer))).
  {
    quod idem est.
  }
  leibniz &unfolded in |- *.
  unfold equal_to in |- *.
  leibniz
    <- (conversion.numerator &x),
    <- (conversion.numerator &y),
    <- (conversion.denominator &x),
    <- (conversion.denominator &y)
    in |- *.
  leibniz
    -> (Comparable.Law.equality.injection Bin.Signed.convert.into.integer
            (@Bin.Signed.Law.conversion.injectivity)
            (Fast.numerator &x \mul Bin.Signed.Positive (Fast.denominator &y))
            (Fast.numerator &y \mul Bin.Signed.Positive (Fast.denominator &x))),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator &x) (Bin.Signed.Positive (Fast.denominator &y))),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator &y) (Bin.Signed.Positive (Fast.denominator &x)))
    in |- *.
  quod idem est.
Qed.

(* Rational.Fast.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (x : Fast) (y : Fast),
      less_than x y = ((convert.into.rational x) \precedes (convert.into.rational y)).
Proof.
  intros x y.
  lemma unfolded
    : ((convert.into.rational &x) \precedes (convert.into.rational &y))
      = ((Rational.numerator (convert.into.rational &x)
            \mul (Rational.denominator (convert.into.rational &y) : \Integer)) \precedes
          (Rational.numerator (convert.into.rational &y)
            \mul (Rational.denominator (convert.into.rational &x) : \Integer))).
  {
    quod idem est.
  }
  leibniz &unfolded in |- *.
  unfold less_than in |- *.
  leibniz
    <- (conversion.numerator &x),
    <- (conversion.numerator &y),
    <- (conversion.denominator &x),
    <- (conversion.denominator &y)
    in |- *.
  leibniz
    -> (Ordered.Law.order.strict.embedding Bin.Signed.convert.into.integer
            Bin.Signed.Law.conversion.order
            (Fast.numerator &x \mul Bin.Signed.Positive (Fast.denominator &y))
            (Fast.numerator &y \mul Bin.Signed.Positive (Fast.denominator &x))),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator &x) (Bin.Signed.Positive (Fast.denominator &y))),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator &y) (Bin.Signed.Positive (Fast.denominator &x)))
    in |- *.
  quod idem est.
Qed.

End comparison. (* Rational.Fast.Law.conversion.comparison *)

(* Rational.Fast.Law.conversion.order *)
Theorem order
  : \forall (x : Fast) (y : Fast),
      LessThan x y
      \Biconditional Rational.LessThan (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  unfold LessThan, Rational.LessThan in |- *.
  leibniz
    <- (conversion.numerator &x),
    <- (conversion.numerator &y),
    <- (conversion.denominator &x),
    <- (conversion.denominator &y)
    in |- *.
  let proof b
    := Bin.Signed.Law.conversion.order
        (Fast.numerator &x \mul Bin.Signed.Positive (Fast.denominator &y))
        (Fast.numerator &y \mul Bin.Signed.Positive (Fast.denominator &x)).
  leibniz
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator &x) (Bin.Signed.Positive (Fast.denominator &y))),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator &y) (Bin.Signed.Positive (Fast.denominator &x)))
    in &b.
  ipso &b.
Qed.

Module reflexive. (* Rational.Fast.Law.conversion.reflexive *)

(* Rational.Fast.Law.conversion.reflexive.order *)
Theorem order
  : \forall (x : Fast) (y : Fast),
      LessThanOrEqualTo x y
      \Biconditional Rational.LessThanOrEqualTo (convert.into.rational x) (convert.into.rational y).
Proof.
  intros x y.
  unfold LessThanOrEqualTo, Rational.LessThanOrEqualTo in |- *.
  divide et impera.
  -
    intro h.
    match &h with | e | l end.
    + ipso ((congru convert.into.rational, &e) \disj _).
    + ipso (_ \disj (modus aequans (conversion.order &x &y), &l)).
  -
    intro h.
    match &h with | e | l end.
    + ipso ((conversion.injectivity &e) \disj _).
    + ipso (_ \disj (modus aequans (conversion.order &x &y), &l)).
Qed.

End reflexive. (* Rational.Fast.Law.conversion.reflexive *)

End conversion. (* Rational.Fast.Law.conversion *)

Module reciprocal. (* Rational.Fast.Law.reciprocal *)

(* Read in [Rational], where [Rational.Law.inverse] holds: an inverse is one,
 * and only [Zero] has none.
 *)
(* Rational.Fast.Law.reciprocal.inversion *)
Theorem inversion
  : \forall (x : Fast), \neg (x = Zero) -> (x \mul reciprocal x) = One.
Proof.
  intros x n.
  let proof c := conversion.inverse x.
  lemma image : convert.into.rational (x \mul reciprocal x) = convert.into.rational One.
  {
    let proof m
      : convert.into.rational (x \mul reciprocal x)
        = (convert.into.rational x) \mul (convert.into.rational (reciprocal x))
      := conversion.multiplication x (reciprocal x).
    leibniz
      -> &m,
      -> conversion.one
      in |- *.
    unfold reciprocal in |- *.
    match (inverse x) with | | y end |- e.
    - unfold (_ \map _), Option_functor, Option.map in c.
      symm in c.
      modus aequans (Rational.Law.inverse.definedness (convert.into.rational x)), c |- z.
      leibniz (symm conversion.zero) in z.
      ex (n (conversion.injectivity z)) quodlibet.
    - unfold (_ \map _), Option_functor, Option.map in c.
      symm in c.
      ipso
        (Rational.Law.inverse.specification (convert.into.rational x) (convert.into.rational y) c).
  }
  ipso (conversion.injectivity image).
Qed.

End reciprocal. (* Rational.Fast.Law.reciprocal *)

(* Rational.Fast.Law.nontriviality *)
Theorem nontriviality : \neg (Zero = One).
Proof.
  intros e.
  congru convert.into.rational, e |- f.
  leibniz
    -> conversion.zero,
    -> conversion.one
    in f.
  ipso (Rational.Law.nontriviality f).
Qed.

(* The laws [mutatis mutandis] reads: from here on a statement of this type is moved into
 * [Rational] and proved by [Rational]'s laws.
 *)
#[local]
Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Rational.Fast.convert.into.rational),
      constr:(@Rational.Fast.Law2.conversion.injectivity))
    :: known ().
#[local]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Rational.Fast.Law2.conversion.numerator)
    :: constr:(@Rational.Fast.Law2.conversion.denominator)
    :: constr:(@Rational.Fast.Law2.conversion.making)
    :: constr:(@Rational.Fast.Law2.conversion.embedding)
    :: constr:(@Rational.Fast.Law2.conversion.zero)
    :: constr:(@Rational.Fast.Law2.conversion.one)
    :: constr:(@Rational.Fast.Law2.conversion.negation)
    :: constr:(@Rational.Fast.Law2.conversion.addition)
    :: constr:(@Rational.Fast.Law2.conversion.subtraction)
    :: constr:(@Rational.Fast.Law2.conversion.multiplication)
    :: constr:(@Rational.Fast.Law2.conversion.inverse)
    :: constr:(@Rational.Fast.Law2.conversion.comparison.equality)
    :: constr:(@Rational.Fast.Law2.conversion.comparison.strict)
    :: constr:(@Rational.Fast.Law2.conversion.order)
    :: constr:(@Rational.Fast.Law2.conversion.reflexive.order)
    :: known ().

#[local]
Open Scope principia_rational_fast_scope.

(* The laws below are the fields of this type's instances, each moved into [Rational] by
 * [mutatis mutandis] and proved there.
 *)

Module addition. (* Rational.Fast.Law.addition *)

(* Rational.Fast.Law.addition.associativity *)
Theorem associativity
  : \forall (x : Fast) (y : Fast) (z : Fast), (x \add y) \add z = x \add (y \add z).
Proof.
  intros x y z.
  mutatis mutandis (Fast -> \Rational) in |- *.
  ipso (Rational.Law.addition.associativity _ _ _).
Qed.

(* Rational.Fast.Law.addition.commutativity *)
Theorem commutativity
  : \forall (x : Fast) (y : Fast), x \add y = y \add x.
Proof.
  intros x y.
  mutatis mutandis (Fast -> \Rational) in |- *.
  ipso (Rational.Law.addition.commutativity _ _).
Qed.

(* Rational.Fast.Law.addition.identity *)
Theorem identity
  : \forall (x : Fast), (Zero \add x = x) \Conjunction (x \add Zero = x).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis (Fast -> \Rational) in |- *.
    ipso (Rational.Law.addition.left.identity _).
  - mutatis mutandis (Fast -> \Rational) in |- *.
    ipso (Rational.Law.addition.right.identity _).
Qed.

(* Rational.Fast.Law.addition.inverse *)
Theorem inverse
  : \forall (x : Fast), ((\negate x) \add x = Zero) \Conjunction (x \add (\negate x) = Zero).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis (Fast -> \Rational) in |- *.
    ipso (Rational.Law.addition.left.inverse _).
  - mutatis mutandis (Fast -> \Rational) in |- *.
    ipso (Rational.Law.addition.right.inverse _).
Qed.

End addition. (* Rational.Fast.Law.addition *)

Module multiplication. (* Rational.Fast.Law.multiplication *)

(* Rational.Fast.Law.multiplication.associativity *)
Theorem associativity
  : \forall (x : Fast) (y : Fast) (z : Fast), (x \mul y) \mul z = x \mul (y \mul z).
Proof.
  intros x y z.
  mutatis mutandis (Fast -> \Rational) in |- *.
  ipso (Rational.Law.multiplication.associativity _ _ _).
Qed.

(* Rational.Fast.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall (x : Fast) (y : Fast), x \mul y = y \mul x.
Proof.
  intros x y.
  mutatis mutandis (Fast -> \Rational) in |- *.
  ipso (Rational.Law.multiplication.commutativity _ _).
Qed.

(* Rational.Fast.Law.multiplication.identity *)
Theorem identity
  : \forall (x : Fast), (One \mul x = x) \Conjunction (x \mul One = x).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis (Fast -> \Rational) in |- *.
    ipso (Rational.Law.multiplication.left.identity _).
  - mutatis mutandis (Fast -> \Rational) in |- *.
    ipso (Rational.Law.multiplication.right.identity _).
Qed.

Module distributivity. (* Rational.Fast.Law.multiplication.distributivity *)

Module over. (* Rational.Fast.Law.multiplication.distributivity.over *)

(* Rational.Fast.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : Fast) (y : Fast) (z : Fast),
      (x \mul (y \add z) = (x \mul y) \add (x \mul z))
      \Conjunction ((y \add z) \mul x = (y \mul x) \add (z \mul x)).
Proof.
  intros x y z.
  divide et impera.
  - mutatis mutandis (Fast -> \Rational) in |- *.
    ipso (Rational.Law.multiplication.left.distributivity.over.addition _ _ _).
  - mutatis mutandis (Fast -> \Rational) in |- *.
    ipso (Rational.Law.multiplication.right.distributivity.over.addition _ _ _).
Qed.

End over. (* Rational.Fast.Law.multiplication.distributivity.over *)

End distributivity. (* Rational.Fast.Law.multiplication.distributivity *)

End multiplication. (* Rational.Fast.Law.multiplication *)

Module order. (* Rational.Fast.Law.order *)

Module strict. (* Rational.Fast.Law.order.strict *)

(* Rational.Fast.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall (x : Fast) (y : Fast) (z : Fast), x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  mutatis mutandis (Fast -> \Rational) in &h1, &h2 |- *.
  ipso (Rational.Law.order.strict.transitivity _ _ _ &h1 &h2).
Qed.

(* Rational.Fast.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : Fast), \neg (x < x).
Proof.
  intro x.
  mutatis mutandis (Fast -> \Rational) in |- *.
  ipso (Rational.Law.order.strict.irreflexivity (convert.into.rational &x)).
Qed.

(* Rational.Fast.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (x : Fast) (y : Fast), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Rational.Law.order.strict.trichotomy (convert.into.rational &x) (convert.into.rational &y).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj (modus aequans (conversion.order &x &y), &less), _.
  - match &rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.injectivity &equal) \disj _)).
    + ipso (_ \disj (_ \disj (modus aequans (conversion.order &y &x), &greater))).
Qed.

(* Rational.Fast.Law.order.strict.reflection *)
Theorem reflection
  : \forall (x : Fast) (y : Fast), less_than x y = true \Biconditional x < y.
Proof.
  intros x y.
  leibniz (conversion.comparison.strict &x &y) in |- *.
  let proof r := Ordered.reflection (convert.into.rational &x) (convert.into.rational &y).
  divide et impera.
  - intro c.
    ipso (modus aequans (conversion.order &x &y), (modus aequans &r, &c)).
  - intro h.
    ipso (modus aequans &r, (modus aequans (conversion.order &x &y), &h)).
Qed.

End strict. (* Rational.Fast.Law.order.strict *)

End order. (* Rational.Fast.Law.order *)

Module equality. (* Rational.Fast.Law.equality *)

(* Rational.Fast.Law.equality.reflection *)
Theorem reflection
  : \forall (x : Fast) (y : Fast), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  leibniz (conversion.comparison.equality &x &y) in |- *.
  let proof r := Setoid.Decidable.reflection (convert.into.rational &x) (convert.into.rational &y).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity (modus aequans &r, &e)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.rational, &e)).
Qed.

End equality. (* Rational.Fast.Law.equality *)

#[local]
Close Scope principia_rational_fast_scope.

End Law2. (* Rational.Fast.Law *)
Import Law2.

#[global]
Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Rational.Fast.convert.into.rational),
      constr:(@Rational.Fast.Law2.conversion.injectivity))
    :: known ().

#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Rational.Fast.Law2.conversion.numerator)
    :: constr:(@Rational.Fast.Law2.conversion.denominator)
    :: constr:(@Rational.Fast.Law2.conversion.making)
    :: constr:(@Rational.Fast.Law2.conversion.embedding)
    :: constr:(@Rational.Fast.Law2.conversion.zero)
    :: constr:(@Rational.Fast.Law2.conversion.one)
    :: constr:(@Rational.Fast.Law2.conversion.negation)
    :: constr:(@Rational.Fast.Law2.conversion.addition)
    :: constr:(@Rational.Fast.Law2.conversion.subtraction)
    :: constr:(@Rational.Fast.Law2.conversion.multiplication)
    :: constr:(@Rational.Fast.Law2.conversion.inverse)
    :: constr:(@Rational.Fast.Law2.conversion.comparison.equality)
    :: constr:(@Rational.Fast.Law2.conversion.comparison.strict)
    :: constr:(@Rational.Fast.Law2.conversion.order)
    :: constr:(@Rational.Fast.Law2.conversion.reflexive.order)
    :: known ().

Module Law := Law1 <+ Law2. (* Rational.Fast.Law *)

End Fast. (* Rational.Fast *)

#[export]
Abbreviation Fast := Fast.T.

End Rational. (* Rational *)

Export (notations) Rational.Fast.

#[export]
Existing Instance Rational.Fast.Rational_Fast_add.
#[export]
Existing Instance Rational.Fast.Rational_Fast_mul.
#[export]
Existing Instance Rational.Fast.Rational_Fast_negate.
#[export]
Existing Instance Rational.Fast.Rational_Fast_sub.

(* A value is written as a decimal literal under its key, [1.5%q_fast], [(-0.25)%q_fast] or
 * [15e-1%q_fast], in decimal digits; a closed value prints back so when it is a decimal.
 *)
#[global]
Number Notation Rational.Fast Rational.Fast.convert.from.numeral
  Rational.Fast.convert.into.numeral
  : principia_rational_fast_scope.

#[export]
Instance Rational_Fast_comparable
  : Comparable \Rational.Fast :=
  {| Setoid.Decidable.equal_to   := Rational.Fast.equal_to
   ; Setoid.Decidable.reflection := Rational.Fast.Law.equality.reflection |}.

#[export]
Instance Rational_Fast_hash
  : Hash \Rational.Fast :=
  {| Hash.absorb :=
      \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . Rational.Fast.hash.absorb |}.

#[export]
Instance Rational_Fast_ordered
  : Ordered (<)%q_fast :=
  {| Ordered.precedes      := Rational.Fast.less_than
   ; Ordered.reflection    := Rational.Fast.Law.order.strict.reflection
   ; Ordered.irreflexivity := Rational.Fast.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := Rational.Fast.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Rational.Fast.Law.order.strict.trichotomy |}.

(* The tests, [compare], [min] and [max] as the instances above write them, moved into
 * [Rational] by [mutatis mutandis] along [convert.into.rational], an order embedding.
 *)
#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(Comparable.Law.equality.injection
              (CA := Rational_Fast_comparable) (CB := Rational_comparable)
              Rational.Fast.convert.into.rational (@Rational.Fast.Law.conversion.injectivity))
    :: constr:(Ordered.Law.order.strict.embedding
                  (OA := Rational_Fast_ordered) (OB := Rational_ordered)
                  Rational.Fast.convert.into.rational Rational.Fast.Law.conversion.order)
    :: constr:(Ordered.Law.minimum.embedding
                  (OA := Rational_Fast_ordered) (OB := Rational_ordered)
                  Rational.Fast.convert.into.rational Rational.Fast.Law.conversion.order)
    :: constr:(Ordered.Law.maximum.embedding
                  (OA := Rational_Fast_ordered) (OB := Rational_ordered)
                  Rational.Fast.convert.into.rational Rational.Fast.Law.conversion.order)
    :: constr:(Ordered.Law.comparison.embedding
                  (OA := Rational_Fast_ordered) (OB := Rational_ordered)
                  Rational.Fast.convert.into.rational Rational.Fast.Law.conversion.order)
    :: known ().

#[export]
Instance Rational_Fast_add_monoid : Monoid (\add) Rational.Fast.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Rational.Fast.Law.addition.associativity |} |}
   ; Monoid.identity := Rational.Fast.Law.addition.identity |}.

#[export]
Instance Rational_Fast_add_commutative : Commutative (A := \Rational.Fast) (\add) :=
  {| Commutative.commutativity := Rational.Fast.Law.addition.commutativity |}.

#[export]
Instance Rational_Fast_mul_monoid : Monoid (\mul) Rational.Fast.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Rational.Fast.Law.multiplication.associativity |} |}
   ; Monoid.identity := Rational.Fast.Law.multiplication.identity |}.

#[export]
Instance Rational_Fast_mul_commutative : Commutative (A := \Rational.Fast) (\mul) :=
  {| Commutative.commutativity := Rational.Fast.Law.multiplication.commutativity |}.

#[export]
Instance Rational_Fast_add_group
  : Group (\add) Rational.Fast.Zero (\negate) :=
  {| Group.monoid  := Rational_Fast_add_monoid
   ; Group.inverse := Rational.Fast.Law.addition.inverse |}.

#[export]
Instance Rational_Fast_add_abelian_group
  : Group.Abelian (\add) Rational.Fast.Zero (\negate) :=
  {| Group.Abelian.group       := Rational_Fast_add_group
   ; Group.Abelian.commutativity := Rational_Fast_add_commutative |}.

#[export]
Instance Rational_Fast_ring
  : Ring (\add) Rational.Fast.Zero (\negate)
      (\mul) Rational.Fast.One :=
  {| Ring.abelian_group  := Rational_Fast_add_abelian_group
   ; Ring.monoid         := Rational_Fast_mul_monoid
   ; Ring.distributivity :=
      {| Distributive.distributivity :=
          Rational.Fast.Law.multiplication.distributivity.over.addition |} |}.

#[export]
Instance Rational_Fast_field
  : Field (\add) Rational.Fast.Zero (\negate)
      (\mul) Rational.Fast.One Rational.Fast.reciprocal :=
  {| Field.ring          := Rational_Fast_ring
   ; Field.commutativity := Rational_Fast_mul_commutative
   ; Field.inversion     := Rational.Fast.Law.reciprocal.inversion
   ; Field.nontriviality := Rational.Fast.Law.nontriviality |}.
