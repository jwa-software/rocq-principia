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
From Principia Require Import Types.Typeclass.Into.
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
          Assert (Nat0.Fast.test.coprime (Bin.Signed.abs n) (d \into \Nat0.Fast)) -> T.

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
  Rational.Fast.introduction 1%b Nat.Fast.Unity \verum.

Module Law1. (* Rational.Fast.Law *)

Module making. (* Rational.Fast.Law.making *)

(* What [make] builds is in lowest terms: [n] and [d] divided by their greatest common
 * divisor [g] share no divisor but one.
 *)
(* Rational.Fast.Law.making.irreducibility *)
Theorem irreducibility
  : \forall (n : Bin.Signed) (d : \Nat.Fast) (g : \Nat.Fast) (d' : \Nat.Fast),
      Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast) = (g \into \Nat0.Fast) ->
      ((d \into \Nat0.Fast) \div g) = (d' \into \Nat0.Fast) ->
      Assert (Nat0.Fast.test.coprime (Bin.Signed.abs (n \div g)) (d' \into \Nat0.Fast)).
Proof.
  intros n d g d' eg ed.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in eg, ed.
  let proof common
    := Nat0.Law.positive.injectivity
        (trans (symm (Nat0.Law.gcd.nat.specification
                      (d \into \Nat) (Integer.abs (n \into \Integer)))), eg).
  leibniz (symm common) in ed.
  let proof exact
    := Nat0.Law.quotient.nat.exact.specification
        (d \into \Nat)
        (Nat0.gcd.nat (Integer.abs (n \into \Integer)) (d \into \Nat))
        (Nat0.Law.gcd.nat.right.divisibility (Integer.abs (n \into \Integer)) (d \into \Nat)).
  let proof quotient := Nat0.Law.positive.injectivity (trans exact, ed).
  let proof lowest
    := Integer.Law.division.exhaustiveness (n \into \Integer) (d \into \Nat).
  leibniz quotient in lowest.
  leibniz common in lowest.
  lemma truth
    : Nat0.Fast.test.coprime (Bin.Signed.abs (n \div g)) (d' \into \Nat0.Fast) = true.
  {
    leibniz
      -> (Nat0.Fast.Law.conversion.coprime
              (Bin.Signed.abs (n \div g)) (d' \into \Nat0.Fast)),
      -> (Bin.Signed.Law.conversion.magnitude (n \div g)),
      -> (Bin.Signed.Law.conversion.division n g)
      in |- *.
    lemma coprime
      : Nat0.Proposition.Coprime
          (Integer.abs ((n \into \Integer) \div (g \into \Nat)))
          (d' \into \Nat \into \Nat0).
    {
      lemma reduced
        : Nat0.gcd
            (Integer.abs ((n \into \Integer) \div (g \into \Nat)))
            (d' \into \Nat \into \Nat0)
          = 1%n0.
      {
        leibniz
          -> (Nat0.Law.conversion.from.nat.computation (d' \into \Nat)),
          -> (Nat0.Law.gcd.nat.specification
                  (d' \into \Nat)
                  (Integer.abs ((n \into \Integer) \div (g \into \Nat)))),
          -> lowest
          in |- *.
        quod idem est.
      }
      ipso (modus aequans (Nat0.Law.coprimality.specification _ _), reduced).
    }
    ipso (modus aequans (Nat0.Law.coprimality.reflection _ _), coprime).
  }
  ipso (modus aequans (Assert.Law.specification _), truth).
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
  match Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast) as c
    return Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast) = c -> Fast
  with
  | Nat0.Fast.Zero       =>
      \fun (_ : Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast) = Nat0.Fast.Zero) .
        Zero
  | Nat0.Fast.Positive g =>
      \fun (eg : Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast) = Nat0.Fast.Positive g) .
        match ((d \into \Nat0.Fast) \div g) as c
          return ((d \into \Nat0.Fast) \div g) = c -> Fast
        with
        | Nat0.Fast.Zero        =>
            \fun (_ : ((d \into \Nat0.Fast) \div g) = Nat0.Fast.Zero) . Zero
        | Nat0.Fast.Positive d' =>
            \fun (ed : ((d \into \Nat0.Fast) \div g) = Nat0.Fast.Positive d') .
              Rational.Fast.introduction (n \div g) d'
                (match Nat0.Fast.test.coprime (Bin.Signed.abs (n \div g)) (d' \into \Nat0.Fast)
                  as b return Assert b -> Assert b
                with
                 | true  => \fun (_ : Assert true) . \verum
                 | false => (\identity)
                 end (making.irreducibility n d g d' eg ed))
        end (Identity.reflexivity ((d \into \Nat0.Fast) \div g))
  end (Identity.reflexivity (Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast))).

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
    (numerator x \mul ((denominator y) \into Bin.Signed)
      \add numerator y \mul ((denominator x) \into Bin.Signed))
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
  | Bin.Signed.Positive p => Some (make ((denominator x) \into Bin.Signed) p)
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

Module Proposition. (* Rational.Fast.Proposition *)

(* Rational.Fast.Proposition.LessThan *)
(* [Fast -> Fast -> \Prop] *)
Definition LessThan := \fun (x : Fast) (y : Fast) .
  (numerator x \mul ((denominator y) \into Bin.Signed)
    < numerator y \mul ((denominator x) \into Bin.Signed))%b.

(* Rational.Fast.Proposition.LessThanOrEqualTo *)
(* [Fast -> Fast -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive Proposition.LessThan.

End Proposition. (* Rational.Fast.Proposition *)

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_rational_fast_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_rational_fast_scope.

#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_rational_fast_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_rational_fast_scope.

(* Rational.Fast.equal_to *)
(* [Fast -> Fast -> \Bool] *)
Definition equal_to := \fun (x : Fast) (y : Fast) .
  ((numerator x \mul ((denominator y) \into Bin.Signed)) ==
    (numerator y \mul ((denominator x) \into Bin.Signed))).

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
  ((numerator x \mul ((denominator y) \into Bin.Signed)) \precedes
    (numerator y \mul ((denominator x) \into Bin.Signed))).


(* The same fraction as a [Rational]. [Rational.make] leaves a pair in lowest terms as it is, so
 * no proof has to be carried over.
 *)
#[export]
Instance Rational_Fast_into_rational
  : Fast \Into \Rational :=
  {| Into.into :=
      \fun (x : Fast) .
        Rational.make ((numerator x) \into \Integer) ((denominator x) \into \Nat) |}.

(* The numerator, when the denominator is one. *)
#[export]
Instance Rational_Fast_into_option_bin_signed
  : Fast \Into Option Bin.Signed :=
  {| Into.into :=
      \fun (x : Fast) .
        match denominator x with
        | Nat.Fast.Unity        => Some (numerator x)
        | Nat.Fast.AppendZero _ => None
        | Nat.Fast.AppendOne _  => None
        end |}.

#[export]
Instance Bin_Signed_into_rational_fast
  : Bin.Signed \Into Fast :=
  {| Into.into := \fun (n : Bin.Signed) . make n Nat.Fast.Unity |}.

Module represent. (* Rational.Fast.represent *)

(* The value as a decimal literal, when it is one. The denominator [d] divides ten to the
 * number [k] of its bits exactly when its prime factors are two and five, and the value is
 * then [n \mul (10^k / d)] over [10^k]: the digits after the point are those of [10^k] plus the
 * remainder with the leading one dropped, so that their leading zeros stay, and their
 * trailing zeros are dropped.
 *)
(* Rational.Fast.represent.numeral *)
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
  match ((power \into \Nat0.Fast) \modulo denominator x) with
  | Nat0.Fast.Positive _ => None
  | Nat0.Fast.Zero       =>
      let scaled
        := (Bin.Signed.abs (numerator x) \mul ((power \into \Nat0.Fast) \div denominator x))
      in
      let integer := Nat0.Fast.represent.dec (scaled \div power) in
      let fraction
        := match Nat0.Fast.represent.dec ((power \into \Nat0.Fast) \add scaled \modulo power)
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

End represent. (* Rational.Fast.represent *)

Module interpret. (* Rational.Fast.interpret *)

(* [m] times ten to the [e], exactly: a positive [e] scales the numerator, a negative one the
 * denominator.
 *)
(* Rational.Fast.interpret.scientific *)
(* [Bin.Signed -> Bin.Signed -> Fast] *)
Definition scientific := \fun (m : Bin.Signed) (e : Bin.Signed) .
  match e with
  | Bin.Signed.Negative p => make m (1010 \pow p)%nat_fast
  | Bin.Signed.Zero       => m \into Fast
  | Bin.Signed.Positive p =>
      (m \mul ((1010 \pow p)%nat_fast \into Bin.Signed))%b \into Fast
  end.

(* A decimal literal read exactly; hexadecimal is refused. The digits after the point divide
 * by ten to their number, which is [interpret.dec 1 f \sub interpret.dec 0 f] for the
 * digits [f], and an exponent multiplies by [interpret.scientific 1 e].
 *)
(* Rational.Fast.interpret.numeral *)
(* [Literal.Fractional -> Option Fast] *)
Definition numeral := \fun (l : Literal.Fractional) .
  let magnitude := \fun (u : Literal.DEC.Unsigned) (f : Literal.DEC.Unsigned) .
    (Nat0.Fast.interpret.dec (Nat0.Fast.interpret.dec 0%nat0_fast u) f) \into Bin.Signed
  in
  let signed := \fun (s : Literal.DEC.Signed) (f : Literal.DEC.Unsigned) .
    match s with
    | Literal.DEC.Signed.Positive u => magnitude u f
    | Literal.DEC.Signed.Negative u => \negate (magnitude u f)
    end
  in
  let scale := \fun (f : Literal.DEC.Unsigned) .
    match Nat0.Fast.sub.saturating
            (Nat0.Fast.interpret.dec 1%nat0_fast f)
            (Nat0.Fast.interpret.dec 0%nat0_fast f) with
    | Nat0.Fast.Zero       => Nat.Fast.Unity
    | Nat0.Fast.Positive q => q
    end
  in
  match l with
  | Literal.Fractional.DEC (Literal.DEC.Fractional.Point s f) => Some (make (signed s f) (scale f))
  | Literal.Fractional.DEC (Literal.DEC.Fractional.PointExponent s f e) =>
      Some
        (make (signed s f) (scale f)
          \mul scientific 1%b (signed e Literal.DEC.Unsigned.End))
  | Literal.Fractional.HEX _ => None
  end.

End interpret. (* Rational.Fast.interpret *)

Module Law2. (* Rational.Fast.Law *)

(* The laws state this type against [Rational] through the conversion into [Rational]. *)
Module conversion. (* Rational.Fast.Law.conversion *)

(* The numerator and the denominator of [x], converted, are in lowest terms. *)
(* Rational.Fast.Law.conversion.lowest *)
#[local]
Lemma lowest
  : \forall (x : Fast),
      Nat0.gcd.nat (Integer.abs ((Fast.numerator x) \into \Integer))
        ((Fast.denominator x) \into \Nat)
      = Nat.One.
Proof.
  intro x.
  match x with | n d p end.
  unfold Fast.numerator, Fast.denominator in |- *.
  modus aequans (Assert.Law.specification _), p |- truth.
  leibniz
    -> (Nat0.Fast.Law.conversion.coprime (Bin.Signed.abs n) (d \into \Nat0.Fast)),
    -> (Bin.Signed.Law.conversion.magnitude n)
    in truth.
  modus aequans (Nat0.Law.coprimality.reflection _ _), truth |- coprime.
  modus aequans (Nat0.Law.coprimality.specification _ _), coprime |- reduced.
  ipso (Nat0.Law.positive.injectivity
          (trans (symm (Nat0.Law.gcd.nat.specification
                          (d \into \Nat) (Integer.abs (n \into \Integer)))), reduced)).
Qed.

(* Rational.Fast.Law.conversion.numerator *)
Theorem numerator
  : \forall (x : Fast),
      ((numerator x) \into \Integer) = Rational.numerator (x \into \Rational).
Proof.
  intro x.
  let proof retraction
    := Rational.Law.making.retraction
        (Rational.introduction
          ((Fast.numerator x) \into \Integer)
          ((Fast.denominator x) \into \Nat) (conversion.lowest x)).
  ipso (symm (congru Rational.numerator, retraction)).
Qed.

(* Rational.Fast.Law.conversion.denominator *)
Theorem denominator
  : \forall (x : Fast),
      ((denominator x) \into \Nat) = Rational.denominator (x \into \Rational).
Proof.
  intro x.
  let proof retraction
    := Rational.Law.making.retraction
        (Rational.introduction
          ((Fast.numerator x) \into \Integer)
          ((Fast.denominator x) \into \Nat) (conversion.lowest x)).
  ipso (symm (congru Rational.denominator, retraction)).
Qed.

(* Rational.Fast.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {x : Fast} {y : Fast}, (x \into \Rational) = (y \into \Rational) -> x = y.
Proof.
  intros x y e.
  congru Rational.numerator, e |- en.
  congru Rational.denominator, e |- ed.
  leibniz
    <- (conversion.numerator x),
    <- (conversion.numerator y)
    in en.
  leibniz
    <- (conversion.denominator x),
    <- (conversion.denominator y)
    in ed.
  let proof sn := Bin.Signed.Law.conversion.injectivity en.
  let proof sd := Nat.Fast.Law.conversion.injectivity ed.
  match x with | n1 d1 p1 end.
  match y with | n2 d2 p2 end.
  unfold Fast.numerator in sn.
  unfold Fast.denominator in sd.
  match sn with end.
  match sd with end.
  leibniz (Assert.Law.uniqueness _ p1 p2) in |- *.
  quod idem est.
Qed.

(* Rational.Fast.Law.conversion.making *)
Theorem making
  : \forall (n : Bin.Signed) (d : \Nat.Fast),
      ((make n d) \into \Rational)
      = Rational.make (n \into \Integer) (d \into \Nat).
Proof.
  intros n d.
  (* [make] matches on the greatest common divisor and on the quotient with each equation
   * kept for the proof, so the case split is over a variable standing for each.
   *)
  lemma outer
    : \forall (c : \Nat0.Fast)
        (eg : Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast) = c),
        ((match c as c'
            return Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast) = c' -> Fast
          with
          | Nat0.Fast.Zero       =>
              \fun (_ : Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast)
                      = Nat0.Fast.Zero) .
                Zero
          | Nat0.Fast.Positive g =>
              \fun (eg' : Nat0.Fast.gcd (Bin.Signed.abs n) (d \into \Nat0.Fast)
                        = Nat0.Fast.Positive g) .
                match ((d \into \Nat0.Fast) \div g) as c'
                  return ((d \into \Nat0.Fast) \div g) = c' -> Fast
                with
                | Nat0.Fast.Zero        =>
                    \fun (_ : ((d \into \Nat0.Fast) \div g) = Nat0.Fast.Zero) . Zero
                | Nat0.Fast.Positive d' =>
                    \fun (ed : ((d \into \Nat0.Fast) \div g) = Nat0.Fast.Positive d') .
                      Rational.Fast.introduction (n \div g) d'
                        (match Nat0.Fast.test.coprime
                                (Bin.Signed.abs (n \div g)) (d' \into \Nat0.Fast)
                          as b return Assert b -> Assert b
                        with
                        | true  => \fun (_ : Assert true) . \verum
                        | false => (\identity)
                        end (making.irreducibility n d g d' eg' ed))
                end (Identity.reflexivity ((d \into \Nat0.Fast) \div g))
          end eg) \into \Rational)
        = Rational.make (n \into \Integer) (d \into \Nat).
  {
  intro c.
  match c with | | g end; intro eg.
  - congru (\into \Nat0), eg |- cg.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in cg.
    ex (trans (symm (Nat0.Law.gcd.nat.specification
                      (d \into \Nat) (Integer.abs (n \into \Integer)))), cg) quodlibet.
  - congru (\into \Nat0), eg |- cg.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in cg.
    let proof below
      := Nat0.Law.gcd.right.divisibility
          (Integer.abs (n \into \Integer)) (d \into \Nat0.Fast \into \Nat0).
    leibniz cg in below.
    let proof above
      := Nat0.Law.gcd.left.divisibility
          (Integer.abs (n \into \Integer)) (d \into \Nat0.Fast \into \Nat0).
    leibniz cg in above.
    lemma inner
      : \forall (c : \Nat0.Fast) (ed : ((d \into \Nat0.Fast) \div g) = c),
          ((match c as c'
              return ((d \into \Nat0.Fast) \div g) = c' -> Fast
            with
            | Nat0.Fast.Zero        =>
                \fun (_ : ((d \into \Nat0.Fast) \div g) = Nat0.Fast.Zero) . Zero
            | Nat0.Fast.Positive d' =>
                \fun (ed' : ((d \into \Nat0.Fast) \div g) = Nat0.Fast.Positive d') .
                  Rational.Fast.introduction (n \div g) d'
                    (match Nat0.Fast.test.coprime
                            (Bin.Signed.abs (n \div g)) (d' \into \Nat0.Fast)
                      as b return Assert b -> Assert b
                    with
                    | true  => \fun (_ : Assert true) . \verum
                    | false => (\identity)
                    end (making.irreducibility n d g d' eg ed'))
            end ed) \into \Rational)
          = Rational.make (n \into \Integer) (d \into \Nat).
    {
    intro c.
    match c with | | d' end; intro ed.
    + congru (\into \Nat0), ed |- cd.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in cd.
      ex (Nat0.Law.division.nat.quotient.positivity
            (d \into \Nat) (g \into \Nat) below cd) quodlibet.
    + congru (\into \Nat0), ed |- cd.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in cd.
      let proof whole
        := Nat0.Law.division.exactness
            (d \into \Nat0.Fast \into \Nat0) (g \into \Nat) below.
      leibniz cd in whole.
      let proof product := Nat0.Law.positive.injectivity whole.
      leibniz (Nat.Law.multiplication.commutativity (d' \into \Nat) (g \into \Nat))
              in product.
      let proof part
        := Integer.Law.division.exactness (n \into \Integer) (g \into \Nat) above.
      leibniz (symm (Integer.Law.conversion.from.nat.computation (g \into \Nat))) in part.
      leibniz (Integer.Law.multiplication.commutativity
                ((n \into \Integer) \div (g \into \Nat))
                (g \into \Nat \into \Integer)) in part.
      let proof scaling
        := Rational.Law.making.invariance
            ((n \into \Integer) \div (g \into \Nat)) (d' \into \Nat) (g \into \Nat).
      leibniz
        -> part,
        -> product
        in scaling.
      leibniz (symm (Bin.Signed.Law.conversion.division n g)) in scaling.
      ipso (symm scaling).
    }
    ipso (inner _ (Identity.reflexivity _)).
  }
  ipso (outer _ (Identity.reflexivity _)).
Qed.

(* Rational.Fast.Law.conversion.embedding *)
Theorem embedding
  : \forall (n : Bin.Signed),
      (n \into Fast \into \Rational) = (n \into \Integer \into \Rational).
Proof.
  intro n.
  ipso (conversion.making n Nat.Fast.Unity).
Qed.

(* Rational.Fast.Law.conversion.zero *)
Theorem zero : (Zero \into \Rational) = Rational.Zero.
Proof.
  ipso (Rational.Law.making.retraction Rational.Zero).
Qed.

(* Rational.Fast.Law.conversion.one *)
Theorem one : (One \into \Rational) = Rational.One.
Proof.
  ipso (Rational.Law.making.retraction Rational.One).
Qed.

(* Rational.Fast.Law.conversion.negation *)
Theorem negation
  : \forall (x : Fast),
      ((\negate x) \into \Rational) = \negate (x \into \Rational).
Proof.
  intro x.
  lemma facto
    : ((make (\negate (Fast.numerator x)) (Fast.denominator x)) \into \Rational)
      = \negate (x \into \Rational).
  {
    leibniz
      -> (conversion.making (\negate (Fast.numerator x)) (Fast.denominator x)),
      -> (Bin.Signed.Law.conversion.negation (Fast.numerator x))
      in |- *.
    leibniz (symm (Rational.Law.making.negation.homomorphism
                    ((Fast.numerator x) \into \Integer)
                    ((Fast.denominator x) \into \Nat))) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Rational.Fast.Law.conversion.addition *)
Theorem addition
  : \forall (x : Fast) (y : Fast),
      ((x \add y) \into \Rational) = ((x \into \Rational) \add (y \into \Rational)).
Proof.
  intros x y.
  lemma facto
    : ((add x y) \into \Rational) = ((x \into \Rational) \add (y \into \Rational)).
  {
    unfold add in |- *.
    leibniz
      -> (conversion.making
              (Fast.numerator x \mul ((Fast.denominator y) \into Bin.Signed)
                \add Fast.numerator y \mul ((Fast.denominator x) \into Bin.Signed))
              ((Fast.denominator x) \mul (Fast.denominator y))),
      -> (Bin.Signed.Law.conversion.addition
              (Fast.numerator x \mul ((Fast.denominator y) \into Bin.Signed))
              (Fast.numerator y \mul ((Fast.denominator x) \into Bin.Signed))),
      -> (Bin.Signed.Law.conversion.multiplication
              (Fast.numerator x) ((Fast.denominator y) \into Bin.Signed)),
      -> (Bin.Signed.Law.conversion.multiplication
              (Fast.numerator y) ((Fast.denominator x) \into Bin.Signed)),
      -> (Nat.Fast.Law.conversion.multiplication (Fast.denominator x) (Fast.denominator y))
      in |- *.
    ipso (symm (Rational.Law.making.addition.homomorphism
                  ((Fast.numerator x) \into \Integer)
                  ((Fast.denominator x) \into \Nat)
                  ((Fast.numerator y) \into \Integer)
                  ((Fast.denominator y) \into \Nat))).
  }
  ipso facto.
Qed.

(* Rational.Fast.Law.conversion.subtraction *)
Theorem subtraction
  : \forall (x : Fast) (y : Fast),
      ((x \sub y) \into \Rational) = ((x \into \Rational) \sub (y \into \Rational)).
Proof.
  intros x y.
  lemma facto
    : ((x \add (\negate y)) \into \Rational)
      = ((x \into \Rational) \add (\negate (y \into \Rational))).
  {
    leibniz
      -> (conversion.addition x (\negate y)),
      -> (conversion.negation y)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Rational.Fast.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (x : Fast) (y : Fast),
      ((x \mul y) \into \Rational) = ((x \into \Rational) \mul (y \into \Rational)).
Proof.
  intros x y.
  lemma facto
    : ((mul x y) \into \Rational) = ((x \into \Rational) \mul (y \into \Rational)).
  {
    unfold mul in |- *.
    leibniz
      -> (conversion.making
              (Fast.numerator x \mul Fast.numerator y)
              ((Fast.denominator x) \mul (Fast.denominator y))),
      -> (Bin.Signed.Law.conversion.multiplication (Fast.numerator x) (Fast.numerator y)),
      -> (Nat.Fast.Law.conversion.multiplication (Fast.denominator x) (Fast.denominator y))
      in |- *.
    ipso (symm (Rational.Law.making.multiplication.homomorphism
                  ((Fast.numerator x) \into \Integer)
                  ((Fast.denominator x) \into \Nat)
                  ((Fast.numerator y) \into \Integer)
                  ((Fast.denominator y) \into \Nat))).
  }
  ipso facto.
Qed.

(* Rational.Fast.Law.conversion.inverse *)
Theorem inverse
  : \forall (x : Fast),
      (\into \Rational) \map (inverse x) = Rational.inverse (x \into \Rational).
Proof.
  intro x.
  unfold Rational.inverse in |- *.
  leibniz
    <- (conversion.numerator x),
    <- (conversion.denominator x)
    in |- *.
  unfold inverse in |- *.
  match (Fast.numerator x) with | p | | p end.
  - ipso (congru Some, (conversion.making (Bin.Signed.Negative (Fast.denominator x)) p)).
  - quod idem est.
  - ipso (congru Some, (conversion.making ((Fast.denominator x) \into Bin.Signed) p)).
Qed.

Module comparison. (* Rational.Fast.Law.conversion.comparison *)

(* Rational.Fast.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (x : Fast) (y : Fast),
      equal_to x y = ((x \into \Rational) == (y \into \Rational)).
Proof.
  intros x y.
  lemma unfolded
    : ((x \into \Rational) == (y \into \Rational))
      = ((Rational.numerator (x \into \Rational)
            \mul ((Rational.denominator (y \into \Rational)) \into \Integer)) ==
          (Rational.numerator (y \into \Rational)
            \mul ((Rational.denominator (x \into \Rational)) \into \Integer))).
  {
    quod idem est.
  }
  leibniz unfolded in |- *.
  unfold equal_to in |- *.
  leibniz
    <- (conversion.numerator x),
    <- (conversion.numerator y),
    <- (conversion.denominator x),
    <- (conversion.denominator y)
    in |- *.
  leibniz
    -> (Comparable.Law.equality.injection (\into \Integer)
            (@Bin.Signed.Law.conversion.injectivity)
            (Fast.numerator x \mul ((Fast.denominator y) \into Bin.Signed))
            (Fast.numerator y \mul ((Fast.denominator x) \into Bin.Signed))),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator x) ((Fast.denominator y) \into Bin.Signed)),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator y) ((Fast.denominator x) \into Bin.Signed))
    in |- *.
  quod idem est.
Qed.

(* Rational.Fast.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (x : Fast) (y : Fast),
      less_than x y = ((x \into \Rational) \precedes (y \into \Rational)).
Proof.
  intros x y.
  lemma unfolded
    : ((x \into \Rational) \precedes (y \into \Rational))
      = ((Rational.numerator (x \into \Rational)
            \mul ((Rational.denominator (y \into \Rational)) \into \Integer)) \precedes
          (Rational.numerator (y \into \Rational)
            \mul ((Rational.denominator (x \into \Rational)) \into \Integer))).
  {
    quod idem est.
  }
  leibniz unfolded in |- *.
  unfold less_than in |- *.
  leibniz
    <- (conversion.numerator x),
    <- (conversion.numerator y),
    <- (conversion.denominator x),
    <- (conversion.denominator y)
    in |- *.
  leibniz
    -> (Ordered.Law.order.strict.embedding (\into \Integer)
            Bin.Signed.Law.conversion.order
            (Fast.numerator x \mul ((Fast.denominator y) \into Bin.Signed))
            (Fast.numerator y \mul ((Fast.denominator x) \into Bin.Signed))),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator x) ((Fast.denominator y) \into Bin.Signed)),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator y) ((Fast.denominator x) \into Bin.Signed))
    in |- *.
  quod idem est.
Qed.

End comparison. (* Rational.Fast.Law.conversion.comparison *)

(* Rational.Fast.Law.conversion.order *)
Theorem order
  : \forall (x : Fast) (y : Fast),
      Proposition.LessThan x y
      \Biconditional Rational.Proposition.LessThan (x \into \Rational) (y \into \Rational).
Proof.
  intros x y.
  unfold Proposition.LessThan, Rational.Proposition.LessThan in |- *.
  leibniz
    <- (conversion.numerator x),
    <- (conversion.numerator y),
    <- (conversion.denominator x),
    <- (conversion.denominator y)
    in |- *.
  let proof b
    := Bin.Signed.Law.conversion.order
        (Fast.numerator x \mul ((Fast.denominator y) \into Bin.Signed))
        (Fast.numerator y \mul ((Fast.denominator x) \into Bin.Signed)).
  leibniz
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator x) ((Fast.denominator y) \into Bin.Signed)),
    -> (Bin.Signed.Law.conversion.multiplication
            (Fast.numerator y) ((Fast.denominator x) \into Bin.Signed))
    in b.
  ipso b.
Qed.

Module reflexive. (* Rational.Fast.Law.conversion.reflexive *)

(* Rational.Fast.Law.conversion.reflexive.order *)
Theorem order
  : \forall (x : Fast) (y : Fast),
      Proposition.LessThanOrEqualTo x y
      \Biconditional Rational.Proposition.LessThanOrEqualTo (x \into \Rational) (y \into \Rational).
Proof.
  intros x y.
  unfold Proposition.LessThanOrEqualTo, Rational.Proposition.LessThanOrEqualTo in |- *.
  divide et impera.
  -
    intro h.
    match h with | e | l end.
    + ipso (Closure.Reflexive.Same (congru (\into \Rational), e)).
    + ipso (Closure.Reflexive.Step (modus aequans (conversion.order x y), l)).
  -
    intro h.
    match h with | e | l end.
    + ipso (Closure.Reflexive.Same (conversion.injectivity e)).
    + ipso (Closure.Reflexive.Step (modus aequans (conversion.order x y), l)).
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
  lemma image : ((x \mul reciprocal x) \into \Rational) = (One \into \Rational).
  {
    let proof m
      : ((x \mul reciprocal x) \into \Rational)
        = (x \into \Rational) \mul ((reciprocal x) \into \Rational)
      := conversion.multiplication x (reciprocal x).
    leibniz
      -> m,
      -> conversion.one
      in |- *.
    unfold reciprocal in |- *.
    match (inverse x) with | | y end |- e.
    - symm in c.
      modus aequans (Rational.Law.inverse.definedness (x \into \Rational)), c |- z.
      leibniz (symm conversion.zero) in z.
      ex (n (conversion.injectivity z)) quodlibet.
    - symm in c.
      ipso
        (Rational.Law.inverse.specification (x \into \Rational) (y \into \Rational) c).
  }
  ipso (conversion.injectivity image).
Qed.

End reciprocal. (* Rational.Fast.Law.reciprocal *)

(* Rational.Fast.Law.nontriviality *)
Theorem nontriviality : \neg (Zero = One).
Proof.
  intros e.
  congru (\into \Rational), e |- f.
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
    (constr:(@Into.into \Rational.Fast \Rational Rational.Fast.Rational_Fast_into_rational),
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
  mutatis mutandis (Fast -> \Rational) in h1, h2 |- *.
  ipso (Rational.Law.order.strict.transitivity _ _ _ h1 h2).
Qed.

(* Rational.Fast.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : Fast), \neg (x < x).
Proof.
  intro x.
  mutatis mutandis (Fast -> \Rational) in |- *.
  ipso (Rational.Law.order.strict.irreflexivity (x \into \Rational)).
Qed.

(* Rational.Fast.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (x : Fast) (y : Fast), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Rational.Law.order.strict.trichotomy (x \into \Rational) (y \into \Rational).
  match t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj (modus aequans (conversion.order x y), less), _.
  - match rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.injectivity equal) \disj _)).
    + ipso (_ \disj (_ \disj (modus aequans (conversion.order y x), greater))).
Qed.

(* Rational.Fast.Law.order.strict.reflection *)
Theorem reflection
  : \forall (x : Fast) (y : Fast), less_than x y = true \Biconditional x < y.
Proof.
  intros x y.
  leibniz (conversion.comparison.strict x y) in |- *.
  let proof r := Ordered.reflection (x \into \Rational) (y \into \Rational).
  divide et impera.
  - intro c.
    ipso (modus aequans (conversion.order x y), (modus aequans r, c)).
  - intro h.
    ipso (modus aequans r, (modus aequans (conversion.order x y), h)).
Qed.

End strict. (* Rational.Fast.Law.order.strict *)

End order. (* Rational.Fast.Law.order *)

Module equality. (* Rational.Fast.Law.equality *)

(* Rational.Fast.Law.equality.reflection *)
Theorem reflection
  : \forall (x : Fast) (y : Fast), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  leibniz (conversion.comparison.equality x y) in |- *.
  let proof r := Setoid.Decidable.reflection (x \into \Rational) (y \into \Rational).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity (modus aequans r, e)).
  - intro e.
    ipso (modus aequans r, (congru (\into \Rational), e)).
Qed.

End equality. (* Rational.Fast.Law.equality *)

#[local]
Close Scope principia_rational_fast_scope.

End Law2. (* Rational.Fast.Law *)
Import Law2.

#[global]
Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Into.into \Rational.Fast \Rational Rational.Fast.Rational_Fast_into_rational),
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
Existing Instance Rational.Fast.Rational_Fast_into_rational.
#[export]
Existing Instance Rational.Fast.Rational_Fast_into_option_bin_signed.
#[export]
Existing Instance Rational.Fast.Bin_Signed_into_rational_fast.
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
Number Notation Rational.Fast Rational.Fast.interpret.numeral
  Rational.Fast.represent.numeral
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

#[export]
Instance Rational_Fast_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Rational.Fast.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

(* The tests, [compare], [min] and [max] as the instances above write them, moved into
 * [Rational] by [mutatis mutandis] along the conversion into [Rational], an order embedding.
 *)
#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(Comparable.Law.equality.injection
              (CA := Rational_Fast_comparable) (CB := Rational_comparable)
              (\into \Rational) (@Rational.Fast.Law.conversion.injectivity))
    :: constr:(Ordered.Law.order.strict.embedding
                  (OA := Rational_Fast_ordered) (OB := Rational_ordered)
                  (\into \Rational) Rational.Fast.Law.conversion.order)
    :: constr:(Ordered.Law.minimum.embedding
                  (OA := Rational_Fast_ordered) (OB := Rational_ordered)
                  (\into \Rational) Rational.Fast.Law.conversion.order)
    :: constr:(Ordered.Law.maximum.embedding
                  (OA := Rational_Fast_ordered) (OB := Rational_ordered)
                  (\into \Rational) Rational.Fast.Law.conversion.order)
    :: constr:(Ordered.Law.comparison.embedding
                  (OA := Rational_Fast_ordered) (OB := Rational_ordered)
                  (\into \Rational) Rational.Fast.Law.conversion.order)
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
