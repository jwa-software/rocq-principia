(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The umbrella under guard, and nothing else that it owes a client. The one
 * other import is a tactic language, not a type: some guards below are proved
 * rather than stated, and [Core.Tactic.All] is what writes them. A type this
 * file can name only because it imported it would defeat the guard.
 *)
From Principia Require Import Core.Tactic.All.
From Principia Require Import Types.Number.All.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Decrement.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.
From Principia Require Import Types.Typeclass.Xor.

Import Nat.Fast.Bits.

Example types_number_all_delivers
  : Nat -> Nat0 -> Integer -> ~ Falsum -> Verum
  := fun (_ : Nat) (_ : Nat0) (_ : Integer) (_ : ~ Falsum) . \verum.

Example types_number_all_delivers_operations
  : Integer
  := (Integer.Zero + Integer.Negative Nat.One * Integer.Positive Nat.One)%z.

Example types_number_all_delivers_well_founded
  : forall (m : Nat) (n : Nat0) (x : Integer),
      Accessible Nat.LessThan m
  := fun (m : Nat) (n : Nat0) (x : Integer) . WF.accessibility m.

Example types_number_all_delivers_well_founded_with_zero
  : forall (n : Nat0), Accessible Nat0.LessThan n
  := fun (n : Nat0) . WF.accessibility n.

Example types_number_all_delivers_nat_equality_decidability
  : forall (m : Nat) (n : Nat), m = n \/ ~ (m = n)
  := Nat.Law.equality.decidability.

Example types_number_all_delivers_nat_equality_uniqueness
  : forall (m : Nat) (n : Nat) (p : m = n) (q : m = n), p = q
  := Nat.Law.equality.uniqueness.

Example types_number_all_delivers_nat0_addition_conicality
  : forall (m : Nat0) (n : Nat0),
      (m + n)%n0 = Nat0.Zero -> m = Nat0.Zero /\ n = Nat0.Zero
  := Nat0.Law.addition.conicality.

Example types_number_all_delivers_nat0_multiplication_integrality
  : forall (m : Nat0) (n : Nat0),
      (m * n)%n0 = Nat0.Zero -> m = Nat0.Zero \/ n = Nat0.Zero
  := Nat0.Law.multiplication.integrality.

Example types_number_all_delivers_nat0_exponentiation_addition_homomorphism
  : forall (m : Nat0) (a : Nat0) (b : Nat0), (m ^ (a + b) = m ^ a * m ^ b)%n0
  := Nat0.Law.exponentiation.addition.homomorphism.

Example types_number_all_delivers_gcd_zero
  : forall (a : Nat0), Nat0.gcd a Nat0.Zero = a
  := Nat0.Law.gcd.zero.

Example types_number_all_delivers_gcd_recurrence
  : forall (a : Nat0) (q : Nat),
      Nat0.gcd a (Nat0.Positive q)
      = Nat0.gcd (Nat0.Positive q) (Nat0.modulo a q)
  := Nat0.Law.gcd.recurrence.

(* The gcds and [Rational] evaluate, checked by reflexivity: if either gcd
 * stops reducing, every [Rational] stops with it, and these fail.
 *)
Example types_number_all_delivers_gcd_computes
  : Nat0.gcd 6%n0 4%n0 = 2%n0
  := Identity.reflexivity _.

Example types_number_all_delivers_gcd_nat_computes
  : Nat0.gcd.nat 6%n0 4%n = 2%n
  := Identity.reflexivity _.

Example types_number_all_delivers_lcm_computes
  : Nat0.lcm 4%n0 6%n0 = 12%n0
  := Identity.reflexivity _.

Example types_number_all_delivers_lcm_left_annihilation_computes
  : Nat0.lcm 0%n0 5%n0 = 0%n0
  := Identity.reflexivity _.

Example types_number_all_delivers_lcm_left_annihilation
  : forall (a : Nat0), Nat0.lcm Nat0.Zero a = Nat0.Zero
  := Nat0.Law.lcm.left.annihilation.

Example types_number_all_delivers_lcm_right_annihilation
  : forall (a : Nat0), Nat0.lcm a Nat0.Zero = Nat0.Zero
  := Nat0.Law.lcm.right.annihilation.

Example types_number_all_delivers_lcm_divisibility
  : forall (a : Nat0) (b : Nat0), Nat0.Divides a (Nat0.lcm a b) /\ Nat0.Divides b (Nat0.lcm a b)
  := fun (a : Nat0) (b : Nat0) .
      (Nat0.Law.lcm.left.divisibility a b) \conj (Nat0.Law.lcm.right.divisibility a b).

Example types_number_all_delivers_lcm_universality
  : forall (a : Nat0) (b : Nat0) (c : Nat0),
      Nat0.Divides a c -> Nat0.Divides b c -> Nat0.Divides (Nat0.lcm a b) c
  := Nat0.Law.lcm.universality.

Example types_number_all_delivers_lcm_commutativity
  : forall (a : Nat0) (b : Nat0), Nat0.lcm a b = Nat0.lcm b a
  := Nat0.Law.lcm.commutativity.

Example types_number_all_delivers_lcm_product
  : forall (a : Nat0) (b : Nat0), (Nat0.gcd a b * Nat0.lcm a b)%n0 = (a * b)%n0
  := Nat0.Law.lcm.product.

Example types_number_all_delivers_lcm_left_distributivity_gcd
  : forall (a : Nat0) (b : Nat0) (c : Nat0),
      Nat0.gcd a (Nat0.lcm b c) = Nat0.lcm (Nat0.gcd a b) (Nat0.gcd a c)
  := Nat0.Law.lcm.left.distributivity.gcd.

Example types_number_all_delivers_lcm_left_distributivity_gcd_computes
  : Nat0.gcd 12%n0 (Nat0.lcm 8%n0 18%n0) = 12%n0
    /\ Nat0.lcm (Nat0.gcd 12%n0 8%n0) (Nat0.gcd 12%n0 18%n0) = 12%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_nat0_order_bottom
  : forall (n : Nat0), (0 <= n)%n0
  := Nat0.Law.order.bottom.

Example types_number_all_delivers_nat0_divisibility_remainder
  : forall (n : Nat0) (d : Nat), Nat0.Divides (Nat0.Positive d) n <-> Nat0.modulo n d = Nat0.Zero
  := Nat0.Law.divisibility.remainder.

Example types_number_all_delivers_nat0_divisibility_reflection
  : forall (d : Nat0) (n : Nat0), Nat0.divides d n = true <-> Nat0.Divides d n
  := Nat0.Law.divisibility.reflection.

Example types_number_all_delivers_nat0_parity_even_reflection
  : forall (n : Nat0), Nat0.test.even n = true <-> Nat0.Even n
  := Nat0.Law.parity.even.reflection.

Example types_number_all_delivers_nat0_parity_odd_reflection
  : forall (n : Nat0), Nat0.test.odd n = true <-> Nat0.Odd n
  := Nat0.Law.parity.odd.reflection.

Example types_number_all_delivers_nat0_parity_exclusion
  : forall (n : Nat0), ~ (Nat0.Even n /\ Nat0.Odd n)
  := Nat0.Law.parity.exclusion.

Example types_number_all_delivers_nat0_odd
  : forall (n : Nat0),
      Nat0.Odd n
      = (forsome (k : Nat0),
          (Nat0.Positive (Nat.Successor Nat.One) * k + Nat0.Positive Nat.One)%n0 = n)
  := fun (n : Nat0) . Identity.reflexivity _.

Example types_number_all_delivers_integer_odd
  : forall (n : Integer),
      Integer.Odd n
      = (forsome (k : Integer),
          (Integer.Positive (Nat.Successor Nat.One) * k + Integer.Positive Nat.One)%z = n)
  := fun (n : Integer) . Identity.reflexivity _.

Example types_number_all_delivers_nat0_addition_left_identity
  : forall (n : Nat0), (Nat0.Zero + n)%n0 = n
  := Nat0.Law.addition.left.identity.

Example types_number_all_delivers_nat0_addition_right_identity
  : forall (n : Nat0), (n + Nat0.Zero)%n0 = n
  := Nat0.Law.addition.right.identity.

Example types_number_all_delivers_nat_multiplication_left_identity
  : forall (n : Nat), (Nat.One * n)%n = n
  := Nat.Law.multiplication.left.identity.

Example types_number_all_delivers_nat_multiplication_right_identity
  : forall (n : Nat), (n * Nat.One)%n = n
  := Nat.Law.multiplication.right.identity.

Example types_number_all_delivers_nat0_coprimality_reflection
  : forall (a : Nat0) (b : Nat0), Nat0.coprime a b = true <-> Nat0.Coprime a b
  := Nat0.Law.coprimality.reflection.

Example types_number_all_computes_nat0_divides
  : Nat0.divides 3%n0 12%n0 = true
    /\ Nat0.divides 5%n0 12%n0 = false
    /\ Nat0.divides 0%n0 0%n0 = true
    /\ Nat0.divides 0%n0 7%n0 = false
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_computes_nat0_parity
  : Nat0.test.even 6%n0 = true
    /\ Nat0.test.even 7%n0 = false
    /\ Nat0.test.odd 7%n0 = true
    /\ Nat0.test.odd 0%n0 = false
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_computes_nat0_coprime
  : Nat0.coprime 8%n0 15%n0 = true /\ Nat0.coprime 6%n0 9%n0 = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_nat_order_discreteness
  : forall (m : Nat) (n : Nat), (m < Nat.Successor n)%n <-> (m <= n)%n
  := Nat.Law.order.discreteness.

Example types_number_all_delivers_nat0_divisibility_bound
  : forall (d : Nat0) (n : Nat),
      Nat0.Divides d (Nat0.Positive n) -> (d <= Nat0.Positive n)%n0
  := Nat0.Law.divisibility.bound.

Example types_number_all_delivers_nat0_trial_specification
  : forall (n : Nat0) (d : Nat),
      Nat0.trial n d = true
      <-> forsome (e : Nat), (e <= d)%n /\ Nat0.Divides (Nat0.Positive (Nat.Successor e)) n
  := Nat0.Law.trial.specification.

Example types_number_all_delivers_nat0_primality_reflection
  : forall (n : Nat0), Nat0.test.prime n = true <-> Nat0.Prime n
  := Nat0.Law.primality.reflection.

Example types_number_all_computes_nat0_test_prime
  : Nat0.test.prime 0%n0 = false
    /\ Nat0.test.prime 1%n0 = false
    /\ Nat0.test.prime 2%n0 = true
    /\ Nat0.test.prime 9%n0 = false
    /\ Nat0.test.prime 13%n0 = true
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _)))).

Example types_number_all_delivers_nat0_compositeness_reflection
  : forall (n : Nat0), Nat0.test.composite n = true <-> Nat0.Composite n
  := Nat0.Law.compositeness.reflection.

Example types_number_all_delivers_nat0_primality_dichotomy
  : forall (n : Nat0),
      (Nat0.Positive Nat.One < n)%n0 -> Nat0.Prime n \/ Nat0.Composite n
  := Nat0.Law.primality.dichotomy.

Example types_number_all_delivers_nat0_primality_parity
  : forall (p : Nat0),
      Nat0.Prime p -> Nat0.Even p -> p = Nat0.Positive (Nat.Successor Nat.One)
  := Nat0.Law.primality.parity.

Example types_number_all_delivers_nat0_primality_coprimality
  : forall (p : Nat0) (n : Nat0),
      Nat0.Prime p -> ~ (Nat0.Divides p n) -> Nat0.Coprime p n
  := Nat0.Law.primality.coprimality.

Example types_number_all_computes_nat0_test_composite
  : Nat0.test.composite 1%n0 = false
    /\ Nat0.test.composite 2%n0 = false
    /\ Nat0.test.composite 9%n0 = true
    /\ Nat0.test.composite 13%n0 = false
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_delivers_nat0_fibonacci_zero
  : Nat0.fibonacci Nat0.Zero = Nat0.Zero
  := Nat0.Law.fibonacci.zero.

Example types_number_all_delivers_nat0_fibonacci_one
  : Nat0.fibonacci (Nat0.Positive Nat.One) = Nat0.Positive Nat.One
  := Nat0.Law.fibonacci.one.

Example types_number_all_delivers_nat0_fibonacci_recurrence
  : forall (n : Nat0),
      Nat0.fibonacci (Nat0.increment (Nat0.increment n))
      = (Nat0.fibonacci (Nat0.increment n) + Nat0.fibonacci n)%n0
  := Nat0.Law.fibonacci.recurrence.

Example types_number_all_delivers_nat0_fibonacci_monotonicity
  : forall (n : Nat0), (Nat0.fibonacci n <= Nat0.fibonacci (Nat0.increment n))%n0
  := Nat0.Law.fibonacci.monotonicity.

Example types_number_all_delivers_nat0_fibonacci_coprimality
  : forall (n : Nat0), Nat0.Coprime (Nat0.fibonacci n) (Nat0.fibonacci (Nat0.increment n))
  := Nat0.Law.fibonacci.coprimality.

Example types_number_all_delivers_nat0_fibonacci_addition
  : forall (m : Nat0) (n : Nat0),
      Nat0.fibonacci (Nat0.increment (m + n)%n0)
      = (Nat0.fibonacci (Nat0.increment m) * Nat0.fibonacci (Nat0.increment n)
        + Nat0.fibonacci m * Nat0.fibonacci n)%n0
  := Nat0.Law.fibonacci.addition.

Example types_number_all_delivers_nat0_fibonacci_divisibility
  : forall (m : Nat0) (n : Nat0),
      Nat0.Divides m n -> Nat0.Divides (Nat0.fibonacci m) (Nat0.fibonacci n)
  := Nat0.Law.fibonacci.divisibility.

Example types_number_all_delivers_nat0_fibonacci_distributivity_over_gcd
  : forall (m : Nat0) (n : Nat0),
      Nat0.fibonacci (Nat0.gcd m n) = Nat0.gcd (Nat0.fibonacci m) (Nat0.fibonacci n)
  := Nat0.Law.fibonacci.distributivity.over.gcd.

Example types_number_all_computes_nat0_fibonacci
  : Nat0.fibonacci 2%n0 = 1%n0
    /\ Nat0.fibonacci 10%n0 = 55%n0
    /\ Nat0.gcd (Nat0.fibonacci 12%n0) (Nat0.fibonacci 8%n0) = Nat0.fibonacci 4%n0
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_delivers_integer_divisibility_magnitude
  : forall (d : Integer) (n : Integer),
      Integer.Divides d n <-> Nat0.Divides (Integer.abs d) (Integer.abs n)
  := Integer.Law.divisibility.magnitude.

Example types_number_all_delivers_integer_divisibility_reflection
  : forall (d : Integer) (n : Integer), Integer.divides d n = true <-> Integer.Divides d n
  := Integer.Law.divisibility.reflection.

Example types_number_all_delivers_integer_parity_even_magnitude
  : forall (n : Integer), Integer.Even n <-> Nat0.Even (Integer.abs n)
  := Integer.Law.parity.even.magnitude.

Example types_number_all_delivers_integer_parity_even_reflection
  : forall (n : Integer), Integer.test.even n = true <-> Integer.Even n
  := Integer.Law.parity.even.reflection.

Example types_number_all_delivers_integer_parity_odd_magnitude
  : forall (n : Integer), Integer.Odd n <-> Nat0.Odd (Integer.abs n)
  := Integer.Law.parity.odd.magnitude.

Example types_number_all_delivers_integer_parity_odd_reflection
  : forall (n : Integer), Integer.test.odd n = true <-> Integer.Odd n
  := Integer.Law.parity.odd.reflection.

Example types_number_all_delivers_integer_parity_exclusion
  : forall (n : Integer), ~ (Integer.Even n /\ Integer.Odd n)
  := Integer.Law.parity.exclusion.

Example types_number_all_delivers_integer_coprimality_reflection
  : forall (a : Integer) (b : Integer), Integer.coprime a b = true <-> Integer.Coprime a b
  := Integer.Law.coprimality.reflection.

Example types_number_all_computes_integer_deciders
  : Integer.divides (-3)%z 12%z = true
    /\ Integer.test.odd (-7)%z = true
    /\ Integer.test.even (-7)%z = false
    /\ Integer.coprime (-8)%z 15%z = true
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_delivers_rational_make_computes
  : Rational.numerator (Rational.make 6%z 4%n) = 3%z
    /\ Rational.denominator (Rational.make 6%z 4%n) = 2%n
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_rational_addition_computes
  : Rational.numerator (Rational.add (Rational.make 1%z 2%n) (Rational.make 1%z 3%n)) = 5%z
    /\ Rational.denominator (Rational.add (Rational.make 1%z 2%n) (Rational.make 1%z 3%n)) = 6%n
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_integer_subtraction_notation
  : (3 - 5)%z = (-2)%z /\ ((1 - 2) - 3)%z = (-4)%z /\ ((-3) - 2)%z = (-5)%z
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_delivers_rational_subtraction_notation
  : Rational.numerator ((Rational.make 1%z 2%n) - (Rational.make 1%z 3%n))%q = 1%z
    /\ Rational.denominator ((Rational.make 1%z 2%n) - (Rational.make 1%z 3%n))%q = 6%n
    /\ Rational.numerator (- (Rational.make 1%z 2%n))%q = (-1)%z
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_delivers_integer_subtraction_specification
  : forall (m : Integer) (n : Integer), (m - n)%z = (m + Integer.negate n)%z
  := Integer.Law.subtraction.specification.

Example types_number_all_delivers_integer_subtraction_inversion_addition
  : forall (m : Integer) (n : Integer), ((m + n) - n)%z = m
  := Integer.Law.subtraction.inversion.addition.

Example types_number_all_delivers_integer_addition_inversion_subtraction
  : forall (m : Integer) (n : Integer), ((m - n) + n)%z = m
  := Integer.Law.addition.inversion.subtraction.

Example types_number_all_delivers_integer_subtraction_right_identity
  : forall (n : Integer), (n - Integer.Zero)%z = n
  := Integer.Law.subtraction.right.identity.

Example types_number_all_delivers_rational_subtraction_specification
  : forall (x : Rational) (y : Rational), (x - y)%q = (x + Rational.negate y)%q
  := Rational.Law.subtraction.specification.

Example types_number_all_delivers_rational_subtraction_inversion_addition
  : forall (x : Rational) (y : Rational), ((x + y) - y)%q = x
  := Rational.Law.subtraction.inversion.addition.

Example types_number_all_delivers_rational_addition_inversion_subtraction
  : forall (x : Rational) (y : Rational), ((x - y) + y)%q = x
  := Rational.Law.addition.inversion.subtraction.

Example types_number_all_delivers_rational_subtraction_right_identity
  : forall (x : Rational), (x - Rational.Zero)%q = x
  := Rational.Law.subtraction.right.identity.

Example types_number_all_delivers_gcd_divisibility
  : forall (b : Nat0) (a : Nat0),
      Nat0.Divides (Nat0.gcd a b) a
      /\ Nat0.Divides (Nat0.gcd a b) b
  := Nat0.Law.gcd.divisibility.

Example types_number_all_delivers_gcd_left_right_divisibility
  : forall (a : Nat0) (b : Nat0),
      Nat0.Divides (Nat0.gcd a b) a
      /\ Nat0.Divides (Nat0.gcd a b) b
  := fun (a : Nat0) (b : Nat0) .
      (Nat0.Law.gcd.left.divisibility a b) \conj (Nat0.Law.gcd.right.divisibility a b).

Example types_number_all_delivers_gcd_universality
  : forall (a : Nat0) (b : Nat0) (d : Nat0),
      Nat0.Divides d a ->
      Nat0.Divides d b -> Nat0.Divides d (Nat0.gcd a b)
  := Nat0.Law.gcd.universality.

Example types_number_all_delivers_gcd_nat
  : forall (q : Nat) (a : Nat0),
      Nat0.gcd a (Nat0.Positive q)
      = Nat0.Positive (Nat0.gcd.nat a q)
  := Nat0.Law.gcd.nat.specification.

Example types_number_all_delivers_integer_divide
  : forall (x : Integer) (d : Nat),
      Integer.abs (Integer.divide x d) = Nat0.divide (Integer.abs x) d
  := Integer.Law.division.magnitude.

Example types_number_all_computes_integer_modulo
  : (7 %. 3%n)%z = 1%z
    /\ ((-7) %. 3%n)%z = (-1)%z
    /\ ((-6) %. 3%n)%z = 0%z
    /\ ((-1) %. 3%n)%z = (-1)%z
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_delivers_integer_division_dividend_reconstruction
  : forall (x : Integer) (d : Nat),
      ((x /. d) * Integer.Positive d + (x %. d))%z = x
  := Integer.Law.division.dividend.reconstruction.

Example types_number_all_delivers_integer_division_remainder_magnitude
  : forall (x : Integer) (d : Nat),
      Integer.abs (Integer.modulo x d) = Nat0.modulo (Integer.abs x) d
  := Integer.Law.division.remainder.magnitude.

Example types_number_all_computes_integer_divide_floored
  : Integer.divide.floored 7%z 3%n = 2%z
    /\ Integer.divide.floored (-6)%z 3%n = (-2)%z
    /\ Integer.divide.floored (-7)%z 3%n = (-3)%z
    /\ Integer.divide.floored (-1)%z 3%n = (-1)%z
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_computes_integer_modulo_floored
  : Integer.modulo.floored 7%z 3%n = 1%n0
    /\ Integer.modulo.floored (-6)%z 3%n = 0%n0
    /\ Integer.modulo.floored (-7)%z 3%n = 2%n0
    /\ Integer.modulo.floored (-1)%z 3%n = 2%n0
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_delivers_integer_division_floored_dividend_reconstruction
  : forall (x : Integer) (d : Nat),
      (Integer.divide.floored x d * Integer.Positive d
        + Integer.convert.from.nat0 (Integer.modulo.floored x d))%z
      = x
  := Integer.Law.division.floored.dividend.reconstruction.

Example types_number_all_delivers_integer_division_floored_remainder_boundedness
  : forall (x : Integer) (d : Nat), (Integer.modulo.floored x d < Nat0.Positive d)%n0
  := Integer.Law.division.floored.remainder.boundedness.

Example types_number_all_delivers_integer_division_floored_uniqueness
  : forall (x : Integer) (d : Nat) (q : Integer) (r : Nat0),
      (q * Integer.Positive d + Integer.convert.from.nat0 r)%z = x
      -> (r < Nat0.Positive d)%n0
      -> Integer.divide.floored x d = q /\ Integer.modulo.floored x d = r
  := Integer.Law.division.floored.uniqueness.

Example types_number_all_delivers_well_founded_magnitude
  : forall (x : Integer),
      Accessible (Induced Nat0.LessThan Integer.abs) x
  := fun (x : Integer) . WF.accessibility x.

Example types_number_all_delivers_divide_nat_exact
  : forall (d : Nat) (g : Nat)
      (h : Nat0.Divides (Nat0.Positive g) (Nat0.Positive d)),
      Nat0.Positive (Nat0.quotient.nat.exact d g h)
      = Nat0.divide (Nat0.Positive d) g
  := Nat0.Law.quotient.nat.exact.specification.

Example types_number_all_delivers_gcd_nat_left_divisibility
  : forall (a : Nat0) (q : Nat),
      Nat0.Divides (Nat0.Positive (Nat0.gcd.nat a q)) a
  := Nat0.Law.gcd.nat.left.divisibility.

Example types_number_all_delivers_gcd_nat_right_divisibility
  : forall (a : Nat0) (q : Nat),
      Nat0.Divides
        (Nat0.Positive (Nat0.gcd.nat a q)) (Nat0.Positive q)
  := Nat0.Law.gcd.nat.right.divisibility.

Example types_number_all_delivers_gcd_nat_divisibility
  : forall (a : Nat0) (q : Nat),
      Nat0.Divides (Nat0.Positive (Nat0.gcd.nat a q)) a
      /\ Nat0.Divides
          (Nat0.Positive (Nat0.gcd.nat a q)) (Nat0.Positive q)
  := Nat0.Law.gcd.nat.divisibility.

Example types_number_all_delivers_multiplication_right_order_extensivity
  : forall (k : Nat) (n : Nat0),
      (n <= Nat0.mul (Nat0.Positive k) n)%n0
  := Nat0.Law.multiplication.right.order.extensivity.

Example types_number_all_delivers_division_uniqueness
  : forall (n : Nat0) (d : Nat) (m : Nat0) (r : Nat0),
      (Nat0.add (Nat0.mul m (Nat0.Positive d)) r = n
        /\ (r < Nat0.Positive d)%n0)
      -> Nat0.divide n d = m /\ Nat0.modulo n d = r
  := Nat0.Law.division.uniqueness.

Example types_number_all_delivers_division_invariance
  : forall (n : Nat0) (d : Nat) (k : Nat),
      Nat0.divide
        (Nat0.mul (Nat0.Positive k) n) (Nat.mul k d)
      = Nat0.divide n d
  := Nat0.Law.division.invariance.

Example types_number_all_delivers_modulo_homogeneity
  : forall (n : Nat0) (d : Nat) (k : Nat),
      Nat0.modulo
        (Nat0.mul (Nat0.Positive k) n) (Nat.mul k d)
      = Nat0.mul (Nat0.Positive k) (Nat0.modulo n d)
  := Nat0.Law.modulo.homogeneity.

Example types_number_all_delivers_gcd_left_distributivity_multiplication
  : forall (k : Nat) (b : Nat0) (a : Nat0),
      Nat0.mul (Nat0.Positive k) (Nat0.gcd a b)
      = Nat0.gcd
          (Nat0.mul (Nat0.Positive k) a)
          (Nat0.mul (Nat0.Positive k) b)
  := Nat0.Law.gcd.left.distributivity.multiplication.

Example types_number_all_delivers_gcd_nat_left_distributivity_multiplication
  : forall (k : Nat) (q : Nat) (a : Nat0),
      Nat.mul k (Nat0.gcd.nat a q)
      = Nat0.gcd.nat
          (Nat0.mul (Nat0.Positive k) a) (Nat.mul k q)
  := Nat0.Law.gcd.nat.left.distributivity.multiplication.

Example types_number_all_delivers_divide_nat_exact_congruence
  : forall (d1 : Nat) (g1 : Nat)
      (h1 : Nat0.Divides
              (Nat0.Positive g1) (Nat0.Positive d1))
      (d2 : Nat) (g2 : Nat)
      (h2 : Nat0.Divides
              (Nat0.Positive g2) (Nat0.Positive d2)),
      Nat0.divide (Nat0.Positive d1) g1
      = Nat0.divide (Nat0.Positive d2) g2
      -> Nat0.quotient.nat.exact d1 g1 h1
        = Nat0.quotient.nat.exact d2 g2 h2
  := Nat0.Law.quotient.nat.exact.congruence.

Example types_number_all_delivers_division_exactness
  : forall (n : Nat0) (d : Nat),
      Nat0.Divides (Nat0.Positive d) n
      -> Nat0.mul (Nat0.divide n d) (Nat0.Positive d) = n
  := Nat0.Law.division.exactness.

Example types_number_all_delivers_gcd_nat_exhaustiveness
  : forall (a : Nat0) (q : Nat),
      Nat0.gcd.nat
        (Nat0.divide a (Nat0.gcd.nat a q))
        (Nat0.quotient.nat.exact q (Nat0.gcd.nat a q)
          (Nat0.Law.gcd.nat.right.divisibility a q))
      = Nat.One
  := Nat0.Law.gcd.nat.exhaustiveness.

Example types_number_all_delivers_gcd_multiplication_cancellation
  : forall (p : Nat0) (q : Nat0) (r : Nat0),
      Nat0.Divides p (Nat0.mul q r)
      -> Nat0.gcd p q = Nat0.Positive Nat.One
      -> Nat0.Divides p r
  := Nat0.Law.gcd.multiplication.cancellation.

Example types_number_all_delivers_gcd_commutativity
  : forall (a : Nat0) (b : Nat0),
      Nat0.gcd a b = Nat0.gcd b a
  := Nat0.Law.gcd.commutativity.

Example types_number_all_delivers_integer_multiplication_magnitude
  : forall (m : Integer) (n : Integer),
      Integer.abs (Integer.mul m n)
      = Nat0.mul (Integer.abs m) (Integer.abs n)
  := Integer.Law.multiplication.magnitude.

Example types_number_all_delivers_integer_division_invariance
  : forall (x : Integer) (d : Nat) (k : Nat),
      Integer.divide (Integer.mul (Integer.Positive k) x) (Nat.mul k d)
      = Integer.divide x d
  := Integer.Law.division.invariance.

Example types_number_all_delivers_integer_division_exactness
  : forall (x : Integer) (d : Nat),
      Nat0.Divides (Nat0.Positive d) (Integer.abs x)
      -> Integer.mul (Integer.divide x d) (Integer.Positive d) = x
  := Integer.Law.division.exactness.

Example types_number_all_delivers_integer_division_exhaustiveness
  : forall (x : Integer) (d : Nat),
      Nat0.gcd.nat
        (Integer.abs
          (Integer.divide x (Nat0.gcd.nat (Integer.abs x) d)))
        (Nat0.quotient.nat.exact d
          (Nat0.gcd.nat (Integer.abs x) d)
          (Nat0.Law.gcd.nat.right.divisibility (Integer.abs x) d))
      = Nat.One
  := Integer.Law.division.exhaustiveness.

Example types_number_all_delivers_integer_multiplication_cancellation
  : forall (k : Integer) (m : Integer) (n : Integer),
      ~ (k = Integer.Zero)
      -> Integer.mul k m = Integer.mul k n
      -> m = n
  := Integer.Law.multiplication.cancellation.

Example types_number_all_delivers_integer_multiplication_interchange
  : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
      Integer.mul (Integer.mul a b) (Integer.mul c d)
      = Integer.mul (Integer.mul a c) (Integer.mul b d)
  := Integer.Law.multiplication.interchange.

Example types_number_all_delivers_integer_multiplication_positive_homomorphism
  : forall (m : Nat) (n : Nat),
      Integer.mul (Integer.Positive m) (Integer.Positive n)
      = Integer.Positive (Nat.mul m n)
  := Integer.Law.multiplication.positive.homomorphism.

Example types_number_all_delivers_integer_difference_nat0_invariance
  : forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
      (a + d = c + b)%n0 -> Integer.sub.nat0 a b = Integer.sub.nat0 c d
  := @Integer.Law.difference.nat0.invariance.

Example types_number_all_delivers_integer_difference_nat0_specification
  : forall (a : Nat0) (b : Nat0),
      (Integer.ramp (Integer.sub.nat0 a b) + b
        = Integer.ramp (Integer.negate (Integer.sub.nat0 a b)) + a)%n0
  := Integer.Law.difference.nat0.specification.

Example types_number_all_delivers_integer_difference_nat0_right_identity
  : forall (a : Nat0), Integer.sub.nat0 a Nat0.Zero = a
  := Integer.Law.difference.nat0.right.identity.

Example types_number_all_delivers_integer_difference_nat0_left_negation
  : forall (b : Nat0), Integer.sub.nat0 Nat0.Zero b = (- (b : Integer))%z
  := Integer.Law.difference.nat0.left.negation.

Example types_number_all_delivers_integer_addition_order_strict_cancellation
  : forall (x : Integer) (y : Integer) (z : Integer), (x + y < x + z -> y < z)%z
  := Integer.Law.addition.order.strict.cancellation.

Example types_number_all_delivers_integer_addition_order_monotonicity
  : forall (x : Integer) (y : Integer) (z : Integer), (y <= z -> x + y <= x + z)%z
  := Integer.Law.addition.order.monotonicity.

Example types_number_all_delivers_integer_addition_order_mixed_monotonicity
  : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
      (a <= c -> b < d -> a + b < c + d)%z
  := Integer.Law.addition.order.mixed.monotonicity.

Example types_number_all_delivers_integer_addition_order_accumulation
  : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
      (a <= c -> b <= d -> a + b <= c + d)%z
  := Integer.Law.addition.order.accumulation.

Example types_number_all_delivers_integer_order_sign_negativity
  : forall (p : Nat), (Integer.Negative p < Integer.Zero)%z
  := Integer.Law.order.sign.negativity.

Example types_number_all_delivers_integer_order_sign_positivity
  : forall (p : Nat), (Integer.Zero < Integer.Positive p)%z
  := Integer.Law.order.sign.positivity.

Example types_number_all_delivers_integer_order_negation_strict_reversal
  : forall (x : Integer) (y : Integer), (x < y <-> - y < - x)%z
  := Integer.Law.order.negation.strict.reversal.

Example types_number_all_delivers_integer_order_negation_reversal
  : forall (x : Integer) (y : Integer), (x <= y -> - y <= - x)%z
  := Integer.Law.order.negation.reversal.

Example types_number_all_delivers_integer_order_subtraction_left_monotonicity
  : forall (x : Integer) (y : Integer) (z : Integer), (y < z -> y - x < z - x)%z
  := Integer.Law.order.subtraction.left.monotonicity.

Example types_number_all_delivers_integer_order_subtraction_right_antitonicity
  : forall (x : Integer) (y : Integer) (z : Integer), (y < z -> x - z < x - y)%z
  := Integer.Law.order.subtraction.right.antitonicity.

Example types_number_all_delivers_integer_order_subtraction_positivity
  : forall (x : Integer) (y : Integer), (x < y <-> 0 < y - x)%z
  := Integer.Law.order.subtraction.positivity.

Example types_number_all_delivers_integer_order_incrementation_extensivity
  : forall (x : Integer), (x < x + 1)%z
  := Integer.Law.order.incrementation.extensivity.

Example types_number_all_delivers_integer_order_incrementation_specification
  : forall (x : Integer) (y : Integer), (x < y <-> x + 1 <= y)%z
  := Integer.Law.order.incrementation.specification.

Example types_number_all_delivers_integer_order_incrementation_adjacency
  : forall (x : Integer) (y : Integer), (~ (x < y /\ y < x + 1))%z
  := Integer.Law.order.incrementation.adjacency.

Example types_number_all_delivers_integer_order_decrementation_extensivity
  : forall (x : Integer), (x - 1 < x)%z
  := Integer.Law.order.decrementation.extensivity.

Example types_number_all_delivers_integer_order_discreteness
  : forall (x : Integer) (y : Integer), (x < y + 1 <-> x <= y)%z
  := Integer.Law.order.discreteness.

Example types_number_all_delivers_integer_order_embedding_preservation
  : forall (m : Nat0) (n : Nat0), (m < n)%n0 <-> (m < n)%z
  := Integer.Law.order.embedding.preservation.

Example types_number_all_delivers_integer_order_embedding_nonnegativity
  : forall (n : Nat0), (0 <= n)%z
  := Integer.Law.order.embedding.nonnegativity.

Example types_number_all_delivers_integer_multiplication_annihilation
  : forall (n : Integer), (0 * n = 0)%z /\ (n * 0 = 0)%z
  := Integer.Law.multiplication.annihilativity.

Example types_number_all_delivers_integer_multiplication_left_order_strict_monotonicity
  : forall (k : Integer) (m : Integer) (n : Integer), (0 < k -> m < n -> k * m < k * n)%z
  := Integer.Law.multiplication.left.order.strict.monotonicity.

Example types_number_all_delivers_integer_multiplication_left_order_strict_reversal
  : forall (k : Integer) (m : Integer) (n : Integer), (k < 0 -> m < n -> k * n < k * m)%z
  := Integer.Law.multiplication.left.order.strict.reversal.

Example types_number_all_delivers_integer_multiplication_left_order_monotonicity
  : forall (k : Integer) (m : Integer) (n : Integer), (0 <= k -> m <= n -> k * m <= k * n)%z
  := Integer.Law.multiplication.left.order.monotonicity.

Example types_number_all_delivers_integer_multiplication_sign_positivity
  : forall (x : Integer) (y : Integer), (0 < x -> 0 < y -> 0 < x * y)%z
  := Integer.Law.multiplication.sign.positivity.

Example types_number_all_delivers_integer_multiplication_sign_negation_positivity
  : forall (x : Integer) (y : Integer), (x < 0 -> y < 0 -> 0 < x * y)%z
  := Integer.Law.multiplication.sign.negation.positivity.

Example types_number_all_delivers_integer_multiplication_sign_left_negativity
  : forall (x : Integer) (y : Integer), (x < 0 -> 0 < y -> x * y < 0)%z
  := Integer.Law.multiplication.sign.left.negativity.

Example types_number_all_delivers_integer_multiplication_sign_right_negativity
  : forall (x : Integer) (y : Integer), (0 < x -> y < 0 -> x * y < 0)%z
  := Integer.Law.multiplication.sign.right.negativity.

Example types_number_all_delivers_integer_comparison_translation
  : forall (z : Integer) (x : Integer) (y : Integer),
      ((z + x)%z <=> (z + y)%z) = (x <=> y)
  := Integer.Law.comparison.translation.

Example types_number_all_delivers_integer_comparison_negation
  : forall (x : Integer) (y : Integer), ((- x)%z <=> (- y)%z) = (y <=> x)
  := Integer.Law.comparison.negation.

Example types_number_all_delivers_integer_minimum_left_distributivity_addition
  : forall (z : Integer) (x : Integer) (y : Integer),
      (z + (\min) x y)%z = \min (z + x)%z (z + y)%z
  := Integer.Law.minimum.left.distributivity.addition.

Example types_number_all_delivers_integer_maximum_left_distributivity_addition
  : forall (z : Integer) (x : Integer) (y : Integer),
      (z + (\max) x y)%z = \max (z + x)%z (z + y)%z
  := Integer.Law.maximum.left.distributivity.addition.

Example types_number_all_delivers_integer_minimum_duality
  : forall (x : Integer) (y : Integer), (- (\min) x y)%z = \max (- x)%z (- y)%z
  := Integer.Law.minimum.duality.

Example types_number_all_delivers_rational_numerator
  : Rational -> Integer
  := Rational.numerator.

Example types_number_all_delivers_rational_denominator
  : Rational -> Nat
  := Rational.denominator.

Example types_number_all_delivers_rational_make
  : Integer -> Nat -> Rational
  := Rational.make.

Example types_number_all_delivers_rational_negate
  : Rational -> Rational
  := Rational.negate.

Example types_number_all_delivers_rational_add
  : Rational -> Rational -> Rational
  := Rational.add.

Example types_number_all_delivers_rational_sub
  : Rational -> Rational -> Rational
  := Rational.sub.

Example types_number_all_delivers_rational_mul
  : Rational -> Rational -> Rational
  := Rational.mul.

Example types_number_all_delivers_rational_inverse
  : Rational -> Option Rational
  := Rational.inverse.

Example types_number_all_delivers_rational_making_invariance
  : forall (n : Integer) (d : Nat) (k : Nat),
      Rational.make (Integer.mul (Integer.Positive k) n) (Nat.mul k d)
      = Rational.make n d
  := Rational.Law.making.invariance.

Example types_number_all_delivers_rational_making_proportionality
  : forall (a : Integer) (b : Nat),
      Integer.mul (Rational.numerator (Rational.make a b)) (Integer.convert.from.nat b)
      = Integer.mul a
          (Integer.convert.from.nat (Rational.denominator (Rational.make a b)))
  := Rational.Law.making.proportionality.

Example types_number_all_delivers_rational_irreducibility
  : forall (x : Rational),
      Nat0.gcd.nat
        (Integer.abs (Rational.numerator x))
        (Rational.denominator x)
      = Nat.One
  := Rational.Law.irreducibility.

Example types_number_all_delivers_rational_extensionality
  : forall (x : Rational) (y : Rational),
      Rational.numerator x = Rational.numerator y
      -> Rational.denominator x = Rational.denominator y
      -> x = y
  := Rational.Law.extensionality.

Example types_number_all_delivers_rational_making_characterisation
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      Rational.make a b = Rational.make c d
      <-> Integer.mul a (Integer.convert.from.nat d)
          = Integer.mul c (Integer.convert.from.nat b)
  := Rational.Law.making.characterisation.

Example types_number_all_delivers_rational_zero
  : Rational
  := Rational.Zero.

Example types_number_all_delivers_rational_one
  : Rational
  := Rational.One.

Example types_number_all_delivers_rational_making_retraction
  : forall (x : Rational),
      Rational.make (Rational.numerator x) (Rational.denominator x) = x
  := Rational.Law.making.retraction.

Example types_number_all_delivers_rational_making_annihilation
  : forall (b : Nat), Rational.make Integer.Zero b = Rational.Zero
  := Rational.Law.making.annihilation.

Example types_number_all_delivers_rational_making_addition_homomorphism
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      Rational.add (Rational.make a b) (Rational.make c d)
      = Rational.make
          (Integer.add (Integer.mul a (Integer.convert.from.nat d))
                      (Integer.mul c (Integer.convert.from.nat b)))
          (Nat.mul b d)
  := Rational.Law.making.addition.homomorphism.

Example types_number_all_delivers_rational_making_multiplication_homomorphism
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      Rational.mul (Rational.make a b) (Rational.make c d)
      = Rational.make (Integer.mul a c) (Nat.mul b d)
  := Rational.Law.making.multiplication.homomorphism.

Example types_number_all_delivers_rational_making_negation_homomorphism
  : forall (a : Integer) (b : Nat),
      Rational.negate (Rational.make a b)
      = Rational.make (Integer.negate a) b
  := Rational.Law.making.negation.homomorphism.

Example types_number_all_delivers_rational_addition_associativity
  : forall (x : Rational) (y : Rational) (z : Rational),
      Rational.add (Rational.add x y) z = Rational.add x (Rational.add y z)
  := Rational.Law.addition.associativity.

Example types_number_all_delivers_rational_addition_commutativity
  : forall (x : Rational) (y : Rational),
      Rational.add x y = Rational.add y x
  := Rational.Law.addition.commutativity.

Example types_number_all_delivers_rational_addition_identity
  : forall (x : Rational),
      (Rational.add Rational.Zero x = x) /\ (Rational.add x Rational.Zero = x)
  := Rational.Law.addition.identity.

Example types_number_all_delivers_rational_addition_inverse
  : forall (x : Rational),
      (Rational.add (Rational.negate x) x = Rational.Zero)
      /\ (Rational.add x (Rational.negate x) = Rational.Zero)
  := Rational.Law.addition.inverse.

Example types_number_all_delivers_rational_addition_cancellativity
  : forall (m : Rational) (n : Rational) (k : Rational),
      (Rational.add m n = Rational.add m k -> n = k)
      /\ (Rational.add m n = Rational.add k n -> m = k)
  := Rational.Law.addition.cancellativity.

Example types_number_all_delivers_rational_multiplication_associativity
  : forall (x : Rational) (y : Rational) (z : Rational),
      Rational.mul (Rational.mul x y) z = Rational.mul x (Rational.mul y z)
  := Rational.Law.multiplication.associativity.

Example types_number_all_delivers_rational_multiplication_commutativity
  : forall (x : Rational) (y : Rational),
      Rational.mul x y = Rational.mul y x
  := Rational.Law.multiplication.commutativity.

Example types_number_all_delivers_rational_multiplication_identity
  : forall (x : Rational),
      (Rational.mul Rational.One x = x) /\ (Rational.mul x Rational.One = x)
  := Rational.Law.multiplication.identity.

Example types_number_all_delivers_rational_multiplication_left_annihilation
  : forall (x : Rational), Rational.mul Rational.Zero x = Rational.Zero
  := Rational.Law.multiplication.left.annihilation.

Example types_number_all_delivers_rational_multiplication_right_annihilation
  : forall (x : Rational), Rational.mul x Rational.Zero = Rational.Zero
  := Rational.Law.multiplication.right.annihilation.

Example types_number_all_delivers_rational_multiplication_distributivity
  : forall (x : Rational) (y : Rational) (z : Rational),
      (Rational.mul x (Rational.add y z)
        = Rational.add (Rational.mul x y) (Rational.mul x z))
      /\ (Rational.mul (Rational.add y z) x
          = Rational.add (Rational.mul y x) (Rational.mul z x))
  := Rational.Law.multiplication.distributivity.over.addition.

Example types_number_all_delivers_rational_inverse_specification
  : forall (x : Rational) (y : Rational),
      Rational.inverse x = Some y -> Rational.mul x y = Rational.One
  := Rational.Law.inverse.specification.

Example types_number_all_delivers_rational_less_than_or_equal_to
  : Rational -> Rational -> Prop
  := Rational.LessThanOrEqualTo.

Example types_number_all_delivers_rational_characterisation
  : forall (x : Rational) (y : Rational),
      x = y
      <-> Integer.mul (Rational.numerator x)
                      (Integer.convert.from.nat (Rational.denominator y))
          = Integer.mul (Rational.numerator y)
                        (Integer.convert.from.nat (Rational.denominator x))
  := Rational.Law.characterisation.

Example types_number_all_delivers_rational_order_strict_transitivity
  : forall (x : Rational) (y : Rational) (z : Rational),
      (x < y -> y < z -> x < z)%q
  := Rational.Law.order.strict.transitivity.

Example types_number_all_delivers_rational_making_order_strict_characterisation
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      Rational.LessThan (Rational.make a b) (Rational.make c d)
      <-> Integer.LessThan (Integer.mul a (Integer.convert.from.nat d))
                          (Integer.mul c (Integer.convert.from.nat b))
  := Rational.Law.making.order.strict.characterisation.

Example types_number_all_delivers_rational_addition_order_strict_monotonicity
  : forall (z : Rational) (x : Rational) (y : Rational),
      (x < y -> Rational.add z x < Rational.add z y)%q
  := Rational.Law.addition.order.strict.monotonicity.

Example types_number_all_delivers_rational_multiplication_left_order_strict_monotonicity
  : forall (z : Rational) (x : Rational) (y : Rational),
      (Rational.Zero < z -> x < y -> Rational.mul z x < Rational.mul z y)%q
  := Rational.Law.multiplication.left.order.strict.monotonicity.

Example types_number_all_delivers_rational_order_strict_reflection
  : forall (x : Rational) (y : Rational), (x \precedes y) = true <-> (x < y)%q
  := Rational.Law.order.strict.reflection.

Example types_number_all_delivers_rational_equality_reflection
  : forall (x : Rational) (y : Rational), (x == y) = true <-> x = y
  := Rational.Law.equality.reflection.

Example types_number_all_delivers_rational_embedding_injectivity
  : forall (m : Integer) (n : Integer),
      Rational.convert.from.integer m = Rational.convert.from.integer n -> m = n
  := fun (m : Integer) (n : Integer) . @Rational.Law.embedding.injectivity m n.

Example types_number_all_delivers_rational_embedding_addition
  : forall (m : Integer) (n : Integer),
      Rational.convert.from.integer (Integer.add m n)
      = Rational.add (Rational.convert.from.integer m) (Rational.convert.from.integer n)
  := Rational.Law.embedding.addition.

Example types_number_all_delivers_rational_embedding_multiplication
  : forall (m : Integer) (n : Integer),
      Rational.convert.from.integer (Integer.mul m n)
      = Rational.mul (Rational.convert.from.integer m) (Rational.convert.from.integer n)
  := Rational.Law.embedding.multiplication.

Example types_number_all_delivers_rational_embedding_order
  : forall (m : Integer) (n : Integer),
      Integer.LessThan m n
      <-> Rational.LessThan (Rational.convert.from.integer m)
                            (Rational.convert.from.integer n)
  := Rational.Law.embedding.order.

Example types_number_all_delivers_gcd_nat_right_annihilation
  : forall (a : Nat0), Nat0.gcd.nat a Nat.One = Nat.One
  := Nat0.Law.gcd.nat.right.annihilation.

Example types_number_all_delivers_nat0_narrowing_nat_retraction
  : forall (p : Nat), Nat0.convert.into.nat p = Some p
  := Nat0.Law.narrowing.nat.retraction.

Example types_number_all_delivers_nat0_narrowing_nat_specification
  : forall (n : Nat0) (p : Nat), Nat0.convert.into.nat n = Some p <-> n = p
  := Nat0.Law.narrowing.nat.specification.

Example types_number_all_delivers_nat0_narrowing_nat_failure
  : forall (n : Nat0), Nat0.convert.into.nat n = None <-> n = Nat0.Zero
  := Nat0.Law.narrowing.nat.failure.

Example types_number_all_delivers_integer_narrowing_nat0_retraction
  : forall (n : Nat0), Integer.convert.into.nat0 n = Some n
  := Integer.Law.narrowing.nat0.retraction.

Example types_number_all_delivers_integer_narrowing_nat0_specification
  : forall (x : Integer) (n : Nat0), Integer.convert.into.nat0 x = Some n <-> x = n
  := Integer.Law.narrowing.nat0.specification.

Example types_number_all_delivers_integer_narrowing_nat0_failure
  : forall (x : Integer), Integer.convert.into.nat0 x = None <-> (x < Integer.Zero)%z
  := Integer.Law.narrowing.nat0.failure.

Example types_number_all_delivers_integer_narrowing_nat_retraction
  : forall (p : Nat), Integer.convert.into.nat p = Some p
  := Integer.Law.narrowing.nat.retraction.

Example types_number_all_delivers_integer_narrowing_nat_specification
  : forall (x : Integer) (p : Nat), Integer.convert.into.nat x = Some p <-> x = p
  := Integer.Law.narrowing.nat.specification.

Example types_number_all_delivers_integer_narrowing_nat_failure
  : forall (x : Integer), Integer.convert.into.nat x = None <-> (x <= Integer.Zero)%z
  := Integer.Law.narrowing.nat.failure.

Example types_number_all_delivers_nat_literal
  : 3%n = Nat.Successor (Nat.Successor Nat.One)
  := Identity.reflexivity _.

Example types_number_all_delivers_nat_literal_hexadecimal
  : 0x1F%n = 31%n
  := Identity.reflexivity _.

Fail Example types_number_all_refuses_nat_literal_zero
  : Nat
  := 0%n.

Example types_number_all_delivers_nat0_literal
  : 3%n0 = Nat0.Positive 3%n
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_literal_zero
  : 0%n0 = Nat0.Zero
  := Identity.reflexivity _.

#[warnings="-abstract-large-number"]
Example types_number_all_delivers_nat0_literal_large
  : Nat0
  := 100000%n0.

Example types_number_all_delivers_integer_literal_negative
  : (-5)%z = Integer.Negative 5%n
  := Identity.reflexivity _.

Example types_number_all_delivers_integer_literal_hexadecimal
  : (-0x10)%z = (-16)%z
  := Identity.reflexivity _.

Example types_number_all_delivers_integer_literal_zero
  : (-0)%z = Integer.Zero
  := Identity.reflexivity _.

#[warnings="-abstract-large-number"]
Example types_number_all_delivers_integer_literal_large
  : Integer
  := (-100000)%z.

Example types_number_all_delivers_integer_minimum_computes
  : \min 3%z (-5)%z = (-5)%z
  := Identity.reflexivity _.

Example types_number_all_delivers_integer_maximum_computes
  : \max 3%z (-5)%z = 3%z
  := Identity.reflexivity _.

Example types_number_all_delivers_bare_numeral
  := 3.

Example types_number_all_delivers_bare_numeral_integer
  : types_number_all_delivers_bare_numeral = Integer.Positive 3%n
  := Identity.reflexivity _.

Example types_number_all_delivers_numeral_expected_type
  : Nat0.add 3 4 = 7%n0
  := Identity.reflexivity _.

Example types_number_all_delivers_rational_narrowing_integer_retraction
  : forall (n : Integer), Rational.convert.into.integer n = Some n
  := Rational.Law.narrowing.integer.retraction.

Example types_number_all_delivers_rational_narrowing_integer_specification
  : forall (x : Rational) (n : Integer), Rational.convert.into.integer x = Some n <-> x = n
  := Rational.Law.narrowing.integer.specification.

Example types_number_all_delivers_rational_narrowing_integer_failure
  : forall (x : Rational),
      Rational.convert.into.integer x = None <-> ~ (Rational.denominator x = Nat.One)
  := Rational.Law.narrowing.integer.failure.

Example types_number_all_delivers_rational_narrowing_nat0_retraction
  : forall (n : Nat0), Rational.convert.into.nat0 n = Some n
  := Rational.Law.narrowing.nat0.retraction.

Example types_number_all_delivers_rational_narrowing_nat0_specification
  : forall (x : Rational) (n : Nat0), Rational.convert.into.nat0 x = Some n <-> x = n
  := Rational.Law.narrowing.nat0.specification.

Example types_number_all_delivers_rational_narrowing_nat0_failure
  : forall (x : Rational),
      Rational.convert.into.nat0 x = None
      <-> ~ (Rational.denominator x = Nat.One)
          \/ (Rational.numerator x < Integer.Zero)%z
  := Rational.Law.narrowing.nat0.failure.

Example types_number_all_delivers_rational_narrowing_nat_retraction
  : forall (p : Nat), Rational.convert.into.nat p = Some p
  := Rational.Law.narrowing.nat.retraction.

Example types_number_all_delivers_rational_narrowing_nat_specification
  : forall (x : Rational) (p : Nat), Rational.convert.into.nat x = Some p <-> x = p
  := Rational.Law.narrowing.nat.specification.

Example types_number_all_delivers_rational_narrowing_nat_failure
  : forall (x : Rational),
      Rational.convert.into.nat x = None
      <-> ~ (Rational.denominator x = Nat.One)
          \/ (Rational.numerator x <= Integer.Zero)%z
  := Rational.Law.narrowing.nat.failure.

Example types_number_all_delivers_unwrap_of_a_narrowing
  : forall (n : Integer) (h : ~ (Rational.convert.into.integer n = None)),
      Option.unwrap (Rational.convert.into.integer n) h = n.
Proof.
  intros n h.
  let proof r := Option.Law.unwrapping.restoration (Rational.convert.into.integer n) h.
  ipso
    (Option.Law.some.injectivity
      (Identity.transitivity r (Rational.Law.narrowing.integer.retraction n))).
Qed.

Example types_number_all_delivers_coercion_nat_to_nat0
  : forall (n : Nat),
      Nat0.add n n = Nat0.add (Nat0.Positive n) (Nat0.Positive n).
Proof.
  intro n.
  quod idem est.
Qed.

Example types_number_all_delivers_coercion_nat_to_integer
  : forall (n : Nat), Integer.negate n = Integer.negate (Integer.Positive n).
Proof.
  intro n.
  quod idem est.
Qed.

Example types_number_all_delivers_coercion_nat0_to_integer
  : forall (w : Nat0), Integer.negate w = Integer.negate (Integer.convert.from.nat0 w).
Proof.
  intro w.
  quod idem est.
Qed.

Example types_number_all_delivers_coercion_integer_to_rational
  : forall (z : Integer), Rational.negate z = Rational.negate (Rational.convert.from.integer z).
Proof.
  intro z.
  quod idem est.
Qed.

Example types_number_all_delivers_coercion_nat_to_rational
  : forall (n : Nat),
      Rational.negate n = Rational.negate (Rational.convert.from.integer (Integer.Positive n)).
Proof.
  intro n.
  quod idem est.
Qed.

Example types_number_all_delivers_coercion_nat0_to_rational
  : forall (w : Nat0),
      Rational.negate w
        = Rational.negate (Rational.convert.from.integer (Integer.convert.from.nat0 w)).
Proof.
  intro w.
  quod idem est.
Qed.

Example types_number_all_delivers_nat_fast_retraction
  : forall (n : Nat), Nat.Fast.convert.into.nat (Nat.Fast.convert.from.nat n) = n
  := Nat.Fast.Law.conversion.retraction.

Example types_number_all_delivers_nat_fast_section
  : forall (b : Nat.Fast), Nat.Fast.convert.from.nat (Nat.Fast.convert.into.nat b) = b
  := Nat.Fast.Law.conversion.section.

Example types_number_all_delivers_nat_fast_incrementation
  : forall (b : Nat.Fast), Nat.Fast.convert.into.nat (\increment b)%nat_fast
    = Nat.Successor (Nat.Fast.convert.into.nat b)
  := Nat.Fast.Law.conversion.incrementation.

Example types_number_all_delivers_nat_fast_addition
  : forall (a : Nat.Fast) (b : Nat.Fast),
      Nat.Fast.convert.into.nat (a + b)%nat_fast
        = (Nat.Fast.convert.into.nat a + Nat.Fast.convert.into.nat b)%n
  := Nat.Fast.Law.conversion.addition.

Example types_number_all_delivers_nat_fast_multiplication
  : forall (a : Nat.Fast) (b : Nat.Fast),
      Nat.Fast.convert.into.nat (a * b)%nat_fast
        = (Nat.Fast.convert.into.nat a * Nat.Fast.convert.into.nat b)%n
  := Nat.Fast.Law.conversion.multiplication.

Example types_number_all_delivers_nat_fast_exponentiation
  : forall (a : Nat.Fast) (n : Nat.Fast),
      Nat.Fast.convert.into.nat (a ^ n)%nat_fast
        = (Nat.Fast.convert.into.nat a ^ Nat.Fast.convert.into.nat n)%n
  := Nat.Fast.Law.conversion.exponentiation.

Example types_number_all_delivers_nat_fast_comparison_equality
  : forall (a : Nat.Fast) (b : Nat.Fast),
      (a == b)
      = ((Nat.Fast.convert.into.nat a) == (Nat.Fast.convert.into.nat b))
  := Nat.Fast.Law.conversion.comparison.equality.

Example types_number_all_delivers_nat_fast_comparison_strict
  : forall (a : Nat.Fast) (b : Nat.Fast),
      (a \precedes b)
      = ((Nat.Fast.convert.into.nat a) \precedes (Nat.Fast.convert.into.nat b))
  := Nat.Fast.Law.conversion.comparison.strict.

Example types_number_all_delivers_nat_fast_subtraction
  : forall (a : Nat.Fast) (b : Nat.Fast),
      Option.map Nat.Fast.convert.into.nat (Nat.Fast.sub a b)
        = Nat.sub (Nat.Fast.convert.into.nat a) (Nat.Fast.convert.into.nat b)
  := Nat.Fast.Law.conversion.subtraction.

Example types_number_all_delivers_nat_fast_saturating_subtraction
  : forall (a : Nat.Fast) (b : Nat.Fast),
      Nat.Fast.convert.into.nat (Nat.Fast.sub.saturating a b)
      = Nat.sub.saturating (Nat.Fast.convert.into.nat a) (Nat.Fast.convert.into.nat b)
  := Nat.Fast.Law.conversion.subtraction.saturating.

Example types_number_all_delivers_nat_fast_multiplication_computes
  : ((Nat.Fast.Unity :: 1) * (Nat.Fast.Unity :: 1 :: 0))%nat_fast
    = (Nat.Fast.Unity :: 0 :: 0 :: 1 :: 0)%nat_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat_fast_comparison_computes
  : ((Nat.Fast.Unity :: 1)%nat_fast <=>
                  (Nat.Fast.Unity :: 1 :: 0)%nat_fast)
    = Comparison.Less
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_retraction
  : forall (n : Nat0),
      Nat0.Fast.convert.into.nat0 (Nat0.Fast.convert.from.nat0 n) = n
  := Nat0.Fast.Law.conversion.retraction.

Example types_number_all_delivers_nat0_fast_addition
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.convert.into.nat0 (m + n)%nat0_fast
      = (Nat0.Fast.convert.into.nat0 m + Nat0.Fast.convert.into.nat0 n)%n0
  := Nat0.Fast.Law.conversion.addition.

Example types_number_all_delivers_nat0_fast_subtraction
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Option.map Nat0.Fast.convert.into.nat0 (Nat0.Fast.sub m n)
      = Nat0.sub (Nat0.Fast.convert.into.nat0 m) (Nat0.Fast.convert.into.nat0 n)
  := Nat0.Fast.Law.conversion.subtraction.

Example types_number_all_delivers_nat0_fast_subtraction_computes
  : Nat0.Fast.sub (Nat.Fast.Unity :: 0)%nat_fast (Nat.Fast.Unity :: 0)%nat_fast
    = Some Nat0.Fast.Zero
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_bitwise_and_commutativity
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m \and n)%nat0_fast = (n \and m)%nat0_fast
  := Nat0.Fast.Law.bitwise.and.commutativity.

Example types_number_all_delivers_nat0_fast_conversion_left_shifting
  : forall (n : Nat0.Fast) (k : Nat0.Fast),
      Nat0.Fast.convert.into.nat0 (Nat0.Fast.shift.left n k)
      = Nat0.shift.left (Nat0.Fast.convert.into.nat0 n) (Nat0.Fast.convert.into.nat0 k)
  := Nat0.Fast.Law.conversion.left.shifting.

Example types_number_all_delivers_nat0_fast_bitwise_and_computes
  : (((Nat.Fast.Unity :: 1 :: 0 :: 0)%nat_fast : Nat0.Fast)
    \and ((Nat.Fast.Unity :: 0 :: 1 :: 0)%nat_fast : Nat0.Fast))%nat0_fast
    = ((Nat.Fast.Unity :: 0 :: 0 :: 0)%nat_fast : Nat0.Fast)
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_bitwise_or_computes
  : (((Nat.Fast.Unity :: 1 :: 0 :: 0)%nat_fast : Nat0.Fast)
    \or ((Nat.Fast.Unity :: 0 :: 1 :: 0)%nat_fast : Nat0.Fast))%nat0_fast
    = ((Nat.Fast.Unity :: 1 :: 1 :: 0)%nat_fast : Nat0.Fast)
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_bitwise_xor_computes
  : (((Nat.Fast.Unity :: 1 :: 0 :: 0)%nat_fast : Nat0.Fast)
    \xor ((Nat.Fast.Unity :: 0 :: 1 :: 0)%nat_fast : Nat0.Fast))%nat0_fast
    = ((Nat.Fast.Unity :: 1 :: 0)%nat_fast : Nat0.Fast)
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_shift_computes
  : Nat0.Fast.shift.left (Nat.Fast.Unity :: 1)%nat_fast (Nat.Fast.Unity :: 0)%nat_fast
    = (Nat.Fast.Unity :: 1 :: 0 :: 0)%nat_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_bit_computes
  : Nat0.Fast.test.bit (Nat.Fast.Unity :: 0 :: 1 :: 0)%nat_fast
                            Nat.Fast.Unity
    = true
  := Identity.reflexivity _.

Example types_number_all_delivers_nat_fast_addition_commutativity
  : forall (a : Nat.Fast) (b : Nat.Fast), (a + b)%nat_fast = (b + a)%nat_fast
  := Nat.Fast.Law.addition.commutativity.

Example types_number_all_delivers_nat_fast_order
  : forall (a : Nat.Fast) (b : Nat.Fast),
      (a < b)%nat_fast <-> (Nat.Fast.convert.into.nat a < Nat.Fast.convert.into.nat b)%n
  := Nat.Fast.Law.conversion.order.

Example types_number_all_delivers_nat_fast_well_founded
  : forall (b : Nat.Fast), Accessible Nat.Fast.LessThan b
  := fun (b : Nat.Fast) . WF.accessibility b.

Example types_number_all_delivers_nat_fast_maximum_computes
  : \max (Nat.Fast.Unity :: 1)%nat_fast (Nat.Fast.Unity :: 0)%nat_fast
    = (Nat.Fast.Unity :: 1)%nat_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_distributivity
  : forall (x : Nat0.Fast) (y : Nat0.Fast) (z : Nat0.Fast),
      ((x * (y + z)) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%nat0_fast
  := Nat0.Fast.Law.multiplication.distributivity.over.addition.

Example types_number_all_delivers_nat0_fast_well_founded
  : forall (n : Nat0.Fast), Accessible Nat0.Fast.LessThan n
  := fun (n : Nat0.Fast) . WF.accessibility n.

Example types_number_all_delivers_nat0_fast_narrowing_nat_fast_specification
  : forall (n : Nat0.Fast) (p : Nat.Fast), Nat0.Fast.convert.into.nat.fast n = Some p <-> n = p
  := Nat0.Fast.Law.narrowing.nat.fast.specification.

Example types_number_all_delivers_nat0_fast_narrowing_nat_fast_failure
  : forall (n : Nat0.Fast),
      Nat0.Fast.convert.into.nat.fast n = None <-> n = Nat0.Fast.Zero
  := Nat0.Fast.Law.narrowing.nat.fast.failure.

Example types_number_all_delivers_nat0_fast_literal
  : (1011 + 1)%nat0_fast = 1100%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_literal_zero
  : 0%nat0_fast = Nat0.Fast.Zero
  := Identity.reflexivity _.

Fail Example types_number_all_refuses_nat0_fast_literal_digit
  : Nat0.Fast
  := 1021%nat0_fast.

Example types_number_all_delivers_nat0_fast_large_power
  : (10 ^ 11001000)%nat0_fast = (100 ^ 1100100)%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_large_product
  : (1111111111111111 * 1111111111111111)%nat0_fast
    = 11111111111111100000000000000001%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_coercion_nat_fast_to_nat0_fast
  : forall (b : Nat.Fast), Nat0.Fast.increment b = Nat0.Fast.increment (Nat0.Fast.Positive b).
Proof.
  intro b.
  quod idem est.
Qed.

Example types_number_all_delivers_nat_fast
  : Bin.Signed -> Verum
  := fun (_ : Bin.Signed) . \verum.

Example types_number_all_delivers_bin_signed_addition
  : forall (x : Bin.Signed) (y : Bin.Signed),
      Bin.Signed.convert.into.integer (x + y)%b
      = (Bin.Signed.convert.into.integer x + Bin.Signed.convert.into.integer y)%z
  := Bin.Signed.Law.conversion.addition.

Example types_number_all_delivers_bin_signed_difference
  : forall (p : Nat.Fast) (q : Nat.Fast),
      Bin.Signed.convert.into.integer (Bin.Signed.sub.nat.fast p q)
      = Integer.sub.nat (Nat.Fast.convert.into.nat p) (Nat.Fast.convert.into.nat q)
  := Bin.Signed.Law.conversion.difference.

Example types_number_all_delivers_bin_signed_order
  : forall (x : Bin.Signed) (y : Bin.Signed),
      (x < y)%b <-> (Bin.Signed.convert.into.integer x < Bin.Signed.convert.into.integer y)%z
  := Bin.Signed.Law.conversion.order.

Example types_number_all_delivers_bin_signed_associativity
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      ((x + y) + z = x + (y + z))%b
  := Bin.Signed.Law.addition.associativity.

Example types_number_all_delivers_bin_signed_inverse
  : forall (x : Bin.Signed),
      ((Bin.Signed.negate x + x = Bin.Signed.Zero)
        /\ (x + Bin.Signed.negate x = Bin.Signed.Zero))%b
  := Bin.Signed.Law.addition.inverse.

Example types_number_all_delivers_bin_signed_order_strict_reflection
  : forall (x : Bin.Signed) (y : Bin.Signed), (x \precedes y) = true <-> (x < y)%b
  := Bin.Signed.Law.order.strict.reflection.

Example types_number_all_delivers_bin_signed_equality_reflection
  : forall (x : Bin.Signed) (y : Bin.Signed), (x == y) = true <-> x = y
  := Bin.Signed.Law.equality.reflection.

Example types_number_all_delivers_bin_signed_literal
  : (1011 + 1)%b = 1100%b
  := Identity.reflexivity _.

Example types_number_all_delivers_bin_signed_literal_negative
  : ((-1011) + 1011)%b = 0%b
  := Identity.reflexivity _.

Example types_number_all_delivers_bin_signed_literal_zero
  : (-0)%b = Bin.Signed.Zero
  := Identity.reflexivity _.

Fail Example types_number_all_refuses_bin_signed_literal_digit
  : Bin.Signed
  := 1021%b.

Example types_number_all_delivers_bin_signed_well_founded_magnitude
  : forall (x : Bin.Signed),
      Accessible (Induced Nat0.Fast.LessThan Bin.Signed.abs) x
  := fun (x : Bin.Signed) . WF.accessibility x.

Example types_number_all_delivers_bin_signed_maximum_computes
  : \max 1011%b (-1011)%b = 1011%b
  := Identity.reflexivity _.

Example types_number_all_delivers_coercion_nat_fast_to_nat_fast
  : forall (b : Nat.Fast),
      Bin.Signed.negate b = Bin.Signed.negate (Bin.Signed.Positive b).
Proof.
  intro b.
  quod idem est.
Qed.

(* The types the operations above return, named rather than merely produced. A
 * client who cannot write [Comparison] cannot state anything about [compare],
 * and every guard here would still have passed while that was true.
 *)
Example types_number_all_delivers_comparison
  : Comparison
  := (Nat.Fast.Unity <=> Nat.Fast.Unity).

Example types_number_all_delivers_bool
  : Bool
  := (Nat.Fast.Unity == Nat.Fast.Unity).

Example types_number_all_delivers_option
  : Option Nat.Fast
  := Nat.Fast.sub (Nat.Fast.Unity :: 0)%nat_fast Nat.Fast.Unity.

Example types_number_all_delivers_numeral
  : Literal.Unsigned
  := Nat0.Fast.convert.into.numeral 1011%nat0_fast.

Example types_number_all_delivers_nat_fast_notation
  : forall (a : Nat.Fast) (b : Nat.Fast), (a + b)%nat_fast = (b + a)%nat_fast
  := Nat.Fast.Law.addition.commutativity.

Example types_number_all_delivers_nat0_fast_notation
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m \and n)%nat0_fast = (n \and m)%nat0_fast
  := Nat0.Fast.Law.bitwise.and.commutativity.

Example types_number_all_delivers_nat0_fast_addition_conicality
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m + n)%nat0_fast = Nat0.Fast.Zero -> m = Nat0.Fast.Zero /\ n = Nat0.Fast.Zero
  := Nat0.Fast.Law.addition.conicality.

Example types_number_all_delivers_nat0_fast_multiplication_integrality
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m * n)%nat0_fast = Nat0.Fast.Zero -> m = Nat0.Fast.Zero \/ n = Nat0.Fast.Zero
  := Nat0.Fast.Law.multiplication.integrality.

Example types_number_all_delivers_nat_fast_literal
  : (1011 + 1)%nat_fast = 1100%nat_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat_fast_decimal_literal
  : 2024%nat_fast_decimal = 11111101000%nat_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat_fast_decimal_digits
  : Nat.Fast.convert.into.dec 11111101000%nat_fast
    = Literal.DEC.Unsigned.Two
        (Literal.DEC.Unsigned.Zero
          (Literal.DEC.Unsigned.Two
            (Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.End)))
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_decimal_literal
  : 738944%nat0_fast_decimal = 10110100011010000000%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_decimal_zero
  : 0%nat0_fast_decimal = 0%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_division_computes
  : (1011 /. 11%nat_fast)%nat0_fast = 11%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_modulo_computes
  : (1011 %. 11%nat_fast)%nat0_fast = 10%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_fast_gcd_computes
  : Nat0.Fast.gcd 1100%nat0_fast 10010%nat0_fast = 110%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_large_division_computes
  : (1111111111111111111111111111111111111111111111111111111111111111
      /. 100000000000000000000000000000001%nat_fast)%nat0_fast
    = 11111111111111111111111111111111%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_large_gcd_computes
  : Nat0.Fast.gcd
      1111111111111111111111111111111111111111111111111111111111111111%nat0_fast
      100000000000000000000000000000001%nat0_fast
    = 100000000000000000000000000000001%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_computes_nat_fast_comparison
  : ((Nat.Fast.Unity :: 1)%nat_fast <=> (Nat.Fast.Unity :: 0)%nat_fast)
    = Comparison.Greater
  := Identity.reflexivity _.

Example types_number_all_delivers_decimal_reading_computes
  : Nat0.Fast.convert.from.dec 0%nat0_fast
      (Literal.DEC.Unsigned.Two
        (Literal.DEC.Unsigned.Five
          (Literal.DEC.Unsigned.Five Literal.DEC.Unsigned.End)))
    = 11111111%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_decimal_printing_computes
  : Nat0.Fast.convert.into.dec 11111111%nat0_fast
    = Literal.DEC.Unsigned.Two
        (Literal.DEC.Unsigned.Five
          (Literal.DEC.Unsigned.Five Literal.DEC.Unsigned.End))
  := Identity.reflexivity _.

(* The types the operations above take and return, named rather than merely
 * produced: a client who cannot write them cannot state anything about them.
 *)
Example types_number_all_delivers_product
  : Product Nat0.Fast Nat0.Fast
  := Nat0.Fast.divide.euclidean 1011%nat0_fast 11%nat_fast.

Example types_number_all_delivers_nat
  : Nat
  := Nat.Fast.convert.into.nat Nat.Fast.Unity.

Example types_number_all_delivers_nat0
  : Nat0
  := Nat0.Fast.convert.into.nat0 1011%nat0_fast.

Example types_number_all_delivers_nat0_fast_dec_section
  : forall (n : Nat0.Fast), Nat0.Fast.convert.from.dec 0%nat0_fast (Nat0.Fast.convert.into.dec n)
    = n
  := Nat0.Fast.Law.dec.section.

Example types_number_all_delivers_nat_fast_dec_leading_positivity
  : forall (b : Nat.Fast),
      match Nat.Fast.convert.into.dec b with
      | Literal.DEC.Unsigned.End    => Falsum
      | Literal.DEC.Unsigned.Zero _ => Falsum
      | _                             => Verum
      end
  := Nat.Fast.Law.dec.leading.positivity.

Example types_number_all_computes_nat0_fast_dec_section
  : Nat0.Fast.convert.from.dec 0%nat0_fast (Nat0.Fast.convert.into.dec 1111101000%nat0_fast)
    = 1111101000%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_delivers_nat0_subtraction_saturating_zero_specification
  : forall (m : Nat0) (n : Nat0), Nat0.sub.saturating m n = Nat0.Zero <-> (m <= n)%n0
  := Nat0.Law.subtraction.saturating.zero.specification.

Example types_number_all_computes_nat0_increment
  : Nat0.increment 4%n0 = 5%n0 /\ Nat.increment 4%n = 5%n
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_increment_and_decrement
  : \increment 4%n0 = 5%n0
    /\ \decrement 5%n0 = Some 4%n0
    /\ \decrement 0%n0 = None
    /\ \decrement 1%n = None
    /\ Nat0.decrement.saturating 0%n0 = 0%n0 /\ Nat.decrement.saturating 1%n = 1%n
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
       \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_fast_decrement
  : \decrement 8%nat0_fast_decimal = Some 7%nat0_fast_decimal
    /\ \decrement 8%nat_fast_decimal = Some 7%nat_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_nat0_decrementation_retraction
  : forall (n : Nat0), \decrement (\increment n) = Some n
  := Nat0.Law.decrementation.retraction.

Example types_number_all_delivers_nat0_decrementation_saturating_retraction
  : forall (n : Nat0), Nat0.decrement.saturating (\increment n) = n
  := Nat0.Law.decrementation.saturating.retraction.

Example types_number_all_computes_nat_square
  : Nat.square 3%n = 9%n
  := Identity.reflexivity _.

Example types_number_all_computes_nat_append_bit
  : Nat.append.bit true 2%n = 5%n /\ Nat.append.bit false 2%n = 4%n
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_nat0_successor
  : Nat0.successor 0%n0 = 1%n /\ Nat0.successor 4%n0 = 5%n
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_nat0_append_bit
  : Nat0.append.bit true 5%n0 = 11%n0 /\ Nat0.append.bit false 0%n0 = 0%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_nat0_halve
  : Nat0.halve 7%n0 = 3%n0 /\ Nat0.halve 0%n0 = 0%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_nat0_and
  : (12 \and 10)%n0 = 8%n0 /\ (0 \and 5)%n0 = 0%n0 /\ (5 \and 0)%n0 = 0%n0
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_computes_nat0_or
  : (12 \or 10)%n0 = 14%n0 /\ (1 \or 12)%n0 = 13%n0 /\ (5 \or 0)%n0 = 5%n0
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_computes_nat0_xor
  : (12 \xor 10)%n0 = 6%n0 /\ (7 \xor 7)%n0 = 0%n0 /\ (0 \xor 5)%n0 = 5%n0
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_computes_nat0_shift_left
  : Nat0.shift.left 3%n0 2%n0 = 12%n0 /\ Nat0.shift.left 3%n0 0%n0 = 3%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_nat0_shift_right
  : Nat0.shift.right 13%n0 2%n0 = 3%n0 /\ Nat0.shift.right 13%n0 0%n0 = 13%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_nat0_test_bit
  : Nat0.test.bit 6%n0 1%n0 = true /\ Nat0.test.bit 6%n0 0%n0 = false
    /\ Nat0.test.bit 6%n0 3%n0 = false
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_delivers_nat0_successor_specification
  : forall (n : Nat0), Nat0.Positive (Nat0.successor n) = (n + 1)%n0
  := Nat0.Law.successor.specification.

Example types_number_all_delivers_nat0_halving_retraction
  : forall (bit : Bool) (n : Nat0), Nat0.halve (Nat0.append.bit bit n) = n
  := Nat0.Law.halving.retraction.

Example types_number_all_delivers_nat0_halving_strict_boundedness
  : forall (p : Nat), (Nat0.halve (Nat0.Positive p) < Nat0.Positive p)%n0
  := Nat0.Law.halving.strict.boundedness.

Example types_number_all_delivers_nat0_shifting_retraction
  : forall (n : Nat0) (k : Nat0), Nat0.shift.right (Nat0.shift.left n k) k = n
  := Nat0.Law.shifting.retraction.

Example types_number_all_delivers_nat0_shifting_left_doubling
  : forall (n : Nat0), Nat0.shift.left n 1%n0 = (2 * n)%n0
  := Nat0.Law.shifting.left.doubling.

Example types_number_all_delivers_nat0_shifting_left_successor
  : forall (n : Nat0) (k : Nat),
      Nat0.shift.left n (Nat0.Positive (Nat.Successor k))
      = Nat0.shift.left (2 * n)%n0 (Nat0.Positive k)
  := Nat0.Law.shifting.left.successor.

Example types_number_all_delivers_nat0_shifting_left_multiplication
  : forall (n : Nat0) (k : Nat0), Nat0.shift.left n k = (n * Nat0.shift.left 1 k)%n0
  := Nat0.Law.shifting.left.multiplication.

Example types_number_all_delivers_nat0_shifting_left_additivity
  : forall (n : Nat0) (a : Nat0) (b : Nat0),
      Nat0.shift.left n (a + b)%n0 = Nat0.shift.left (Nat0.shift.left n a) b
  := Nat0.Law.shifting.left.additivity.

Example types_number_all_delivers_nat0_shifting_right_successor
  : forall (n : Nat0) (i : Nat0),
      Nat0.shift.right n (Nat0.increment i) = Nat0.shift.right (Nat0.halve n) i
  := Nat0.Law.shifting.right.successor.

Example types_number_all_delivers_nat0_shifting_right_quotient
  : forall (n : Nat0) (k : Nat), Nat0.shift.right n (Nat0.Positive k) = (n /. (2 ^ k)%n)%n0
  := Nat0.Law.shifting.right.quotient.

Example types_number_all_delivers_nat0_shifting_right_additivity
  : forall (n : Nat0) (a : Nat0) (b : Nat0),
      Nat0.shift.right n (a + b)%n0 = Nat0.shift.right (Nat0.shift.right n a) b
  := Nat0.Law.shifting.right.additivity.

Example types_number_all_delivers_nat0_bit_absence
  : forall (i : Nat0), Nat0.test.bit 0%n0 i = false
  := Nat0.Law.bit.absence.

Example types_number_all_delivers_nat0_bit_parity
  : forall (bit : Bool) (n : Nat0), Nat0.test.bit (Nat0.append.bit bit n) 0%n0 = bit
  := Nat0.Law.bit.parity.

Example types_number_all_delivers_nat0_bit_successor
  : forall (bit : Bool) (n : Nat0) (i : Nat0),
      Nat0.test.bit (Nat0.append.bit bit n) (Nat0.increment i) = Nat0.test.bit n i
  := Nat0.Law.bit.successor.

Example types_number_all_delivers_nat0_appending_induction
  : forall (P : Nat0 -> Prop),
      P 0%n0 ->
      (forall (bit : Bool) (n : Nat0), P n -> P (Nat0.append.bit bit n)) ->
      forall (n : Nat0), P n
  := Nat0.Law.appending.induction.

Example types_number_all_delivers_nat0_appending_distributivity_over_and
  : forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      Nat0.append.bit (b \and c) (m \and n)%n0 = (Nat0.append.bit b m \and Nat0.append.bit c n)%n0
  := Nat0.Law.appending.distributivity.over.and.

Example types_number_all_delivers_nat0_appending_distributivity_over_or
  : forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      Nat0.append.bit (b \or c) (m \or n)%n0 = (Nat0.append.bit b m \or Nat0.append.bit c n)%n0
  := Nat0.Law.appending.distributivity.over.or.

Example types_number_all_delivers_nat0_appending_distributivity_over_xor
  : forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      Nat0.append.bit (b \xor c) (m \xor n)%n0 = (Nat0.append.bit b m \xor Nat0.append.bit c n)%n0
  := Nat0.Law.appending.distributivity.over.xor.

Example types_number_all_delivers_nat0_bitwise_and_annihilation
  : forall (n : Nat0), (0 \and n = 0)%n0 /\ (n \and 0 = 0)%n0
  := Nat0.Law.bitwise.and.annihilativity.

Example types_number_all_delivers_nat0_bitwise_and_commutativity
  : forall (m : Nat0) (n : Nat0), (m \and n)%n0 = (n \and m)%n0
  := Nat0.Law.bitwise.and.commutativity.

Example types_number_all_delivers_nat0_bitwise_and_associativity
  : forall (m : Nat0) (n : Nat0) (o : Nat0), ((m \and n) \and o)%n0 = (m \and (n \and o))%n0
  := Nat0.Law.bitwise.and.associativity.

Example types_number_all_delivers_nat0_bitwise_and_idempotence
  : forall (n : Nat0), (n \and n)%n0 = n
  := Nat0.Law.bitwise.and.idempotence.

Example types_number_all_delivers_nat0_bitwise_or_identity
  : forall (n : Nat0), (0 \or n = n)%n0 /\ (n \or 0 = n)%n0
  := Nat0.Law.bitwise.or.identity.

Example types_number_all_delivers_nat0_bitwise_or_commutativity
  : forall (m : Nat0) (n : Nat0), (m \or n)%n0 = (n \or m)%n0
  := Nat0.Law.bitwise.or.commutativity.

Example types_number_all_delivers_nat0_bitwise_or_associativity
  : forall (m : Nat0) (n : Nat0) (o : Nat0), ((m \or n) \or o)%n0 = (m \or (n \or o))%n0
  := Nat0.Law.bitwise.or.associativity.

Example types_number_all_delivers_nat0_bitwise_or_idempotence
  : forall (n : Nat0), (n \or n)%n0 = n
  := Nat0.Law.bitwise.or.idempotence.

Example types_number_all_delivers_nat0_bitwise_xor_identity
  : forall (n : Nat0), (0 \xor n = n)%n0 /\ (n \xor 0 = n)%n0
  := Nat0.Law.bitwise.xor.identity.

Example types_number_all_delivers_nat0_bitwise_xor_commutativity
  : forall (m : Nat0) (n : Nat0), (m \xor n)%n0 = (n \xor m)%n0
  := Nat0.Law.bitwise.xor.commutativity.

Example types_number_all_delivers_nat0_bitwise_xor_associativity
  : forall (m : Nat0) (n : Nat0) (o : Nat0), ((m \xor n) \xor o)%n0 = (m \xor (n \xor o))%n0
  := Nat0.Law.bitwise.xor.associativity.

Example types_number_all_delivers_nat0_bitwise_xor_irreflexivity
  : forall (n : Nat0), (n \xor n)%n0 = 0%n0
  := Nat0.Law.bitwise.xor.irreflexivity.

Example types_number_all_delivers_nat0_bitwise_xor_inverse
  : forall (n : Nat0), (n \xor n = 0)%n0 /\ (n \xor n = 0)%n0
  := Nat0.Law.bitwise.xor.inverse.

Example types_number_all_delivers_nat0_fast_conversion_and
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.convert.into.nat0 (m \and n)%nat0_fast
      = (Nat0.Fast.convert.into.nat0 m \and Nat0.Fast.convert.into.nat0 n)%n0
  := Nat0.Fast.Law.conversion.and.

Example types_number_all_delivers_nat0_fast_conversion_or
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.convert.into.nat0 (m \or n)%nat0_fast
      = (Nat0.Fast.convert.into.nat0 m \or Nat0.Fast.convert.into.nat0 n)%n0
  := Nat0.Fast.Law.conversion.or.

Example types_number_all_delivers_nat0_fast_conversion_xor
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.convert.into.nat0 (m \xor n)%nat0_fast
      = (Nat0.Fast.convert.into.nat0 m \xor Nat0.Fast.convert.into.nat0 n)%n0
  := Nat0.Fast.Law.conversion.xor.

Example types_number_all_delivers_nat0_fast_conversion_bit
  : forall (n : Nat0.Fast) (i : Nat0.Fast),
      Nat0.Fast.test.bit n i
      = Nat0.test.bit (Nat0.Fast.convert.into.nat0 n) (Nat0.Fast.convert.into.nat0 i)
  := Nat0.Fast.Law.conversion.bit.

Example types_number_all_delivers_nat0_fast_conversion_reflexive_order
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m <= n)%nat0_fast <-> (Nat0.Fast.convert.into.nat0 m <= Nat0.Fast.convert.into.nat0 n)%n0
  := Nat0.Fast.Law.conversion.reflexive.order.

Example types_number_all_delivers_nat0_fast_conversion_primality
  : forall (n : Nat0.Fast),
      Nat0.Fast.test.prime n = Nat0.test.prime (Nat0.Fast.convert.into.nat0 n)
  := Nat0.Fast.Law.conversion.primality.

Example types_number_all_delivers_nat0_fast_conversion_primality_reflection
  : forall (n : Nat0),
      Nat0.Fast.test.prime (Nat0.Fast.convert.from.nat0 n) = true <-> Nat0.Prime n
  := Nat0.Fast.Law.conversion.primality.reflection.

Example types_number_all_delivers_nat0_fast_conversion_comparison_equality
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m == n)
      = ((Nat0.Fast.convert.into.nat0 m) == (Nat0.Fast.convert.into.nat0 n))
  := Nat0.Fast.Law.conversion.comparison.equality.

Example types_number_all_delivers_nat0_fast_conversion_comparison_strict
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m \precedes n)
      = ((Nat0.Fast.convert.into.nat0 m) \precedes (Nat0.Fast.convert.into.nat0 n))
  := Nat0.Fast.Law.conversion.comparison.strict.

Example types_number_all_delivers_nat0_fast_conversion_minimum
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.convert.into.nat0 (\min m n)
      = \min (Nat0.Fast.convert.into.nat0 m) (Nat0.Fast.convert.into.nat0 n)
  := Ordered.Law.minimum.embedding Nat0.Fast.convert.into.nat0 Nat0.Fast.Law.conversion.order.

Example types_number_all_delivers_nat0_fast_conversion_maximum
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.convert.into.nat0 (\max m n)
      = \max (Nat0.Fast.convert.into.nat0 m) (Nat0.Fast.convert.into.nat0 n)
  := Ordered.Law.maximum.embedding Nat0.Fast.convert.into.nat0 Nat0.Fast.Law.conversion.order.

Example types_number_all_computes_nat0_fast_test_prime
  : Nat0.Fast.test.prime 0%nat0_fast_decimal = false
    /\ Nat0.Fast.test.prime 1%nat0_fast_decimal = false
    /\ Nat0.Fast.test.prime 91%nat0_fast_decimal = false
    /\ Nat0.Fast.test.prime 97%nat0_fast_decimal = true
    /\ Nat0.Fast.test.prime 65537%nat0_fast_decimal = true
    /\ Nat0.Fast.test.prime 4294967297%nat0_fast_decimal = false
  := (Identity.reflexivity _) \conj
    ((Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj
          ((Identity.reflexivity _) \conj (Identity.reflexivity _))))).

Example types_number_all_delivers_nat_fast_conversion_squaring
  : forall (b : Nat.Fast),
      Nat.Fast.convert.into.nat (Nat.Fast.square b) = Nat.square (Nat.Fast.convert.into.nat b)
  := Nat.Fast.Law.conversion.squaring.

Example types_number_all_delivers_nat_fast_conversion_appending
  : forall (bit : Bool) (b : Nat.Fast),
      Nat.Fast.convert.into.nat (Nat.Fast.append.bit bit b)
      = Nat.append.bit bit (Nat.Fast.convert.into.nat b)
  := Nat.Fast.Law.conversion.appending.

Example types_number_all_delivers_nat_fast_conversion_reflexive_order
  : forall (a : Nat.Fast) (b : Nat.Fast),
      (a <= b)%nat_fast <-> (Nat.Fast.convert.into.nat a <= Nat.Fast.convert.into.nat b)%n
  := Nat.Fast.Law.conversion.reflexive.order.

Example types_number_all_computes_nat0_fast_coprime
  : Nat0.Fast.coprime 4%nat0_fast_decimal 9%nat0_fast_decimal = true
    /\ Nat0.Fast.coprime 4%nat0_fast_decimal 6%nat0_fast_decimal = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_nat0_fast_conversion_coprime
  : forall (a : Nat0.Fast) (b : Nat0.Fast),
      Nat0.Fast.coprime a b
      = Nat0.coprime (Nat0.Fast.convert.into.nat0 a) (Nat0.Fast.convert.into.nat0 b)
  := Nat0.Fast.Law.conversion.coprime.

Example types_number_all_delivers_rational_fast
  : forall (n : Bin.Signed) (d : Nat.Fast),
      Assert (Nat0.Fast.coprime (Bin.Signed.abs n) (Nat0.Fast.Positive d)) -> Rational.Fast
  := Rational.Fast.introduction.

Example types_number_all_computes_rational_fast_make
  : Rational.Fast.numerator
      (Rational.Fast.make (Bin.Signed.Positive 4%nat_fast_decimal) 6%nat_fast_decimal)
    = Bin.Signed.Positive 2%nat_fast_decimal
    /\ Rational.Fast.denominator
        (Rational.Fast.make (Bin.Signed.Positive 4%nat_fast_decimal) 6%nat_fast_decimal)
        = 3%nat_fast_decimal
    /\ Rational.Fast.numerator
        (Rational.Fast.make (Bin.Signed.Negative 4%nat_fast_decimal) 6%nat_fast_decimal)
        = Bin.Signed.Negative 2%nat_fast_decimal
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_computes_rational_fast_make_zero
  : Rational.Fast.make Bin.Signed.Zero 5%nat_fast_decimal = Rational.Fast.Zero
  := Identity.reflexivity _.

Example types_number_all_computes_rational_fast_constants
  : Rational.Fast.numerator Rational.Fast.Zero = Bin.Signed.Zero
    /\ Rational.Fast.denominator Rational.Fast.Zero = Nat.Fast.Unity
    /\ Rational.Fast.numerator Rational.Fast.One = Bin.Signed.Positive Nat.Fast.Unity
    /\ Rational.Fast.denominator Rational.Fast.One = Nat.Fast.Unity
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_computes_rational_fast_convert_into_bin_signed
  : Rational.Fast.convert.into.bin.signed
      (Rational.Fast.make (Bin.Signed.Positive 6%nat_fast_decimal) 3%nat_fast_decimal)
    = Some (Bin.Signed.Positive 2%nat_fast_decimal)
    /\ Rational.Fast.convert.into.bin.signed
        (Rational.Fast.make (Bin.Signed.Positive 1%nat_fast_decimal) 2%nat_fast_decimal)
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_rational_fast_convert_from_bin_signed
  : Rational.Fast.numerator
      (Rational.Fast.convert.from.bin.signed (Bin.Signed.Negative 5%nat_fast_decimal))
    = Bin.Signed.Negative 5%nat_fast_decimal
    /\ Rational.Fast.denominator
        (Rational.Fast.convert.from.bin.signed (Bin.Signed.Negative 5%nat_fast_decimal))
        = Nat.Fast.Unity
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_rational_fast_convert_into_rational
  : Rational.numerator
      (Rational.Fast.convert.into.rational
        (Rational.Fast.make (Bin.Signed.Negative 4%nat_fast_decimal) 6%nat_fast_decimal))
    = (-2)%z
    /\ Rational.denominator
        (Rational.Fast.convert.into.rational
          (Rational.Fast.make (Bin.Signed.Negative 4%nat_fast_decimal) 6%nat_fast_decimal))
        = 3%n
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_rational_fast_making_irreducibility
  : forall (n : Bin.Signed) (d : Nat.Fast) (g : Nat.Fast) (d' : Nat.Fast),
      Nat0.Fast.gcd (Bin.Signed.abs n) (Nat0.Fast.Positive d) = Nat0.Fast.Positive g ->
      (Nat0.Fast.Positive d /. g)%nat0_fast = Nat0.Fast.Positive d' ->
      Assert (Nat0.Fast.coprime (Bin.Signed.abs (n /. g)%b) (Nat0.Fast.Positive d'))
  := Rational.Fast.Law.making.irreducibility.

Example types_number_all_delivers_rational_fast_conversion_numerator
  : forall (x : Rational.Fast),
      Bin.Signed.convert.into.integer (Rational.Fast.numerator x)
      = Rational.numerator (Rational.Fast.convert.into.rational x)
  := Rational.Fast.Law.conversion.numerator.

Example types_number_all_delivers_rational_fast_conversion_denominator
  : forall (x : Rational.Fast),
      Nat.Fast.convert.into.nat (Rational.Fast.denominator x)
      = Rational.denominator (Rational.Fast.convert.into.rational x)
  := Rational.Fast.Law.conversion.denominator.

Example types_number_all_delivers_rational_fast_conversion_injectivity
  : forall (x : Rational.Fast) (y : Rational.Fast),
      Rational.Fast.convert.into.rational x = Rational.Fast.convert.into.rational y -> x = y
  := @Rational.Fast.Law.conversion.injectivity.

Example types_number_all_delivers_rational_fast_conversion_making
  : forall (n : Bin.Signed) (d : Nat.Fast),
      Rational.Fast.convert.into.rational (Rational.Fast.make n d)
      = Rational.make (Bin.Signed.convert.into.integer n) (Nat.Fast.convert.into.nat d)
  := Rational.Fast.Law.conversion.making.

Example types_number_all_delivers_rational_fast_conversion_embedding
  : forall (n : Bin.Signed),
      Rational.Fast.convert.into.rational (Rational.Fast.convert.from.bin.signed n)
      = Rational.convert.from.integer (Bin.Signed.convert.into.integer n)
  := Rational.Fast.Law.conversion.embedding.

Example types_number_all_delivers_rational_fast_conversion_zero
  : Rational.Fast.convert.into.rational Rational.Fast.Zero = Rational.Zero
  := Rational.Fast.Law.conversion.zero.

Example types_number_all_delivers_rational_fast_conversion_one
  : Rational.Fast.convert.into.rational Rational.Fast.One = Rational.One
  := Rational.Fast.Law.conversion.one.

Example types_number_all_rational_fast_half
  : Rational.Fast
  := Rational.Fast.make (Bin.Signed.Positive 1%nat_fast_decimal) 2%nat_fast_decimal.

Example types_number_all_rational_fast_third
  : Rational.Fast
  := Rational.Fast.make (Bin.Signed.Positive 1%nat_fast_decimal) 3%nat_fast_decimal.

Example types_number_all_computes_rational_fast_addition
  : Rational.Fast.numerator
      (types_number_all_rational_fast_half + types_number_all_rational_fast_third)%q_fast
    = Bin.Signed.Positive 5%nat_fast_decimal
    /\ Rational.Fast.denominator
        (types_number_all_rational_fast_half + types_number_all_rational_fast_third)%q_fast
        = 6%nat_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_rational_fast_subtraction
  : Rational.Fast.numerator
      (types_number_all_rational_fast_half - types_number_all_rational_fast_third)%q_fast
    = Bin.Signed.Positive 1%nat_fast_decimal
    /\ Rational.Fast.denominator
        (types_number_all_rational_fast_half - types_number_all_rational_fast_third)%q_fast
        = 6%nat_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_rational_fast_multiplication
  : Rational.Fast.numerator
      (Rational.Fast.make (Bin.Signed.Positive 2%nat_fast_decimal) 3%nat_fast_decimal
        * Rational.Fast.make (Bin.Signed.Positive 3%nat_fast_decimal) 4%nat_fast_decimal)%q_fast
    = Bin.Signed.Positive 1%nat_fast_decimal
    /\ Rational.Fast.denominator
        (Rational.Fast.make (Bin.Signed.Positive 2%nat_fast_decimal) 3%nat_fast_decimal
          * Rational.Fast.make (Bin.Signed.Positive 3%nat_fast_decimal) 4%nat_fast_decimal)%q_fast
        = 2%nat_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_rational_fast_negation
  : Rational.Fast.numerator (- types_number_all_rational_fast_half)%q_fast
    = Bin.Signed.Negative 1%nat_fast_decimal
    /\ Rational.Fast.denominator (- types_number_all_rational_fast_half)%q_fast
        = 2%nat_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_rational_fast_inverse
  : Option.map Rational.Fast.numerator
      (Rational.Fast.inverse
        (Rational.Fast.make (Bin.Signed.Negative 2%nat_fast_decimal) 3%nat_fast_decimal))
    = Some (Bin.Signed.Negative 3%nat_fast_decimal)
    /\ Option.map Rational.Fast.denominator
        (Rational.Fast.inverse
          (Rational.Fast.make (Bin.Signed.Negative 2%nat_fast_decimal) 3%nat_fast_decimal))
        = Some 2%nat_fast_decimal
    /\ Rational.Fast.inverse Rational.Fast.Zero = None
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_computes_rational_fast_comparison
  : (types_number_all_rational_fast_third <=> types_number_all_rational_fast_half)
    = Comparison.Less
    /\ (types_number_all_rational_fast_half <=>
        (Rational.Fast.make (Bin.Signed.Positive 2%nat_fast_decimal) 4%nat_fast_decimal))
        = Comparison.Equal
    /\ (types_number_all_rational_fast_third \precedes types_number_all_rational_fast_half)
        = true
    /\ Rational.Fast.denominator
        (\max types_number_all_rational_fast_third types_number_all_rational_fast_half)
        = 2%nat_fast_decimal
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_delivers_rational_fast_conversion_negation
  : forall (x : Rational.Fast),
      Rational.Fast.convert.into.rational (- x)%q_fast
      = Rational.negate (Rational.Fast.convert.into.rational x)
  := Rational.Fast.Law.conversion.negation.

Example types_number_all_delivers_rational_fast_conversion_addition
  : forall (x : Rational.Fast) (y : Rational.Fast),
      Rational.Fast.convert.into.rational (x + y)%q_fast
      = Rational.add (Rational.Fast.convert.into.rational x) (Rational.Fast.convert.into.rational y)
  := Rational.Fast.Law.conversion.addition.

Example types_number_all_delivers_rational_fast_conversion_subtraction
  : forall (x : Rational.Fast) (y : Rational.Fast),
      Rational.Fast.convert.into.rational (x - y)%q_fast
      = Rational.sub (Rational.Fast.convert.into.rational x) (Rational.Fast.convert.into.rational y)
  := Rational.Fast.Law.conversion.subtraction.

Example types_number_all_delivers_rational_fast_conversion_multiplication
  : forall (x : Rational.Fast) (y : Rational.Fast),
      Rational.Fast.convert.into.rational (x * y)%q_fast
      = Rational.mul (Rational.Fast.convert.into.rational x) (Rational.Fast.convert.into.rational y)
  := Rational.Fast.Law.conversion.multiplication.

Example types_number_all_delivers_rational_fast_conversion_inverse
  : forall (x : Rational.Fast),
      Option.map Rational.Fast.convert.into.rational (Rational.Fast.inverse x)
      = Rational.inverse (Rational.Fast.convert.into.rational x)
  := Rational.Fast.Law.conversion.inverse.

Example types_number_all_delivers_rational_fast_conversion_comparison_strict
  : forall (x : Rational.Fast) (y : Rational.Fast),
      (x \precedes y)
      = ((Rational.Fast.convert.into.rational x) \precedes (Rational.Fast.convert.into.rational y))
  := Rational.Fast.Law.conversion.comparison.strict.

Example types_number_all_delivers_rational_fast_conversion_comparison_equality
  : forall (x : Rational.Fast) (y : Rational.Fast),
      (x == y)
      = ((Rational.Fast.convert.into.rational x) == (Rational.Fast.convert.into.rational y))
  := Rational.Fast.Law.conversion.comparison.equality.

Example types_number_all_delivers_rational_fast_conversion_minimum
  : forall (x : Rational.Fast) (y : Rational.Fast),
      Rational.Fast.convert.into.rational (\min x y)
      = \min (Rational.Fast.convert.into.rational x) (Rational.Fast.convert.into.rational y)
  := Ordered.Law.minimum.embedding Rational.Fast.convert.into.rational
      Rational.Fast.Law.conversion.order.

Example types_number_all_delivers_rational_fast_conversion_maximum
  : forall (x : Rational.Fast) (y : Rational.Fast),
      Rational.Fast.convert.into.rational (\max x y)
      = \max (Rational.Fast.convert.into.rational x) (Rational.Fast.convert.into.rational y)
  := Ordered.Law.maximum.embedding Rational.Fast.convert.into.rational
      Rational.Fast.Law.conversion.order.

Example types_number_all_delivers_rational_fast_conversion_order
  : forall (x : Rational.Fast) (y : Rational.Fast),
      (x < y)%q_fast
      <-> Rational.LessThan
            (Rational.Fast.convert.into.rational x) (Rational.Fast.convert.into.rational y)
  := Rational.Fast.Law.conversion.order.

Example types_number_all_delivers_rational_fast_conversion_reflexive_order
  : forall (x : Rational.Fast) (y : Rational.Fast),
      (x <= y)%q_fast
      <-> Rational.LessThanOrEqualTo
            (Rational.Fast.convert.into.rational x) (Rational.Fast.convert.into.rational y)
  := Rational.Fast.Law.conversion.reflexive.order.

Example types_number_all_delivers_rational_fast_addition_associativity
  : forall (x : Rational.Fast) (y : Rational.Fast) (z : Rational.Fast),
      ((x + y) + z = x + (y + z))%q_fast
  := Rational.Fast.Law.addition.associativity.

Example types_number_all_delivers_rational_fast_addition_commutativity
  : forall (x : Rational.Fast) (y : Rational.Fast), (x + y = y + x)%q_fast
  := Rational.Fast.Law.addition.commutativity.

Example types_number_all_delivers_rational_fast_addition_identity
  : forall (x : Rational.Fast),
      (Rational.Fast.Zero + x = x)%q_fast /\ (x + Rational.Fast.Zero = x)%q_fast
  := Rational.Fast.Law.addition.identity.

Example types_number_all_delivers_rational_fast_addition_inverse
  : forall (x : Rational.Fast),
      ((- x) + x = Rational.Fast.Zero)%q_fast /\ (x + (- x) = Rational.Fast.Zero)%q_fast
  := Rational.Fast.Law.addition.inverse.

Example types_number_all_delivers_rational_fast_multiplication_associativity
  : forall (x : Rational.Fast) (y : Rational.Fast) (z : Rational.Fast),
      ((x * y) * z = x * (y * z))%q_fast
  := Rational.Fast.Law.multiplication.associativity.

Example types_number_all_delivers_rational_fast_multiplication_commutativity
  : forall (x : Rational.Fast) (y : Rational.Fast), (x * y = y * x)%q_fast
  := Rational.Fast.Law.multiplication.commutativity.

Example types_number_all_delivers_rational_fast_multiplication_identity
  : forall (x : Rational.Fast),
      (Rational.Fast.One * x = x)%q_fast /\ (x * Rational.Fast.One = x)%q_fast
  := Rational.Fast.Law.multiplication.identity.

Example types_number_all_delivers_rational_fast_multiplication_distributivity_over_addition
  : forall (x : Rational.Fast) (y : Rational.Fast) (z : Rational.Fast),
      (x * (y + z) = (x * y) + (x * z))%q_fast /\ ((y + z) * x = (y * x) + (z * x))%q_fast
  := Rational.Fast.Law.multiplication.distributivity.over.addition.

Example types_number_all_delivers_rational_fast_order_strict_transitivity
  : forall (x : Rational.Fast) (y : Rational.Fast) (z : Rational.Fast),
      (x < y)%q_fast -> (y < z)%q_fast -> (x < z)%q_fast
  := Rational.Fast.Law.order.strict.transitivity.

Example types_number_all_delivers_rational_fast_order_strict_reflection
  : forall (x : Rational.Fast) (y : Rational.Fast), (x \precedes y) = true <-> (x < y)%q_fast
  := Rational.Fast.Law.order.strict.reflection.

Example types_number_all_delivers_rational_fast_equality_reflection
  : forall (x : Rational.Fast) (y : Rational.Fast), (x == y) = true <-> x = y
  := Rational.Fast.Law.equality.reflection.

Example types_number_all_computes_rational_fast_literal
  : 1.5%q_fast
    = Rational.Fast.make (Bin.Signed.Positive 3%nat_fast_decimal) 2%nat_fast_decimal
    /\ (-0.25)%q_fast
        = Rational.Fast.make (Bin.Signed.Negative 1%nat_fast_decimal) 4%nat_fast_decimal
    /\ 15e-1%q_fast = 1.5%q_fast
    /\ 7%q_fast = Rational.Fast.convert.from.bin.signed (Bin.Signed.Positive 7%nat_fast_decimal)
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example types_number_all_computes_rational_fast_convert_from_scientific
  : Rational.Fast.convert.from.scientific 1111%b (-1)%b = 1.5%q_fast
    /\ Rational.Fast.convert.from.scientific 101%b 10%b = 500%q_fast
    /\ Rational.Fast.convert.from.scientific 111%b 0%b = 7%q_fast
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_computes_rational_fast_literal_arithmetic
  : (0.5 + 0.25)%q_fast = 0.75%q_fast
    /\ (0.1 * 0.1)%q_fast = 0.01%q_fast
    /\ (1 - 2.5)%q_fast = (-1.5)%q_fast
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example types_number_all_computes_rational_fast_convert_into_numeral
  : Rational.Fast.convert.into.numeral 0.05%q_fast
    = Some
        (Literal.Fractional.DEC
          (Literal.DEC.Fractional.Point
            (Literal.DEC.Signed.Positive (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End))
            (Literal.DEC.Unsigned.Zero (Literal.DEC.Unsigned.Five Literal.DEC.Unsigned.End))))
    /\ Rational.Fast.convert.into.numeral
        (Rational.Fast.make (Bin.Signed.Positive 1%nat_fast_decimal) 3%nat_fast_decimal)
        = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_nat_exponentiation_order_extensivity
  : forall (m : Nat) (n : Nat), (m <= m ^ n)%n
  := Nat.Law.exponentiation.order.extensivity.

Example types_number_all_delivers_nat_fast_length
  : Nat.Fast -> Nat.Fast
  := Nat.Fast.length.

Example types_number_all_computes_nat_fast_length
  : Nat.Fast.length 1%nat_fast = 1%nat_fast /\ Nat.Fast.length 1011%nat_fast = 100%nat_fast
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_nat_fast_length_boundedness
  : forall (b : Nat.Fast),
      (b < 10 ^ Nat.Fast.length b)%nat_fast /\ (10 ^ Nat.Fast.length b <= (b :: 0))%nat_fast
  := Nat.Fast.Law.length.boundedness.

Example types_number_all_delivers_nat0_positive_order_positivity
  : forall (n : Nat), (0 < Nat0.Positive n)%n0
  := Nat0.Law.positive.order.positivity.

Example types_number_all_delivers_nat0_multiplication_interchange
  : forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0), ((a * b) * (c * d) = (a * c) * (b * d))%n0
  := Nat0.Law.multiplication.interchange.

Example types_number_all_delivers_nat0_multiplication_left_commutativity
  : forall (a : Nat0) (b : Nat0) (c : Nat0), (a * (b * c) = b * (a * c))%n0
  := Nat0.Law.multiplication.left.commutativity.

Example types_number_all_delivers_nat0_multiplication_left_cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0), (0 < k)%n0 -> (k * m = k * n)%n0 -> m = n
  := Nat0.Law.multiplication.left.cancellation.

Example types_number_all_delivers_nat0_multiplication_left_doubling
  : forall (n : Nat0), (2 * n = n + n)%n0
  := Nat0.Law.multiplication.left.doubling.

Example types_number_all_delivers_nat0_multiplication_right_doubling
  : forall (n : Nat0), (n * 2 = n + n)%n0
  := Nat0.Law.multiplication.right.doubling.

Example types_number_all_delivers_nat0_multiplication_left_order_strict_cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0), (k * m < k * n -> m < n)%n0
  := Nat0.Law.multiplication.left.order.strict.cancellation.

Example types_number_all_delivers_nat0_multiplication_left_order_cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0), (0 < k -> k * m <= k * n -> m <= n)%n0
  := Nat0.Law.multiplication.left.order.cancellation.

Example types_number_all_delivers_nat0_comparison_right_scaling
  : forall (a : Nat0) (b : Nat0) (c : Nat),
      ((a * Nat0.Positive c)%n0 <=> (b * Nat0.Positive c)%n0) = (a <=> b)
  := Nat0.Law.comparison.right.scaling.

Example types_number_all_delivers_nat0_fast_root_square_step
  : Product Nat0.Fast Nat0.Fast -> Nat0.Fast -> Product Nat0.Fast Nat0.Fast
  := Nat0.Fast.root.square.step.

Example types_number_all_delivers_nat0_fast_root_square_nat_fast
  : Nat.Fast -> Product Nat0.Fast Nat0.Fast
  := Nat0.Fast.root.square.nat.fast.

Example types_number_all_delivers_nat0_fast_root_square
  : Nat0.Fast -> Product Nat0.Fast Nat0.Fast
  := Nat0.Fast.root.square.

Example types_number_all_computes_nat0_fast_root_square
  : Nat0.Fast.root.square 0%nat0_fast = (0%nat0_fast \product 0%nat0_fast)
    /\ Nat0.Fast.root.square 1010%nat0_fast = (11%nat0_fast \product 1%nat0_fast)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_nat0_fast_radication_square_step
  : forall (q : Nat0.Fast) (rho : Nat0.Fast) (n : Nat0.Fast) (b : Nat0.Fast) (q' : Nat0.Fast)
      (rho' : Nat0.Fast),
      (q * q + rho = n)%nat0_fast
      -> (rho <= q + q)%nat0_fast
      -> (b <= 11)%nat0_fast
      -> Nat0.Fast.root.square.step (q \product rho) b = (q' \product rho')
      -> (q' * q' + rho' = 100 * n + b)%nat0_fast /\ (rho' <= q' + q')%nat0_fast
  := Nat0.Fast.Law.radication.square.step.

Example types_number_all_delivers_nat0_fast_radication_square_nat_fast_specification
  : forall (n : Nat.Fast) (q : Nat0.Fast) (rho : Nat0.Fast),
      Nat0.Fast.root.square.nat.fast n = (q \product rho)
      -> (q * q + rho = (n : Nat0.Fast))%nat0_fast /\ (rho <= q + q)%nat0_fast
  := Nat0.Fast.Law.radication.square.nat.fast.specification.

Example types_number_all_delivers_nat0_fast_radication_square_characterization
  : forall (n : Nat0.Fast) (q : Nat0.Fast) (rho : Nat0.Fast) (u : Nat0.Fast),
      Nat0.Fast.root.square n = (q \product rho) -> (u * u <= n <-> u <= q)%nat0_fast
  := Nat0.Fast.Law.radication.square.characterization.

Example types_number_all_delivers_integer_subtraction_anticommutativity
  : forall (x : Integer) (y : Integer), Integer.negate (x - y)%z = (y - x)%z
  := Integer.Law.subtraction.anticommutativity.

Example types_number_all_delivers_integer_order_subtraction_nonnegativity
  : forall (x : Integer) (y : Integer), (x <= y <-> 0 <= y - x)%z
  := Integer.Law.order.subtraction.nonnegativity.

Example types_number_all_delivers_integer_comparison_right_translation
  : forall (x : Integer) (y : Integer) (z : Integer),
      ((x + z)%z <=> (y + z)%z) = (x <=> y)
  := Integer.Law.comparison.right.translation.

Example types_number_all_delivers_rational_abs
  : Rational -> Rational
  := Rational.abs.

Example types_number_all_computes_rational_abs
  : Rational.numerator (Rational.abs (Rational.make (-3)%z 4%n)) = 3%z
    /\ Rational.numerator (Rational.abs (Rational.make 3%z 4%n)) = 3%z
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_delivers_rational_subtraction_anticommutativity
  : forall (a : Rational) (b : Rational), Rational.negate (b - a)%q = (a - b)%q
  := Rational.Law.subtraction.anticommutativity.

Example types_number_all_delivers_rational_order_negation_strict_reversal
  : forall (x : Rational) (y : Rational), (x < y -> - y < - x)%q
  := Rational.Law.order.negation.strict.reversal.

Example types_number_all_delivers_rational_order_subtraction_left_monotonicity
  : forall (x : Rational) (y : Rational) (z : Rational), (x < y -> x - z < y - z)%q
  := Rational.Law.order.subtraction.left.monotonicity.

Example types_number_all_delivers_rational_order_subtraction_right_antitonicity
  : forall (x : Rational) (y : Rational) (z : Rational), (x < y -> z - y < z - x)%q
  := Rational.Law.order.subtraction.right.antitonicity.

Example types_number_all_delivers_rational_order_subtraction_positivity
  : forall (a : Rational) (b : Rational), (a < b <-> Rational.Zero < b - a)%q
  := Rational.Law.order.subtraction.positivity.

Example types_number_all_delivers_rational_magnitude_identity
  : forall (c : Rational), (Rational.Zero <= c)%q -> Rational.abs c = c
  := Rational.Law.magnitude.identity.

Example types_number_all_delivers_rational_magnitude_nonnegativity
  : forall (w : Rational), (Rational.Zero <= Rational.abs w)%q
  := Rational.Law.magnitude.nonnegativity.

Example types_number_all_delivers_rational_negation_magnitude
  : forall (w : Rational), Rational.abs (Rational.negate w) = Rational.abs w
  := Rational.Law.negation.magnitude.

Example types_number_all_delivers_nat0_fast_remainder_boundedness
  : forall (n : Nat0.Fast) (d : Nat.Fast), (n %. d < Nat0.Fast.Positive d)%nat0_fast
  := Nat0.Fast.Law.division.remainder.boundedness.

Example types_number_all_delivers_nat0_bitwise_and_remainder
  : forall (k : Nat) (m : Nat0) (n : Nat0),
      (m + Nat0.Positive Nat.One = Nat0.Positive (Nat.power (Nat.Successor Nat.One) k))%n0
      -> (n \and m)%n0 = Nat0.modulo n (Nat.power (Nat.Successor Nat.One) k)
  := Nat0.Law.bitwise.and.remainder.

Example types_number_all_delivers_nat0_fast_bitwise_and_remainder
  : forall (k : Nat.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
      (m + Nat0.Fast.Positive Nat.Fast.Unity
        = Nat0.Fast.Positive (Nat.Fast.power 10%nat_fast k))%nat0_fast
      -> (n \and m = n %. Nat.Fast.power 10%nat_fast k)%nat0_fast
  := Nat0.Fast.Law.bitwise.and.remainder.

Example types_number_all_delivers_nat0_bitwise_and_folding
  : forall (k : Nat) (d : Nat) (n : Nat0),
      (Nat0.Positive d + Nat0.Positive Nat.One
        = Nat0.Positive (Nat.power (Nat.Successor Nat.One) k))%n0
      -> Nat0.modulo n d
         = Nat0.modulo ((n \and Nat0.Positive d) + Nat0.shift.right n (Nat0.Positive k))%n0 d
  := Nat0.Law.bitwise.and.folding.

Example types_number_all_delivers_nat0_fast_bitwise_and_folding
  : forall (k : Nat.Fast) (d : Nat.Fast) (n : Nat0.Fast),
      (Nat0.Fast.Positive d + Nat0.Fast.Positive Nat.Fast.Unity
       = Nat0.Fast.Positive (Nat.Fast.power 10%nat_fast k))%nat0_fast
      -> (n %. d
          = ((n \and Nat0.Fast.Positive d) + Nat0.Fast.shift.right n (Nat0.Fast.Positive k)) %.
            d)%nat0_fast
  := Nat0.Fast.Law.bitwise.and.folding.

Example types_number_all_computes_nat0_fast_and
  : (110 \and 11)%nat0_fast = 10%nat0_fast
  := Identity.reflexivity _.

Example types_number_all_computes_nat_arithmetic
  : (7 + 3)%n = 10%n
    /\ (7 - 3)%n = Some 4%n
    /\ (3 - 7)%n = None
    /\ (7 * 3)%n = 21%n
    /\ (2 ^ 10)%n = 1024%n
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_nat0_arithmetic
  : (7 + 3)%n0 = 10%n0
    /\ (7 - 3)%n0 = Some 4%n0
    /\ (3 - 7)%n0 = None
    /\ (7 * 3)%n0 = 21%n0
    /\ (7 /. 3%n)%n0 = 2%n0
    /\ (7 %. 3%n)%n0 = 1%n0
    /\ (2 ^ 10)%n0 = 1024%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_number_all_computes_integer_arithmetic
  : (7 + (-3))%z = 4%z
    /\ (3 - 7)%z = (-4)%z
    /\ ((-7) * 3)%z = (-21)%z
    /\ ((-7) /. 3%n)%z = (-2)%z
    /\ ((-7) %. 3%n)%z = (-1)%z
    /\ (- 5)%z = (-5)%z
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_rational_arithmetic
  : (1 + 2)%q = 3%q
    /\ (1 - 2)%q = (-1)%q
    /\ (2 * 3)%q = 6%q
    /\ (- 2)%q = (-2)%q
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_number_all_computes_nat_fast_arithmetic
  : (7 + 3)%nat_fast_decimal = 10%nat_fast_decimal
    /\ (7 - 3)%nat_fast_decimal = Some 4%nat_fast_decimal
    /\ (3 - 7)%nat_fast_decimal = None
    /\ (7 * 3)%nat_fast_decimal = 21%nat_fast_decimal
    /\ (2 ^ 10)%nat_fast_decimal = 1024%nat_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_nat0_fast_arithmetic
  : (7 + 3)%nat0_fast_decimal = 10%nat0_fast_decimal
    /\ (7 - 3)%nat0_fast_decimal = Some 4%nat0_fast_decimal
    /\ (3 - 7)%nat0_fast_decimal = None
    /\ (7 * 3)%nat0_fast_decimal = 21%nat0_fast_decimal
    /\ (7 /. 3%nat_fast_decimal)%nat0_fast_decimal = 2%nat0_fast_decimal
    /\ (7 %. 3%nat_fast_decimal)%nat0_fast_decimal = 1%nat0_fast_decimal
    /\ (2 ^ 10)%nat0_fast_decimal = 1024%nat0_fast_decimal
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).

Example types_number_all_computes_bin_signed_arithmetic
  : (101 + 11)%b = 1000%b
    /\ (11 - 101)%b = (-10)%b
    /\ (11 * 11)%b = 1001%b
    /\ ((-111) /. 10%nat_fast)%b = (-11)%b
    /\ ((-111) %. 10%nat_fast)%b = (-1)%b
    /\ (- 101)%b = (-101)%b
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_number_all_computes_rational_fast_arithmetic
  : (0.5 + 0.25)%q_fast = 0.75%q_fast
    /\ (0.5 - 0.75)%q_fast = (-0.25)%q_fast
    /\ (0.5 * 0.5)%q_fast = 0.25%q_fast
    /\ (- 0.5)%q_fast = (-0.5)%q_fast
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _).
