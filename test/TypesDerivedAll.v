(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Types.Derived.All] by importing that umbrella and nothing else,
 * so anything it fails to re-export is a build failure here.
 *)
From Principia Require Import Types.Derived.All.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Or.

Example types_derived_all_computes_power_nat0
  : Power.nat0 Nat0.add 0%n0 3%n0 2%n0 = 6%n0
  := Identity.reflexivity _.

Example types_derived_all_delivers_power_specialization
  : forall (m : Nat0) (k : Nat0), Power.nat0 Nat0.mul (Nat0.Positive Nat.One) k m = Nat0.power m k
  := Power.Law.nat0.specialization.

Example types_derived_all_computes_support
  : Support.test 0%n0 5%n0 = true /\ Support.indicator 0%n0 1%n0 5%n0 = 1%n0
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_derived_all_delivers_support_homomorphism
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (N : Semi.Ring.Conical add zero mul one) (D : Semi.Ring.Integral add zero mul one)
      (C : Comparable A),
      ~ (one = zero) ->
      Semi.Ring.Homomorphism add zero mul one (\or) false (\and) true
        (@Support.test A C zero)
  := @Support.Law.testing.homomorphism.
