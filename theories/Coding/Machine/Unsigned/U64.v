(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Modular.
From Principia Require Import Coding.Machine.Unsigned.
From Principia Require Import Coding.Machine.Word.W64.
From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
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

Import Nat.Fast.Bits.

#[local]
Unset Elimination Schemes.

(* An unsigned integer of sixty-four bits: a [Word.W64] read as a number from 0
 * to 18446744073709551615 (2^64 \sub 1), its arithmetic wrapping modulo
 * 18446744073709551616 (2^64). In this file [1000000] is 64, written in binary
 * digits.
 *)

Module U64. (* U64 *)

(* Sixty-four bits as an [Unsigned.Width]: every field is that of [Word.W64].
 * [Unsigned.Model] gives the type, its operations and their laws from these.
 *)
Module Width <: Unsigned.Width. (* U64.Width *)

(* U64.Width.Bits *)
Definition Bits := Word.W64.
(* U64.Width.bits *)
Definition bits := 1000000%nat_fast.
(* U64.Width.modulus *)
Definition modulus := Word.W64.modulus.

Module represent. (* U64.Width.represent *)

Module nat0. (* U64.Width.represent.nat0 *)

(* U64.Width.represent.nat0.fast *)
Definition fast := Word.W64.represent.nat0.fast.

End nat0. (* U64.Width.represent.nat0 *)

End represent. (* U64.Width.represent *)

Module interpret. (* U64.Width.interpret *)

Module nat0. (* U64.Width.interpret.nat0 *)

(* U64.Width.interpret.nat0.fast *)
Definition fast := Word.W64.interpret.nat0.fast.

End nat0. (* U64.Width.interpret.nat0 *)

End interpret. (* U64.Width.interpret *)

Module shift. (* U64.Width.shift *)

(* U64.Width.shift.left *)
Definition left := Word.W64.shift.left.
(* U64.Width.shift.right *)
Definition right := Word.W64.shift.right.

End shift. (* U64.Width.shift *)

Module Law. (* U64.Width.Law *)

Module modulus. (* U64.Width.Law.modulus *)

(* U64.Width.Law.modulus.specification *)
Theorem specification
  : (modulus \into \Nat0.Fast) = Nat0.Fast.shift.left 1%nat0_fast (bits \into \Nat0.Fast).
Proof.
  ipso Word.W64.Law.modulus.specification.
Qed.

End modulus. (* U64.Width.Law.modulus *)

Module representation. (* U64.Width.Law.representation *)

(* U64.Width.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W64.Law.representation.nat0.fast.boundedness.
Qed.

(* U64.Width.Law.representation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso Word.W64.Law.representation.nat0.fast.reduction.
Qed.

Module shifting. (* U64.Width.Law.representation.shifting *)

(* U64.Width.Law.representation.shifting.left *)
Theorem left
  : \forall (x : Bits) (k : \Nat0.Fast),
      (represent.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (represent.nat0.fast x) k \modulo modulus).
Proof.
  ipso Word.W64.Law.representation.nat0.fast.shifting.left.
Qed.

(* U64.Width.Law.representation.shifting.right *)
Theorem right
  : \forall (x : Bits) (k : \Nat0.Fast),
      represent.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (represent.nat0.fast x) k.
Proof.
  ipso Word.W64.Law.representation.nat0.fast.shifting.right.
Qed.

End shifting. (* U64.Width.Law.representation.shifting *)

End representation. (* U64.Width.Law.representation *)

Module interpretation. (* U64.Width.Law.interpretation *)

(* U64.Width.Law.interpretation.section *)
Theorem section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  ipso Word.W64.Law.interpretation.nat0.fast.section.
Qed.

End interpretation. (* U64.Width.Law.interpretation *)

End Law. (* U64.Width.Law *)

End Width. (* U64.Width *)

Include Unsigned.Model Width.

#[export]
Abbreviation U64 := T.

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_u64_scope.
#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_u64_scope.
#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_u64_scope.
#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_u64_scope.
#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_u64_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_u64_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_u64_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_u64_scope.


#[local]
Open Scope principia_u64_scope.

Module hash. (* U64.hash *)

(* [x] read into a hasher as the bits of its word, by [Word.W64.hash.absorb]. *)
(* U64.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> U64 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : U64) (s : S) .
  match x with
  | introduction w => Word.W64.hash.absorb w s
  end.

End hash. (* U64.hash *)

#[export]
Instance U64_comparable
  : Comparable U64 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := U64.Law.equality.reflection |}.

#[export]
Instance U64_hash
  : Hash U64 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance U64_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := U64.Law.order.strict.reflection
   ; Ordered.irreflexivity := U64.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @U64.Law.order.strict.transitivity
   ; Ordered.trichotomy    := U64.Law.order.strict.trichotomy |}.

End U64. (* U64 *)

#[export]
Abbreviation U64 := U64.T.

Export (notations) U64.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u64] or [0xFF%u64], and a closed one prints in decimal.
 *)
#[global]
Number Notation U64 U64.interpret.numeral U64.represent.numeral
  : principia_u64_scope.

#[global]
Bind Scope principia_u64_scope with U64.

#[export]
Existing Instance U64.Bits_into_t.
#[export]
Existing Instance U64.T_add.
#[export]
Existing Instance U64.T_div.
#[export]
Existing Instance U64.T_into_bin_signed.
#[export]
Existing Instance U64.T_into_bits.
#[export]
Existing Instance U64.T_into_nat0_fast.
#[export]
Existing Instance U64.T_modulo.
#[export]
Existing Instance U64.T_mul.
#[export]
Existing Instance U64.T_negate.
#[export]
Existing Instance U64.T_sub.
#[export]
Existing Instance U64.U64_comparable.
#[export]
Existing Instance U64.U64_hash.
#[export]
Existing Instance U64.U64_ordered.

#[export]
Instance U64_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive U64.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance U64_add_monoid
  : Monoid (\add) U64.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := U64.Law.addition.associativity |} |}
   ; Monoid.identity := U64.Law.addition.identity |}.

#[export]
Instance U64_mul_monoid
  : Monoid (\mul) U64.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := U64.Law.multiplication.associativity |} |}
   ; Monoid.identity := U64.Law.multiplication.identity |}.

#[export]
Instance U64_add_commutative
  : Commutative (A := U64) (\add) :=
  {| Commutative.commutativity := U64.Law.addition.commutativity |}.

#[export]
Instance U64_mul_commutative
  : Commutative (A := U64) (\mul) :=
  {| Commutative.commutativity := U64.Law.multiplication.commutativity |}.

#[export]
Instance U64_add_group
  : Group (\add) U64.Zero (\negate) :=
  {| Group.monoid := U64_add_monoid
   ; Group.inverse := U64.Law.addition.inverse |}.

#[export]
Instance U64_add_abelian_group
  : Group.Abelian (\add) U64.Zero (\negate) :=
  {| Group.Abelian.group := U64_add_group
   ; Group.Abelian.commutativity := U64_add_commutative |}.

#[export]
Instance U64_ring
  : Ring (\add) U64.Zero (\negate) (\mul) U64.One :=
  {| Ring.abelian_group := U64_add_abelian_group
   ; Ring.monoid := U64_mul_monoid
   ; Ring.distributivity
      := {| Distributive.distributivity := U64.Law.multiplication.distributivity.over.addition |}
        |}.
