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
From Principia Require Import Coding.Machine.Word.W32.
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

(* An unsigned integer of thirty-two bits: a [Word.W32] read as a number from 0
 * to 4294967295 (2^32 \sub 1), its arithmetic wrapping modulo 4294967296 (2^32).
 * In this file [100000] is 32, written in binary digits.
 *)

Module U32. (* U32 *)

(* Thirty-two bits as an [Unsigned.Width]: every field is that of [Word.W32].
 * [Unsigned.Model] gives the type, its operations and their laws from these.
 *)
Module Width <: Unsigned.Width. (* U32.Width *)

(* U32.Width.Bits *)
Definition Bits := Word.W32.
(* U32.Width.bits *)
Definition bits := 100000%nat_fast.
(* U32.Width.modulus *)
Definition modulus := Word.W32.modulus.

Module represent. (* U32.Width.represent *)

Module nat0. (* U32.Width.represent.nat0 *)

(* U32.Width.represent.nat0.fast *)
Definition fast := Word.W32.represent.nat0.fast.

End nat0. (* U32.Width.represent.nat0 *)

End represent. (* U32.Width.represent *)

Module interpret. (* U32.Width.interpret *)

Module nat0. (* U32.Width.interpret.nat0 *)

(* U32.Width.interpret.nat0.fast *)
Definition fast := Word.W32.interpret.nat0.fast.

End nat0. (* U32.Width.interpret.nat0 *)

End interpret. (* U32.Width.interpret *)

Module shift. (* U32.Width.shift *)

(* U32.Width.shift.left *)
Definition left := Word.W32.shift.left.
(* U32.Width.shift.right *)
Definition right := Word.W32.shift.right.

End shift. (* U32.Width.shift *)

Module Law. (* U32.Width.Law *)

Module modulus. (* U32.Width.Law.modulus *)

(* U32.Width.Law.modulus.specification *)
Theorem specification
  : (modulus \into \Nat0.Fast) = Nat0.Fast.shift.left 1%nat0_fast (bits \into \Nat0.Fast).
Proof.
  ipso Word.W32.Law.modulus.specification.
Qed.

End modulus. (* U32.Width.Law.modulus *)

Module representation. (* U32.Width.Law.representation *)

(* U32.Width.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W32.Law.representation.nat0.fast.boundedness.
Qed.

(* U32.Width.Law.representation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso Word.W32.Law.representation.nat0.fast.reduction.
Qed.

Module shifting. (* U32.Width.Law.representation.shifting *)

(* U32.Width.Law.representation.shifting.left *)
Theorem left
  : \forall (x : Bits) (k : \Nat0.Fast),
      (represent.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (represent.nat0.fast x) k \modulo modulus).
Proof.
  ipso Word.W32.Law.representation.nat0.fast.shifting.left.
Qed.

(* U32.Width.Law.representation.shifting.right *)
Theorem right
  : \forall (x : Bits) (k : \Nat0.Fast),
      represent.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (represent.nat0.fast x) k.
Proof.
  ipso Word.W32.Law.representation.nat0.fast.shifting.right.
Qed.

End shifting. (* U32.Width.Law.representation.shifting *)

End representation. (* U32.Width.Law.representation *)

Module interpretation. (* U32.Width.Law.interpretation *)

(* U32.Width.Law.interpretation.section *)
Theorem section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  ipso Word.W32.Law.interpretation.nat0.fast.section.
Qed.

End interpretation. (* U32.Width.Law.interpretation *)

End Law. (* U32.Width.Law *)

End Width. (* U32.Width *)

Include Unsigned.Model Width.

#[export]
Abbreviation U32 := T.

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_u32_scope.
#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_u32_scope.
#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_u32_scope.
#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_u32_scope.
#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_u32_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_u32_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_u32_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_u32_scope.


#[local]
Open Scope principia_u32_scope.

Module hash. (* U32.hash *)

(* [x] read into a hasher as the bits of its word, by [Word.W32.hash.absorb]. *)
(* U32.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> U32 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : U32) (s : S) .
  match x with
  | introduction w => Word.W32.hash.absorb w s
  end.

End hash. (* U32.hash *)

#[export]
Instance U32_comparable
  : Comparable U32 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := U32.Law.equality.reflection |}.

#[export]
Instance U32_hash
  : Hash U32 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance U32_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := U32.Law.order.strict.reflection
   ; Ordered.irreflexivity := U32.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @U32.Law.order.strict.transitivity
   ; Ordered.trichotomy    := U32.Law.order.strict.trichotomy |}.

End U32. (* U32 *)

#[export]
Abbreviation U32 := U32.T.

Export (notations) U32.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u32] or [0xFF%u32], and a closed one prints in decimal.
 *)
#[global]
Number Notation U32 U32.interpret.numeral U32.represent.numeral
  : principia_u32_scope.

#[global]
Bind Scope principia_u32_scope with U32.

#[export]
Existing Instance U32.Bits_into_t.
#[export]
Existing Instance U32.T_add.
#[export]
Existing Instance U32.T_div.
#[export]
Existing Instance U32.T_into_bin_signed.
#[export]
Existing Instance U32.T_into_bits.
#[export]
Existing Instance U32.T_into_nat0_fast.
#[export]
Existing Instance U32.T_modulo.
#[export]
Existing Instance U32.T_mul.
#[export]
Existing Instance U32.T_negate.
#[export]
Existing Instance U32.T_sub.
#[export]
Existing Instance U32.U32_comparable.
#[export]
Existing Instance U32.U32_hash.
#[export]
Existing Instance U32.U32_ordered.

#[export]
Instance U32_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive U32.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance U32_add_monoid
  : Monoid (\add) U32.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := U32.Law.addition.associativity |} |}
   ; Monoid.identity := U32.Law.addition.identity |}.

#[export]
Instance U32_mul_monoid
  : Monoid (\mul) U32.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := U32.Law.multiplication.associativity |} |}
   ; Monoid.identity := U32.Law.multiplication.identity |}.

#[export]
Instance U32_add_commutative
  : Commutative (A := U32) (\add) :=
  {| Commutative.commutativity := U32.Law.addition.commutativity |}.

#[export]
Instance U32_mul_commutative
  : Commutative (A := U32) (\mul) :=
  {| Commutative.commutativity := U32.Law.multiplication.commutativity |}.

#[export]
Instance U32_add_group
  : Group (\add) U32.Zero (\negate) :=
  {| Group.monoid := U32_add_monoid
   ; Group.inverse := U32.Law.addition.inverse |}.

#[export]
Instance U32_add_abelian_group
  : Group.Abelian (\add) U32.Zero (\negate) :=
  {| Group.Abelian.group := U32_add_group
   ; Group.Abelian.commutativity := U32_add_commutative |}.

#[export]
Instance U32_ring
  : Ring (\add) U32.Zero (\negate) (\mul) U32.One :=
  {| Ring.abelian_group := U32_add_abelian_group
   ; Ring.monoid := U32_mul_monoid
   ; Ring.distributivity
      := {| Distributive.distributivity
        := U32.Law.multiplication.distributivity.over.addition |} |}.
