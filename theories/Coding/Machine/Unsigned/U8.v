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
From Principia Require Import Coding.Machine.Word.W8.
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

(* An unsigned integer of eight bits: a [Word.W8] read as a number from 0 to
 * 255 (2^8 \sub 1), its arithmetic wrapping modulo 256 (2^8). In this file
 * [1000] is 8, written in binary digits.
 *)

Module U8. (* U8 *)

(* Eight bits as an [Unsigned.Width]: every field is that of [Word.W8].
 * [Unsigned.Model] gives the type, its operations and their laws from these.
 *)
Module Width <: Unsigned.Width. (* U8.Width *)

(* U8.Width.Bits *)
Definition Bits := Word.W8.
(* U8.Width.bits *)
Definition bits := 1000%nat_fast.
(* U8.Width.modulus *)
Definition modulus := Word.W8.modulus.

Module represent. (* U8.Width.represent *)

Module nat0. (* U8.Width.represent.nat0 *)

(* U8.Width.represent.nat0.fast *)
Definition fast := Word.W8.represent.nat0.fast.

End nat0. (* U8.Width.represent.nat0 *)

End represent. (* U8.Width.represent *)

Module interpret. (* U8.Width.interpret *)

Module nat0. (* U8.Width.interpret.nat0 *)

(* U8.Width.interpret.nat0.fast *)
Definition fast := Word.W8.interpret.nat0.fast.

End nat0. (* U8.Width.interpret.nat0 *)

End interpret. (* U8.Width.interpret *)

Module shift. (* U8.Width.shift *)

(* U8.Width.shift.left *)
Definition left := Word.W8.shift.left.
(* U8.Width.shift.right *)
Definition right := Word.W8.shift.right.

End shift. (* U8.Width.shift *)

Module Law. (* U8.Width.Law *)

Module modulus. (* U8.Width.Law.modulus *)

(* U8.Width.Law.modulus.specification *)
Theorem specification
  : (modulus \into \Nat0.Fast) = Nat0.Fast.shift.left 1%nat0_fast (bits \into \Nat0.Fast).
Proof.
  ipso Word.W8.Law.modulus.specification.
Qed.

End modulus. (* U8.Width.Law.modulus *)

Module representation. (* U8.Width.Law.representation *)

(* U8.Width.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W8.Law.representation.nat0.fast.boundedness.
Qed.

(* U8.Width.Law.representation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso Word.W8.Law.representation.nat0.fast.reduction.
Qed.

Module shifting. (* U8.Width.Law.representation.shifting *)

(* U8.Width.Law.representation.shifting.left *)
Theorem left
  : \forall (x : Bits) (k : \Nat0.Fast),
      (represent.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (represent.nat0.fast x) k \modulo modulus).
Proof.
  ipso Word.W8.Law.representation.nat0.fast.shifting.left.
Qed.

(* U8.Width.Law.representation.shifting.right *)
Theorem right
  : \forall (x : Bits) (k : \Nat0.Fast),
      represent.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (represent.nat0.fast x) k.
Proof.
  ipso Word.W8.Law.representation.nat0.fast.shifting.right.
Qed.

End shifting. (* U8.Width.Law.representation.shifting *)

End representation. (* U8.Width.Law.representation *)

Module interpretation. (* U8.Width.Law.interpretation *)

(* U8.Width.Law.interpretation.section *)
Theorem section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  ipso Word.W8.Law.interpretation.nat0.fast.section.
Qed.

End interpretation. (* U8.Width.Law.interpretation *)

End Law. (* U8.Width.Law *)

End Width. (* U8.Width *)

Include Unsigned.Model Width.

#[export]
Abbreviation U8 := T.

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_u8_scope.
#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_u8_scope.
#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_u8_scope.
#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_u8_scope.
#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_u8_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_u8_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_u8_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_u8_scope.


#[local]
Open Scope principia_u8_scope.

Module hash. (* U8.hash *)

(* [x] read into a hasher as the bits of its word, by [Byte.hash.absorb]. *)
(* U8.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> U8 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : U8) (s : S) .
  match x with
  | introduction w => Byte.hash.absorb w s
  end.

End hash. (* U8.hash *)

#[export]
Instance U8_comparable
  : Comparable U8 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := U8.Law.equality.reflection |}.

#[export]
Instance U8_hash
  : Hash U8 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance U8_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := U8.Law.order.strict.reflection
   ; Ordered.irreflexivity := U8.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @U8.Law.order.strict.transitivity
   ; Ordered.trichotomy    := U8.Law.order.strict.trichotomy |}.

End U8. (* U8 *)

#[export]
Abbreviation U8 := U8.T.

Export (notations) U8.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u8] or [0xFF%u8], and a closed one prints in decimal.
 *)
#[global]
Number Notation U8 U8.interpret.numeral U8.represent.numeral
  : principia_u8_scope.

#[global]
Bind Scope principia_u8_scope with U8.

#[export]
Existing Instance U8.Bits_into_t.
#[export]
Existing Instance U8.T_add.
#[export]
Existing Instance U8.T_div.
#[export]
Existing Instance U8.T_into_bin_signed.
#[export]
Existing Instance U8.T_into_bits.
#[export]
Existing Instance U8.T_into_nat0_fast.
#[export]
Existing Instance U8.T_modulo.
#[export]
Existing Instance U8.T_mul.
#[export]
Existing Instance U8.T_negate.
#[export]
Existing Instance U8.T_sub.
#[export]
Existing Instance U8.U8_comparable.
#[export]
Existing Instance U8.U8_hash.
#[export]
Existing Instance U8.U8_ordered.

#[export]
Instance U8_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive U8.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance U8_add_monoid
  : Monoid (\add) U8.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := U8.Law.addition.associativity |} |}
   ; Monoid.identity := U8.Law.addition.identity |}.

#[export]
Instance U8_mul_monoid
  : Monoid (\mul) U8.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := U8.Law.multiplication.associativity |} |}
   ; Monoid.identity := U8.Law.multiplication.identity |}.

#[export]
Instance U8_add_commutative
  : Commutative (A := U8) (\add) :=
  {| Commutative.commutativity := U8.Law.addition.commutativity |}.

#[export]
Instance U8_mul_commutative
  : Commutative (A := U8) (\mul) :=
  {| Commutative.commutativity := U8.Law.multiplication.commutativity |}.

#[export]
Instance U8_add_group
  : Group (\add) U8.Zero (\negate) :=
  {| Group.monoid := U8_add_monoid
   ; Group.inverse := U8.Law.addition.inverse |}.

#[export]
Instance U8_add_abelian_group
  : Group.Abelian (\add) U8.Zero (\negate) :=
  {| Group.Abelian.group := U8_add_group
   ; Group.Abelian.commutativity := U8_add_commutative |}.

#[export]
Instance U8_ring
  : Ring (\add) U8.Zero (\negate) (\mul) U8.One :=
  {| Ring.abelian_group := U8_add_abelian_group
   ; Ring.monoid := U8_mul_monoid
   ; Ring.distributivity
      := {| Distributive.distributivity := U8.Law.multiplication.distributivity.over.addition |} |}.
