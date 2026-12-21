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
From Principia Require Import Coding.Machine.Word.W16.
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

(* An unsigned integer of sixteen bits: a [Word.W16] read as a number from 0 to
 * 65535 (2^16 \sub 1), its arithmetic wrapping modulo 65536 (2^16). In this file
 * [10000] is 16, written in binary digits.
 *)

Module U16. (* U16 *)

(* Sixteen bits as an [Unsigned.Width]: every field is that of [Word.W16].
 * [Unsigned.Model] gives the type, its operations and their laws from these.
 *)
Module Width <: Unsigned.Width. (* U16.Width *)

(* U16.Width.Bits *)
Definition Bits := Word.W16.
(* U16.Width.bits *)
Definition bits := 10000%nat_fast.
(* U16.Width.modulus *)
Definition modulus := Word.W16.modulus.

Module represent. (* U16.Width.represent *)

Module nat0. (* U16.Width.represent.nat0 *)

(* U16.Width.represent.nat0.fast *)
Definition fast := Word.W16.represent.nat0.fast.

End nat0. (* U16.Width.represent.nat0 *)

End represent. (* U16.Width.represent *)

Module interpret. (* U16.Width.interpret *)

Module nat0. (* U16.Width.interpret.nat0 *)

(* U16.Width.interpret.nat0.fast *)
Definition fast := Word.W16.interpret.nat0.fast.

End nat0. (* U16.Width.interpret.nat0 *)

End interpret. (* U16.Width.interpret *)

Module shift. (* U16.Width.shift *)

(* U16.Width.shift.left *)
Definition left := Word.W16.shift.left.
(* U16.Width.shift.right *)
Definition right := Word.W16.shift.right.

End shift. (* U16.Width.shift *)

Module Law. (* U16.Width.Law *)

Module modulus. (* U16.Width.Law.modulus *)

(* U16.Width.Law.modulus.specification *)
Theorem specification
  : (modulus \into \Nat0.Fast) = Nat0.Fast.shift.left 1%nat0_fast (bits \into \Nat0.Fast).
Proof.
  ipso Word.W16.Law.modulus.specification.
Qed.

End modulus. (* U16.Width.Law.modulus *)

Module representation. (* U16.Width.Law.representation *)

(* U16.Width.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W16.Law.representation.nat0.fast.boundedness.
Qed.

(* U16.Width.Law.representation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso Word.W16.Law.representation.nat0.fast.reduction.
Qed.

Module shifting. (* U16.Width.Law.representation.shifting *)

(* U16.Width.Law.representation.shifting.left *)
Theorem left
  : \forall (x : Bits) (k : \Nat0.Fast),
      (represent.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (represent.nat0.fast x) k \modulo modulus).
Proof.
  ipso Word.W16.Law.representation.nat0.fast.shifting.left.
Qed.

(* U16.Width.Law.representation.shifting.right *)
Theorem right
  : \forall (x : Bits) (k : \Nat0.Fast),
      represent.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (represent.nat0.fast x) k.
Proof.
  ipso Word.W16.Law.representation.nat0.fast.shifting.right.
Qed.

End shifting. (* U16.Width.Law.representation.shifting *)

End representation. (* U16.Width.Law.representation *)

Module interpretation. (* U16.Width.Law.interpretation *)

(* U16.Width.Law.interpretation.section *)
Theorem section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  ipso Word.W16.Law.interpretation.nat0.fast.section.
Qed.

End interpretation. (* U16.Width.Law.interpretation *)

End Law. (* U16.Width.Law *)

End Width. (* U16.Width *)

Include Unsigned.Model Width.

#[export]
Abbreviation U16 := T.

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_u16_scope.
#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_u16_scope.
#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_u16_scope.
#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_u16_scope.
#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_u16_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_u16_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_u16_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_u16_scope.


#[local]
Open Scope principia_u16_scope.

Module hash. (* U16.hash *)

(* [x] read into a hasher as the bits of its word, by [Word.W16.hash.absorb]. *)
(* U16.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> U16 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : U16) (s : S) .
  match x with
  | introduction w => Word.W16.hash.absorb w s
  end.

End hash. (* U16.hash *)

#[export]
Instance U16_comparable
  : Comparable U16 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := U16.Law.equality.reflection |}.

#[export]
Instance U16_hash
  : Hash U16 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance U16_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := U16.Law.order.strict.reflection
   ; Ordered.irreflexivity := U16.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @U16.Law.order.strict.transitivity
   ; Ordered.trichotomy    := U16.Law.order.strict.trichotomy |}.

End U16. (* U16 *)

#[export]
Abbreviation U16 := U16.T.

Export (notations) U16.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u16] or [0xFF%u16], and a closed one prints in decimal.
 *)
#[global]
Number Notation U16 U16.interpret.numeral U16.represent.numeral
  : principia_u16_scope.

#[global]
Bind Scope principia_u16_scope with U16.

#[export]
Existing Instance U16.Bits_into_t.
#[export]
Existing Instance U16.T_add.
#[export]
Existing Instance U16.T_div.
#[export]
Existing Instance U16.T_into_bin_signed.
#[export]
Existing Instance U16.T_into_bits.
#[export]
Existing Instance U16.T_into_nat0_fast.
#[export]
Existing Instance U16.T_modulo.
#[export]
Existing Instance U16.T_mul.
#[export]
Existing Instance U16.T_negate.
#[export]
Existing Instance U16.T_sub.
#[export]
Existing Instance U16.U16_comparable.
#[export]
Existing Instance U16.U16_hash.
#[export]
Existing Instance U16.U16_ordered.

#[export]
Instance U16_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive U16.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance U16_add_monoid
  : Monoid (\add) U16.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := U16.Law.addition.associativity |} |}
   ; Monoid.identity := U16.Law.addition.identity |}.

#[export]
Instance U16_mul_monoid
  : Monoid (\mul) U16.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := U16.Law.multiplication.associativity |} |}
   ; Monoid.identity := U16.Law.multiplication.identity |}.

#[export]
Instance U16_add_commutative
  : Commutative (A := U16) (\add) :=
  {| Commutative.commutativity := U16.Law.addition.commutativity |}.

#[export]
Instance U16_mul_commutative
  : Commutative (A := U16) (\mul) :=
  {| Commutative.commutativity := U16.Law.multiplication.commutativity |}.

#[export]
Instance U16_add_group
  : Group (\add) U16.Zero (\negate) :=
  {| Group.monoid := U16_add_monoid
   ; Group.inverse := U16.Law.addition.inverse |}.

#[export]
Instance U16_add_abelian_group
  : Group.Abelian (\add) U16.Zero (\negate) :=
  {| Group.Abelian.group := U16_add_group
   ; Group.Abelian.commutativity := U16_add_commutative |}.

#[export]
Instance U16_ring
  : Ring (\add) U16.Zero (\negate) (\mul) U16.One :=
  {| Ring.abelian_group := U16_add_abelian_group
   ; Ring.monoid := U16_mul_monoid
   ; Ring.distributivity :=
     {| Distributive.distributivity := U16.Law.multiplication.distributivity.over.addition |} |}.
