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
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sub.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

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

Module convert. (* U64.Width.convert *)

Module into. (* U64.Width.convert.into *)

Module nat0. (* U64.Width.convert.into.nat0 *)

(* U64.Width.convert.into.nat0.fast *)
Definition fast := Word.W64.convert.into.nat0.fast.

End nat0. (* U64.Width.convert.into.nat0 *)

End into. (* U64.Width.convert.into *)

Module from. (* U64.Width.convert.from *)

Module nat0. (* U64.Width.convert.from.nat0 *)

(* U64.Width.convert.from.nat0.fast *)
Definition fast := Word.W64.convert.from.nat0.fast.

End nat0. (* U64.Width.convert.from.nat0 *)

End from. (* U64.Width.convert.from *)

End convert. (* U64.Width.convert *)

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
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).
Proof.
  ipso Word.W64.Law.modulus.specification.
Qed.

End modulus. (* U64.Width.Law.modulus *)

Module conversion. (* U64.Width.Law.conversion *)

(* U64.Width.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.boundedness.
Qed.

(* U64.Width.Law.conversion.reduction *)
Theorem reduction
  : \forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus)%nat0_fast.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.reduction.
Qed.

(* U64.Width.Law.conversion.section *)
Theorem section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.section.
Qed.

Module shifting. (* U64.Width.Law.conversion.shifting *)

(* U64.Width.Law.conversion.shifting.left *)
Theorem left
  : \forall (x : Bits) (k : Nat0.Fast),
      (convert.into.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (convert.into.nat0.fast x) k \modulo modulus)%nat0_fast.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.shifting.left.
Qed.

(* U64.Width.Law.conversion.shifting.right *)
Theorem right
  : \forall (x : Bits) (k : Nat0.Fast),
      convert.into.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (convert.into.nat0.fast x) k.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.shifting.right.
Qed.

End shifting. (* U64.Width.Law.conversion.shifting *)

End conversion. (* U64.Width.Law.conversion *)

End Law. (* U64.Width.Law *)

End Width. (* U64.Width *)

Include Unsigned.Model Width.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@U64.Law.order.strict.reflection) :: known ().

Abbreviation U64 := T.

Instance U64_add
  : Add U64 U64 U64 :=
  {| Add.add := add |}.

Instance U64_sub
  : Sub U64 U64 U64 :=
  {| Sub.sub := sub |}.

Instance U64_negate
  : Negate U64 U64 :=
  {| Negate.negate := negate |}.

Instance U64_mul
  : Mul U64 U64 U64 :=
  {| Mul.mul := mul |}.

Instance U64_div
  : Div U64 U64 (Option U64) :=
  {| Div.div := divide |}.

Instance U64_modulo
  : Modulo U64 U64 (Option U64) :=
  {| Modulo.modulo := modulo |}.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_u64_scope.
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_u64_scope.
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_u64_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_u64_scope.
Notation "'(<)'" := LessThan (only parsing)
  : principia_u64_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_u64_scope.


Local Open Scope principia_u64_scope.

Module hash. (* U64.hash *)

(* [x] read into a hasher as the bits of its word, by [Word.W64.hash.absorb]. *)
(* U64.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> U64 -> S -> S] *)
Definition absorb := fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : U64) (s : S) .
  match x with
  | introduction w => Word.W64.hash.absorb w s
  end.

End hash. (* U64.hash *)

Instance U64_comparable
  : Comparable U64 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := U64.Law.equality.reflection |}.

Instance U64_hash
  : Hash U64 :=
  {| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

Instance U64_ordered
  : Ordered (<) :=
  {| Ordered.less_than     := less_than
   ; Ordered.reflection    := U64.Law.order.strict.reflection
   ; Ordered.irreflexivity := U64.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @U64.Law.order.strict.transitivity
   ; Ordered.trichotomy    := U64.Law.order.strict.trichotomy |}.

End U64. (* U64 *)

Abbreviation U64 := U64.T.

Export (notations) U64.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u64] or [0xFF%u64], and a closed one prints in decimal.
 *)
Number Notation U64 U64.convert.from.numeral U64.convert.into.numeral
  : principia_u64_scope.

Bind Scope principia_u64_scope with U64.

(* A [U64] stands wherever a [Nat0.Fast] is expected, read as its value; the
 * conversion is printed where it happened.
 *)
Coercion U64.convert.into.nat0.fast : U64 >-> Nat0.Fast.
Add Printing Coercion U64.convert.into.nat0.fast.

Existing Instance U64.U64_add.
Existing Instance U64.U64_div.
Existing Instance U64.U64_modulo.
Existing Instance U64.U64_mul.
Existing Instance U64.U64_negate.
Existing Instance U64.U64_sub.
Existing Instance U64.U64_comparable.
Existing Instance U64.U64_hash.
Existing Instance U64.U64_ordered.

Instance U64_add_monoid
  : Monoid (\add) U64.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := U64.Law.addition.associativity |} |}
   ; Monoid.identity := U64.Law.addition.identity |}.

Instance U64_mul_monoid
  : Monoid (\mul) U64.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := U64.Law.multiplication.associativity |} |}
   ; Monoid.identity := U64.Law.multiplication.identity |}.

Instance U64_add_commutative
  : Commutative (A := U64) (\add) :=
  {| Commutative.commutativity := U64.Law.addition.commutativity |}.

Instance U64_mul_commutative
  : Commutative (A := U64) (\mul) :=
  {| Commutative.commutativity := U64.Law.multiplication.commutativity |}.

Instance U64_add_group
  : Group (\add) U64.Zero (\negate) :=
  {| Group.monoid := U64_add_monoid
   ; Group.inverse := U64.Law.addition.inverse |}.

Instance U64_add_abelian_group
  : Group.Abelian (\add) U64.Zero (\negate) :=
  {| Group.Abelian.group := U64_add_group
   ; Group.Abelian.commutativity := U64_add_commutative |}.

Instance U64_ring
  : Ring (\add) U64.Zero (\negate) (\mul) U64.One :=
  {| Ring.abelian_group := U64_add_abelian_group
   ; Ring.monoid := U64_mul_monoid
   ; Ring.distributivity := {| Distributive.distributivity := U64.Law.multiplication.distributivity.over.addition |} |}.
