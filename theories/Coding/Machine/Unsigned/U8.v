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

Module convert. (* U8.Width.convert *)

Module into. (* U8.Width.convert.into *)

Module nat0. (* U8.Width.convert.into.nat0 *)

(* U8.Width.convert.into.nat0.fast *)
Definition fast := Word.W8.convert.into.nat0.fast.

End nat0. (* U8.Width.convert.into.nat0 *)

End into. (* U8.Width.convert.into *)

Module from. (* U8.Width.convert.from *)

Module nat0. (* U8.Width.convert.from.nat0 *)

(* U8.Width.convert.from.nat0.fast *)
Definition fast := Word.W8.convert.from.nat0.fast.

End nat0. (* U8.Width.convert.from.nat0 *)

End from. (* U8.Width.convert.from *)

End convert. (* U8.Width.convert *)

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
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).
Proof.
  ipso Word.W8.Law.modulus.specification.
Qed.

End modulus. (* U8.Width.Law.modulus *)

Module conversion. (* U8.Width.Law.conversion *)

(* U8.Width.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.boundedness.
Qed.

(* U8.Width.Law.conversion.reduction *)
Theorem reduction
  : \forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus)%nat0_fast.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.reduction.
Qed.

(* U8.Width.Law.conversion.section *)
Theorem section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.section.
Qed.

Module shifting. (* U8.Width.Law.conversion.shifting *)

(* U8.Width.Law.conversion.shifting.left *)
Theorem left
  : \forall (x : Bits) (k : Nat0.Fast),
      (convert.into.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (convert.into.nat0.fast x) k \modulo modulus)%nat0_fast.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.shifting.left.
Qed.

(* U8.Width.Law.conversion.shifting.right *)
Theorem right
  : \forall (x : Bits) (k : Nat0.Fast),
      convert.into.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (convert.into.nat0.fast x) k.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.shifting.right.
Qed.

End shifting. (* U8.Width.Law.conversion.shifting *)

End conversion. (* U8.Width.Law.conversion *)

End Law. (* U8.Width.Law *)

End Width. (* U8.Width *)

Include Unsigned.Model Width.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@U8.Law.order.strict.reflection) :: known ().

Abbreviation U8 := T.

Instance U8_add
  : Add U8 U8 U8 :=
  {| Add.add := add |}.

Instance U8_sub
  : Sub U8 U8 U8 :=
  {| Sub.sub := sub |}.

Instance U8_negate
  : Negate U8 U8 :=
  {| Negate.negate := negate |}.

Instance U8_mul
  : Mul U8 U8 U8 :=
  {| Mul.mul := mul |}.

Instance U8_div
  : Div U8 U8 (Option U8) :=
  {| Div.div := divide |}.

Instance U8_modulo
  : Modulo U8 U8 (Option U8) :=
  {| Modulo.modulo := modulo |}.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_u8_scope.
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_u8_scope.
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_u8_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_u8_scope.
Notation "'(<)'" := LessThan (only parsing)
  : principia_u8_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_u8_scope.


Local Open Scope principia_u8_scope.

Module hash. (* U8.hash *)

(* [x] read into a hasher as the bits of its word, by [Byte.hash.absorb]. *)
(* U8.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> U8 -> S -> S] *)
Definition absorb := fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : U8) (s : S) .
  match x with
  | introduction w => Byte.hash.absorb w s
  end.

End hash. (* U8.hash *)

Instance U8_comparable
  : Comparable U8 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := U8.Law.equality.reflection |}.

Instance U8_hash
  : Hash U8 :=
  {| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

Instance U8_ordered
  : Ordered (<) :=
  {| Ordered.less_than     := less_than
   ; Ordered.reflection    := U8.Law.order.strict.reflection
   ; Ordered.irreflexivity := U8.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @U8.Law.order.strict.transitivity
   ; Ordered.trichotomy    := U8.Law.order.strict.trichotomy |}.

End U8. (* U8 *)

Abbreviation U8 := U8.T.

Export (notations) U8.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u8] or [0xFF%u8], and a closed one prints in decimal.
 *)
Number Notation U8 U8.convert.from.numeral U8.convert.into.numeral
  : principia_u8_scope.

Bind Scope principia_u8_scope with U8.

(* A [U8] stands wherever a [Nat0.Fast] is expected, read as its value; the
 * conversion is printed where it happened.
 *)
Coercion U8.convert.into.nat0.fast : U8 >-> Nat0.Fast.
Add Printing Coercion U8.convert.into.nat0.fast.

Existing Instance U8.U8_add.
Existing Instance U8.U8_div.
Existing Instance U8.U8_modulo.
Existing Instance U8.U8_mul.
Existing Instance U8.U8_negate.
Existing Instance U8.U8_sub.
Existing Instance U8.U8_comparable.
Existing Instance U8.U8_hash.
Existing Instance U8.U8_ordered.

Instance U8_add_monoid
  : Monoid (\add) U8.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := U8.Law.addition.associativity |} |}
   ; Monoid.identity := U8.Law.addition.identity |}.

Instance U8_mul_monoid
  : Monoid (\mul) U8.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := U8.Law.multiplication.associativity |} |}
   ; Monoid.identity := U8.Law.multiplication.identity |}.

Instance U8_add_commutative
  : Commutative (A := U8) (\add) :=
  {| Commutative.commutativity := U8.Law.addition.commutativity |}.

Instance U8_mul_commutative
  : Commutative (A := U8) (\mul) :=
  {| Commutative.commutativity := U8.Law.multiplication.commutativity |}.

Instance U8_add_group
  : Group (\add) U8.Zero (\negate) :=
  {| Group.monoid := U8_add_monoid
   ; Group.inverse := U8.Law.addition.inverse |}.

Instance U8_add_abelian_group
  : Group.Abelian (\add) U8.Zero (\negate) :=
  {| Group.Abelian.group := U8_add_group
   ; Group.Abelian.commutativity := U8_add_commutative |}.

Instance U8_ring
  : Ring (\add) U8.Zero (\negate) (\mul) U8.One :=
  {| Ring.abelian_group := U8_add_abelian_group
   ; Ring.monoid := U8_mul_monoid
   ; Ring.distributivity := {| Distributive.distributivity := U8.Law.multiplication.distributivity.over.addition |} |}.
