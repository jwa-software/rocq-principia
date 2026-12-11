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

Module convert. (* U16.Width.convert *)

Module into. (* U16.Width.convert.into *)

Module nat0. (* U16.Width.convert.into.nat0 *)

(* U16.Width.convert.into.nat0.fast *)
Definition fast := Word.W16.convert.into.nat0.fast.

End nat0. (* U16.Width.convert.into.nat0 *)

End into. (* U16.Width.convert.into *)

Module from. (* U16.Width.convert.from *)

Module nat0. (* U16.Width.convert.from.nat0 *)

(* U16.Width.convert.from.nat0.fast *)
Definition fast := Word.W16.convert.from.nat0.fast.

End nat0. (* U16.Width.convert.from.nat0 *)

End from. (* U16.Width.convert.from *)

End convert. (* U16.Width.convert *)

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
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).
Proof.
  ipso Word.W16.Law.modulus.specification.
Qed.

End modulus. (* U16.Width.Law.modulus *)

Module conversion. (* U16.Width.Law.conversion *)

(* U16.Width.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  ipso Word.W16.Law.conversion.nat0.fast.boundedness.
Qed.

(* U16.Width.Law.conversion.reduction *)
Theorem reduction
  : \forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus)%nat0_fast.
Proof.
  ipso Word.W16.Law.conversion.nat0.fast.reduction.
Qed.

(* U16.Width.Law.conversion.section *)
Theorem section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  ipso Word.W16.Law.conversion.nat0.fast.section.
Qed.

Module shifting. (* U16.Width.Law.conversion.shifting *)

(* U16.Width.Law.conversion.shifting.left *)
Theorem left
  : \forall (x : Bits) (k : Nat0.Fast),
      (convert.into.nat0.fast (shift.left x k)
        = Nat0.Fast.shift.left (convert.into.nat0.fast x) k \modulo modulus)%nat0_fast.
Proof.
  ipso Word.W16.Law.conversion.nat0.fast.shifting.left.
Qed.

(* U16.Width.Law.conversion.shifting.right *)
Theorem right
  : \forall (x : Bits) (k : Nat0.Fast),
      convert.into.nat0.fast (shift.right x k)
      = Nat0.Fast.shift.right (convert.into.nat0.fast x) k.
Proof.
  ipso Word.W16.Law.conversion.nat0.fast.shifting.right.
Qed.

End shifting. (* U16.Width.Law.conversion.shifting *)

End conversion. (* U16.Width.Law.conversion *)

End Law. (* U16.Width.Law *)

End Width. (* U16.Width *)

Include Unsigned.Model Width.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@U16.Law.order.strict.reflection) :: known ().

Abbreviation U16 := T.

Instance U16_add
  : Add U16 U16 U16 :=
  {| Add.add := add |}.

Instance U16_sub
  : Sub U16 U16 U16 :=
  {| Sub.sub := sub |}.

Instance U16_negate
  : Negate U16 U16 :=
  {| Negate.negate := negate |}.

Instance U16_mul
  : Mul U16 U16 U16 :=
  {| Mul.mul := mul |}.

Instance U16_div
  : Div U16 U16 (Option U16) :=
  {| Div.div := divide |}.

Instance U16_modulo
  : Modulo U16 U16 (Option U16) :=
  {| Modulo.modulo := modulo |}.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_u16_scope.
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_u16_scope.
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_u16_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_u16_scope.
Notation "'(<)'" := LessThan (only parsing)
  : principia_u16_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_u16_scope.


Local Open Scope principia_u16_scope.

Module hash. (* U16.hash *)

(* [x] read into a hasher as the bits of its word, by [Word.W16.hash.absorb]. *)
(* U16.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> U16 -> S -> S] *)
Definition absorb := fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : U16) (s : S) .
  match x with
  | introduction w => Word.W16.hash.absorb w s
  end.

End hash. (* U16.hash *)

Instance U16_comparable
  : Comparable U16 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := U16.Law.equality.reflection |}.

Instance U16_hash
  : Hash U16 :=
  {| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

Instance U16_ordered
  : Ordered (<) :=
  {| Ordered.less_than     := less_than
   ; Ordered.reflection    := U16.Law.order.strict.reflection
   ; Ordered.irreflexivity := U16.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @U16.Law.order.strict.transitivity
   ; Ordered.trichotomy    := U16.Law.order.strict.trichotomy |}.

End U16. (* U16 *)

Abbreviation U16 := U16.T.

Export (notations) U16.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%u16] or [0xFF%u16], and a closed one prints in decimal.
 *)
Number Notation U16 U16.convert.from.numeral U16.convert.into.numeral
  : principia_u16_scope.

Bind Scope principia_u16_scope with U16.

(* A [U16] stands wherever a [Nat0.Fast] is expected, read as its value; the
 * conversion is printed where it happened.
 *)
Coercion U16.convert.into.nat0.fast : U16 >-> Nat0.Fast.
Add Printing Coercion U16.convert.into.nat0.fast.

Existing Instance U16.U16_add.
Existing Instance U16.U16_div.
Existing Instance U16.U16_modulo.
Existing Instance U16.U16_mul.
Existing Instance U16.U16_negate.
Existing Instance U16.U16_sub.
Existing Instance U16.U16_comparable.
Existing Instance U16.U16_hash.
Existing Instance U16.U16_ordered.

Instance U16_add_monoid
  : Monoid (\add) U16.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := U16.Law.addition.associativity |} |}
   ; Monoid.identity := U16.Law.addition.identity |}.

Instance U16_mul_monoid
  : Monoid (\mul) U16.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := U16.Law.multiplication.associativity |} |}
   ; Monoid.identity := U16.Law.multiplication.identity |}.

Instance U16_add_commutative
  : Commutative (A := U16) (\add) :=
  {| Commutative.commutativity := U16.Law.addition.commutativity |}.

Instance U16_mul_commutative
  : Commutative (A := U16) (\mul) :=
  {| Commutative.commutativity := U16.Law.multiplication.commutativity |}.

Instance U16_add_group
  : Group (\add) U16.Zero (\negate) :=
  {| Group.monoid := U16_add_monoid
   ; Group.inverse := U16.Law.addition.inverse |}.

Instance U16_add_abelian_group
  : Group.Abelian (\add) U16.Zero (\negate) :=
  {| Group.Abelian.group := U16_add_group
   ; Group.Abelian.commutativity := U16_add_commutative |}.

Instance U16_ring
  : Ring (\add) U16.Zero (\negate) (\mul) U16.One :=
  {| Ring.abelian_group := U16_add_abelian_group
   ; Ring.monoid := U16_mul_monoid
   ; Ring.distributivity := {| Distributive.distributivity := U16.Law.multiplication.distributivity.over.addition |} |}.
