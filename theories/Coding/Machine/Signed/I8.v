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
From Principia Require Import Coding.Machine.Signed.
From Principia Require Import Coding.Machine.Word.W8.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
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

#[local]
Unset Elimination Schemes.

(* A signed integer of eight bits: a [Word.W8] read in two's complement, from
 * -128 (-2^7) to 127 (2^7 \sub 1), its arithmetic wrapping modulo 256 (2^8). In
 * this file [10000000] is 2^7 and [110000000] is 2^8 \add 2^7, written in binary
 * digits.
 *)

Module I8. (* I8 *)

(* Eight bits as a [Signed.Width]: every field is that of [Word.W8], and the
 * constants are closed computations. [Signed.Model] gives the type, its
 * operations and their laws from these.
 *)
Module Width <: Signed.Width. (* I8.Width *)

(* I8.Width.Bits *)
Definition Bits := Word.W8.
(* I8.Width.modulus *)
Definition modulus := Word.W8.modulus.
(* I8.Width.half *)
Definition half := 10000000%nat_fast.
(* I8.Width.beyond *)
Definition beyond := 110000000%nat_fast.

Module bit. (* I8.Width.bit *)

(* I8.Width.bit.highest *)
Definition highest := Word.W8.bit.highest.

End bit. (* I8.Width.bit *)

Module convert. (* I8.Width.convert *)

Module into. (* I8.Width.convert.into *)

Module nat0. (* I8.Width.convert.into.nat0 *)

(* I8.Width.convert.into.nat0.fast *)
Definition fast := Word.W8.convert.into.nat0.fast.

End nat0. (* I8.Width.convert.into.nat0 *)

End into. (* I8.Width.convert.into *)

Module from. (* I8.Width.convert.from *)

Module nat0. (* I8.Width.convert.from.nat0 *)

(* I8.Width.convert.from.nat0.fast *)
Definition fast := Word.W8.convert.from.nat0.fast.

End nat0. (* I8.Width.convert.from.nat0 *)

End from. (* I8.Width.convert.from *)

End convert. (* I8.Width.convert *)

Module shift. (* I8.Width.shift *)

(* I8.Width.shift.left *)
Definition left := Word.W8.shift.left.
(* I8.Width.shift.right *)
Definition right := Word.W8.shift.right.signed.

End shift. (* I8.Width.shift *)

Module Law. (* I8.Width.Law *)

Module half. (* I8.Width.Law.half *)

(* I8.Width.Law.half.exceedance *)
Theorem exceedance : (1 < Nat0.Fast.Positive half)%nat0_fast.
Proof.
  let proof strict := Ordered.reflection 1%nat0_fast (Nat0.Fast.Positive half).
  ipso (modus aequans &strict, (refl true)).
Qed.

End half. (* I8.Width.Law.half *)

Module modulus. (* I8.Width.Law.modulus *)

(* I8.Width.Law.modulus.specification *)
Theorem specification : modulus = (half \add half).
Proof.
  quod idem est.
Qed.

End modulus. (* I8.Width.Law.modulus *)

Module beyond. (* I8.Width.Law.beyond *)

(* I8.Width.Law.beyond.specification *)
Theorem specification : beyond = (modulus \add half).
Proof.
  quod idem est.
Qed.

End beyond. (* I8.Width.Law.beyond *)

Module conversion. (* I8.Width.Law.conversion *)

(* I8.Width.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.boundedness.
Qed.

(* I8.Width.Law.conversion.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.reduction.
Qed.

(* I8.Width.Law.conversion.section *)
Theorem section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.section.
Qed.

Module highest. (* I8.Width.Law.conversion.highest *)

(* I8.Width.Law.conversion.highest.clear *)
Theorem clear
  : \forall (x : Bits),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.Positive half)%nat0_fast.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.highest.clear.
Qed.

(* I8.Width.Law.conversion.highest.set *)
Theorem set
  : \forall (x : Bits),
      bit.highest x = Bit.One ->
      (Nat0.Fast.Positive half <= convert.into.nat0.fast x)%nat0_fast.
Proof.
  ipso Word.W8.Law.conversion.nat0.fast.highest.set.
Qed.

End highest. (* I8.Width.Law.conversion.highest *)

Module shifting. (* I8.Width.Law.conversion.shifting *)

Module right. (* I8.Width.Law.conversion.shifting.right *)

(* I8.Width.Law.conversion.shifting.right.halving *)
Theorem halving
  : \forall (x : Bits),
      (convert.into.nat0.fast (shift.right x 1)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          \add Bit.convert.into.nat0.fast (bit.highest x) \mul Nat0.Fast.Positive half)%nat0_fast.
Proof.
  intro x.
  ipso (Word.W8.Law.conversion.nat0.fast.halving.signed &x).
Qed.

End right. (* I8.Width.Law.conversion.shifting.right *)

End shifting. (* I8.Width.Law.conversion.shifting *)

End conversion. (* I8.Width.Law.conversion *)

End Law. (* I8.Width.Law *)

End Width. (* I8.Width *)

Include Signed.Model Width.

#[export]
Abbreviation I8 := T.

#[global]
Notation "x < y" := (LessThan x y) (only parsing)
  : principia_i8_scope.
#[global]
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_i8_scope.
#[global]
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_i8_scope.
#[global]
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_i8_scope.
#[global]
Notation "'(<)'" := LessThan (only parsing)
  : principia_i8_scope.
#[global]
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_i8_scope.


#[local]
Open Scope principia_i8_scope.

Module hash. (* I8.hash *)

(* [x] read into a hasher as the bits of its word, by [Byte.hash.absorb]. *)
(* I8.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> I8 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : I8) (s : S) .
  match x with
  | introduction w => Byte.hash.absorb w s
  end.

End hash. (* I8.hash *)

#[export]
Instance I8_comparable
  : Comparable I8 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := I8.Law.equality.reflection |}.

#[export]
Instance I8_hash
  : Hash I8 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance I8_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := I8.Law.order.strict.reflection
   ; Ordered.irreflexivity := I8.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @I8.Law.order.strict.transitivity
   ; Ordered.trichotomy    := I8.Law.order.strict.trichotomy |}.

End I8. (* I8 *)

#[export]
Abbreviation I8 := I8.T.

Export (notations) I8.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [100%i8], [(-100)%i8] or [0x7F%i8], and a closed one prints
 * in decimal.
 *)
#[global]
Number Notation I8 I8.convert.from.numeral I8.convert.into.numeral
  : principia_i8_scope.

#[global]
Bind Scope principia_i8_scope with I8.

(* An [I8] stands wherever a [Bin.Signed] is expected, read as its value in
 * two's complement; the conversion is printed where it happened.
 *)
#[global]
Coercion I8.convert.into.bin.signed : I8 >-> Bin.Signed.
#[export]
Add Printing Coercion I8.convert.into.bin.signed.

#[export]
Existing Instance I8.T_add.
#[export]
Existing Instance I8.T_div.
#[export]
Existing Instance I8.T_modulo.
#[export]
Existing Instance I8.T_mul.
#[export]
Existing Instance I8.T_negate.
#[export]
Existing Instance I8.T_sub.
#[export]
Existing Instance I8.I8_comparable.
#[export]
Existing Instance I8.I8_hash.
#[export]
Existing Instance I8.I8_ordered.

#[export]
Instance I8_add_monoid
  : Monoid (\add) I8.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := I8.Law.addition.associativity |} |}
   ; Monoid.identity := I8.Law.addition.identity |}.

#[export]
Instance I8_mul_monoid
  : Monoid (\mul) I8.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := I8.Law.multiplication.associativity |} |}
   ; Monoid.identity := I8.Law.multiplication.identity |}.

#[export]
Instance I8_add_commutative
  : Commutative (A := I8) (\add) :=
  {| Commutative.commutativity := I8.Law.addition.commutativity |}.

#[export]
Instance I8_mul_commutative
  : Commutative (A := I8) (\mul) :=
  {| Commutative.commutativity := I8.Law.multiplication.commutativity |}.

#[export]
Instance I8_add_group
  : Group (\add) I8.Zero (\negate) :=
  {| Group.monoid := I8_add_monoid
   ; Group.inverse := I8.Law.addition.inverse |}.

#[export]
Instance I8_add_abelian_group
  : Group.Abelian (\add) I8.Zero (\negate) :=
  {| Group.Abelian.group := I8_add_group
   ; Group.Abelian.commutativity := I8_add_commutative |}.

#[export]
Instance I8_ring
  : Ring (\add) I8.Zero (\negate) (\mul) I8.One :=
  {| Ring.abelian_group := I8_add_abelian_group
   ; Ring.monoid := I8_mul_monoid
   ; Ring.distributivity :=
      {| Distributive.distributivity := I8.Law.multiplication.distributivity.over.addition |} |}.
