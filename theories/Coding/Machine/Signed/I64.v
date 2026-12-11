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
From Principia Require Import Coding.Machine.Word.W64.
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

Local Unset Elimination Schemes.

(* A signed integer of sixty-four bits: a [Word.W64] read in two's complement,
 * from -9223372036854775808 (-2^63) to 9223372036854775807 (2^63 \sub 1), its
 * arithmetic wrapping modulo 18446744073709551616 (2^64). In this file
 * [1000000000000000000000000000000000000000000000000000000000000000] is 2^63
 * and [11000000000000000000000000000000000000000000000000000000000000000] is
 * 2^64 \add 2^63, written in binary digits.
 *)

Module I64. (* I64 *)

(* Sixty-four bits as a [Signed.Width]: every field is that of [Word.W64], and
 * the constants are closed computations. [Signed.Model] gives the type, its
 * operations and their laws from these.
 *)
Module Width <: Signed.Width. (* I64.Width *)

(* I64.Width.Bits *)
Definition Bits := Word.W64.
(* I64.Width.modulus *)
Definition modulus := Word.W64.modulus.
(* I64.Width.half *)
Definition half :=
  1000000000000000000000000000000000000000000000000000000000000000%nat_fast.
(* I64.Width.beyond *)
Definition beyond :=
  11000000000000000000000000000000000000000000000000000000000000000%nat_fast.

Module bit. (* I64.Width.bit *)

(* I64.Width.bit.highest *)
Definition highest := Word.W64.bit.highest.

End bit. (* I64.Width.bit *)

Module convert. (* I64.Width.convert *)

Module into. (* I64.Width.convert.into *)

Module nat0. (* I64.Width.convert.into.nat0 *)

(* I64.Width.convert.into.nat0.fast *)
Definition fast := Word.W64.convert.into.nat0.fast.

End nat0. (* I64.Width.convert.into.nat0 *)

End into. (* I64.Width.convert.into *)

Module from. (* I64.Width.convert.from *)

Module nat0. (* I64.Width.convert.from.nat0 *)

(* I64.Width.convert.from.nat0.fast *)
Definition fast := Word.W64.convert.from.nat0.fast.

End nat0. (* I64.Width.convert.from.nat0 *)

End from. (* I64.Width.convert.from *)

End convert. (* I64.Width.convert *)

Module shift. (* I64.Width.shift *)

(* I64.Width.shift.left *)
Definition left := Word.W64.shift.left.
(* I64.Width.shift.right *)
Definition right := Word.W64.shift.right.signed.

End shift. (* I64.Width.shift *)

Module Law. (* I64.Width.Law *)

Module half. (* I64.Width.Law.half *)

(* I64.Width.Law.half.exceedance *)
Theorem exceedance : (1 < Nat0.Fast.Positive half)%nat0_fast.
Proof.
  let proof strict := Ordered.reflection 1%nat0_fast (Nat0.Fast.Positive half).
  ipso (modus aequans &strict, (refl true)).
Qed.

End half. (* I64.Width.Law.half *)

Module modulus. (* I64.Width.Law.modulus *)

(* I64.Width.Law.modulus.specification *)
Theorem specification : modulus = (half \add half)%nat_fast.
Proof.
  quod idem est.
Qed.

End modulus. (* I64.Width.Law.modulus *)

Module beyond. (* I64.Width.Law.beyond *)

(* I64.Width.Law.beyond.specification *)
Theorem specification : beyond = (modulus \add half)%nat_fast.
Proof.
  quod idem est.
Qed.

End beyond. (* I64.Width.Law.beyond *)

Module conversion. (* I64.Width.Law.conversion *)

(* I64.Width.Law.conversion.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.boundedness.
Qed.

(* I64.Width.Law.conversion.reduction *)
Theorem reduction
  : \forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n \modulo modulus)%nat0_fast.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.reduction.
Qed.

(* I64.Width.Law.conversion.section *)
Theorem section
  : \forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.section.
Qed.

Module highest. (* I64.Width.Law.conversion.highest *)

(* I64.Width.Law.conversion.highest.clear *)
Theorem clear
  : \forall (x : Bits),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.Positive half)%nat0_fast.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.highest.clear.
Qed.

(* I64.Width.Law.conversion.highest.set *)
Theorem set
  : \forall (x : Bits),
      bit.highest x = Bit.One ->
      (Nat0.Fast.Positive half <= convert.into.nat0.fast x)%nat0_fast.
Proof.
  ipso Word.W64.Law.conversion.nat0.fast.highest.set.
Qed.

End highest. (* I64.Width.Law.conversion.highest *)

Module shifting. (* I64.Width.Law.conversion.shifting *)

Module right. (* I64.Width.Law.conversion.shifting.right *)

(* I64.Width.Law.conversion.shifting.right.halving *)
Theorem halving
  : \forall (x : Bits),
      (convert.into.nat0.fast (shift.right x 1)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          \add Bit.convert.into.nat0.fast (bit.highest x) \mul Nat0.Fast.Positive half)%nat0_fast.
Proof.
  intro x.
  ipso (Word.W64.Law.conversion.nat0.fast.halving.signed &x).
Qed.

End right. (* I64.Width.Law.conversion.shifting.right *)

End shifting. (* I64.Width.Law.conversion.shifting *)

End conversion. (* I64.Width.Law.conversion *)

End Law. (* I64.Width.Law *)

End Width. (* I64.Width *)

Include Signed.Model Width.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@I64.Law.order.strict.reflection) :: known ().

Abbreviation I64 := T.

Instance I64_add
  : Add I64 I64 I64 :=
  {| Add.add := add |}.

Instance I64_sub
  : Sub I64 I64 I64 :=
  {| Sub.sub := sub |}.

Instance I64_negate
  : Negate I64 I64 :=
  {| Negate.negate := negate |}.

Instance I64_mul
  : Mul I64 I64 I64 :=
  {| Mul.mul := mul |}.

Instance I64_div
  : Div I64 I64 (Option I64) :=
  {| Div.div := divide |}.

Instance I64_modulo
  : Modulo I64 I64 (Option I64) :=
  {| Modulo.modulo := modulo |}.

Notation "x < y" := (LessThan x y) (only parsing)
  : principia_i64_scope.
Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : principia_i64_scope.
Notation "x > y" := (LessThan y x) (only parsing)
  : principia_i64_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : principia_i64_scope.
Notation "'(<)'" := LessThan (only parsing)
  : principia_i64_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_i64_scope.


Local Open Scope principia_i64_scope.

Module hash. (* I64.hash *)

(* [x] read into a hasher as the bits of its word, by [Word.W64.hash.absorb]. *)
(* I64.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> I64 -> S -> S] *)
Definition absorb := fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : I64) (s : S) .
  match x with
  | introduction w => Word.W64.hash.absorb w s
  end.

End hash. (* I64.hash *)

Instance I64_comparable
  : Comparable I64 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := I64.Law.equality.reflection |}.

Instance I64_hash
  : Hash I64 :=
  {| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

Instance I64_ordered
  : Ordered (<) :=
  {| Ordered.less_than     := less_than
   ; Ordered.reflection    := I64.Law.order.strict.reflection
   ; Ordered.irreflexivity := I64.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @I64.Law.order.strict.transitivity
   ; Ordered.trichotomy    := I64.Law.order.strict.trichotomy |}.

End I64. (* I64 *)

Abbreviation I64 := I64.T.

Export (notations) I64.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [100%i64], [(-100)%i64] or [0x7F%i64], and a closed one prints
 * in decimal.
 *)
Number Notation I64 I64.convert.from.numeral I64.convert.into.numeral
  : principia_i64_scope.

Bind Scope principia_i64_scope with I64.

(* An [I64] stands wherever a [Bin.Signed] is expected, read as its value in
 * two's complement; the conversion is printed where it happened.
 *)
Coercion I64.convert.into.bin.signed : I64 >-> Bin.Signed.
Add Printing Coercion I64.convert.into.bin.signed.

Existing Instance I64.I64_add.
Existing Instance I64.I64_div.
Existing Instance I64.I64_modulo.
Existing Instance I64.I64_mul.
Existing Instance I64.I64_negate.
Existing Instance I64.I64_sub.
Existing Instance I64.I64_comparable.
Existing Instance I64.I64_hash.
Existing Instance I64.I64_ordered.

Instance I64_add_monoid
  : Monoid (\add) I64.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := I64.Law.addition.associativity |} |}
   ; Monoid.identity := I64.Law.addition.identity |}.

Instance I64_mul_monoid
  : Monoid (\mul) I64.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := I64.Law.multiplication.associativity |} |}
   ; Monoid.identity := I64.Law.multiplication.identity |}.

Instance I64_add_commutative
  : Commutative (A := I64) (\add) :=
  {| Commutative.commutativity := I64.Law.addition.commutativity |}.

Instance I64_mul_commutative
  : Commutative (A := I64) (\mul) :=
  {| Commutative.commutativity := I64.Law.multiplication.commutativity |}.

Instance I64_add_group
  : Group (\add) I64.Zero (\negate) :=
  {| Group.monoid := I64_add_monoid
   ; Group.inverse := I64.Law.addition.inverse |}.

Instance I64_add_abelian_group
  : Group.Abelian (\add) I64.Zero (\negate) :=
  {| Group.Abelian.group := I64_add_group
   ; Group.Abelian.commutativity := I64_add_commutative |}.

Instance I64_ring
  : Ring (\add) I64.Zero (\negate) (\mul) I64.One :=
  {| Ring.abelian_group := I64_add_abelian_group
   ; Ring.monoid := I64_mul_monoid
   ; Ring.distributivity := {| Distributive.distributivity := I64.Law.multiplication.distributivity.over.addition |} |}.
