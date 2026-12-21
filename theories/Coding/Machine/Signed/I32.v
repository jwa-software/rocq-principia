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
From Principia Require Import Coding.Machine.Word.W32.
From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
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
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sub.

Import Nat.Fast.Bits.

#[local]
Unset Elimination Schemes.

(* A signed integer of thirty-two bits: a [Word.W32] read in two's complement,
 * from -2147483648 (-2^31) to 2147483647 (2^31 \sub 1), its arithmetic wrapping
 * modulo 4294967296 (2^32). In this file [10000000000000000000000000000000] is
 * 2^31 and [110000000000000000000000000000000] is 2^32 \add 2^31, written in
 * binary digits.
 *)

Module I32. (* I32 *)

(* Thirty-two bits as a [Signed.Width]: every field is that of [Word.W32], and
 * the constants are closed computations. [Signed.Model] gives the type, its
 * operations and their laws from these.
 *)
Module Width <: Signed.Width. (* I32.Width *)

(* I32.Width.Bits *)
Definition Bits := Word.W32.
(* I32.Width.modulus *)
Definition modulus := Word.W32.modulus.
(* I32.Width.half *)
Definition half := 10000000000000000000000000000000%nat_fast.
(* I32.Width.beyond *)
Definition beyond := 110000000000000000000000000000000%nat_fast.

Module bit. (* I32.Width.bit *)

(* I32.Width.bit.highest *)
Definition highest := Word.W32.bit.highest.

End bit. (* I32.Width.bit *)

Module represent. (* I32.Width.represent *)

Module nat0. (* I32.Width.represent.nat0 *)

(* I32.Width.represent.nat0.fast *)
Definition fast := Word.W32.represent.nat0.fast.

End nat0. (* I32.Width.represent.nat0 *)

End represent. (* I32.Width.represent *)

Module interpret. (* I32.Width.interpret *)

Module nat0. (* I32.Width.interpret.nat0 *)

(* I32.Width.interpret.nat0.fast *)
Definition fast := Word.W32.interpret.nat0.fast.

End nat0. (* I32.Width.interpret.nat0 *)

End interpret. (* I32.Width.interpret *)

Module shift. (* I32.Width.shift *)

(* I32.Width.shift.left *)
Definition left := Word.W32.shift.left.
(* I32.Width.shift.right *)
Definition right := Word.W32.shift.right.signed.

End shift. (* I32.Width.shift *)

Module Law. (* I32.Width.Law *)

Module half. (* I32.Width.Law.half *)

(* I32.Width.Law.half.exceedance *)
Theorem exceedance : (1 < (half \into \Nat0.Fast))%nat0_fast.
Proof.
  let proof strict := Ordered.reflection 1%nat0_fast (half \into \Nat0.Fast).
  ipso (modus aequans strict, (refl true)).
Qed.

End half. (* I32.Width.Law.half *)

Module modulus. (* I32.Width.Law.modulus *)

(* I32.Width.Law.modulus.specification *)
Theorem specification : modulus = (half \add half).
Proof.
  quod idem est.
Qed.

End modulus. (* I32.Width.Law.modulus *)

Module beyond. (* I32.Width.Law.beyond *)

(* I32.Width.Law.beyond.specification *)
Theorem specification : beyond = (modulus \add half).
Proof.
  quod idem est.
Qed.

End beyond. (* I32.Width.Law.beyond *)

Module representation. (* I32.Width.Law.representation *)

(* I32.Width.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W32.Law.representation.nat0.fast.boundedness.
Qed.

(* I32.Width.Law.representation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso Word.W32.Law.representation.nat0.fast.reduction.
Qed.

Module highest. (* I32.Width.Law.representation.highest *)

(* I32.Width.Law.representation.highest.clear *)
Theorem clear
  : \forall (x : Bits),
      bit.highest x = Bit.Zero ->
      (represent.nat0.fast x < (half \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W32.Law.representation.nat0.fast.highest.clear.
Qed.

(* I32.Width.Law.representation.highest.set *)
Theorem set
  : \forall (x : Bits),
      bit.highest x = Bit.One ->
      ((half \into \Nat0.Fast) <= represent.nat0.fast x)%nat0_fast.
Proof.
  ipso Word.W32.Law.representation.nat0.fast.highest.set.
Qed.

End highest. (* I32.Width.Law.representation.highest *)

Module shifting. (* I32.Width.Law.representation.shifting *)

Module right. (* I32.Width.Law.representation.shifting.right *)

(* I32.Width.Law.representation.shifting.right.halving *)
Theorem halving
  : \forall (x : Bits),
      (represent.nat0.fast (shift.right x 1)
        = Nat0.Fast.halve (represent.nat0.fast x)
          \add ((bit.highest x) \into \Nat0.Fast) \mul (half \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  ipso (Word.W32.Law.representation.nat0.fast.halving.signed x).
Qed.

End right. (* I32.Width.Law.representation.shifting.right *)

End shifting. (* I32.Width.Law.representation.shifting *)

End representation. (* I32.Width.Law.representation *)

Module interpretation. (* I32.Width.Law.interpretation *)

(* I32.Width.Law.interpretation.section *)
Theorem section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  ipso Word.W32.Law.interpretation.nat0.fast.section.
Qed.

End interpretation. (* I32.Width.Law.interpretation *)

End Law. (* I32.Width.Law *)

End Width. (* I32.Width *)

Include Signed.Model Width.

#[export]
Abbreviation I32 := T.

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_i32_scope.
#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_i32_scope.
#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_i32_scope.
#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_i32_scope.
#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_i32_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_i32_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_i32_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_i32_scope.


#[local]
Open Scope principia_i32_scope.

Module hash. (* I32.hash *)

(* [x] read into a hasher as the bits of its word, by [Word.W32.hash.absorb]. *)
(* I32.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> I32 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : I32) (s : S) .
  match x with
  | introduction w => Word.W32.hash.absorb w s
  end.

End hash. (* I32.hash *)

#[export]
Instance I32_comparable
  : Comparable I32 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := I32.Law.equality.reflection |}.

#[export]
Instance I32_hash
  : Hash I32 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance I32_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := I32.Law.order.strict.reflection
   ; Ordered.irreflexivity := I32.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @I32.Law.order.strict.transitivity
   ; Ordered.trichotomy    := I32.Law.order.strict.trichotomy |}.

End I32. (* I32 *)

#[export]
Abbreviation I32 := I32.T.

Export (notations) I32.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [100%i32], [(-100)%i32] or [0x7F%i32], and a closed one prints
 * in decimal.
 *)
#[global]
Number Notation I32 I32.interpret.numeral I32.represent.numeral
  : principia_i32_scope.

#[global]
Bind Scope principia_i32_scope with I32.

#[export]
Existing Instance I32.T_add.
#[export]
Existing Instance I32.T_div.
#[export]
Existing Instance I32.T_into_bin_signed.
#[export]
Existing Instance I32.T_modulo.
#[export]
Existing Instance I32.T_mul.
#[export]
Existing Instance I32.T_negate.
#[export]
Existing Instance I32.T_sub.
#[export]
Existing Instance I32.I32_comparable.
#[export]
Existing Instance I32.I32_hash.
#[export]
Existing Instance I32.I32_ordered.

#[export]
Instance I32_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive I32.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance I32_add_monoid
  : Monoid (\add) I32.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := I32.Law.addition.associativity |} |}
   ; Monoid.identity := I32.Law.addition.identity |}.

#[export]
Instance I32_mul_monoid
  : Monoid (\mul) I32.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := I32.Law.multiplication.associativity |} |}
   ; Monoid.identity := I32.Law.multiplication.identity |}.

#[export]
Instance I32_add_commutative
  : Commutative (A := I32) (\add) :=
  {| Commutative.commutativity := I32.Law.addition.commutativity |}.

#[export]
Instance I32_mul_commutative
  : Commutative (A := I32) (\mul) :=
  {| Commutative.commutativity := I32.Law.multiplication.commutativity |}.

#[export]
Instance I32_add_group
  : Group (\add) I32.Zero (\negate) :=
  {| Group.monoid := I32_add_monoid
   ; Group.inverse := I32.Law.addition.inverse |}.

#[export]
Instance I32_add_abelian_group
  : Group.Abelian (\add) I32.Zero (\negate) :=
  {| Group.Abelian.group := I32_add_group
   ; Group.Abelian.commutativity := I32_add_commutative |}.

#[export]
Instance I32_ring
  : Ring (\add) I32.Zero (\negate) (\mul) I32.One :=
  {| Ring.abelian_group := I32_add_abelian_group
   ; Ring.monoid := I32_mul_monoid
   ; Ring.distributivity
      := {| Distributive.distributivity
        := I32.Law.multiplication.distributivity.over.addition |} |}.
