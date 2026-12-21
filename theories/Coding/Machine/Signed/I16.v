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
From Principia Require Import Coding.Machine.Word.W16.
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

(* A signed integer of sixteen bits: a [Word.W16] read in two's complement,
 * from -32768 (-2^15) to 32767 (2^15 \sub 1), its arithmetic wrapping modulo
 * 65536 (2^16). In this file [1000000000000000] is 2^15 and
 * [11000000000000000] is 2^16 \add 2^15, written in binary digits.
 *)

Module I16. (* I16 *)

(* Sixteen bits as a [Signed.Width]: every field is that of [Word.W16], and
 * the constants are closed computations. [Signed.Model] gives the type, its
 * operations and their laws from these.
 *)
Module Width <: Signed.Width. (* I16.Width *)

(* I16.Width.Bits *)
Definition Bits := Word.W16.
(* I16.Width.modulus *)
Definition modulus := Word.W16.modulus.
(* I16.Width.half *)
Definition half := 1000000000000000%nat_fast.
(* I16.Width.beyond *)
Definition beyond := 11000000000000000%nat_fast.

Module bit. (* I16.Width.bit *)

(* I16.Width.bit.highest *)
Definition highest := Word.W16.bit.highest.

End bit. (* I16.Width.bit *)

Module represent. (* I16.Width.represent *)

Module nat0. (* I16.Width.represent.nat0 *)

(* I16.Width.represent.nat0.fast *)
Definition fast := Word.W16.represent.nat0.fast.

End nat0. (* I16.Width.represent.nat0 *)

End represent. (* I16.Width.represent *)

Module interpret. (* I16.Width.interpret *)

Module nat0. (* I16.Width.interpret.nat0 *)

(* I16.Width.interpret.nat0.fast *)
Definition fast := Word.W16.interpret.nat0.fast.

End nat0. (* I16.Width.interpret.nat0 *)

End interpret. (* I16.Width.interpret *)

Module shift. (* I16.Width.shift *)

(* I16.Width.shift.left *)
Definition left := Word.W16.shift.left.
(* I16.Width.shift.right *)
Definition right := Word.W16.shift.right.signed.

End shift. (* I16.Width.shift *)

Module Law. (* I16.Width.Law *)

Module half. (* I16.Width.Law.half *)

(* I16.Width.Law.half.exceedance *)
Theorem exceedance : (1 < (half \into \Nat0.Fast))%nat0_fast.
Proof.
  let proof strict := Ordered.reflection 1%nat0_fast (half \into \Nat0.Fast).
  ipso (modus aequans strict, (refl true)).
Qed.

End half. (* I16.Width.Law.half *)

Module modulus. (* I16.Width.Law.modulus *)

(* I16.Width.Law.modulus.specification *)
Theorem specification : modulus = (half \add half).
Proof.
  quod idem est.
Qed.

End modulus. (* I16.Width.Law.modulus *)

Module beyond. (* I16.Width.Law.beyond *)

(* I16.Width.Law.beyond.specification *)
Theorem specification : beyond = (modulus \add half).
Proof.
  quod idem est.
Qed.

End beyond. (* I16.Width.Law.beyond *)

Module representation. (* I16.Width.Law.representation *)

(* I16.Width.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W16.Law.representation.nat0.fast.boundedness.
Qed.

(* I16.Width.Law.representation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso Word.W16.Law.representation.nat0.fast.reduction.
Qed.

Module highest. (* I16.Width.Law.representation.highest *)

(* I16.Width.Law.representation.highest.clear *)
Theorem clear
  : \forall (x : Bits),
      bit.highest x = Bit.Zero ->
      (represent.nat0.fast x < (half \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W16.Law.representation.nat0.fast.highest.clear.
Qed.

(* I16.Width.Law.representation.highest.set *)
Theorem set
  : \forall (x : Bits),
      bit.highest x = Bit.One ->
      ((half \into \Nat0.Fast) <= represent.nat0.fast x)%nat0_fast.
Proof.
  ipso Word.W16.Law.representation.nat0.fast.highest.set.
Qed.

End highest. (* I16.Width.Law.representation.highest *)

Module shifting. (* I16.Width.Law.representation.shifting *)

Module right. (* I16.Width.Law.representation.shifting.right *)

(* I16.Width.Law.representation.shifting.right.halving *)
Theorem halving
  : \forall (x : Bits),
      (represent.nat0.fast (shift.right x 1)
        = Nat0.Fast.halve (represent.nat0.fast x)
          \add ((bit.highest x) \into \Nat0.Fast) \mul (half \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  ipso (Word.W16.Law.representation.nat0.fast.halving.signed x).
Qed.

End right. (* I16.Width.Law.representation.shifting.right *)

End shifting. (* I16.Width.Law.representation.shifting *)

End representation. (* I16.Width.Law.representation *)

Module interpretation. (* I16.Width.Law.interpretation *)

(* I16.Width.Law.interpretation.section *)
Theorem section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  ipso Word.W16.Law.interpretation.nat0.fast.section.
Qed.

End interpretation. (* I16.Width.Law.interpretation *)

End Law. (* I16.Width.Law *)

End Width. (* I16.Width *)

Include Signed.Model Width.

#[export]
Abbreviation I16 := T.

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_i16_scope.
#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_i16_scope.
#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_i16_scope.
#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_i16_scope.
#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_i16_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_i16_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_i16_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_i16_scope.


#[local]
Open Scope principia_i16_scope.

Module hash. (* I16.hash *)

(* [x] read into a hasher as the bits of its word, by [Word.W16.hash.absorb]. *)
(* I16.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> I16 -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : I16) (s : S) .
  match x with
  | introduction w => Word.W16.hash.absorb w s
  end.

End hash. (* I16.hash *)

#[export]
Instance I16_comparable
  : Comparable I16 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := I16.Law.equality.reflection |}.

#[export]
Instance I16_hash
  : Hash I16 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance I16_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := I16.Law.order.strict.reflection
   ; Ordered.irreflexivity := I16.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @I16.Law.order.strict.transitivity
   ; Ordered.trichotomy    := I16.Law.order.strict.trichotomy |}.

End I16. (* I16 *)

#[export]
Abbreviation I16 := I16.T.

Export (notations) I16.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [100%i16], [(-100)%i16] or [0x7F%i16], and a closed one prints
 * in decimal.
 *)
#[global]
Number Notation I16 I16.interpret.numeral I16.represent.numeral
  : principia_i16_scope.

#[global]
Bind Scope principia_i16_scope with I16.

#[export]
Existing Instance I16.T_add.
#[export]
Existing Instance I16.T_div.
#[export]
Existing Instance I16.T_into_bin_signed.
#[export]
Existing Instance I16.T_modulo.
#[export]
Existing Instance I16.T_mul.
#[export]
Existing Instance I16.T_negate.
#[export]
Existing Instance I16.T_sub.
#[export]
Existing Instance I16.I16_comparable.
#[export]
Existing Instance I16.I16_hash.
#[export]
Existing Instance I16.I16_ordered.

#[export]
Instance I16_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive I16.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance I16_add_monoid
  : Monoid (\add) I16.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := I16.Law.addition.associativity |} |}
   ; Monoid.identity := I16.Law.addition.identity |}.

#[export]
Instance I16_mul_monoid
  : Monoid (\mul) I16.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := I16.Law.multiplication.associativity |} |}
   ; Monoid.identity := I16.Law.multiplication.identity |}.

#[export]
Instance I16_add_commutative
  : Commutative (A := I16) (\add) :=
  {| Commutative.commutativity := I16.Law.addition.commutativity |}.

#[export]
Instance I16_mul_commutative
  : Commutative (A := I16) (\mul) :=
  {| Commutative.commutativity := I16.Law.multiplication.commutativity |}.

#[export]
Instance I16_add_group
  : Group (\add) I16.Zero (\negate) :=
  {| Group.monoid := I16_add_monoid
   ; Group.inverse := I16.Law.addition.inverse |}.

#[export]
Instance I16_add_abelian_group
  : Group.Abelian (\add) I16.Zero (\negate) :=
  {| Group.Abelian.group := I16_add_group
   ; Group.Abelian.commutativity := I16_add_commutative |}.

#[export]
Instance I16_ring
  : Ring (\add) I16.Zero (\negate) (\mul) I16.One :=
  {| Ring.abelian_group := I16_add_abelian_group
   ; Ring.monoid := I16_mul_monoid
   ; Ring.distributivity
      := {| Distributive.distributivity := I16.Law.multiplication.distributivity.over.addition |}
        |}.
