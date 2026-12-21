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

Module represent. (* I8.Width.represent *)

Module nat0. (* I8.Width.represent.nat0 *)

(* I8.Width.represent.nat0.fast *)
Definition fast := Word.W8.represent.nat0.fast.

End nat0. (* I8.Width.represent.nat0 *)

End represent. (* I8.Width.represent *)

Module interpret. (* I8.Width.interpret *)

Module nat0. (* I8.Width.interpret.nat0 *)

(* I8.Width.interpret.nat0.fast *)
Definition fast := Word.W8.interpret.nat0.fast.

End nat0. (* I8.Width.interpret.nat0 *)

End interpret. (* I8.Width.interpret *)

Module shift. (* I8.Width.shift *)

(* I8.Width.shift.left *)
Definition left := Word.W8.shift.left.
(* I8.Width.shift.right *)
Definition right := Word.W8.shift.right.signed.

End shift. (* I8.Width.shift *)

Module Law. (* I8.Width.Law *)

Module half. (* I8.Width.Law.half *)

(* I8.Width.Law.half.exceedance *)
Theorem exceedance : (1 < (half \into \Nat0.Fast))%nat0_fast.
Proof.
  let proof strict := Ordered.reflection 1%nat0_fast (half \into \Nat0.Fast).
  ipso (modus aequans strict, (refl true)).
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

Module representation. (* I8.Width.Law.representation *)

(* I8.Width.Law.representation.boundedness *)
Theorem boundedness
  : \forall (x : Bits), (represent.nat0.fast x < (modulus \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W8.Law.representation.nat0.fast.boundedness.
Qed.

(* I8.Width.Law.representation.reduction *)
Theorem reduction
  : \forall (n : \Nat0.Fast),
      represent.nat0.fast (interpret.nat0.fast n) = (n \modulo modulus).
Proof.
  ipso Word.W8.Law.representation.nat0.fast.reduction.
Qed.

Module highest. (* I8.Width.Law.representation.highest *)

(* I8.Width.Law.representation.highest.clear *)
Theorem clear
  : \forall (x : Bits),
      bit.highest x = Bit.Zero ->
      (represent.nat0.fast x < (half \into \Nat0.Fast))%nat0_fast.
Proof.
  ipso Word.W8.Law.representation.nat0.fast.highest.clear.
Qed.

(* I8.Width.Law.representation.highest.set *)
Theorem set
  : \forall (x : Bits),
      bit.highest x = Bit.One ->
      ((half \into \Nat0.Fast) <= represent.nat0.fast x)%nat0_fast.
Proof.
  ipso Word.W8.Law.representation.nat0.fast.highest.set.
Qed.

End highest. (* I8.Width.Law.representation.highest *)

Module shifting. (* I8.Width.Law.representation.shifting *)

Module right. (* I8.Width.Law.representation.shifting.right *)

(* I8.Width.Law.representation.shifting.right.halving *)
Theorem halving
  : \forall (x : Bits),
      (represent.nat0.fast (shift.right x 1)
        = Nat0.Fast.halve (represent.nat0.fast x)
          \add ((bit.highest x) \into \Nat0.Fast) \mul (half \into \Nat0.Fast))%nat0_fast.
Proof.
  intro x.
  ipso (Word.W8.Law.representation.nat0.fast.halving.signed x).
Qed.

End right. (* I8.Width.Law.representation.shifting.right *)

End shifting. (* I8.Width.Law.representation.shifting *)

End representation. (* I8.Width.Law.representation *)

Module interpretation. (* I8.Width.Law.interpretation *)

(* I8.Width.Law.interpretation.section *)
Theorem section
  : \forall (x : Bits), interpret.nat0.fast (represent.nat0.fast x) = x.
Proof.
  ipso Word.W8.Law.interpretation.nat0.fast.section.
Qed.

End interpretation. (* I8.Width.Law.interpretation *)

End Law. (* I8.Width.Law *)

End Width. (* I8.Width *)

Include Signed.Model Width.

#[export]
Abbreviation I8 := T.

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_i8_scope.
#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_i8_scope.
#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_i8_scope.
#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_i8_scope.
#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_i8_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_i8_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_i8_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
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
Number Notation I8 I8.interpret.numeral I8.represent.numeral
  : principia_i8_scope.

#[global]
Bind Scope principia_i8_scope with I8.

#[export]
Existing Instance I8.T_add.
#[export]
Existing Instance I8.T_div.
#[export]
Existing Instance I8.T_into_bin_signed.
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
Instance I8_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive I8.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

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
