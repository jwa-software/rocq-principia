(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Mul. (* Mul *)

(* An operation [mul] from a value of [L] and one of [R] to one of [O]. It states no law: the laws
 * of a multiplication are those of the classes of [Algebra] over [(\mul)].
 *)
(* Mul.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { mul : L -> R -> O }.

Arguments mul : simpl never.

#[global] Hint Mode T ! ! - : typeclass_instances.

Abbreviation Mul := T.

End Mul. (* Mul *)

Abbreviation Mul := Mul.T.

(* [m \mul n] and [m * n] are the product of [m] and [n]; [(\mul)] is the operation by itself. *)
Notation "( \mul )" := Mul.mul
  : principia_type_scope.
Notation "m \mul n" := (Mul.mul m n) (only parsing)
  : principia_type_scope.
Notation "m * n" := (Mul.mul m n)
  : principia_type_scope.
