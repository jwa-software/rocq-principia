(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Xor. (* Xor *)

(* An operation [xor] from a value of [L] and one of [R] to one of [O]. It states no law: the laws
 * of a xor are those of the classes of [Algebra] over [(\xor)].
 *)
(* Xor.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { xor : L -> R -> O }.

#[global]
Arguments xor : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Xor := T.

End Xor. (* Xor *)

#[export]
Abbreviation Xor := Xor.T.

(* [a \xor b] is the xor of the type of [a] and [b]; [(\xor)] is the operation by itself. *)
#[global]
Notation "( \xor )" := Xor.xor
  : principia_type_scope.
#[global]
Notation "a \xor b" := (Xor.xor a b)
  : principia_type_scope.
