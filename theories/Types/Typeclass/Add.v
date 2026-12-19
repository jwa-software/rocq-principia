(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Add. (* Add *)

(* An operation [add] from a value of [L] and one of [R] to one of [O]. It states no law: the laws
 * of an addition are those of the classes of [Algebra] over [(\add)].
 *)
(* Add.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { add : L -> R -> O }.

#[global]
Arguments add : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Add := T.

End Add. (* Add *)

#[export]
Abbreviation Add := Add.T.

(* [m \add n] and [m + n] are the sum of [m] and [n]; [(\add)] is the operation by itself. *)
#[global]
Notation "( \add )" := Add.add
  : principia_type_scope.
#[global]
Notation "m \add n" := (Add.add m n) (only parsing)
  : principia_type_scope.
#[global]
Notation "m + n" := (Add.add m n)
  : principia_type_scope.
#[global]
Notation "( + )" := Add.add (only parsing)
  : principia_type_scope.
