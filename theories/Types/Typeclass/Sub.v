(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Sub. (* Sub *)

(* An operation [sub] from a value of [L] and one of [R] to one of [O]. It states no law: each
 * type states its own.
 *)
(* Sub.T *)
Class T (L : \Universe) (R : \Universe) (O : \Universe) : \Universe :=
  { sub : L -> R -> O }.

#[global]
Arguments sub : simpl never.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Sub := T.

End Sub. (* Sub *)

#[export]
Abbreviation Sub := Sub.T.

(* [m \sub n] and [m - n] are the difference of [m] and [n]; [(\sub)] is the operation by
 * itself.
 *)
#[global]
Notation "( \sub )" := Sub.sub
  : principia_type_scope.
#[global]
Notation "m \sub n" := (Sub.sub m n) (only parsing)
  : principia_type_scope.
#[global]
Notation "m - n" := (Sub.sub m n)
  : principia_type_scope.
#[global]
Notation "( - )" := Sub.sub (only parsing)
  : principia_type_scope.
