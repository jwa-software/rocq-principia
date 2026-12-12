(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.

Module Hasher. (* Hasher *)

(* A hasher reads bits, each written as a [Bool], one at a time into a
 * state of type [S]: it starts from [initial], takes each bit by [absorb],
 * and gives its code by [squeeze]. Each hasher has a state type of its own,
 * and its instance is found by that type.
 *)
(* Hasher.T *)
Class T (S : \Universe) (Code : \Universe) : \Universe :=
  { initial
    : S
  ; absorb
    : \Bool -> S -> S
  ; squeeze
    : S -> Code }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Hasher := T.

End Hasher. (* Hasher *)

#[export]
Abbreviation Hasher := Hasher.T.
