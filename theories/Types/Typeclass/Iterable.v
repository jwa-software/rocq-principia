(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Export Types.Typeclass.Iterator.

Module Iterable. (* Iterable *)

(* A collection of [C] is iterable over elements of [A] when [seed] turns it into the starting
 * state of an iterator, which then yields its elements.
 *)
(* Iterable.T *)
Class T (C : Type) (A : Type) : Type :=
  { State
    : Type
  ; seed
    : C -> State
  ; iterator
    :: Iterator State A }.

Abbreviation Iterable := T.

End Iterable. (* Iterable *)

Abbreviation Iterable := Iterable.T.

#[export] Existing Instance Iterable.iterator.
