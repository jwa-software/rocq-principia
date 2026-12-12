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
Class T (C : \Universe) (A : \Universe) : \Universe :=
  { State
    : \Universe
  ; seed
    : C -> State
  ; iterator
    :: Iterator State A }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Iterable := T.

End Iterable. (* Iterable *)

#[export]
Abbreviation Iterable := Iterable.T.

#[export]
Existing Instance Iterable.iterator.
