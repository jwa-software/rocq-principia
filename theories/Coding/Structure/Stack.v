(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.

Module Stack. (* Stack *)

(* [Stack] is the name programs give [List] when only its head is reached:
 * [push] puts an element there, [top] reads it and [pop] takes it off. Each
 * name below is an abbreviation of that list operation, so a law of the one
 * is a law of the other.
 *)
#[export]
Abbreviation T := List.T.

#[export]
Abbreviation Stack := T.

#[export]
Abbreviation empty := List.Nil.

#[export]
Abbreviation push := List.Cons.

#[export]
Abbreviation top := List.head.

#[export]
Abbreviation pop := List.pop.

Module Law. (* Stack.Law *)

Module pushing. (* Stack.Law.pushing *)

(* Stack.Law.pushing.retrieval *)
Theorem retrieval : \forall {A : \Universe} (a : A) (s : Stack A), top (push a s) = Some a.
Proof.
  intros A a s.
  quod idem est.
Qed.

End pushing. (* Stack.Law.pushing *)

Module popping. (* Stack.Law.popping *)

Module inversion. (* Stack.Law.popping.inversion *)

(* Stack.Law.popping.inversion.pushing *)
Theorem pushing
  : \forall {A : \Universe} (a : A) (s : Stack A), pop (push a s) = Some (a \product s).
Proof.
  intros A a s.
  quod idem est.
Qed.

End inversion. (* Stack.Law.popping.inversion *)

End popping. (* Stack.Law.popping *)

End Law. (* Stack.Law *)

End Stack. (* Stack *)

#[export]
Abbreviation Stack := Stack.T.
