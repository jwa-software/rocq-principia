(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Unit.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.List.Heterogeneous.
From Principia Require Import Types.Former.Product.

Module Tuple. (* Tuple *)

(* [Tuple] is the name programs give [List.Heterogeneous]. Each name below is
 * that type's own given again, an abbreviation of its operation or an alias
 * of its module, so a law about the one is a law about the other.
 *)
#[export]
Abbreviation T := List.Heterogeneous.T.

#[export]
Abbreviation Tuple := T.

#[export]
Abbreviation Element := List.Heterogeneous.Element.

#[export]
Abbreviation get := List.Heterogeneous.get.

#[export]
Abbreviation concat := List.Heterogeneous.concat.

#[export]
Abbreviation split := List.Heterogeneous.split.

Module convert := List.Heterogeneous.convert. (* Tuple.convert *)

(* Tuple.first *)
(* [\forall {A : \Universe} {types : \List[\Universe]}, Tuple (A :: types) -> A] *)
Definition first := \fun {A : \Universe} {types : \List[\Universe]} (x : Tuple (A :: types)%list) .
  match x return A with
  | List.Heterogeneous.Nil e    => match e with end
  | List.Heterogeneous.Cons a _ => a
  end.

(* Tuple.rest *)
(* [\forall {A : \Universe} {types : \List[\Universe]}, Tuple (A :: types) -> Tuple types] *)
Definition rest := \fun {A : \Universe} {types : \List[\Universe]} (x : Tuple (A :: types)%list) .
  match x return Tuple types with
  | List.Heterogeneous.Nil e     => match e with end
  | List.Heterogeneous.Cons _ x' => x'
  end.

Module Law. (* Tuple.Law *)

Module conversion := List.Heterogeneous.Law.conversion. (* Tuple.Law.conversion *)

Module retrieval := List.Heterogeneous.Law.retrieval. (* Tuple.Law.retrieval *)

Module concatenation := List.Heterogeneous.Law.concatenation. (* Tuple.Law.concatenation *)

Module splitting := List.Heterogeneous.Law.splitting. (* Tuple.Law.splitting *)

Module projection. (* Tuple.Law.projection *)

(* Tuple.Law.projection.first *)
Theorem first
  : \forall {A : \Universe} {types : \List[\Universe]} (a : A) (x : Tuple types),
      Tuple.first (types := types) (a :: x)%list_heterogeneous = a.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* Tuple.Law.projection.rest *)
Theorem rest
  : \forall {A : \Universe} {types : \List[\Universe]} (a : A) (x : Tuple types),
      Tuple.rest (A := A) (a :: x)%list_heterogeneous = x.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* A tuple of one place or more is its first element in front of the rest. *)
(* Tuple.Law.projection.surjectivity *)
Theorem surjectivity
  : \forall {A : \Universe} {types : \List[\Universe]} (x : Tuple (A :: types)%list),
      List.Heterogeneous.Cons (types := (A :: types)%list) (Tuple.first x) (Tuple.rest x) = x.
Proof.
  intros A types x.
  match &x with | e | a x' end.
  - match &e with end.
  - unfold Tuple.first, Tuple.rest in |- *.
    quod idem est.
Qed.

End projection. (* Tuple.Law.projection *)

End Law. (* Tuple.Law *)

End Tuple. (* Tuple *)

#[export]
Abbreviation Tuple := Tuple.T.
