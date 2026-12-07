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
Abbreviation T := List.Heterogeneous.T.

Abbreviation Tuple := T.

Abbreviation Element := List.Heterogeneous.Element.

Abbreviation get := List.Heterogeneous.get.

Abbreviation concat := List.Heterogeneous.concat.

Abbreviation split := List.Heterogeneous.split.

Module convert := List.Heterogeneous.convert. (* Tuple.convert *)

Module conversion := List.Heterogeneous.conversion. (* Tuple.conversion *)

Module retrieval := List.Heterogeneous.retrieval. (* Tuple.retrieval *)

Module concatenation := List.Heterogeneous.concatenation. (* Tuple.concatenation *)

Module splitting := List.Heterogeneous.splitting. (* Tuple.splitting *)

(* Tuple.first *)
(* [forall {A : Type} {types : List Type}, Tuple (A :: types) -> A] *)
Definition first := fun {A : Type} {types : List Type} (x : Tuple (A :: types)%list) .
  match x with
  | Product.introduction a _ => a
  end.

(* Tuple.rest *)
(* [forall {A : Type} {types : List Type}, Tuple (A :: types) -> Tuple types] *)
Definition rest := fun {A : Type} {types : List Type} (x : Tuple (A :: types)%list) .
  match x with
  | Product.introduction _ x' => x'
  end.

Module projection. (* Tuple.projection *)

(* Tuple.projection.first *)
Theorem first
  : forall {A : Type} {types : List Type} (a : A) (x : Tuple types),
      Tuple.first (types := types) (Product.introduction a x) = a.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* Tuple.projection.rest *)
Theorem rest
  : forall {A : Type} {types : List Type} (a : A) (x : Tuple types),
      Tuple.rest (A := A) (Product.introduction a x) = x.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* A tuple of one place or more is its first element in front of the rest. *)
(* Tuple.projection.surjectivity *)
Theorem surjectivity
  : forall {A : Type} {types : List Type} (x : Tuple (A :: types)%list),
      Product.introduction (Tuple.first x) (Tuple.rest x) = x.
Proof.
  intros A types x.
  match &x with | a x' end.
  simpl Tuple.first, Tuple.rest in |- *.
  (* The two pairs differ only in how their second type is written,
   * [Tuple types] against its unfolding.
   *)
  quod idem est.
Qed.

End projection. (* Tuple.projection *)

End Tuple. (* Tuple *)

Abbreviation Tuple := Tuple.T.
