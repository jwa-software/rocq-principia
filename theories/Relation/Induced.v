(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Irreflexive.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.

Module Induced. (* Induced *)

(* [y] is below [x] under [Induced R f] exactly when [f y] is below [f x]
 * under [R].
 *)
(* Induced.T *)
(* [\forall {A : \Universe} {B : \Universe}, (B -> B -> \Prop) -> (A -> B) -> A -> A -> \Prop] *)
Definition T :=
  \fun {A : \Universe} {B : \Universe}
    (R : B -> B -> \Prop) (f : A -> B) (y : A) (x : A) .
    (R (f y) (f x)).

#[export]
Abbreviation Induced := T.

Module Law. (* Induced.Law *)

(* Induced.Law.introduction *)
Theorem introduction
  : \forall {A : \Universe} {B : \Universe} {R : B -> B -> \Prop} {f : A -> B} {y : A} {x : A},
      R (f y) (f x) -> Induced R f y x.
Proof.
  ut supra.
Qed.

(* Induced.Law.elimination *)
Theorem elimination
  : \forall {A : \Universe} {B : \Universe} {R : B -> B -> \Prop} {f : A -> B} {y : A} {x : A},
      Induced R f y x -> R (f y) (f x).
Proof.
  ut supra.
Qed.

(* Each property below passes from [R] to [Induced R f], since a law of
 * [Induced R f] at [x] and [y] is the law of [R] at [f x] and [f y].
 * Antisymmetry does not pass unless [f] is injective. They are theorems
 * rather than instances, as [WF.induced.preservation] is.
 *)

(* Induced.Law.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {B : \Universe} (R : B -> B -> \Prop) (f : A -> B),
      Reflexive R -> Reflexive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Reflexive.reflexivity := \fun (x : A) . Reflexive.reflexivity (f x) |}.
Qed.

(* Induced.Law.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {B : \Universe} (R : B -> B -> \Prop) (f : A -> B),
      Irreflexive R -> Irreflexive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Irreflexive.irreflexivity := \fun (x : A) . Irreflexive.irreflexivity (f x) |}.
Qed.

(* Induced.Law.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {B : \Universe} (R : B -> B -> \Prop) (f : A -> B),
      Symmetric R -> Symmetric (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Symmetric.symmetry :=
            \fun (x : A) (y : A) (h : Induced R f x y) .
              Symmetric.symmetry (f x) (f y) (elimination h) |}.
Qed.

(* Induced.Law.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {B : \Universe} (R : B -> B -> \Prop) (f : A -> B),
      Transitive R -> Transitive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Transitive.transitivity :=
            \fun (x : A) (y : A) (z : A) (h : Induced R f x y) (k : Induced R f y z) .
              Transitive.transitivity (f x) (f y) (f z)
                (elimination h) (elimination k) |}.
Qed.

End Law. (* Induced.Law *)

End Induced. (* Induced *)

#[export]
Abbreviation Induced := Induced.T.
