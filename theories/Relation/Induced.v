(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Irreflexive.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.

#[local]
Unset Elimination Schemes.

Module Induced. (* Induced *)

(* Let [A] and [B] be types, [R : B -> B -> \Prop] a binary relation
 * on [B], and [f : A -> B] a function from [A] to [B].
 * The application [Induced R f] returns the binary relation on [A]
 * induced by [R] along [f].
 * For any [y : A] and [x : A], [Induced R f y x] holds if and only if
 * [R (f y) (f x)] holds.
 *)
(* Induced.T *)
(* Type:
 *   [\forall {A : \Universe} {B : \Universe},
 *      (B -> B -> \Prop) -> (A -> B) -> A -> A -> \Prop]
 *
 * Schematic representation:
 *   [\forall {A : \Universe@{i}} {B : \Universe@{j}},
 *      (B -> B -> \Prop) ->
 *      (A -> B) ->
 *      (A -> A -> \Prop)]
 *)
Inductive T {A : \Universe} {B : \Universe} (R : B -> B -> \Prop) (f : A -> B) (y : A) (x : A)
  : \Prop :=
  | introduction : R (f y) (f x) -> T R f y x.

(* The relation, the function and the two values come from the expected type, which is
 * read before the proof given.
 *)
#[global]
Arguments Induced.introduction {A} {B} {R} {f} {y} {x} & r.

#[export]
Abbreviation Induced := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Induced.induction *)
Definition induction
  : \forall (A : \Universe) (B : \Universe) (R : B -> B -> \Prop) (f : A -> B) (y : A) (x : A)
      (P : T R f y x -> \Prop),
      (\forall (r : R (f y) (f x)), P (Induced.introduction r)) ->
      \forall (t : T R f y x), P t
  := \fun (A : \Universe) (B : \Universe) (R : B -> B -> \Prop) (f : A -> B) (y : A) (x : A)
      (P : T R f y x -> \Prop)
      (introduced : \forall (r : R (f y) (f x)), P (Induced.introduction r))
      (t : T R f y x) .
      match t with
      | Induced.introduction r => introduced r
      end.

Module Law. (* Induced.Law *)

(* To prove [Induced R f y x], it suffices to show that [R (f y) (f x)] holds. *)
(* Induced.Law.introduction *)
Theorem introduction
  : \forall {A : \Universe} {B : \Universe}
      {R : B -> B -> \Prop} {f : A -> B} {y : A} {x : A},
      R (f y) (f x) -> Induced R f y x.
Proof.
  intros A B R f y x r.
  ipso (Induced.introduction r).
Qed.

(* Given a proof of [Induced R f y x], we can conclude that [R (f y) (f x)] holds. *)
(* Induced.Law.elimination *)
Theorem elimination
  : \forall {A : \Universe} {B : \Universe}
      {R : B -> B -> \Prop} {f : A -> B} {y : A} {x : A},
      Induced R f y x -> R (f y) (f x).
Proof.
  intros A B R f y x h.
  match h : Induced with | introduction r end.
  ipso r.
Qed.

(* If [R] is reflexive, then [Induced R f x x] holds for every [x : A]. *)
(* Induced.Law.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {B : \Universe}
      (R : B -> B -> \Prop) (f : A -> B),
      Reflexive R -> Reflexive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Reflexive.reflexivity :=
          \fun (x : A) . Induced.introduction (Reflexive.reflexivity (f x)) |}.
Qed.

(* If [R] is irreflexive, then [Induced R f x x] does not hold for any [x : A]. *)
(* Induced.Law.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {B : \Universe}
      (R : B -> B -> \Prop) (f : A -> B),
      Irreflexive R -> Irreflexive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Irreflexive.irreflexivity :=
            \fun (x : A) (h : Induced R f x x) .
              Irreflexive.irreflexivity (f x) (elimination h) |}.
Qed.

(* If [R] is symmetric, then for any [x : A] and [y : A],
 * [Induced R f y x] holds whenever [Induced R f x y] holds.
 *)
(* Induced.Law.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {B : \Universe}
      (R : B -> B -> \Prop) (f : A -> B),
      Symmetric R -> Symmetric (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Symmetric.symmetry :=
            \fun (x : A) (y : A) (h : Induced R f x y) .
              Induced.introduction (Symmetric.symmetry (f x) (f y) (elimination h)) |}.
Qed.

(* If [R] is transitive, then for any [x : A], [y : A], and [z : A],
 * [Induced R f x z] holds whenever both [Induced R f x y] and [Induced R f y z] hold.
 *)
(* Induced.Law.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {B : \Universe}
      (R : B -> B -> \Prop) (f : A -> B),
      Transitive R -> Transitive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Transitive.transitivity :=
            \fun (x : A) (y : A) (z : A) (h : Induced R f x y) (k : Induced R f y z) .
              Induced.introduction
                (Transitive.transitivity (f x) (f y) (f z) (elimination h) (elimination k)) |}.
Qed.

End Law. (* Induced.Law *)

End Induced. (* Induced *)

#[export]
Abbreviation Induced := Induced.T.
