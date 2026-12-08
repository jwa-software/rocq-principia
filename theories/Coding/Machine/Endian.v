(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Endian. (* Endian *)

(* The order in which the bytes of a word are laid out: [Little] puts the
 * least significant byte first, [Big] the most significant.
 *)
(* Endian.T *)
Inductive T : Type :=
  | Little : T
  | Big : T.

Abbreviation Endian := T.

(* Endian.equal_to *)
(* [Endian -> Endian -> Bool] *)
Definition equal_to := fun (e1 : Endian) (e2 : Endian) .
  match e1, e2 with
  | Little, Little => true
  | Big,    Big    => true
  | _,      _      => false
  end.

Module Law. (* Endian.Law *)

Module equality. (* Endian.Law.equality *)

(* Endian.Law.equality.reflection *)
Theorem reflection
  : forall (e1 : Endian) (e2 : Endian), equal_to e1 e2 = true <-> e1 = e2.
Proof.
  intros e1 e2.
  match &e1 with | | end; match &e2 with | | end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Endian.Law.equality.reflection) :: known ().

End equality. (* Endian.Law.equality *)

End Law. (* Endian.Law *)

Instance Endian_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := Endian.Law.equality.reflection |}.

End Endian. (* Endian *)

Abbreviation Endian := Endian.T.

Existing Instance Endian.Endian_comparable.
