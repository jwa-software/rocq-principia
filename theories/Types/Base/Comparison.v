(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Comparison. (* Comparison *)

(* The answer of a three-way comparison,
 * read as "the first argument is ... the second".
 *)
(* Comparison.T *)
Inductive T : Type :=
  | Less : T
  | Equal : T
  | Greater : T.

Abbreviation Comparison := T.

(* Comparison.induction *)
(* [forall (P : Comparison -> Prop),
 *    P Less -> P Equal -> P Greater -> forall (c : Comparison), P c]
 *)
Definition induction
  : forall (P : Comparison -> Prop),
      P Less ->
      P Equal ->
      P Greater ->
      forall (c : Comparison), P c
  := fun (P : Comparison -> Prop)
      (less : P Less)
      (equal : P Equal)
      (greater : P Greater)
      (c : Comparison) .
      match c with
      | Less    => less
      | Equal   => equal
      | Greater => greater
      end.

(* Comparison.transpose *)
(* [Comparison -> Comparison] *)
Definition transpose := fun (c : Comparison) .
  match c with
  | Less    => Greater
  | Equal   => Equal
  | Greater => Less
  end.

(* Comparison.equal_to *)
(* [Comparison -> Comparison -> Bool] *)
Definition equal_to := fun (c1 : Comparison) (c2 : Comparison) .
  match c1, c2 with
  | Less,    Less    => true
  | Equal,   Equal   => true
  | Greater, Greater => true
  | _,       _       => false
  end.

Module Law. (* Comparison.Law *)

Module transposition. (* Comparison.Law.transposition *)

(* Comparison.Law.transposition.involution *)
Theorem involution
  : forall (c : Comparison), transpose (transpose c) = c.
Proof.
  intros c.
  match c with | | | end; quod idem est.
Qed.

End transposition. (* Comparison.Law.transposition *)

Module equality. (* Comparison.Law.equality *)

(* Comparison.Law.equality.reflection *)
Theorem reflection
  : forall (c1 : Comparison) (c2 : Comparison), equal_to c1 c2 = true <-> c1 = c2.
Proof.
  intros c1 c2.
  match &c1 with | | | end; match &c2 with | | | end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Comparison.Law.equality.reflection) :: known ().

End equality. (* Comparison.Law.equality *)

End Law. (* Comparison.Law *)

Instance Comparison_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := Comparison.Law.equality.reflection |}.

End Comparison. (* Comparison *)

Abbreviation Comparison := Comparison.T.

Existing Instance Comparison.Comparison_comparable.
