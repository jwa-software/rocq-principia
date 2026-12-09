(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Algebra.Associative.
From Principia Require Import Algebra.Magma.
From Principia Require Import Core.All.

Module Semi. (* Semi *)

Module Group. (* Semi.Group *)

(* Semi.Group.T *)
Class T {A : Type} (op : A -> A -> A) : Prop :=
  { magma
    :: Magma op
  ; associativity
    :: Associative op }.

Abbreviation Group := T.

Module Law. (* Semi.Group.Law *)

(* Semi.Group.Law.reassociation *)
Theorem reassociation
  : forall {A : Type} {op : A -> A -> A} {S : Group op} (w : A) (x : A) (y : A) (z : A),
      op (op w x) (op y z) = op w (op (op x y) z).
Proof.
  intros A op S w x y z.
  leibniz
    (Associative.associativity &w &x (&op &y &z)),
    <- (Associative.associativity &x &y &z)
    in |- *.
  quod idem est.
Qed.

End Law. (* Semi.Group.Law *)

End Group. (* Semi.Group *)

Abbreviation Group := Group.T.

End Semi. (* Semi *)

#[export] Existing Instance Semi.Group.magma.
#[export] Existing Instance Semi.Group.associativity.
