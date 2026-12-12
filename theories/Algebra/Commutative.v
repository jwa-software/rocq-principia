(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.

Module Commutative. (* Commutative *)

(* Commutative.T *)
Class T {A : \Universe} (op : A -> A -> A) : \Prop :=
  { commutativity
    : \forall (x : A) (y : A), op x y = op y x }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Commutative := T.

Module Law. (* Commutative.Law *)

(* Inside [left] and [right] the field is written [Commutative.commutativity],
 * so that it never reads as the law being proved.
 *)
Module left. (* Commutative.Law.left *)

(* Commutative.Law.left.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {op : A -> A -> A} {S : Semi.Group op} {C : Commutative op}
      (x : A) (y : A) (z : A),
      op x (op y z) = op y (op x z).
Proof.
  intros A op S C x y z.
  euclid &op &x (&op &y &z)
    = &op (&op &x &y) &z   per Associative.associativity &x &y &z
    = &op (&op &y &x) &z   per Commutative.commutativity &x &y
    = &op &y (&op &x &z)   per Associative.associativity &y &x &z.
Qed.

End left. (* Commutative.Law.left *)

Module right. (* Commutative.Law.right *)

(* Commutative.Law.right.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {op : A -> A -> A} {S : Semi.Group op} {C : Commutative op}
      (x : A) (y : A) (z : A),
      op (op x y) z = op (op x z) y.
Proof.
  intros A op S C x y z.
  euclid &op (&op &x &y) &z
    = &op &x (&op &y &z)   per Associative.associativity &x &y &z
    = &op &x (&op &z &y)   per Commutative.commutativity &y &z
    = &op (&op &x &z) &y   per Associative.associativity &x &z &y.
Qed.

End right. (* Commutative.Law.right *)

(* Four operands in two pairs trade their inner members: the medial law. *)
(* Commutative.Law.interchange *)
Theorem interchange
  : \forall {A : \Universe} {op : A -> A -> A} {S : Semi.Group op} {C : Commutative op}
      (w : A) (x : A) (y : A) (z : A),
      op (op w x) (op y z) = op (op w y) (op x z).
Proof.
  intros A op S C w x y z.
  euclid &op (&op &w &x) (&op &y &z)
    = &op &w (&op &x (&op &y &z))   per Associative.associativity &w &x (&op &y &z)
    = &op &w (&op &y (&op &x &z))   per left.commutativity &x &y &z
    = &op (&op &w &y) (&op &x &z)   per Associative.associativity &w &y (&op &x &z).
Qed.

End Law. (* Commutative.Law *)

End Commutative. (* Commutative *)

#[export]
Abbreviation Commutative := Commutative.T.
