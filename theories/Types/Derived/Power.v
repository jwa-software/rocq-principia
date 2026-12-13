(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.

Import Nat.Fast.Bits.

(* The power of an element under an operation: [x] combined with itself a
 * number of times. The operation is an argument, since one type can carry
 * several, and the laws take the class it must belong to. Each power is
 * named by the type of its count.
 *)
Module Power. (* Power *)

(* [x] combined with itself [k] times, [k] counted from one, so no identity
 * is needed.
 *)
(* Power.nat *)
(* [\forall {A : \Universe}, (A -> A -> A) -> \Nat -> A -> A] *)
Fixpoint nat {A : \Universe} (op : A -> A -> A) (k : \Nat) (x : A) : A :=
  match k with
  | Nat.One          => x
  | Nat.Successor k' => op x (nat op k' x)
  end.

(* [op y y], a function so that [y] is computed once. *)
(* Power.square *)
(* [\forall {A : \Universe}, (A -> A -> A) -> A -> A] *)
Definition square := \fun {A : \Universe} (op : A -> A -> A) (y : A) . op y y.

Module nat. (* Power.nat *)

(* As [nat], squaring once per bit of [k], so that it costs as many steps as
 * [k] has bits.
 *)
(* Power.nat.fast *)
(* [\forall {A : \Universe}, (A -> A -> A) -> \Nat.Fast -> A -> A] *)
Fixpoint fast {A : \Universe} (op : A -> A -> A) (k : \Nat.Fast) (x : A) : A :=
  match k with
  | Nat.Fast.Unity   => x
  | (k' :: 0)%nat_fast => square op (fast op k' x)
  | (k' :: 1)%nat_fast => op x (square op (fast op k' x))
  end.

End nat. (* Power.nat *)

(* [x] combined with itself [k] times, [k] counted from zero, and [e] at
 * [0], so a monoid is needed.
 *)
(* Power.nat0 *)
(* [\forall {A : \Universe}, (A -> A -> A) -> A -> \Nat0 -> A -> A] *)
Definition nat0 := \fun {A : \Universe} (op : A -> A -> A) (e : A) (k : \Nat0) (x : A) .
  match k with
  | Nat0.Zero       => e
  | Nat0.Positive p => nat op p x
  end.

Module nat0. (* Power.nat0 *)

(* As [nat0], with the count in binary. *)
(* Power.nat0.fast *)
(* [\forall {A : \Universe}, (A -> A -> A) -> A -> \Nat0.Fast -> A -> A] *)
Definition fast := \fun {A : \Universe} (op : A -> A -> A) (e : A) (k : \Nat0.Fast) (x : A) .
  match k with
  | Nat0.Fast.Zero       => e
  | Nat0.Fast.Positive p => nat.fast op p x
  end.

End nat0. (* Power.nat0 *)

Module Law. (* Power.Law *)

Module nat. (* Power.Law.nat *)

(* Power.Law.nat.identity *)
Theorem identity
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (k : \Nat),
      nat op k e = e.
Proof.
  intros A op e M k.
  match k with | | k' by IH end per Nat.induction.
  - quod idem est.
  - simpl.
    leibniz &IH in |- *.
    match (Monoid.identity &e) with | l _ end.
    ipso &l.
Qed.

Module exponent. (* Power.Law.nat.exponent *)

(* Power.Law.nat.exponent.addition *)
Theorem addition
  : \forall {A : \Universe} {op : A -> A -> A} {Sg : Semi.Group op} (x : A) (a : \Nat) (b : \Nat),
      op (nat op a x) (nat op b x) = nat op (a \add b) x.
Proof.
  intros A op Sg x a b.
  match a with | | a' by IH end per Nat.induction.
  - quod idem est.
  - simpl.
    leibniz
      -> (Associative.associativity &x (nat &op &a' &x) (nat &op &b &x)),
      -> &IH
      in |- *.
    quod idem est.
Qed.

(* Power.Law.nat.exponent.multiplication *)
Theorem multiplication
  : \forall {A : \Universe} {op : A -> A -> A} {Sg : Semi.Group op} (x : A) (a : \Nat) (b : \Nat),
      nat op b (nat op a x) = nat op (a \mul b) x.
Proof.
  intros A op Sg x a b.
  match b with | | b' by IH end per Nat.induction.
  - leibniz (Nat.Law.multiplication.commutativity &a Nat.One) in |- *.
    quod idem est.
  - leibniz (Nat.Law.multiplication.commutativity &a (Nat.Successor &b')) in |- *.
    simpl.
    lemma unfolding : (Nat.Successor &b' \mul &a) = (&a \add (&b' \mul &a)).
    {
      quod idem est.
    }
    leibniz
      -> &unfolding,
      -> (Nat.Law.multiplication.commutativity &b' &a),
      -> &IH
      in |- *.
    ipso (addition &x &a (&a \mul &b')).
Qed.

End exponent. (* Power.Law.nat.exponent *)

(* Power.Law.nat.distributivity *)
Theorem distributivity
  : \forall {A : \Universe} {op : A -> A -> A} {Sg : Semi.Group op} {C : Commutative op}
      (x : A) (y : A) (a : \Nat),
      nat op a (op x y) = op (nat op a x) (nat op a y).
Proof.
  intros A op Sg C x y a.
  match a with | | a' by IH end per Nat.induction.
  - quod idem est.
  - simpl.
    leibniz &IH in |- *.
    ipso (Commutative.Law.interchange &x &y (nat &op &a' &x) (nat &op &a' &y)).
Qed.

(* Power.Law.nat.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {op : A -> A -> A} {I : Idempotent op} (x : A) (a : \Nat),
      nat op a x = x.
Proof.
  intros A op I x a.
  match a with | | a' by IH end per Nat.induction.
  - quod idem est.
  - simpl.
    leibniz &IH in |- *.
    ipso (Idempotent.idempotence &x).
Qed.

(* Power.Law.nat.replication *)
Theorem replication
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A) (a : \Nat),
      nat op a x = List.fold.right op e (List.replicate.nat a x).
Proof.
  intros A op e M x a.
  match a with | | a' by IH end per Nat.induction.
  - apply \delta-reduction nat to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (Monoid.identity &x) with | _ r end.
    ipso &r.
  - simpl.
    leibniz
      -> (List.Law.replication.nat.case.recurrence &a' &x),
      -> (List.Law.folding.right.case.recurrence &op &e &x (List.replicate.nat &a' &x))
      in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

(* Power.Law.nat.specialization *)
Theorem specialization
  : \forall (m : \Nat) (k : \Nat), nat (\mul) k m = (m \pow k).
Proof.
  intros m k.
  match k with | | k' by IH end per Nat.induction.
  - quod idem est.
  - simpl.
    leibniz &IH in |- *.
    quod idem est.
Qed.

Module fast. (* Power.Law.nat.fast *)

(* Squaring regroups the operands, so the agreement with [nat] needs
 * associativity.
 *)
(* Power.Law.nat.fast.conversion *)
Theorem conversion
  : \forall {A : \Universe} {op : A -> A -> A} {Sg : Semi.Group op} (x : A) (k : \Nat.Fast),
      nat.fast op k x = nat op (Nat.Fast.convert.into.nat k) x.
Proof.
  intros A op Sg x k.
  match k with | | k' by IH | k' by IH end per Nat.Fast.induction.
  - quod idem est.
  - simpl.
    unfold square in |- *.
    leibniz &IH in |- *.
    ipso (nat.exponent.addition &x (Nat.Fast.convert.into.nat &k') (Nat.Fast.convert.into.nat &k')).
  - simpl.
    unfold square in |- *.
    leibniz &IH in |- *.
    leibniz
      (nat.exponent.addition &x (Nat.Fast.convert.into.nat &k') (Nat.Fast.convert.into.nat &k'))
      in |- *.
    quod idem est.
Qed.

(* Unlike [conversion], this needs no associativity: each square of [x] is
 * [x] already.
 *)
(* Power.Law.nat.fast.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {op : A -> A -> A} {I : Idempotent op} (x : A) (k : \Nat.Fast),
      nat.fast op k x = x.
Proof.
  intros A op I x k.
  match k with | | k' by IH | k' by IH end per Nat.Fast.induction.
  - quod idem est.
  - simpl.
    unfold square in |- *.
    leibniz &IH in |- *.
    ipso (Idempotent.idempotence &x).
  - simpl.
    unfold square in |- *.
    leibniz &IH in |- *.
    leibniz (Idempotent.idempotence &x) in |- *.
    ipso (Idempotent.idempotence &x).
Qed.

(* Power.Law.nat.fast.specialization *)
Theorem specialization
  : \forall (m : \Nat.Fast) (k : \Nat.Fast), nat.fast (\mul) k m = (m \pow k).
Proof.
  intros m k.
  match k with | | k' by IH | k' by IH end per Nat.Fast.induction.
  - quod idem est.
  - simpl.
    leibniz &IH in |- *.
    quod idem est.
  - simpl.
    leibniz &IH in |- *.
    quod idem est.
Qed.

End fast. (* Power.Law.nat.fast *)

End nat. (* Power.Law.nat *)

Module nat0. (* Power.Law.nat0 *)

(* Power.Law.nat0.identity *)
Theorem identity
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (k : \Nat0),
      nat0 op e k e = e.
Proof.
  intros A op e M k.
  match k with | | p end; simpl.
  - quod idem est.
  - ipso (nat.identity &p).
Qed.

Module exponent. (* Power.Law.nat0.exponent *)

(* Power.Law.nat0.exponent.addition *)
Theorem addition
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A) (a : \Nat0)
      (b : \Nat0),
      op (nat0 op e a x) (nat0 op e b x) = nat0 op e (a \add b) x.
Proof.
  intros A op e M x a b.
  match a with | | p end; match b with | | q end; simpl.
  - match (Monoid.identity &e) with | l _ end.
    ipso &l.
  - match (Monoid.identity (nat &op &q &x)) with | l _ end.
    ipso &l.
  - match (Monoid.identity (nat &op &p &x)) with | _ r end.
    ipso &r.
  - ipso (nat.exponent.addition &x &p &q).
Qed.

(* Power.Law.nat0.exponent.multiplication *)
Theorem multiplication
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A) (a : \Nat0)
      (b : \Nat0),
      nat0 op e b (nat0 op e a x) = nat0 op e (a \mul b) x.
Proof.
  intros A op e M x a b.
  match a with | | p end; match b with | | q end; simpl.
  - quod idem est.
  - ipso (nat.identity &q).
  - quod idem est.
  - ipso (nat.exponent.multiplication &x &p &q).
Qed.

End exponent. (* Power.Law.nat0.exponent *)

(* Power.Law.nat0.distributivity *)
Theorem distributivity
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} {C : Commutative op}
      (x : A) (y : A) (a : \Nat0),
      nat0 op e a (op x y) = op (nat0 op e a x) (nat0 op e a y).
Proof.
  intros A op e M C x y a.
  match a with | | p end; simpl.
  - match (Monoid.identity &e) with | l _ end.
    ipso &l.
  - ipso (nat.distributivity &x &y &p).
Qed.

(* Power.Law.nat0.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {I : Idempotent op} (x : A) (a : \Nat0),
      \neg (a = Nat0.Zero) -> nat0 op e a x = x.
Proof.
  intros A op e I x a h.
  match a with | | p end.
  - ex (&h (Identity.reflexivity Nat0.Zero)) quodlibet.
  - simpl.
    ipso (nat.idempotence &x &p).
Qed.

(* Under an idempotent operation only whether the count is [0] matters, so
 * the count can be replaced by its indicator. The indicator reduces on [0]
 * and on [Nat0.Positive p] alike, its test being [==] of
 * [Nat0], so each case holds by computation.
 *)
(* Power.Law.nat0.support *)
Theorem support
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {I : Idempotent op} (x : A) (a : \Nat0),
      nat0 op e a x = nat0 op e (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) a) x.
Proof.
  intros A op e I x a.
  match a with | | p end.
  - quod idem est.
  - ipso (nat.idempotence &x &p).
Qed.

(* [List.Law.replication.specification] turns [List.replicate] into
 * [List.replicate.nat], which [nat.replication] is stated with.
 *)
(* Power.Law.nat0.replication *)
Theorem replication
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A) (a : \Nat0),
      nat0 op e a x
      = List.fold.right op e (List.replicate (Nat0.Fast.convert.from.nat0 a) x).
Proof.
  intros A op e M x a.
  match a with | | p end.
  - quod idem est.
  - lemma power : nat0 &op &e (Nat0.Positive &p) &x = nat &op &p &x.
    {
      quod idem est.
    }
    lemma count
      : Nat0.Fast.convert.from.nat0 (Nat0.Positive &p)
        = Nat0.Fast.Positive (Nat.Fast.convert.from.nat &p).
    {
      quod idem est.
    }
    leibniz
      -> &power,
      -> &count,
      -> (List.Law.replication.specification (Nat.Fast.convert.from.nat &p) &x),
      -> (Nat.Fast.Law.conversion.retraction &p)
      in |- *.
    ipso (nat.replication &x &p).
Qed.

(* Power.Law.nat0.specialization *)
Theorem specialization
  : \forall (m : \Nat0) (k : \Nat0),
      nat0 (\mul) (Nat0.Positive Nat.One) k m = (m \pow k).
Proof.
  intros m k.
  match k with | | q end.
  - quod idem est.
  - unfold nat0, (_ \pow _) in |- *.
    match m with | | p end.
    + match q with | | q' end; quod idem est.
    + match q with | | q' by IH end per Nat.induction.
      * quod idem est.
      * simpl.
        leibniz &IH in |- *.
        quod idem est.
Qed.

Module fast. (* Power.Law.nat0.fast *)

(* Power.Law.nat0.fast.conversion *)
Theorem conversion
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {Sg : Semi.Group op} (x : A)
      (k : \Nat0.Fast),
      nat0.fast op e k x = nat0 op e (Nat0.Fast.convert.into.nat0 k) x.
Proof.
  intros A op e Sg x k.
  match k with | | p end; simpl.
  - quod idem est.
  - ipso (nat.fast.conversion &x &p).
Qed.

(* Power.Law.nat0.fast.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {I : Idempotent op} (x : A) (a : \Nat0.Fast),
      \neg (a = Nat0.Fast.Zero) -> nat0.fast op e a x = x.
Proof.
  intros A op e I x a h.
  match a with | | p end.
  - ex (&h (Identity.reflexivity Nat0.Fast.Zero)) quodlibet.
  - simpl.
    ipso (nat.fast.idempotence &x &p).
Qed.

(* As [nat0.support], the indicator of a [Nat0.Fast] reducing on [0] and on
 * [Nat0.Fast.Positive p] alike through [==] of [Nat0.Fast].
 *)
(* Power.Law.nat0.fast.support *)
Theorem support
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {I : Idempotent op} (x : A) (a : \Nat0.Fast),
      nat0.fast op e a x
        = nat0.fast op e (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) a) x.
Proof.
  intros A op e I x a.
  match a with | | p end.
  - quod idem est.
  - ipso (nat.fast.idempotence &x &p).
Qed.

(* Power.Law.nat0.fast.specialization *)
Theorem specialization
  : \forall (m : \Nat0.Fast) (k : \Nat0.Fast),
      nat0.fast (\mul) (Nat0.Fast.Positive Nat.Fast.Unity) k m = (m \pow k).
Proof.
  intros m k.
  match k with | | q end.
  - quod idem est.
  - unfold nat0.fast, (_ \pow _) in |- *.
    match m with | | p end.
    + match q with | | q' by IH | q' by IH end per Nat.Fast.induction.
      * quod idem est.
      * simpl.
        leibniz &IH in |- *.
        quod idem est.
      * quod idem est.
    + match q with | | q' by IH | q' by IH end per Nat.Fast.induction.
      * quod idem est.
      * simpl.
        leibniz &IH in |- *.
        quod idem est.
      * simpl.
        leibniz &IH in |- *.
        quod idem est.
Qed.

End fast. (* Power.Law.nat0.fast *)

End nat0. (* Power.Law.nat0 *)

End Law. (* Power.Law *)

End Power. (* Power *)
