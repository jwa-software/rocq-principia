(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Field.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.

(* Whether a value of a semiring differs from [zero], and the two values that
 * carry the answer back into the semiring. [zero] and [one] are arguments,
 * since one type can carry several semirings; the test of equality is found
 * through [Comparable].
 *)
Module Support. (* Support *)

(* [true] when [x] is not [zero]. *)
(* Support.test *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> A -> Bool] *)
Definition test := fun {A : \Universe} {C : Comparable A}
                    (zero : A) (x : A) .
  \not (x == zero).

(* [one] for [true] and [zero] for [false]: the Iverson bracket, read in a
 * semiring.
 *)
(* Support.iverson *)
(* [\forall {A : \Universe}, A -> A -> Bool -> A] *)
Definition iverson := fun {A : \Universe} (zero : A) (one : A) (b : Bool) .
  match b with
  | Bool.true  => one
  | Bool.false => zero
  end.

(* [one] where [x] is in the support, [zero] elsewhere. *)
(* Support.Law.indicator *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> A -> A -> A] *)
Definition indicator := fun {A : \Universe} {C : Comparable A}
                          (zero : A) (one : A) (x : A) .
  iverson zero one (test zero x).

Module complement. (* Support.complement *)

(* [zero] where [x] is in the support, [one] elsewhere. *)
(* Support.complement.indicator *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> A -> A -> A] *)
Definition indicator := fun {A : \Universe} {C : Comparable A}
                          (zero : A) (one : A) (x : A) .
  iverson zero one (\not (test zero x)).

End complement. (* Support.complement *)

Module Law. (* Support.Law *)

Module testing. (* Support.Law.testing *)

(* Support.Law.testing.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (zero : A) (x : A),
      test zero x = true \Biconditional \neg (x = zero).
Proof.
  intros A C zero x.
  simpl test in |- *.
  let proof r := Setoid.Decidable.Law.equality.refutation &x &zero.
  match (&x == &zero) with | | end; simpl (\not _) in |- *.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      let proof t := modus aequans &r, &n.
      ex &t quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans &r, (Identity.reflexivity false)).
    + intro n.
      quod idem est.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Support.Law.testing.reflection) :: known ().

(* Support.Law.testing.refutation *)
Theorem refutation
  : \forall {A : \Universe} {C : Comparable A} (zero : A) (x : A),
      test zero x = false \Biconditional x = zero.
Proof.
  intros A C zero x.
  simpl test in |- *.
  let proof r := Setoid.Decidable.reflection &x &zero.
  match (&x == &zero) with | | end; simpl (\not _) in |- *.
  - divide et impera.
    + intro e.
      ipso (modus aequans &r, (Identity.reflexivity true)).
    + intro e.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof t := modus aequans &r, &h.
      ex &t quodlibet.
Qed.

(* Every value is [zero] or is not, as [test] answers. *)
(* Support.Law.testing.decision *)
Theorem decision
  : \forall {A : \Universe} {C : Comparable A} (zero : A) (x : A), x = zero \Disjunction (\neg (x = zero)).
Proof.
  intros A C zero x.
  match (test &zero &x) with | | end |- t.
  - ipso (_ \disj (modus aequans (reflection &zero &x), &t)).
  - ipso ((modus aequans (refutation &zero &x), &t) \disj _).
Qed.

(* Without [\neg (one = zero)], [test zero one] is [false] where [true] is due.
 * The sum keeps a value in the support by [conicality], the product by
 * [integrality].
 *)
(* Support.Law.testing.homomorphism *)
Theorem homomorphism
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {N : Semi.Ring.Conical add zero mul one} {D : Semi.Ring.Integral add zero mul one}
      {C : Comparable A},
      \neg (one = zero)
      -> Semi.Ring.Homomorphism add zero mul one (\or) false (\and) true (test zero).
Proof.
  intros A add zero mul one N D C h.
  divide et impera.
  - divide et impera.
    divide et impera.
    + intros x y.
      match (test &zero &x) with | | end |- cx; match (test &zero &y) with | | end |- cy.
      * lemma n : \neg (&add &x &y = &zero).
        {
          intro e.
          match (Semi.Ring.Conical.conicality &x &y &e) with | hx _ end.
          let proof nx := modus aequans (testing.reflection &zero &x), &cx.
          ex (&nx &hx) quodlibet.
        }
        ipso (modus aequans (testing.reflection &zero (&add &x &y)), &n).
      * lemma n : \neg (&add &x &y = &zero).
        {
          intro e.
          match (Semi.Ring.Conical.conicality &x &y &e) with | hx _ end.
          let proof nx := modus aequans (testing.reflection &zero &x), &cx.
          ex (&nx &hx) quodlibet.
        }
        ipso (modus aequans (testing.reflection &zero (&add &x &y)), &n).
      * lemma n : \neg (&add &x &y = &zero).
        {
          intro e.
          match (Semi.Ring.Conical.conicality &x &y &e) with | _ hy end.
          let proof ny := modus aequans (testing.reflection &zero &y), &cy.
          ex (&ny &hy) quodlibet.
        }
        ipso (modus aequans (testing.reflection &zero (&add &x &y)), &n).
      * let proof zx := modus aequans (testing.refutation &zero &x), &cx.
        let proof zy := modus aequans (testing.refutation &zero &y), &cy.
        lemma z : &add &x &y = &zero.
        {
          leibniz &zx, &zy in |- *.
          match (Monoid.identity (op := &add) &zero) with | l _ end.
          ipso &l.
        }
        ipso (modus aequans (testing.refutation &zero (&add &x &y)), &z).
    + ipso (modus aequans (testing.refutation &zero &zero), (Identity.reflexivity &zero)).
  - divide et impera.
    divide et impera.
    + intros x y.
      match (test &zero &x) with | | end |- cx; match (test &zero &y) with | | end |- cy.
      * lemma n : \neg (&mul &x &y = &zero).
        {
          intro e.
          let proof nx := modus aequans (testing.reflection &zero &x), &cx.
          let proof ny := modus aequans (testing.reflection &zero &y), &cy.
          match (Semi.Ring.Integral.integrality &x &y &e) with | hx | hy end.
          - ex (&nx &hx) quodlibet.
          - ex (&ny &hy) quodlibet.
        }
        ipso (modus aequans (testing.reflection &zero (&mul &x &y)), &n).
      * let proof zy := modus aequans (testing.refutation &zero &y), &cy.
        lemma z : &mul &x &y = &zero.
        {
          leibniz &zy in |- *.
          match (Annihilative.annihilativity &x) with | _ r end.
          ipso &r.
        }
        ipso (modus aequans (testing.refutation &zero (&mul &x &y)), &z).
      * let proof zx := modus aequans (testing.refutation &zero &x), &cx.
        lemma z : &mul &x &y = &zero.
        {
          leibniz &zx in |- *.
          match (Annihilative.annihilativity &y) with | l _ end.
          ipso &l.
        }
        ipso (modus aequans (testing.refutation &zero (&mul &x &y)), &z).
      * let proof zx := modus aequans (testing.refutation &zero &x), &cx.
        lemma z : &mul &x &y = &zero.
        {
          leibniz &zx in |- *.
          match (Annihilative.annihilativity &y) with | l _ end.
          ipso &l.
        }
        ipso (modus aequans (testing.refutation &zero (&mul &x &y)), &z).
    + ipso (modus aequans (testing.reflection &zero &one), &h).
Qed.

End testing. (* Support.Law.testing *)

Module indicator. (* Support.Law.indicator *)

(* Support.Law.indicator.specification *)
Theorem specification
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {S : Semi.Ring add zero mul one} {C : Comparable A}
      (x : A),
      indicator zero one x = zero \Biconditional x = zero.
Proof.
  intros A add zero mul one S C x.
  simpl indicator in |- *.
  match (test &zero &x) with | | end |- c.
  - let proof nx := modus aequans (testing.reflection &zero &x), &c.
    simpl iverson in |- *.
    divide et impera.
    + intro e.
      match (Monoid.identity (op := &mul) &x) with | _ r end.
      match (Annihilative.annihilativity &x) with | _ a end.
      leibniz &e in &r.
      leibniz &a in &r.
      ipso &r.
    + intro e.
      ex (&nx &e) quodlibet.
  - let proof zx := modus aequans (testing.refutation &zero &x), &c.
    simpl iverson in |- *.
    divide et impera.
    + intro e.
      ipso &zx.
    + intro e.
      quod idem est.
Qed.

(* No [\neg (one = zero)] is needed: when [one] is [zero], every indicator is
 * [zero].
 *)
(* Support.Law.indicator.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {S : Semi.Ring add zero mul one} {C : Comparable A}
      (x : A),
      indicator zero one (indicator zero one x) = indicator zero one x
      \Conjunction mul (indicator zero one x) (indicator zero one x) = indicator zero one x.
Proof.
  intros A add zero mul one S C x.
  match (test &zero &x) with | | end |- c.
  - lemma i : indicator &zero &one &x = &one.
    {
      simpl indicator in |- *.
      leibniz &c in |- *.
      quod idem est.
    }
    leibniz &i in |- *.
    divide et impera.
    + simpl indicator in |- *.
      match (test &zero &one) with | | end |- d.
      * quod idem est.
      * let proof z := modus aequans (testing.refutation &zero &one), &d.
        ipso &z.
    + match (Monoid.identity (op := &mul) &one) with | l _ end.
      ipso &l.
  - lemma i : indicator &zero &one &x = &zero.
    {
      simpl indicator in |- *.
      leibniz &c in |- *.
      quod idem est.
    }
    leibniz &i in |- *.
    divide et impera.
    + simpl indicator in |- *.
      let proof t := modus aequans (testing.refutation &zero &zero), (Identity.reflexivity &zero).
      leibniz &t in |- *.
      quod idem est.
    + match (Annihilative.annihilativity &zero) with | l _ end.
      ipso &l.
Qed.

(* Support.Law.indicator.complementarity *)
Theorem complementarity
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {S : Semi.Ring add zero mul one} {C : Comparable A}
      (x : A),
      add (indicator zero one x) (complement.indicator zero one x) = one
      \Conjunction mul (indicator zero one x) (complement.indicator zero one x) = zero.
Proof.
  intros A add zero mul one S C x.
  simpl indicator, complement.indicator in |- *.
  match (test &zero &x) with | | end.
  - divide et impera.
    + match (Monoid.identity (op := &add) &one) with | _ r end.
      ipso &r.
    + match (Annihilative.annihilativity &one) with | _ r end.
      ipso &r.
  - divide et impera.
    + match (Monoid.identity (op := &add) &one) with | l _ end.
      ipso &l.
    + match (Annihilative.annihilativity &one) with | l _ end.
      ipso &l.
Qed.

End indicator. (* Support.Law.indicator *)

End Law. (* Support.Law *)

End Support. (* Support *)

(* A semifield is integral once a value can be told from [zero], as
 * [Comparable] tells it; the law is [Semi.Field.Law.integrality].
 *)
Instance Semi_Field_integral
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {inverse : A -> A} {C : Comparable A},
      Semi.Field add zero mul one inverse -> Semi.Ring.Integral add zero mul one :=
  fun {A : \Universe} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
    {inverse : A -> A} {C : Comparable A} (F : Semi.Field add zero mul one inverse) .
    ({| Semi.Ring.Integral.semi_ring    := Semi.Field.semi_ring
      ; Semi.Ring.Integral.integrality :=
          Semi.Field.Law.integrality (Support.Law.testing.decision zero) |}).
