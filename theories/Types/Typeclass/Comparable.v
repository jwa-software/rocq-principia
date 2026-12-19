(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Export Types.Typeclass.Setoid.Decidable.

Module Comparable. (* Comparable *)

(* [A] is comparable when its equality is decided: a decidable setoid whose
 * equivalence is [=], so that [a == b] answers [true] exactly on equal values.
 *)
(* Comparable.T *)
(* [\Universe -> \Universe] *)
#[export]
Abbreviation T A := (\Setoid.Decidable (@Identity A)).

#[export]
Abbreviation Comparable A := (T A).

Module Law. (* Comparable.Law *)

Module equality. (* Comparable.Law.equality *)

(* [Setoid.Decidable.reflection] with [=] written out: its right side is the equation itself. *)
(* Comparable.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (b : A),
      (a == b) = true \Biconditional a = b.
Proof.
  intros A C a b.
  ipso (Setoid.Decidable.reflection &a &b).
Qed.

(* An injective [f] keeps the answer of [==]. *)
(* Comparable.Law.equality.injection *)
Theorem injection
  : \forall {A : \Universe} {CA : Comparable A} {B : \Universe} {CB : Comparable B} (f : A -> B),
      (\forall (a : A) (b : A), f a = f b -> a = b) ->
      \forall (a : A) (b : A), (a == b) = (f a == f b).
Proof.
  intros A CA B CB f h a b.
  match (&a == &b) with | true | false end |- c.
  - let proof e := modus aequans (Setoid.Decidable.reflection &a &b), &c.
    ipso (modus aequans (Setoid.Decidable.reflection (&f &a) (&f &b)), (congru &f, &e)).
  - match (&f &a == &f &b) with | true | false end |- d;
      try? [quod idem est].
    let proof e := &h &a &b (modus aequans (Setoid.Decidable.reflection (&f &a) (&f &b)), &d).
    let proof t := modus aequans (Setoid.Decidable.reflection &a &b), &e.
    leibniz &c in &t.
    ex &t quodlibet.
Qed.

End equality. (* Comparable.Law.equality *)

End Law. (* Comparable.Law *)

End Comparable. (* Comparable *)

#[export]
Abbreviation Comparable A := (Comparable.T A).

(* Declared here and not in [Bool.v], which this file imports. *)
#[export]
Instance Bool_comparable
  : Comparable \Bool :=
  {| Setoid.Decidable.equal_to := Bool.equal_to
   ; Setoid.Decidable.reflection := Bool.Law.equality.reflection |}.
