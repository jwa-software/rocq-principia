(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.

Module Comparable. (* Comparable *)

(* [A] is comparable when [equal_to] answers [true] exactly on equal values. *)
(* Comparable.T *)
Class T (A : Type) : Type :=
  { equal_to
    : A -> A -> Bool
  ; reflection
    : forall (a : A) (b : A),
      equal_to a b = true <-> a = b }.

Arguments equal_to : simpl never.

Abbreviation Comparable := T.

(* [true] when [equal_to] finds the values different. *)
(* Comparable.not_equal_to *)
(* [forall {A : Type}, Comparable A -> A -> A -> Bool] *)
Definition not_equal_to := fun {A : Type} {C : Comparable A} (a : A) (b : A) .
  \not (equal_to a b).

Module Law. (* Comparable.Law *)

Module equality. (* Comparable.Law.equality *)

(* Comparable.Law.equality.reflexivity *)
Theorem reflexivity
  : forall {A : Type} {C : Comparable A} (a : A),
      Comparable.equal_to a a = true.
Proof.
  intros A C a.
  ipso (modus aequans (Comparable.reflection &a &a), (Identity.reflexivity &a)).
Qed.

(* Comparable.Law.equality.refutation *)
Theorem refutation
  : forall {A : Type} {C : Comparable A} (a : A) (b : A),
      Comparable.equal_to a b = false <-> ~ (a = b).
Proof.
  intros A C a b.
  let proof r := Comparable.reflection &a &b.
  match (Comparable.equal_to &a &b) with | | end.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      ex (&n (modus aequans &r, (Identity.reflexivity true))) quodlibet.
  - divide et impera.
    + intro e.
      simpl (~ _) in |- *.
      intro h.
      let proof t := modus aequans &r, &h.
      ex &t quodlibet.
    + intro n.
      quod idem est.
Qed.

(* Comparable.Law.equality.symmetry *)
Theorem symmetry
  : forall {A : Type} {C : Comparable A} (a : A) (b : A),
      Comparable.equal_to a b = Comparable.equal_to b a.
Proof.
  intros A C a b.
  let proof forth := Comparable.reflection &a &b.
  let proof back := Comparable.reflection &b &a.
  match (Comparable.equal_to &a &b) with | | end; match (Comparable.equal_to &b &a) with | | end.
  - quod idem est.
  - let proof ab := modus aequans &forth, (Identity.reflexivity true).
    let proof t := modus aequans &back, &ab.
    ex &t quodlibet.
  - let proof ba := modus aequans &back, (Identity.reflexivity true).
    let proof t := modus aequans &forth, &ba.
    ex &t quodlibet.
  - quod idem est.
Qed.

(* An injective [f] keeps the answer of [equal_to]. *)
(* Comparable.Law.equality.injection *)
Theorem injection
  : forall {A : Type} {CA : Comparable A} {B : Type} {CB : Comparable B} (f : A -> B),
      (forall (a : A) (b : A), f a = f b -> a = b) ->
      forall (a : A) (b : A), Comparable.equal_to a b = Comparable.equal_to (f a) (f b).
Proof.
  intros A CA B CB f h a b.
  match (Comparable.equal_to &a &b) with | true | false end |- c.
  - let proof e := modus aequans (Comparable.reflection &a &b), &c.
    ipso (modus aequans (Comparable.reflection (&f &a) (&f &b)), (congru &f, &e)).
  - match (Comparable.equal_to (&f &a) (&f &b)) with | true | false end |- d;
      try? [quod idem est].
    let proof e := &h &a &b (modus aequans (Comparable.reflection (&f &a) (&f &b)), &d).
    let proof t := modus aequans (Comparable.reflection &a &b), &e.
    leibniz &c in &t.
    ex &t quodlibet.
Qed.

End equality. (* Comparable.Law.equality *)

Module inequality. (* Comparable.Law.inequality *)

(* [not_equal_to] answers [true] exactly on different values. *)
(* Comparable.Law.inequality.reflection *)
Theorem reflection
  : forall {A : Type} {C : Comparable A} (a : A) (b : A),
      not_equal_to a b = true <-> ~ (a = b).
Proof.
  intros A C a b.
  simpl not_equal_to in |- *.
  let proof r := Comparable.Law.equality.refutation &a &b.
  match (Comparable.equal_to &a &b) with | | end.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      ex (modus aequans &r, &n) quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans &r, (Identity.reflexivity false)).
    + intro n.
      quod idem est.
Qed.

End inequality. (* Comparable.Law.inequality *)

End Law. (* Comparable.Law *)

End Comparable. (* Comparable *)

Abbreviation Comparable := Comparable.T.

(* [a == b] asks whether [a] and [b] are equal and [a =/= b] whether they
 * differ, for every [Comparable] type; [a = b] is the proposition. Each test
 * by itself is in parentheses, [(==)], declared before its infix form so that
 * both are read and printed.
 *)
Notation "( == )" := Comparable.equal_to
  : principia_type_scope.
Notation "( =/= )" := Comparable.not_equal_to
  : principia_type_scope.
Notation "a == b" := (Comparable.equal_to a b)
  : principia_type_scope.
Notation "a =/= b" := (Comparable.not_equal_to a b)
  : principia_type_scope.

(* Declared here and not in [Bool.v], which this file imports. *)
#[export] Instance Bool_comparable
  : Comparable Bool :=
  {| Comparable.equal_to := Bool.equal_to
   ; Comparable.reflection := Bool.Law.equality.reflection |}.
