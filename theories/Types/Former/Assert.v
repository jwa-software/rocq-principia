(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Xor.

(* The bridge from a computed answer to a statement. [Assert true] is
 * [\Verum] and [Assert false] is [\Falsum] by reduction, so case analysis on
 * a [Bool] turns each law below into a concrete implication in both
 * directions.
 *)
(* Assert *)
(* [\Bool -> \Prop] *)
Definition Assert := \fun (b : \Bool) .
  match b with
  | true  => \Verum
  | false => \Falsum
  end.

(* The laws carry the name of what they are about, as a type's do; the
 * bridge itself is declared above them.
 *)
Module Assert. (* Assert *)

(* [Some (f \verum)] when [b] is [true], [None] otherwise: [f] is applied only
 * where its premise holds, so a value that needs a proof of [Assert b] is
 * built from a [b] computed at run time.
 *)
(* Assert.guard *)
(* [\forall {X : \Universe} (b : \Bool), (Assert b -> X) -> Option X] *)
Definition guard := \fun {X : \Universe} (b : \Bool) (f : Assert b -> X) .
  match b as r return (Assert r -> X) -> Option X with
  | true => \fun (g : Assert true -> X) . Some (g \verum)
  | false => \fun (_ : Assert false -> X) . None
  end f.

Module Law. (* Assert.Law *)

(* Assert.Law.conjunction *)
Theorem conjunction
  : \forall (b1 : \Bool) (b2 : \Bool),
      Assert (b1 \and b2) \Biconditional Assert b1 \Conjunction Assert b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl; divide et impera; intro h.
  - divide et impera; ipso \verum.
  - ipso \verum.
  - ex h quodlibet.
  - match h with | _ h end.
    ipso h.
  - ex h quodlibet.
  - match h with | h _ end.
    ipso h.
  - ex h quodlibet.
  - match h with | h _ end.
    ipso h.
Qed.

(* Assert.Law.disjunction *)
Theorem disjunction
  : \forall (b1 : \Bool) (b2 : \Bool),
      Assert (b1 \or b2) \Biconditional Assert b1 \Disjunction Assert b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl; divide et impera; intro h.
  - ipso (\verum \disj _).
  - ipso \verum.
  - ipso (\verum \disj _).
  - ipso \verum.
  - ipso (_ \disj \verum).
  - ipso \verum.
  - ex h quodlibet.
  - match h with | h1 | h2 end; ut supra.
Qed.

(* Assert.Law.sejunction *)
Theorem sejunction
  : \forall (b1 : \Bool) (b2 : \Bool),
      Assert (b1 \xor b2) \Biconditional Assert b1 \Sejunction Assert b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl; divide et impera; intro h.
  - ex h quodlibet.
  - match h with | t nt | nt t end; ipso (modus ponens nt, t).
  - ipso (\verum \sej (\fun (f : \Falsum) . f)).
  - ipso \verum.
  - ipso ((\fun (f : \Falsum) . f) \sej \verum).
  - ipso \verum.
  - ex h quodlibet.
  - match h with | f _ | _ f end; ipso f.
Qed.

(* Assert.Law.negation *)
Theorem negation
  : \forall (b : \Bool), Assert (\not b) \Biconditional \neg Assert b.
Proof.
  intros b.
  unfold (\neg _) in |- *.
  match b with | | end; simpl; divide et impera; intro h.
  - ex h quodlibet.
  - ipso (modus ponens h, \verum).
  - intro k.
    match k with end.
  - ipso \verum.
Qed.

(* Assert.Law.specification *)
Theorem specification : \forall (b : \Bool), Assert b \Biconditional b = true.
Proof.
  intros b.
  match b with | | end; simpl; divide et impera; intro h.
  - quod idem est.
  - ipso \verum.
  - ex h quodlibet.
  - ex h quodlibet.
Qed.

(* Two proofs of one [Assert b] are equal: [\Verum] has one, [\Falsum] none. *)
(* Assert.Law.uniqueness *)
Theorem uniqueness : \forall (b : \Bool) (p : Assert b) (q : Assert b), p = q.
Proof.
  intros b p q.
  match &b with | | end.
  - unfold Assert in &p, &q.
    match &p with end.
    match &q with end.
    quod idem est.
  - ex &p quodlibet.
Qed.

Module guarding. (* Assert.Law.guarding *)

(* Assert.Law.guarding.evaluation *)
Theorem evaluation
  : \forall {X : \Universe} (b : \Bool) (f : Assert b -> X) (p : Assert b), guard b f = Some (f p).
Proof.
  intros X b f p.
  match &b with | | end.
  - unfold guard in |- *.
    leibniz (uniqueness true &p \verum) in |- *.
    quod idem est.
  - ex &p quodlibet.
Qed.

(* Assert.Law.guarding.inversion *)
Theorem inversion
  : \forall {X : \Universe} (b : \Bool) (f : Assert b -> X) (x : X),
      guard b f = Some x -> \forsome (p : Assert b), f p = x.
Proof.
  intros X b f x h.
  match &b with | | end.
  - unfold guard in &h.
    exists \verum.
    ipso (Option.Law.some.injectivity &h).
  - ex &h quodlibet.
Qed.

End guarding. (* Assert.Law.guarding *)

End Law. (* Assert.Law *)

End Assert. (* Assert *)
