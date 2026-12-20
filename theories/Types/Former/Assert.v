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


#[local]
Unset Elimination Schemes.

Module Assert. (* Assert *)

(* The bridge from a computed answer to a statement: [Assert b] has a proof exactly when [b]
 * is [true].
 *)
(* Assert.T *)
(* [\Bool -> \Prop] *)
Inductive T : \Bool -> \Prop :=
  | introduction : T true.

#[export]
Abbreviation Assert := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Assert.induction *)
Definition induction
  : \forall (P : \Bool -> \Prop), P true -> \forall (b : \Bool), T b -> P b
  := \fun (P : \Bool -> \Prop) (base : P true) (b : \Bool) (h : T b) .
      match h in T r return P r with
      | introduction => base
      end.

(* [Some (f Assert.introduction)] when [b] is [true], [None] otherwise: [f] is applied only
 * where its premise holds, so a value that needs a proof of [Assert b] is
 * built from a [b] computed at run time.
 *)
(* Assert.guard *)
(* [\forall {X : \Universe} (b : \Bool), (Assert b -> X) -> Option X] *)
Definition guard := \fun {X : \Universe} (b : \Bool) (f : Assert b -> X) .
  match b as r return (Assert r -> X) -> Option X with
  | true => \fun (g : Assert true -> X) . Some (g Assert.introduction)
  | false => \fun (_ : Assert false -> X) . None
  end f.

Module Law. (* Assert.Law *)

(* Assert.Law.specification *)
Theorem specification : \forall (b : \Bool), Assert b \Biconditional b = true.
Proof.
  intros b.
  divide et impera.
  - intro h.
    match h with | introduction end.
    quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso Assert.introduction.
Qed.

(* [Assert false] has no proof. *)
(* Assert.Law.absurdity *)
Theorem absurdity : \neg (Assert false).
Proof.
  intro h.
  let proof e := modus aequans (specification false), h.
  ex e quodlibet.
Qed.

(* Assert.Law.conjunction *)
Theorem conjunction
  : \forall (b1 : \Bool) (b2 : \Bool),
      Assert (b1 \and b2) \Biconditional Assert b1 \Conjunction Assert b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; unfold (_ \and _) in |- *; simpl;
    divide et impera; intro h.
  - divide et impera; ipso Assert.introduction.
  - ipso Assert.introduction.
  - ex (absurdity h) quodlibet.
  - match h with | _ h end.
    ipso h.
  - ex (absurdity h) quodlibet.
  - match h with | h _ end.
    ipso h.
  - ex (absurdity h) quodlibet.
  - match h with | h _ end.
    ipso h.
Qed.

(* Assert.Law.disjunction *)
Theorem disjunction
  : \forall (b1 : \Bool) (b2 : \Bool),
      Assert (b1 \or b2) \Biconditional Assert b1 \Disjunction Assert b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; unfold (_ \or _) in |- *; simpl;
    divide et impera; intro h.
  - ipso (Assert.introduction \disj _).
  - ipso Assert.introduction.
  - ipso (Assert.introduction \disj _).
  - ipso Assert.introduction.
  - ipso (_ \disj Assert.introduction).
  - ipso Assert.introduction.
  - ex (absurdity h) quodlibet.
  - match h with | h1 | h2 end; ut supra.
Qed.

(* Assert.Law.sejunction *)
Theorem sejunction
  : \forall (b1 : \Bool) (b2 : \Bool),
      Assert (b1 \xor b2) \Biconditional Assert b1 \Sejunction Assert b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; unfold (_ \xor _) in |- *; simpl;
    divide et impera; intro h.
  - ex (absurdity h) quodlibet.
  - match h with | t nt | nt t end; ex (modus ponens nt, t) quodlibet.
  - ipso (Assert.introduction \sej absurdity).
  - ipso Assert.introduction.
  - ipso (absurdity \sej Assert.introduction).
  - ipso Assert.introduction.
  - ex (absurdity h) quodlibet.
  - match h with | f _ | _ f end; ipso f.
Qed.

(* Assert.Law.negation *)
Theorem negation
  : \forall (b : \Bool), Assert (\not b) \Biconditional \neg Assert b.
Proof.
  intros b.
  unfold (\neg _) in |- *.
  match b with | | end; unfold (\not _) in |- *; simpl; divide et impera; intro h.
  - ex (absurdity h) quodlibet.
  - ex (modus ponens h, Assert.introduction) quodlibet.
  - ipso absurdity.
  - ipso Assert.introduction.
Qed.

(* Two proofs of one [Assert b] are equal: [Assert true] has one, [Assert false] none. *)
(* Assert.Law.uniqueness *)
Theorem uniqueness : \forall (b : \Bool) (p : Assert b) (q : Assert b), p = q.
Proof.
  intros b p q.
  lemma canonical
    : \forall (r : \Bool) (h : Assert r),
        match r return Assert r -> \Prop with
        | true  => \fun (k : Assert true) . k = Assert.introduction
        | false => \fun (_ : Assert false) . \Verum
        end h.
  {
    intros r h.
    match h with | introduction end.
    quod idem est.
  }
  match b with | | end.
  - let proof first
      : p = Assert.introduction
      := canonical true p.
    let proof second
      : q = Assert.introduction
      := canonical true q.
    ipso (trans first, (symm second)).
  - ex (absurdity p) quodlibet.
Qed.

Module guarding. (* Assert.Law.guarding *)

(* Assert.Law.guarding.evaluation *)
Theorem evaluation
  : \forall {X : \Universe} (b : \Bool) (f : Assert b -> X) (p : Assert b), guard b f = Some (f p).
Proof.
  intros X b f p.
  match b with | | end.
  - unfold guard in |- *.
    leibniz (uniqueness true p Assert.introduction) in |- *.
    quod idem est.
  - ex (absurdity p) quodlibet.
Qed.

(* Assert.Law.guarding.inversion *)
Theorem inversion
  : \forall {X : \Universe} (b : \Bool) (f : Assert b -> X) (x : X),
      guard b f = Some x -> \forsome (p : Assert b), f p = x.
Proof.
  intros X b f x h.
  match b with | | end.
  - unfold guard in h.
    exists Assert.introduction.
    ipso (Option.Law.some.injectivity h).
  - ex h quodlibet.
Qed.

End guarding. (* Assert.Law.guarding *)

End Law. (* Assert.Law *)

End Assert. (* Assert *)

#[export]
Abbreviation Assert := Assert.T.

(* [Assert b] is decided by [b]: it holds at [true] and fails at [false]. *)
#[global]
Ltac2 Set PER_REFLEXIONEM.decided as known := fun () =>
  (constr:(@Assert.T), constr:(true), constr:(Assert.introduction), constr:(false),
   constr:(Assert.Law.absurdity))
  :: known ().
