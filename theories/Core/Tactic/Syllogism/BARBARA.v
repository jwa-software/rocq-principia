(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Syllogism.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* barbara <Hmp>, <Hsm>    \forall x, M x -> P x,
 *                         \forall x, S x -> M x
 *                         |- \forall x, S x -> P x
 *
 * Two premises meeting in a middle term compose into a third. Bare, it is
 * not a tactic but a term, so it closes nothing and stands where its
 * conclusion is wanted -- inside [ipso], a [let proof], or another of the
 * same. Only [barbara <H1>, <H2> |- <p>] is a tactic, putting the
 * conclusion into the context under the intro pattern <p>.
 *
 * A term notation makes its head a keyword, so nothing anywhere may be
 * named [barbara].
 *
 * The premises are taken in the order written: the middle term is what the
 * first concludes and the second assumes. Giving them the other way round
 * is a type error naming the argument at fault; both premises look alike,
 * so their order is what says which one is the major.
 *
 * The tactic takes its proofs as [preterm]s and types the whole application
 * at once. In the term form and in the tactic, a lemma's implicit binders
 * may be fixed by the other premise.
 *)

(* The level is reserved in [Core.Notations]; only the meaning belongs here. *)
#[global]
Notation "'barbara' Hmp , Hsm" := (Syllogism.Law.Barbara Hmp Hsm)
  (only parsing).

#[global]
Ltac2 Notation "barbara" hmp(preterm) "," hsm(preterm) "|-" p(intropattern) :=
  Control.enter (fun () =>
    Local.check_preterms "barbara" [hmp; hsm];
    Std.specialize
      (Local.elaborate preterm:(Syllogism.Law.Barbara $preterm:hmp $preterm:hsm), Std.NoBindings)
      (Some p)).

