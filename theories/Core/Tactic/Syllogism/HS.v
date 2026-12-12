(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* hs <Hab>, <Hbc>                        A -> B, B -> C |- A -> C
 * hypothetical syllogism <Hab>, <Hbc>    the same rule, spelled out
 *
 * Two premises meeting in a middle term compose into a third. Bare, it is
 * not a tactic but a term, so it closes nothing and stands where its
 * conclusion is wanted -- inside [ipso], a [let proof], or another of the
 * same, which is what lets two syllogisms be written as one expression,
 * [hs (hs hab, hbc), hcd]. Only [hs <H1>, <H2> |- <p>] is a tactic, putting
 * the conclusion into the context under the intro pattern <p>.
 *
 * A term notation makes its head a keyword, so nothing anywhere may be
 * named [hs], [hypothetical] or [syllogism].
 *
 * The premises are taken in the order written: the middle term is what the
 * first concludes and the second assumes. Giving them the other way round
 * is a type error naming the argument at fault; both premises look alike,
 * so their order is what says which one is the major.
 *
 * The tactics take their proofs as [preterm]s and type the whole
 * application at once. In the term form and in the tactics, a lemma's
 * implicit binders may be fixed by the other premise.
 *)

(* The level is reserved in [Core.Notations]; only the meaning belongs here. *)
#[global]
Notation "'hs' Hab , Hbc" := (Conditional.Law.transitivity Hab Hbc)
  (only parsing).

#[global]
Ltac2 Notation "hs" hab(preterm) "," hbc(preterm) "|-" p(intropattern) :=
  Control.enter (fun () =>
    Local.check_preterms "hs" [hab; hbc];
    Std.specialize
      (Local.elaborate preterm:(Conditional.Law.transitivity $preterm:hab $preterm:hbc),
        Std.NoBindings)
      (Some p)).

(* The level is reserved in [Core.Notations]; only the meaning belongs here. *)
#[global]
Notation "'hypothetical' 'syllogism' Hab , Hbc"
    := (Conditional.Law.transitivity Hab Hbc)
  (only parsing).

#[global]
Ltac2 Notation "hypothetical" "syllogism" hab(preterm) "," hbc(preterm)
    "|-" p(intropattern) :=
  Control.enter (fun () =>
    Local.check_preterms "hypothetical syllogism" [hab; hbc];
    Std.specialize
      (Local.elaborate preterm:(Conditional.Law.transitivity $preterm:hab $preterm:hbc),
        Std.NoBindings)
      (Some p)).
