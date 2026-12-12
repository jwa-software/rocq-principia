(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.IPSO.
From Principia Require Export Tactic.Ltac.
From Ltac2 Require Constr Control List Message.

(* Ut supra: the goal is closed by an item of the context.
 *
 *   ut supra                 an error when no item of the context proves
 *                            the goal
 *   ut supra?                the goal is left as it was, with no error
 *   ut supra, sed fusius     as [ut supra], and the item that closes the
 *   ut supra?, sed fusius    goal is printed; the comma may be left out
 *
 * The items of the context are tried from its top to its bottom, and the
 * first that [ipso <item>] takes closes the goal: an item whose statement
 * computes to the goal, and an equation with its sides the other way round,
 * are taken as [ipso] takes them. When none closes it, the premises of the
 * goal are moved into the context one at a time, as [intro] moves them, and
 * the items are tried again after each, the premises last; when none closes
 * it then either, the premises are taken back out. An item is tried as it
 * stands, never put to an argument.
 *
 * [sed fusius] prints one line for each goal: the item that closes it, with
 * its statement, and for a goal that [ut supra?] leaves, that the context
 * holds no proof of it. Tactic notations, not term notations, so [ut],
 * [supra], [sed] and [fusius] stay free as names.
 *)

Ltac2 says (s : string) : message := Message.of_string s.

(* The line that [sed fusius] prints for the item <x> with the statement <t>. *)
Ltac2 closing (x : ident) (t : constr) : message :=
  List.fold_left Message.concat (says "ut supra: `")
    [Message.of_ident x; says " : "; Message.of_constr t; says "` closes the goal"].

(* The same line for a premise of the goal that [ut supra] moved into the context. *)
Ltac2 premise_closing (x : ident) (t : constr) : message :=
  List.fold_left Message.concat (says "ut supra: the premise `")
    [Message.of_ident x; says " : "; Message.of_constr t; says "` closes the goal"].

Ltac2 ut_supra (strict : bool) (verbose : bool) :=
  Control.enter (fun () =>
    Auxiliary.close_by_first_or_premises
      (fun p => IPSO.exact_preterm preterm:($p))
      closing premise_closing
      (says "ut supra: the context holds no proof of the goal")
      strict verbose).

#[global]
Ltac2 Notation "ut" "supra" := ut_supra true false.

#[global]
Ltac2 Notation "ut" "supra" "?" := ut_supra false false.

#[global]
Ltac2 Notation "ut" "supra" "," "sed" "fusius" := ut_supra true true.

#[global]
Ltac2 Notation "ut" "supra" "sed" "fusius" := ut_supra true true.

#[global]
Ltac2 Notation "ut" "supra" "?" "," "sed" "fusius" := ut_supra false true.

#[global]
Ltac2 Notation "ut" "supra" "?" "sed" "fusius" := ut_supra false true.
