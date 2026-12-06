(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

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
 * are taken as [ipso] takes them. An item is tried as it stands, never put
 * to an argument.
 *
 * [sed fusius] prints one line for a goal that is closed, the item with its
 * statement, and nothing for a goal that [ut supra?] leaves. Tactic
 * notations, not term notations, so [ut], [supra], [sed] and [fusius] stay
 * free as names.
 *)

Ltac2 says (s : string) : message := Message.of_string s.

(* The line that [sed fusius] prints for the item <x> with the statement <t>. *)
Ltac2 closing (x : ident) (t : constr) : message :=
  List.fold_left Message.concat (says "ut supra: `")
    [Message.of_ident x; says " : "; Message.of_constr t; says "` closes the goal"].

(* The statement of an item is read before the goal is closed: once it is
 * closed there is no context to read it in.
 *)
Ltac2 rec first_proof
  (items : (ident * constr option * constr) list) (strict : bool) (verbose : bool) : unit :=
  match items with
  | [] =>
      if strict
      then
        Control.zero
          (Tactic_failure (Some (says "ut supra: the context holds no proof of the goal")))
      else ()
  | item :: rest =>
      match item with
      | (x, _, t) =>
          let p := Control.hyp x in
          let line := closing x t in
          Control.once_plus
            (fun () =>
              IPSO.exact_preterm preterm:($p);
              if verbose then Message.print line else ())
            (fun _ => first_proof rest strict verbose)
      end
  end.

Ltac2 ut_supra (strict : bool) (verbose : bool) :=
  Control.enter (fun () => first_proof (Control.hyps ()) strict verbose).

Ltac2 Notation "ut" "supra" := ut_supra true false.

Ltac2 Notation "ut" "supra" "?" := ut_supra false false.

Ltac2 Notation "ut" "supra" "," "sed" "fusius" := ut_supra true true.

Ltac2 Notation "ut" "supra" "sed" "fusius" := ut_supra true true.

Ltac2 Notation "ut" "supra" "?" "," "sed" "fusius" := ut_supra false true.

Ltac2 Notation "ut" "supra" "?" "sed" "fusius" := ut_supra false true.
