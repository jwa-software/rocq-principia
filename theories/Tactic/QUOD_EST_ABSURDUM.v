(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.EX_FALSO_QUODLIBET.
From Principia Require Export Tactic.Ltac.
From Ltac2 Require Constr Control List Message.

(* Quod est absurdum: the goal is closed by an item of the context that
 * proves something impossible.
 *
 *   quod est absurdum                 an error when no item of the context
 *                                     is impossible
 *   quod est absurdum?                the goal is left as it was, with no
 *                                     error
 *   quod est absurdum, sed fusius     as [quod est absurdum], and the item
 *   quod est absurdum?, sed fusius    that closes the goal is printed; the
 *                                     comma may be left out
 *
 * The items of the context are tried from its top to its bottom, and the
 * first that [ex <item> quodlibet] takes closes the goal: an item of an
 * empty type, and an equation whose sides different constructors build,
 * each after its statement is computed. When none closes it, the premises
 * of the goal are moved into the context one at a time, as [intro] moves
 * them, and the items are tried again after each, the premises last; when
 * none closes it then either, the premises are taken back out. An item is
 * tried as it stands, never put to an argument: of [n : \neg A] and [a : A]
 * neither is impossible, and their application is named first,
 * [let proof falso := n a].
 *
 * [sed fusius] prints one line for each goal: the item that closes it, with
 * its statement, and for a goal that [quod est absurdum?] leaves, that the
 * context holds no absurdity. Tactic notations, not term notations, so
 * [quod], [est], [absurdum], [sed] and [fusius] stay free as names.
 *)

Ltac2 says (s : string) : message := Message.of_string s.

(* The line that [sed fusius] prints for the item <x> with the statement <t>. *)
Ltac2 absurd (x : ident) (t : constr) : message :=
  List.fold_left Message.concat (says "quod est absurdum: `")
    [Message.of_ident x; says " : "; Message.of_constr t; says "` is absurd"].

(* The same line for a premise of the goal that [quod est absurdum] moved into the context. *)
Ltac2 premise_absurd (x : ident) (t : constr) : message :=
  List.fold_left Message.concat (says "quod est absurdum: the premise `")
    [Message.of_ident x; says " : "; Message.of_constr t; says "` is absurd"].

Ltac2 quod_est_absurdum (strict : bool) (verbose : bool) :=
  Control.enter (fun () =>
    Auxiliary.close_by_first_or_premises
      (fun p => EX_FALSO_QUODLIBET.ex_quodlibet (fun () => p))
      absurd premise_absurd
      (says "quod est absurdum: the context holds no absurdity")
      strict verbose).

#[global]
Ltac2 Notation "quod" "est" "absurdum" := quod_est_absurdum true false.

#[global]
Ltac2 Notation "quod" "est" "absurdum" "?" := quod_est_absurdum false false.

#[global]
Ltac2 Notation "quod" "est" "absurdum" "," "sed" "fusius" := quod_est_absurdum true true.

#[global]
Ltac2 Notation "quod" "est" "absurdum" "sed" "fusius" := quod_est_absurdum true true.

#[global]
Ltac2 Notation "quod" "est" "absurdum" "?" "," "sed" "fusius" := quod_est_absurdum false true.

#[global]
Ltac2 Notation "quod" "est" "absurdum" "?" "sed" "fusius" := quod_est_absurdum false true.
