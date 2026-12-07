(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Tactic.Ltac.
From Ltac2 Require Control Int Message.

(* try: the goal is closed by the first tactic of a list that closes it.
 *
 *   try <t1>, <t2>, ...             an error when no tactic of the list
 *                                   closes the goal
 *   try [<t1> | <t2> | ...]         as [try], the list in brackets
 *   try? <t1>, <t2>, ...            the goal is left as it was, with no
 *                                   error, when none closes it
 *   try verbose <t1>, <t2>, ...     as [try], and a success prints which
 *                                   tactic it was
 *   try? verbose <t1>, <t2>, ...    as [try?], and each goal prints which
 *                                   tactic closed it, or that none did
 *
 * The list holds one tactic or more, tried from the left; the first that
 * closes the goal is used and those after it are not run. A tactic closes
 * the goal when no goal is left after it: one that succeeds and leaves a
 * goal, as a rewriting does, counts as one that fails, and the goal is put
 * back as it was before the next is tried.
 *
 * After [;] each goal is treated by itself, so the branches of one case
 * analysis may be closed by different tactics of the list, and [try?] closes
 * those it can and leaves the others.
 *
 * A tactic of the list stands bare, [try ex &e quodlibet, quod idem est],
 * or in parentheses. It takes parentheses when it is a sequence,
 * [(simpl in |- *; quod idem est)], and when it ends in a list of its own
 * that commas separate. In brackets the tactics are separated by [|] and
 * none takes parentheses: [try [simpl in |- *; quod idem est | ex &e quodlibet]].
 *
 * The line a [verbose] form prints names the tactic by its place in the
 * list, [try: tactic 2 closes the goal], one line for each goal closed, in
 * the order of the goals. For a goal that it leaves, [try? verbose] prints
 * [try?: no tactic of the list closes the goal].
 *)

(* [Control.enter] runs its argument once for each goal that is left, so the
 * second line fails exactly when [t] has left one.
 *)
Ltac2 try_closes (t : unit -> unit) : unit :=
  t ();
  Control.enter (fun () => Control.zero (Tactic_failure None)).

(* [Control.plus] puts the goal back as it was when its first argument fails,
 * which is what restores a goal that a tactic changed without closing it.
 *)
Ltac2 rec try_first
  (name : string) (lenient : bool) (verbose : bool) (place : int) (ts : (unit -> unit) list)
  : unit :=
  match ts with
  | [] =>
      let none :=
        Message.concat (Message.of_string name)
          (Message.of_string ": no tactic of the list closes the goal") in
      if lenient
      then (if verbose then Message.print none else ())
      else Control.zero (Tactic_failure (Some none))
  | t :: rest =>
      Control.plus
        (fun () =>
          try_closes t;
          if verbose
          then
            Message.print
              (Message.concat (Message.of_string name)
                (Message.concat (Message.of_string ": tactic ")
                  (Message.concat (Message.of_int place)
                    (Message.of_string " closes the goal"))))
          else ())
        (fun _ => try_first name lenient verbose (Int.add place 1) rest)
  end.

(* [Control.once] keeps a failure further down the proof from coming back to
 * try a later tactic of the list on a goal an earlier one has closed.
 *)
Ltac2 try_tactic
  (name : string) (lenient : bool) (verbose : bool) (ts : (unit -> unit) list) : unit :=
  Control.enter (fun () => Control.once (fun () => try_first name lenient verbose 1 ts)).

Ltac2 Notation "try" ts(list1(thunk(tactic(1)), ",")) :=
  try_tactic "try" false false ts.

Ltac2 Notation "try" "[" ts(list1(thunk(tactic(6)), "|")) "]" :=
  try_tactic "try" false false ts.

Ltac2 Notation "try?" ts(list1(thunk(tactic(1)), ",")) :=
  try_tactic "try?" true false ts.

Ltac2 Notation "try" "verbose" ts(list1(thunk(tactic(1)), ",")) :=
  try_tactic "try" false true ts.

Ltac2 Notation "try?" "verbose" ts(list1(thunk(tactic(1)), ",")) :=
  try_tactic "try?" true true ts.
