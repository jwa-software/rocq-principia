(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Tactic.Ltac.
From Ltac2 Require Char Control Int List Message String.

(* A guard of a refusal, for the tests:
 *
 *   refuses "<message>" <tactic>
 *
 * passes when <tactic> fails with a message of its own that reads <message>,
 * and leaves the goal as it was. It fails, and says what it met, when
 * <tactic> does not fail, when its message reads otherwise, and when the
 * failure is an error of Rocq's own, which a tactic of the library is not to
 * let through.
 *
 * A run of blanks counts as one space on both sides: a message that prints a
 * term breaks its lines by the width of the display. A sequence [a; b] takes
 * parentheses.
 *)

Ltac2 is_blank (c : char) : bool :=
  let n := Char.to_int c in
  if Int.equal n 32
  then true
  else if Int.equal n 10 then true else if Int.equal n 9 then true else Int.equal n 13.

(* The characters of <s> from <i> on, each run of blanks as one space;
 * <blank> says that the character before <i> was a blank.
 *)
Ltac2 rec squeezed_from (s : string) (i : int) (blank : bool) : string list :=
  if Int.equal i (String.length s)
  then []
  else
    let c := String.get s i in
    if is_blank c
    then
      if blank
      then squeezed_from s (Int.add i 1) true
      else " " :: squeezed_from s (Int.add i 1) true
    else String.make 1 c :: squeezed_from s (Int.add i 1) false.

Ltac2 squeezed (s : string) : string :=
  String.concat "" (squeezed_from s 0 false).

Ltac2 says (s : string) : message := Message.of_string s.

Ltac2 unmet (parts : message list) :=
  Control.zero
    (Tactic_failure (Some (List.fold_right Message.concat parts (says "")))).

Ltac2 refuses (expected : string) (t : unit -> unit) :=
  match Control.case t with
  | Val _ => unmet [says "refuses: the tactic did not fail"]
  | Err e =>
      match e with
      | Tactic_failure said =>
          match said with
          | Some m =>
              let read := squeezed (Message.to_string m) in
              if String.equal read (squeezed expected)
              then ()
              else unmet [says "refuses: the message was: "; says read]
          | None => unmet [says "refuses: the failure has no message"]
          end
      | _ => unmet [says "refuses: the error is not the tactic's own: "; Message.of_exn e]
      end
  end.

Ltac2 Notation "refuses" expected(tactic(0)) t(thunk(tactic)) :=
  refuses expected t.
