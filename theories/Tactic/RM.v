(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Control Ident Int List Message Std.

(* rm <H1> ... <Hn>       clear <H1> ... <Hn>
 * rm -f <H1> ... <Hn>    clear those of <H1> ... <Hn> nothing depends on
 * rm -r <H1> ... <Hn>    clear <H1> ... <Hn> and every hypothesis that
 *                        depends on one, as [clear dependent] does
 *
 * [rm] takes one name or more, space-separated, and fails without clearing
 * any of them when one is not in the context, or when another hypothesis or
 * the goal still depends on one. [rm -f] leaves in place, without complaint,
 * a name something still depends on; [rm -r] clears with it every hypothesis
 * that depends on it, and fails when the goal does. Both Local.refuse a name not
 * in the context.
 *)

Ltac2 all_in_context (hypotheses : ident list) :=
  List.iter
    (fun h =>
      if Local.in_context h
      then ()
      else Local.refuse [Message.of_string "rm: "; Message.of_ident h;
                        Message.of_string " is not in the context"])
    hypotheses.

Ltac2 try_clear (h : ident) : bool :=
  Control.once_plus (fun () => (Std.clear [h]; true)) (fun _ => false).

(* A name cleared late may free one tried early, so the names left are
 * tried again for as long as some are cleared.
 *)
Ltac2 rec clear_what_can (hypotheses : ident list) :=
  let left := List.filter (fun h => if try_clear h then false else true) hypotheses in
  if Int.lt (List.length left) (List.length hypotheses) then clear_what_can left else ().

Ltac2 remove_force (hypotheses : ident list) :=
  Control.enter (fun () =>
    (all_in_context hypotheses;
      clear_what_can hypotheses)).

Ltac2 remove (hypotheses : ident list) :=
  Control.enter (fun () =>
    (all_in_context hypotheses;
      let goal := Control.goal () in
      match List.find_opt (fun x => Auxiliary.occurs x goal) hypotheses with
      | Some x =>
        Local.refuse [Message.of_string "rm: the goal depends on "; Message.of_ident x;
                      Message.of_string ", so it cannot be cleared"]
      | None =>
        let left :=
          List.filter (fun y => if List.exist (Ident.equal y) hypotheses then false else true)
            (Auxiliary.with_dependents hypotheses) in
        match left with
        | [] => Std.clear hypotheses
        | _ =>
            Local.refuse [Message.of_string "rm:"; Auxiliary.names_message left "";
                          Message.of_string " would be left depending on what is cleared; write rm";
                          Auxiliary.names_message (Auxiliary.with_dependents hypotheses) "&";
                          Message.of_string ", or rm -r"; Auxiliary.names_message hypotheses "&"]
        end
      end)).

Ltac2 remove_recursive (hypotheses : ident list) :=
  Control.enter (fun () =>
    (all_in_context hypotheses;
      let gathered := Auxiliary.with_dependents hypotheses in
      let goal := Control.goal () in
      match List.find_opt (fun x => Auxiliary.occurs x goal) gathered with
      | Some x =>
        Local.refuse [Message.of_string "rm -r: the goal depends on "; Message.of_ident x;
                      Message.of_string ", so it cannot be cleared"]
      | None => Std.clear gathered
      end)).

#[global]
Ltac2 Notation "rm" hypotheses(list1(context_name)) :=
  remove (Local.context_idents "rm" hypotheses).

#[global]
Ltac2 Notation "rm" "-" "f" hypotheses(list1(context_name)) :=
  remove_force (Local.context_idents "rm -f" hypotheses).

#[global]
Ltac2 Notation "rm" "-" "r" hypotheses(list1(context_name)) :=
  remove_recursive (Local.context_idents "rm -r" hypotheses).
