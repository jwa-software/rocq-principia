(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Ltac2 Require Array Constr Control Int Message Std Unification.

(* quod idem est    closes a goal <a> = <b> whose two sides are the same
 *
 * Latin for "which is the same thing". The two sides are the same when they
 * compute to the same term, a definition standing for what it is defined
 * as: Rocq compares them as it compares the type of a proof with the goal,
 * so no step that computes is written before. A goal that is a definition
 * of an equation is read as that equation. Sides that stay different are
 * refused, and the goal is left as it was. Any other goal is refused, one
 * a constructor proves included: [ipso <constructor>] closes that. A
 * tactic notation, not a term notation, so [quod], [idem] and [est] stay
 * free as names.
 *)
Ltac2 idem_refuse (m : string) :=
  Control.zero
    (Tactic_failure
      (Some (Message.concat (Message.of_string "quod idem est: ") (Message.of_string m)))).

(* The sides are the last two arguments, [<a> = <b>] carrying its type
 * argument in front of them. A goal written [<a> = <a>] is closed at once;
 * any other is first restated as [<a> = <a>], which the comparison has just
 * shown to be the same statement.
 *)
Ltac2 quod_idem_est () :=
  Control.enter (fun () =>
    let written := Control.goal () in
    let goal := if Auxiliary.is_equation written then written else Std.eval_hnf written in
    if Auxiliary.is_equation goal
    then
      match Constr.Unsafe.kind goal with
      | Constr.Unsafe.App head args =>
          let n := Array.length args in
          let a := Array.get args (Int.sub n 2) in
          let b := Array.get args (Int.sub n 1) in
          let same := Array.copy args in
          Array.set same (Int.sub n 1) a;
          let restated := Constr.Unsafe.make (Constr.Unsafe.App head same) in
          if Constr.equal written restated
          then Std.reflexivity ()
          else if Unification.conv_full a b
          then (Std.change None (fun _ => restated) Auxiliary.goal; Std.reflexivity ())
          else idem_refuse "the two sides are not identical"
      | _ => idem_refuse "the goal is not an identity"
      end
    else idem_refuse "the goal is not an identity").

#[global]
Ltac2 Notation "quod" "idem" "est" :=
  quod_idem_est ().
