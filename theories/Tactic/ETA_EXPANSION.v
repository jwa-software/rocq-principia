(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Constr Control Message Std.

(* [apply \eta-expansion] applies the rule eta in the places named: the
 * function named, [f], is written as [fun x . f x], which is the same
 * function. Below, <hypotheses> is a comma-separated list of hypothesis
 * names, one or more.
 *
 *   apply \eta-expansion <f> to <hypotheses>
 *   apply \eta-expansion <f> to <hypotheses> |- *
 *   apply \eta-expansion <f> to |- *
 *   apply \eta-expansion <f> to *
 *
 * A hypothesis and the goal may each carry the occurrence, counted from one,
 * that is the only one expanded there:
 *
 *   apply \eta-expansion <f> to &h at <n>, &k |- * at <n>
 *
 * [|- *] is the goal, and [*] every hypothesis together with the goal. A
 * function that does not occur in a place named is refused, and with [*] one
 * that occurs nowhere; [apply \eta-expansion? ...] passes such a place.
 *)

Ltac2 says (s : string) : message := Message.of_string s.

(* [fun x . f x], for an [f] whose type is a product once computed. *)
Ltac2 expanded (f : constr) : constr :=
  match Constr.Unsafe.kind (Std.eval_hnf (Constr.type f)) with
  | Constr.Unsafe.Prod b _ =>
      Constr.Unsafe.make
        (Constr.Unsafe.Lambda b
          (Constr.Unsafe.make
            (Constr.Unsafe.App (Constr.Unsafe.liftn 1 1 f)
              [| Constr.Unsafe.make (Constr.Unsafe.Rel 1) |])))
  | _ => Local.refuse [says "eta-expansion: "; Message.of_constr f; says " is no function"]
  end.

Ltac2 place_name (p : Auxiliary.place) : message :=
  match p with
  | Auxiliary.Place_hypothesis (h, _) => Message.of_ident h
  | _ => says "the goal"
  end.

Ltac2 eta (strict : bool) (read : unit -> constr) (ps : Auxiliary.place list) :=
  Control.enter (fun () =>
    let f := read () in
    let fun_f := expanded f in
    Auxiliary.convert "eta-expansion"
      (fun p =>
        Auxiliary.replace_occurrences f fun_f p
          (fun n =>
            if strict
            then Local.refuse [says "eta-expansion: "; Message.of_constr f;
                               says " has no occurrence "; Message.of_int n; says " in ";
                               place_name p]
            else ()))
      strict
      (fun location =>
        Local.refuse [says "eta-expansion: "; Message.of_constr f; says " does not occur ";
                      location])
      ps).

#[global]
Ltac2 Notation "apply" "\eta-expansion" f(thunk(constr))
  "to" hypotheses(opt(list1(seq(context_name, opt(seq("at", tactic(0)))), ",")))
  goal(opt(seq("|-", "*", opt(seq("at", tactic(0)))))) everywhere(opt("*")) :=
  eta true f (Auxiliary.places "eta-expansion" hypotheses goal everywhere).

#[global]
Ltac2 Notation "apply" "\eta-expansion?" f(thunk(constr))
  "to" hypotheses(opt(list1(seq(context_name, opt(seq("at", tactic(0)))), ",")))
  goal(opt(seq("|-", "*", opt(seq("at", tactic(0)))))) everywhere(opt("*")) :=
  eta false f (Auxiliary.places "eta-expansion" hypotheses goal everywhere).
