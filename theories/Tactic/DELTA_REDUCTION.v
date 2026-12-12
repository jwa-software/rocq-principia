(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Control Env List Message RedFlags Std.

(* [apply \delta-reduction] applies the rule delta and no other in the places
 * named: each definition named is replaced by its body, and nothing else
 * changes. Below, <definitions> is a comma-separated list of definitions,
 * one or more, a local definition of the context written [&P]; <hypotheses>
 * is a comma-separated list of hypothesis names, one or more.
 *
 *   apply \delta-reduction <definitions> to <hypotheses>
 *   apply \delta-reduction <definitions> to <hypotheses> |- *
 *   apply \delta-reduction <definitions> to |- *
 *   apply \delta-reduction <definitions> to *
 *
 * With one definition, a hypothesis and the goal may each carry the
 * occurrence, counted from one, that is the only one replaced there:
 *
 *   apply \delta-reduction <d> to &h at <n>, &k, &l at <n> |- * at <n>
 *
 * [|- *] is the goal, and [*] every hypothesis together with the goal. A
 * definition that does not occur in a place named is refused, and with [*]
 * one that occurs nowhere; [apply \delta-reduction? ...] passes such a place.
 *)

Ltac2 says (s : string) : message := Message.of_string s.

(* The term a definition stands for, and its body. *)
Ltac2 term_of (r : Std.reference) : constr :=
  match r with
  | Std.VarRef x => Control.hyp x
  | _ => Env.instantiate r
  end.

Ltac2 body_of (r : Std.reference) : constr :=
  Std.eval_cbv { RedFlags.none with Std.rConst := [r] } (term_of r).

Ltac2 place_name (p : Auxiliary.place) : message :=
  match p with
  | Auxiliary.Place_hypothesis (h, _) => Message.of_ident h
  | _ => says "the goal"
  end.

(* One definition in every place named; [strict] refuses a place where it
 * does not occur, or has no <n>th occurrence.
 *)
Ltac2 reduce_one (strict : bool) (d : Std.reference * message) (ps : Auxiliary.place list) :=
  match d with
  | (r, shown) =>
      let c := term_of r in
      let body := body_of r in
      Auxiliary.convert "delta-reduction"
        (fun p =>
          Auxiliary.replace_occurrences c body p
            (fun n =>
              if strict
              then Local.refuse [says "delta-reduction: "; shown; says " has no occurrence ";
                                 Message.of_int n; says " in "; place_name p]
              else ()))
        strict
        (fun location =>
          Local.refuse [says "delta-reduction: "; shown; says " does not occur "; location])
        ps
  end.

Ltac2 carries_occurrence (p : Auxiliary.place) : bool :=
  match Auxiliary.occurrence_of p with
  | Some _ => true
  | None => false
  end.

Ltac2 delta
  (strict : bool) (ds : (unit option * (unit -> constr)) list) (ps : Auxiliary.place list) :=
  Control.enter (fun () =>
    match ds with
    | [_] => ()
    | _ =>
        if List.exist carries_occurrence ps
        then Local.refuse [says "delta-reduction: an occurrence needs one definition"]
        else ()
    end;
    List.iter
      (fun d => reduce_one strict (Auxiliary.definition "delta-reduction" d) ps)
      ds).

#[global]
Ltac2 Notation "apply" "\delta-reduction" ds(list1(seq(opt("&"), thunk(open_constr)), ","))
  "to" hypotheses(opt(list1(seq(context_name, opt(seq("at", tactic(0)))), ",")))
  goal(opt(seq("|-", "*", opt(seq("at", tactic(0)))))) everywhere(opt("*")) :=
  delta true ds (Auxiliary.places "delta-reduction" hypotheses goal everywhere).

#[global]
Ltac2 Notation "apply" "\delta-reduction?" ds(list1(seq(opt("&"), thunk(open_constr)), ","))
  "to" hypotheses(opt(list1(seq(context_name, opt(seq("at", tactic(0)))), ",")))
  goal(opt(seq("|-", "*", opt(seq("at", tactic(0)))))) everywhere(opt("*")) :=
  delta false ds (Auxiliary.places "delta-reduction" hypotheses goal everywhere).
