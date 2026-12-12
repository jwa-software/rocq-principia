(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Message RedFlags Std.

(* [apply \zeta-reduction] applies the rule zeta and no other in the places
 * named: every [let x := v in b] becomes [b] with [v] for [x]. Below,
 * <hypotheses> is a comma-separated list of hypothesis names, one or more.
 *
 *   apply \zeta-reduction to <hypotheses>
 *   apply \zeta-reduction to <hypotheses> |- *
 *   apply \zeta-reduction to |- *
 *   apply \zeta-reduction to *
 *
 * [|- *] is the goal, and [*] every hypothesis together with the goal. A
 * place named with no [let] is refused, and [*] when no place has one;
 * [apply \zeta-reduction? to ...] passes such a place.
 *)

(* Each place is reduced by the rule alone; [strict] refuses a place named
 * with nothing to reduce.
 *)
Ltac2 zeta (strict : bool) (ps : Auxiliary.place list) :=
  Auxiliary.convert "zeta-reduction"
    (fun p => Std.cbv RedFlags.zeta (Auxiliary.clause_of p))
    strict
    (fun location =>
      Local.refuse [Message.of_string "zeta-reduction: no let occurs "; location])
    ps.

#[global]
Ltac2 Notation "apply" "\zeta-reduction" "to"
  hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  zeta true (Auxiliary.places_without_occurrences "zeta-reduction" hypotheses goal everywhere).

#[global]
Ltac2 Notation "apply" "\zeta-reduction?" "to"
  hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  zeta false (Auxiliary.places_without_occurrences "zeta-reduction" hypotheses goal everywhere).
