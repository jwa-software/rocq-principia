(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Message RedFlags Std.

(* [apply \beta-reduction] applies the rule beta and no other in the places
 * named: every [fun] applied to an argument becomes its body with the
 * argument for its variable, until none is left, the ones the reduction
 * makes included. Below, <hypotheses> is a comma-separated list of
 * hypothesis names, one or more.
 *
 *   apply \beta-reduction to <hypotheses>
 *   apply \beta-reduction to <hypotheses> |- *
 *   apply \beta-reduction to |- *
 *   apply \beta-reduction to *
 *
 * [|- *] is the goal, and [*] every hypothesis together with the goal. A
 * place named with no beta-redex is refused, and [*] when no place has one;
 * [apply \beta-reduction? to ...] passes such a place.
 *)

(* Each place is reduced by the rule alone; [strict] refuses a place named
 * with nothing to reduce.
 *)
Ltac2 beta (strict : bool) (ps : Auxiliary.place list) :=
  Auxiliary.convert "beta-reduction"
    (fun p => Std.cbv RedFlags.beta (Auxiliary.clause_of p))
    strict
    (fun location =>
      Local.refuse [Message.of_string "beta-reduction: no beta-redex occurs "; location])
    ps.

#[global]
Ltac2 Notation "apply" "\beta-reduction" "to"
  hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  beta true (Auxiliary.places_without_occurrences "beta-reduction" hypotheses goal everywhere).

#[global]
Ltac2 Notation "apply" "\beta-reduction?" "to"
  hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  beta false (Auxiliary.places_without_occurrences "beta-reduction" hypotheses goal everywhere).
