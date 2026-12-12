(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Message RedFlags Std.

(* [apply \iota-reduction] applies the rule iota and no other in the places
 * named: a [match] whose object is a constructor becomes the branch of that
 * constructor, its fields put in, and a [fix] or [cofix] applied to a
 * constructor is unfolded one layer. Below, <hypotheses> is a
 * comma-separated list of hypothesis names, one or more.
 *
 *   apply \iota-reduction to <hypotheses>
 *   apply \iota-reduction to <hypotheses> |- *
 *   apply \iota-reduction to |- *
 *   apply \iota-reduction to *
 *
 * [|- *] is the goal, and [*] every hypothesis together with the goal. A
 * place named with no iota-redex is refused, and [*] when no place has one;
 * [apply \iota-reduction? to ...] passes such a place.
 *)

(* The flags of iota: [match], [fix] and [cofix]. *)
Ltac2 iota_flags : Std.red_flags :=
  { Std.rStrength := Std.Norm; Std.rBeta := false; Std.rMatch := true; Std.rFix := true;
    Std.rCofix := true; Std.rZeta := false; Std.rDelta := false; Std.rConst := [] }.

(* Each place is reduced by the rule alone; [strict] refuses a place named
 * with nothing to reduce.
 *)
Ltac2 iota (strict : bool) (ps : Auxiliary.place list) :=
  Auxiliary.convert "iota-reduction"
    (fun p => Std.cbv iota_flags (Auxiliary.clause_of p))
    strict
    (fun location =>
      Local.refuse [Message.of_string "iota-reduction: no iota-redex occurs "; location])
    ps.

#[global]
Ltac2 Notation "apply" "\iota-reduction" "to"
  hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  iota true (Auxiliary.places_without_occurrences "iota-reduction" hypotheses goal everywhere).

#[global]
Ltac2 Notation "apply" "\iota-reduction?" "to"
  hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  iota false (Auxiliary.places_without_occurrences "iota-reduction" hypotheses goal everywhere).
