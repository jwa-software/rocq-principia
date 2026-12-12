(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Tactic.Ltac.
From Ltac2 Require Std.

(* intro [<name>] [<location>]    intro one premise
 *
 * Rocq's own tactic, borrowed as it is. [Tactic.Ltac] loads Ltac2 without
 * [Ltac2.Notations], which holds the syntax of every Rocq tactic, so none
 * exists until it is declared; this declaration is copied from
 * [Ltac2.Notations]. The abbreviation lets the bare name be passed where a
 * tactic is expected, as Rocq's own does.
 *)

#[global]
Ltac2 Notation "intro" id(opt(ident)) mv(opt(move_location)) :=
  Std.intro id mv.
Ltac2 Abbreviation intro := intro.

