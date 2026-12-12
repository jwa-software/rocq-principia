(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* The reflexivity of [=].
 *
 *   refl <x>    |- x = x
 *
 * Bare, it is a term: [ipso (refl &n)], [(refl unknown) \disj _]. Only
 * [refl <x> |- <p>] is a tactic, and <p> must be new. A goal [x = x] is
 * closed by [quod idem est]. Nothing anywhere may be named [refl].
 *)
#[global]
Notation "'refl' X" := (Identity.reflexivity X)
  (only parsing).

Ltac2 refl_turnstile (x : unit -> constr) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    let c := Local.checked "refl" x in
    Auxiliary.must_be_new "refl" p;
    Std.specialize (constr:(Identity.reflexivity $c), Std.NoBindings) (Some p)).

#[global]
Ltac2 Notation "refl" x(thunk(constr)) "|-" p(intropattern) :=
  refl_turnstile x p.
