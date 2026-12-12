(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Tactic.Ltac.
From Ltac2 Require Control Std.

(* divide et impera    turns a goal whose type has one constructor into one
 *                     goal per premise of it, as Rocq's [split] does
 *
 * Latin for "divide and rule": the goal is divided here, and each part is
 * proved after. [A \Conjunction B] leaves [A] and [B]; [P \Biconditional Q] leaves [P -> Q] and
 * [Q -> P]. A tactic notation, not a term notation, so [divide], [et] and
 * [impera] stay free as names.
 *)
#[global]
Ltac2 Notation "divide" "et" "impera" :=
  Control.enter (fun () => Std.split false Std.NoBindings).
