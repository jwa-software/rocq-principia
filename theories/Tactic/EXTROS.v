(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.

(* extros <H1> ... <Hn>    put <H1> ... <Hn> back, the reverse of [intros]
 *
 * [extros a b] turns the goal G into [A -> B -> G], or [forall] where G
 * mentions them, so [intros a b] gives it back; a local definition returns
 * as [let]. Each name must be in the context and come after those it
 * depends on, and a hypothesis that depends on one of them must be named
 * too: nothing is put back that the line does not name.
 *)

#[global]
Ltac2 Notation "extros" hypotheses(list1(context_name)) :=
  Auxiliary.extro_names "extros" (Local.context_idents "extros" hypotheses).

