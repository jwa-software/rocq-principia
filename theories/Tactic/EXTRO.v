(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.

(* extro <H>    put <H> back into the goal, the reverse of [intro]
 *
 * [extro h] turns the goal G into [H -> G], or [forall] where G mentions
 * [h], so [intro h] gives it back; a local definition returns as [let].
 * <H> must be in the context, and a hypothesis that depends on it is
 * refused: [extros] puts both back.
 *)

#[global]
Ltac2 Notation "extro" h(context_name) :=
  Auxiliary.extro_names "extro" [Local.context_ident "extro" h].
