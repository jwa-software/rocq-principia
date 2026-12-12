(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The tactic language: Ltac2 with Rocq's own tactic syntax hidden, and the
 * tactics that name no definition of this library. The tactics that apply
 * the laws of [Core] live in [Principia.Core.Tactic].
 *)

From Principia Require Export Tactic.Auxiliary.
From Principia Require Export Tactic.BETA_REDUCTION.
From Principia Require Export Tactic.DELTA_REDUCTION.
From Principia Require Export Tactic.DIVIDE_ET_IMPERA.
From Principia Require Export Tactic.ETA_EXPANSION.
From Principia Require Export Tactic.EX_FALSO_QUODLIBET.
From Principia Require Export Tactic.EXTRO.
From Principia Require Export Tactic.EXTROS.
From Principia Require Export Tactic.INTRO.
From Principia Require Export Tactic.INTROS.
From Principia Require Export Tactic.IOTA_REDUCTION.
From Principia Require Export Tactic.IPSO.
From Principia Require Export Tactic.LEIBNIZ.
From Principia Require Export Tactic.LEMMA.
From Principia Require Export Tactic.LET.
From Principia Require Export Tactic.LET_PROOF.
From Principia Require Export Tactic.Local.
From Principia Require Export Tactic.Ltac.
From Principia Require Export Tactic.MATCH.
From Principia Require Export Tactic.MV.
From Principia Require Export Tactic.QUOD_EST_ABSURDUM.
From Principia Require Export Tactic.QUOD_IDEM_EST.
From Principia Require Export Tactic.RM.
From Principia Require Export Tactic.SIMPL.
From Principia Require Export Tactic.TRY.
From Principia Require Export Tactic.UNFOLD.
From Principia Require Export Tactic.UT_SUPRA.
From Principia Require Export Tactic.ZETA_REDUCTION.
