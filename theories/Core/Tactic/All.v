(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The tactics that apply the laws of [Core]: the rules of inference by name,
 * the laws of [=] as terms, witnesses, and the move of a statement along a
 * conversion.
 *)

(* [Require Export], not a plain [Require]: a tactic notation reaches a file
 * that requires this one only through [Import].
 *)
From Principia Require Export Core.Tactic.CONGRU.
From Principia Require Export Core.Tactic.DE_MORGAN.
From Principia Require Export Core.Tactic.DNI.
From Principia Require Export Core.Tactic.EUCLID.
From Principia Require Export Core.Tactic.EXISTS.
From Principia Require Export Core.Tactic.EXUE.
From Principia Require Export Core.Tactic.Join.All.
From Principia Require Export Core.Tactic.MUTATIS_MUTANDIS.
From Principia Require Export Core.Tactic.Modus.All.
From Principia Require Export Core.Tactic.PER_REFLEXIONEM.
From Principia Require Export Core.Tactic.REFL.
From Principia Require Export Core.Tactic.SYMM.
From Principia Require Export Core.Tactic.Syllogism.All.
From Principia Require Export Core.Tactic.TNR.
From Principia Require Export Core.Tactic.TRANS.
