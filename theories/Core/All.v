(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The definitions, notations, connectives and equality that every other layer
 * shares.
 *)

(* [Require Export], not a plain [Require]: a notation and an open scope reach
 * a file that requires this one only through [Import], so qualified access
 * would deliver nothing.
 *
 * [Tactic.All] is exported too, though it is a layer of its own: a file that
 * takes [Core] writes its proofs, and without the tactic language it would fall
 * back to Rocq's default proof mode, where every built-in tactic is open again.
 *)
From Principia Require Export Core.Combinator.
From Principia Require Export Core.Deduction.All.
From Principia Require Export Core.Identity.
From Principia Require Export Core.Notations.
From Principia Require Export Core.Tactic.All.
From Principia Require Export Tactic.All.

(* Instance resolution looks up a hint database named [typeclass_instances],
 * and [class_tactics.ml] expects it to already exist rather than creating it.
 * [Corelib.Init.Notations] is where it normally comes from; with [-noinit]
 * this line is. Declaring a class with a substructure field is the first
 * thing that reaches for it.
 *)
Create HintDb typeclass_instances discriminated.
