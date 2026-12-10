(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The connectives, [\Verum], [\Falsum], [\forsome] and the syllogisms. *)

(* [Require Export], not a plain [Require]: a notation reaches a file that
 * requires this one only through [Import].
 *)
From Principia Require Export Core.Deduction.Abjunction.
From Principia Require Export Core.Deduction.Biconditional.
From Principia Require Export Core.Deduction.Conditional.
From Principia Require Export Core.Deduction.Conjunction.
From Principia Require Export Core.Deduction.Disjunction.
From Principia Require Export Core.Deduction.Exists.
From Principia Require Export Core.Deduction.Falsum.
From Principia Require Export Core.Deduction.Negation.
From Principia Require Export Core.Deduction.Sejunction.
From Principia Require Export Core.Deduction.Syllogism.
From Principia Require Export Core.Deduction.Verum.

From Principia Require Export Core.Notations.
