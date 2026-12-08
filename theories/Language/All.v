(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Languages as data: the terms of a language, the substitution of terms for
 * their variables, how the terms compute, and their types.
 *)

(* A term is built from values of [Types], so a file that imports this
 * umbrella gets that layer too.
 *)
From Principia Require Export Types.All.

From Principia Require Export Language.Binding.
From Principia Require Export Language.Imp.
From Principia Require Export Language.Imp.Pointer.
From Principia Require Export Language.Imp.Pointer.LinkedList.
From Principia Require Export Language.Lambda.
From Principia Require Export Language.Memory.
