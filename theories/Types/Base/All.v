(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* A base type is built from no other type: every constructor takes no
 * argument, so the values can be listed. [Empty] has none, [Unit] one, [Bool]
 * two, [Comparison] and [Kleene3] three.
 *)

From Principia Require Export Core.All.

From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Base.Comparison.
From Principia Require Export Types.Base.Empty.
From Principia Require Export Types.Base.Kleene3.
From Principia Require Export Types.Base.Kleene3.Logic.
From Principia Require Export Types.Base.Kleene3.Strong.
From Principia Require Export Types.Base.Kleene3.Weak.
From Principia Require Export Types.Base.Unit.
