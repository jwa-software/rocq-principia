(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Core.All.

(* The types the number types name, so that a file that imports this
 * umbrella can write down what they take and return.
 *)
From Principia Require Export Relation.Accessible.
From Principia Require Export Relation.Induced.
From Principia Require Export Relation.WF.
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Base.Comparison.
From Principia Require Export Types.Former.Assert.
From Principia Require Export Types.Former.Option.

From Principia Require Export Types.Literal.Literal.
From Principia Require Export Types.Number.Binary.All.
From Principia Require Export Types.Number.Integer.
From Principia Require Export Types.Number.Nat.
From Principia Require Export Types.Number.Nat.Fast.
From Principia Require Export Types.Number.Nat0.
From Principia Require Export Types.Number.Nat0.Fast.
From Principia Require Export Types.Number.Rational.
From Principia Require Export Types.Number.Rational.Fast.

(* A numeral with no [%] key is an [Integer] wherever no number type is
 * expected: [Nat], [Nat0] and [Integer] bind their scopes to themselves, and
 * this opens the integer one for a file that imports the umbrella. It opens
 * the scope's notations as well, so a bare [a + b] reads as [Integer.add].
 *)
Open Scope principia_integer_scope.
