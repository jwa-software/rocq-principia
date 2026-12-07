(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* A binary number carries its digits, where the unary types carry their value
 * in units, so an operation costs a step per digit rather than per unit.
 * [Nat.Fast] is the positives, [Nat0.Fast] adds zero, [Bin.Signed] adds a sign.
 *)

From Principia Require Export Core.All.

(* The types the binary number types name, so that a file that imports this
 * umbrella can write down what they take and return.
 *)
From Principia Require Export Relation.Accessible.
From Principia Require Export Relation.Induced.
From Principia Require Export Relation.WF.
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Base.Comparison.
From Principia Require Export Types.Former.Option.
From Principia Require Export Types.Former.Product.
From Principia Require Export Types.Literal.Literal.
From Principia Require Export Types.Number.Integer.
From Principia Require Export Types.Number.Nat.
From Principia Require Export Types.Number.Nat.Fast.
From Principia Require Export Types.Number.Nat0.
From Principia Require Export Types.Number.Nat0.Fast.

From Principia Require Export Types.Number.Binary.Bin.
