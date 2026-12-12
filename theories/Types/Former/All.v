(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* A type former builds a type from other types: [Option A], [A \Product B],
 * [A \Coproduct B], [Result E A], [K \Assignment V], [Extended A], the
 * dependent [Sigma], and [Assert b], the proposition a [Bool] reads as.
 *)

From Principia Require Export Core.All.

(* The types and classes the formers name, so that a file that imports this
 * umbrella can write down what they take and return.
 *)
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Typeclass.Applicative.
From Principia Require Export Types.Typeclass.Comparable.
From Principia Require Export Types.Typeclass.Functor.
From Principia Require Export Types.Typeclass.Monad.

From Principia Require Export Types.Former.Assert.
From Principia Require Export Types.Former.Assignment.
From Principia Require Export Types.Former.Coproduct.
From Principia Require Export Types.Former.Extended.
From Principia Require Export Types.Former.Option.
From Principia Require Export Types.Former.Product.
From Principia Require Export Types.Former.Result.
From Principia Require Export Types.Former.Sigma.
