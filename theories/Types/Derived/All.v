(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Power] combines an element with itself under an operation, a number of
 * times; [Support] tells a value of a semiring from [zero] and carries the
 * answer back into the semiring.
 *)

From Principia Require Export Core.All.

(* The classes and types the operations name, so that a file that imports
 * this umbrella can write down what they take and return.
 *)
From Principia Require Export Algebra.All.
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Collection.List.
From Principia Require Export Types.Collection.List.Fixed.
From Principia Require Export Types.Collection.List.Heterogeneous.
From Principia Require Export Types.Collection.List.Plus.
From Principia Require Export Types.Number.Nat.
From Principia Require Export Types.Number.Nat.Fast.
From Principia Require Export Types.Number.Nat0.
From Principia Require Export Types.Number.Nat0.Fast.
From Principia Require Export Types.Typeclass.Comparable.
From Principia Require Export Types.Typeclass.Ordered.

From Principia Require Export Types.Derived.Power.
From Principia Require Export Types.Derived.Support.
