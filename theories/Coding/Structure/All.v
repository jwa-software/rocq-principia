(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The structures a program knows by name: [Tuple] and [Array] are
 * [List.Heterogeneous] and [List.Fixed], [Stack] is [List] reached at its
 * head, [Queue] and [Queue.DE] hold two lists each, and [Queue.Priority] is
 * [Tree.Heap].
 *)

From Principia Require Export Core.All.

(* The types the structures name, so that a file that imports this umbrella
 * can write down what they take and return.
 *)
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Base.Unit.
From Principia Require Export Types.Collection.List.
From Principia Require Export Types.Collection.List.Fixed.
From Principia Require Export Types.Collection.List.Heterogeneous.
From Principia Require Export Types.Collection.List.Plus.
From Principia Require Export Types.Collection.Tree.Heap.
From Principia Require Export Types.Former.Option.
From Principia Require Export Types.Former.Product.
From Principia Require Export Types.Number.Nat.
From Principia Require Export Types.Number.Nat.Fast.
From Principia Require Export Types.Number.Nat0.
From Principia Require Export Types.Number.Nat0.Fast.
From Principia Require Export Types.Typeclass.Iterable.
From Principia Require Export Types.Typeclass.Membership.
From Principia Require Export Types.Typeclass.Sized.

From Principia Require Export Coding.Structure.Array.
From Principia Require Export Coding.Structure.Queue.
From Principia Require Export Coding.Structure.Stack.
From Principia Require Export Coding.Structure.Tuple.
