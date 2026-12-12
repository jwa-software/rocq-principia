(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The collection types and the interfaces they answer to. *)

From Principia Require Export Core.All.

(* The types the collections name, so that a file that imports this umbrella
 * can write down what they take and return. The classes of [Algebra] are
 * left to [Types.All].
 *)
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Base.Comparison.
From Principia Require Export Types.Derived.Support.
From Principia Require Export Types.Former.Assert.
From Principia Require Export Types.Former.Extended.
From Principia Require Export Types.Former.Option.
From Principia Require Export Types.Former.Product.
From Principia Require Export Types.Number.Nat.
From Principia Require Export Types.Number.Nat.Fast.
From Principia Require Export Types.Number.Nat0.
From Principia Require Export Types.Number.Nat0.Fast.
From Principia Require Export Types.Typeclass.Ordered.

(* The interfaces the collections answer to, which live with the other
 * type classes.
 *)
From Principia Require Export Types.Typeclass.Applicative.
From Principia Require Export Types.Typeclass.Container.
From Principia Require Export Types.Typeclass.Emptiable.
From Principia Require Export Types.Typeclass.Functor.
From Principia Require Export Types.Typeclass.Iterable.
From Principia Require Export Types.Typeclass.Iterator.
From Principia Require Export Types.Typeclass.Monad.
From Principia Require Export Types.Typeclass.Sized.

From Principia Require Export Types.Collection.Graph.Directed.
From Principia Require Export Types.Collection.Graph.Directed.Search.Breadth.
From Principia Require Export Types.Collection.Graph.Directed.Search.Depth.
From Principia Require Export Types.Collection.Graph.Directed.Topological.
From Principia Require Export Types.Collection.Interval.
From Principia Require Export Types.Collection.Interval.Allen.
From Principia Require Export Types.Collection.Interval.Endpoint.
From Principia Require Export Types.Collection.List.
From Principia Require Export Types.Collection.List.Fixed.
From Principia Require Export Types.Collection.List.Heterogeneous.
From Principia Require Export Types.Collection.List.Plus.
From Principia Require Export Types.Collection.Map.
From Principia Require Export Types.Collection.Map.Avl.
From Principia Require Export Types.Collection.Map.Avl.Annotated.
From Principia Require Export Types.Collection.Map.Ordered.
From Principia Require Export Types.Collection.Menge.
From Principia Require Export Types.Collection.Menge.Avl.
From Principia Require Export Types.Collection.Menge.Ordered.
From Principia Require Export Types.Collection.Menge.Predicate.
From Principia Require Export Types.Collection.Multiset.
From Principia Require Export Types.Collection.Multiset.Avl.
From Principia Require Export Types.Collection.Multiset.Ordered.
From Principia Require Export Types.Collection.Range.
From Principia Require Export Types.Collection.Tree.
From Principia Require Export Types.Collection.Tree.Avl.
From Principia Require Export Types.Collection.Tree.Bst.
From Principia Require Export Types.Collection.Tree.Canonical.
From Principia Require Export Types.Collection.Tree.Heap.
