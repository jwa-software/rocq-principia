(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Ordered] and [Comparable] order and tell apart the values of a type, and
 * [Setoid.Decidable] tells whether two values are equivalent;
 * [Bifunctor] maps both parameters of a type that takes two;
 * [Membership], [Emptiable], [Functor], [Inclusion], [Monad] and [Sized] describe a container;
 * [Iterator] and [Iterable] walk through one; [Hash] reads a value into a
 * [Hasher], such as [Hasher.Polynomial], which gives its code; [Into] converts
 * a value of one type to another.
 *)

From Principia Require Export Core.All.

(* The types the classes name: [Bool] and [Comparison] for their tests,
 * [Nat0] for [Sized.cardinality], [Assert] for the reflection laws, [Option]
 * and [Product] for [Iterator.next], [WF] and [Accessible] for [Iterator.wf],
 * and [Nat] for the fuel of [Iterator.fold.avec.fuel].
 *)
From Principia Require Export Relation.Accessible.
From Principia Require Export Relation.WF.
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Base.Comparison.
From Principia Require Export Types.Former.Assert.
From Principia Require Export Types.Former.Option.
From Principia Require Export Types.Former.Product.
From Principia Require Export Types.Number.Nat.
From Principia Require Export Types.Number.Nat.Fast.
From Principia Require Export Types.Number.Nat0.
From Principia Require Export Types.Number.Nat0.Fast.

From Principia Require Export Types.Typeclass.Add.
From Principia Require Export Types.Typeclass.And.
From Principia Require Export Types.Typeclass.Applicative.
From Principia Require Export Types.Typeclass.Bifunctor.
From Principia Require Export Types.Typeclass.Comparable.
From Principia Require Export Types.Typeclass.Decrement.
From Principia Require Export Types.Typeclass.Div.
From Principia Require Export Types.Typeclass.Emptiable.
From Principia Require Export Types.Typeclass.Functor.
From Principia Require Export Types.Typeclass.Hash.
From Principia Require Export Types.Typeclass.Hasher.
From Principia Require Export Types.Typeclass.Hasher.Polynomial.
From Principia Require Export Types.Typeclass.Hasher.Polynomial.Octet.
From Principia Require Export Types.Typeclass.Implies.
From Principia Require Export Types.Typeclass.Inclusion.
From Principia Require Export Types.Typeclass.Increment.
From Principia Require Export Types.Typeclass.Into.
From Principia Require Export Types.Typeclass.Iterable.
From Principia Require Export Types.Typeclass.Iterator.
From Principia Require Export Types.Typeclass.Membership.
From Principia Require Export Types.Typeclass.Modulo.
From Principia Require Export Types.Typeclass.Monad.
From Principia Require Export Types.Typeclass.Mul.
From Principia Require Export Types.Typeclass.Nand.
From Principia Require Export Types.Typeclass.Negate.
From Principia Require Export Types.Typeclass.Nimplies.
From Principia Require Export Types.Typeclass.Nor.
From Principia Require Export Types.Typeclass.Not.
From Principia Require Export Types.Typeclass.Or.
From Principia Require Export Types.Typeclass.Ordered.
From Principia Require Export Types.Typeclass.Pow.
From Principia Require Export Types.Typeclass.Setoid.
From Principia Require Export Types.Typeclass.Setoid.Decidable.
From Principia Require Export Types.Typeclass.Sized.
From Principia Require Export Types.Typeclass.Sub.
From Principia Require Export Types.Typeclass.Transposition.
From Principia Require Export Types.Typeclass.Xnor.
From Principia Require Export Types.Typeclass.Xor.

