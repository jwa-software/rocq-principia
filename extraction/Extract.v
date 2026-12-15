(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The extraction plugin ships with Rocq in [Corelib], apart from its
 * standard library, so loading it brings in nothing but the command.
 *)
From Corelib Require Extraction.
From Principia Require Import Coding.All.
From Principia Require Import Types.All.

(* Each name below is a module, and also the prefix of the abbreviation of
 * the same name inside it, as [Bool.Bool]; extraction warns of the two
 * readings and takes the module, which is the one meant.
 *)
Set Warnings "-extraction-ambiguous-name".

(* The files land beside this one in the build directory, which is where dune
 * looks for them; extraction warns that it chose that directory by default.
 *)
Set Warnings "-extraction-default-directory".

Extraction Language OCaml.

(* Five types become their OCaml counterparts. Each mapping is trusted: the
 * constructors are paired with the OCaml ones by position, in the order the
 * [Inductive] declares them, and nothing checks the pairing. [Option]
 * declares [None] first. A wrong order for [Option], [Product] or [List]
 * fails to compile, the arities differing; for [Bool] it would compile and
 * swap [true] and [false], and for [Result] it would compile wherever the
 * value and the error share a type, both of which [extraction_test.ml] would
 * catch. [Result] takes its error type first, so it becomes
 * [Principia_result.t], OCaml's [('a, 'e) result] with its parameters swapped.
 *)
Extract Inductive Principia.Types.Base.Bool.Bool       => "bool"   [ "true" "false" ].
Extract Inductive Principia.Types.Former.Option.Option        => "option" [ "None" "Some" ].
Extract Inductive Principia.Types.Former.Product.Product      => "( * )"  [ "(,)" ].
Extract Inductive Principia.Types.Former.Result.Result        => "Principia_result.t" [ "Ok" "Error" ].
Extract Inductive Principia.Types.Collection.List.List => "list"   [ "[]" "(::)" ].

(* The combinators and the projections are written out where they are used, so
 * that a function given to a fold is called directly and not through
 * [Combinator.swap] or [Projection.left].
 *)
Extraction Inline
  Principia.Core.Combinator.Combinator.identity
  Principia.Core.Combinator.Combinator.compose
  Principia.Core.Combinator.Combinator.swap
  Principia.Core.Combinator.Combinator.compose.strong
  Principia.Algebra.Projection.Projection.left
  Principia.Algebra.Projection.Projection.right.

(* Every module of [Types] and [Coding] that computes, and [Tropical] of
 * [Algebra], into one file [Principia.ml]: the proofs are erased, so
 * [Menge.Ordered] becomes the [Tree.Binary] of its canonical tree and [Map.Avl] the
 * [Tree.Avl] it holds.
 *)
Extraction "Principia.ml"
  Principia.Algebra.Tropical.Tropical
  Principia.Types.Base.Bool.Bool
  Principia.Types.Base.Comparison.Comparison
  Principia.Types.Base.Void.Void
  Principia.Types.Base.Kleene3.Kleene3
  Principia.Types.Base.Kleene3.Strong.Kleene3.Strong
  Principia.Types.Base.Kleene3.Weak.Kleene3.Weak
  Principia.Types.Base.Unit.Unit
  Principia.Coding.Calendar.Month.Month
  Principia.Coding.Calendar.Weekday.Weekday
  Principia.Coding.Calendar.Gregorian.Date.Date
  Principia.Coding.Calendar.Gregorian.IsoWeekDate.IsoWeekDate
  Principia.Types.Typeclass.Setoid.Setoid
  Principia.Types.Typeclass.Comparable.Comparable
  Principia.Types.Former.Coproduct.Coproduct
  Principia.Types.Former.Option.Option
  Principia.Types.Typeclass.Ordered.Ordered
  Principia.Types.Derived.Power.Power
  Principia.Types.Former.Product.Product
  Principia.Types.Former.Assignment.Assignment
  Principia.Types.Former.Result.Result
  Principia.Types.Former.Sigma.Sigma
  Principia.Types.Derived.Support.Support
  Principia.Types.Number.Nat.Nat
  Principia.Types.Number.Nat.Fast.Nat
  Principia.Types.Number.Nat0.Nat0
  Principia.Types.Number.Nat0.Fast.Nat0
  Principia.Types.Number.Integer.Integer
  Principia.Types.Number.Rational.Rational
  Principia.Types.Number.Rational.Fast.Rational
  Principia.Types.Literal.DEC.Literal.DEC
  Principia.Types.Literal.HEX.Literal.HEX
  Principia.Types.Literal.Literal.Literal
  Principia.Types.Number.Binary.Bin.Bin
  Principia.Coding.Machine.Bit.Bit
  Principia.Coding.Machine.Byte.Byte
  Principia.Coding.Machine.Endian.Endian
  Principia.Coding.Machine.Word.W16.Word.W16
  Principia.Coding.Machine.Word.W32.Word.W32
  Principia.Coding.Machine.Word.W64.Word.W64
  Principia.Coding.Machine.Word.W128.Word.W128
  Principia.Coding.Machine.Unsigned.U8.U8
  Principia.Coding.Machine.Unsigned.U16.U16
  Principia.Coding.Machine.Unsigned.U32.U32
  Principia.Coding.Machine.Unsigned.U64.U64
  Principia.Coding.Machine.Signed.I8.I8
  Principia.Coding.Machine.Signed.I16.I16
  Principia.Coding.Machine.Signed.I32.I32
  Principia.Coding.Machine.Signed.I64.I64
  Principia.Types.Collection.List.List
  Principia.Types.Collection.List.Plus.List
  Principia.Types.Collection.List.Heterogeneous.List
  Principia.Types.Collection.List.Fixed.List
  Principia.Types.Collection.Tree.Tree
  Principia.Types.Collection.Tree.Bst.Tree
  Principia.Types.Collection.Tree.Avl.Tree
  Principia.Types.Collection.Tree.Heap.Tree
  Principia.Types.Collection.Menge.Menge
  Principia.Types.Collection.Menge.Ordered.Menge
  Principia.Types.Collection.Map.Avl.Map
  Principia.Types.Collection.Map.Avl.Annotated.Map
  Principia.Types.Collection.Graph.Directed.Graph
  Principia.Types.Collection.Graph.Directed.Search.Breadth.Graph
  Principia.Types.Collection.Graph.Directed.Search.Depth.Graph
  Principia.Types.Collection.Graph.Directed.Topological.Graph
  Principia.Coding.Text.Ascii.Ascii
  Principia.Coding.Text.Utf8.Utf8
  Principia.Coding.Serialization.Json.Json.
