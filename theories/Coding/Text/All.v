(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Ascii] is a character of one byte, ASCII below 128 and Latin-1 above;
 * [Ascii.String] is a string of [Ascii] characters; [Utf8] is a Unicode
 * character, held as its UTF-8 bytes; [Utf8.String] is a string of [Utf8]
 * characters. A string literal arrives as the [Literal.Byte]s of its UTF-8
 * bytes.
 *)

From Principia Require Export Core.All.

(* The types the text types name, so that a file that imports this umbrella
 * can write down what they take and return.
 *)
From Principia Require Export Coding.Machine.Byte.
From Principia Require Export Coding.Machine.Unsigned.U32.
From Principia Require Export Coding.Machine.Unsigned.U8.
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Base.Comparison.
From Principia Require Export Types.Collection.List.
From Principia Require Export Types.Collection.List.Fixed.
From Principia Require Export Types.Collection.List.Heterogeneous.
From Principia Require Export Types.Collection.List.Plus.
From Principia Require Export Types.Former.Assert.
From Principia Require Export Types.Former.Option.
From Principia Require Export Types.Literal.Literal.
From Principia Require Export Types.Number.Nat0.
From Principia Require Export Types.Number.Nat0.Fast.
From Principia Require Export Types.Typeclass.Iterable.
From Principia Require Export Types.Typeclass.Membership.
From Principia Require Export Types.Typeclass.Ordered.
From Principia Require Export Types.Typeclass.Sized.

From Principia Require Export Coding.Text.Ascii.
From Principia Require Export Coding.Text.Utf8.
