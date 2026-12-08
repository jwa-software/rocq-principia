(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* A machine unit is a value of fixed width, the shape a machine stores and
 * moves: [Bit], [Byte], the words [Word.W8] to [Word.W128], the integers
 * [U8] to [U64] and [I8] to [I64], which read one to eight [Byte]s as a
 * number, unsigned or in two's complement, and the floating-point numbers
 * [F32] and [F64], which read a [U32] or a [U64] as IEEE 754 does.
 *)

From Principia Require Export Core.All.

(* The types the machine units name, so that a file that imports this
 * umbrella can write down what they take and return.
 *)
From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Base.Comparison.
From Principia Require Export Types.Collection.List.
From Principia Require Export Types.Collection.List.Fixed.
From Principia Require Export Types.Collection.List.Heterogeneous.
From Principia Require Export Types.Collection.List.Plus.
From Principia Require Export Types.Former.Option.
From Principia Require Export Types.Former.Product.
From Principia Require Export Types.Literal.Literal.
From Principia Require Export Types.Number.Binary.Bin.
From Principia Require Export Types.Number.Integer.
From Principia Require Export Types.Number.Nat.
From Principia Require Export Types.Number.Nat.Fast.
From Principia Require Export Types.Number.Nat0.
From Principia Require Export Types.Number.Nat0.Fast.
From Principia Require Export Types.Typeclass.Ordered.

From Principia Require Export Coding.Machine.Bit.
From Principia Require Export Coding.Machine.Byte.
From Principia Require Export Coding.Machine.Endian.
From Principia Require Export Coding.Machine.Float.IEEE754.
From Principia Require Export Coding.Machine.Float.IEEE754.F32.
From Principia Require Export Coding.Machine.Float.IEEE754.F64.
From Principia Require Export Coding.Machine.Modular.
From Principia Require Export Coding.Machine.Signed.
From Principia Require Export Coding.Machine.Signed.I16.
From Principia Require Export Coding.Machine.Signed.I32.
From Principia Require Export Coding.Machine.Signed.I64.
From Principia Require Export Coding.Machine.Signed.I8.
From Principia Require Export Coding.Machine.Unsigned.
From Principia Require Export Coding.Machine.Unsigned.U16.
From Principia Require Export Coding.Machine.Unsigned.U32.
From Principia Require Export Coding.Machine.Unsigned.U64.
From Principia Require Export Coding.Machine.Unsigned.U8.
From Principia Require Export Coding.Machine.Word.
From Principia Require Export Coding.Machine.Word.ARM.
From Principia Require Export Coding.Machine.Word.MIPS.
From Principia Require Export Coding.Machine.Word.RISCV.
From Principia Require Export Coding.Machine.Word.W128.
From Principia Require Export Coding.Machine.Word.W16.
From Principia Require Export Coding.Machine.Word.W32.
From Principia Require Export Coding.Machine.Word.W64.
From Principia Require Export Coding.Machine.Word.W8.
From Principia Require Export Coding.Machine.Word.X86.
