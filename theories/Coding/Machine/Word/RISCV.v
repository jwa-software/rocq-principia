(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Word.W16.
From Principia Require Import Coding.Machine.Word.W32.
From Principia Require Import Coding.Machine.Word.W64.
From Principia Require Import Coding.Machine.Word.W128.

(* The words under the names RISC-V gives them, where a word is 32 bits. Each
 * is the width module itself, not a copy: [Word.RISCV.W.T] is [Word.W32].
 *)

(* The halfword, 16 bits. *)
Module H := Principia.Coding.Machine.Word.W16.Word.W16. (* H *)

(* The word, 32 bits. *)
Module W := Principia.Coding.Machine.Word.W32.Word.W32. (* W *)

(* The doubleword, 64 bits. *)
Module D := Principia.Coding.Machine.Word.W64.Word.W64. (* D *)

(* The quadword, 128 bits. *)
Module Q := Principia.Coding.Machine.Word.W128.Word.W128. (* Q *)
