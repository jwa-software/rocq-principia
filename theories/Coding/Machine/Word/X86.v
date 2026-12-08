(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Word.W16.
From Principia Require Import Coding.Machine.Word.W32.
From Principia Require Import Coding.Machine.Word.W64.

(* The words under the names x86 gives them, where a word is 16 bits. Each is
 * the width module itself, not a copy: [Word.X86.D.T] is [Word.W32].
 *)

(* The word, 16 bits. *)
Module W := Principia.Coding.Machine.Word.W16.Word.W16. (* W *)

(* The doubleword, 32 bits. *)
Module D := Principia.Coding.Machine.Word.W32.Word.W32. (* D *)

(* The quadword, 64 bits. *)
Module Q := Principia.Coding.Machine.Word.W64.Word.W64. (* Q *)
