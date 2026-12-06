(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Byte.

Module Word. (* Word *)

(* Eight bits under the name of their width, beside [Word.W16] to
 * [Word.W128]. It is the module [Byte] itself, not a copy: [Word.W8.T] is
 * [Byte.T].
 *)
Module W8 := Principia.Coding.Machine.Byte.Byte. (* Word.W8 *)

Abbreviation W8 := W8.T.

End Word. (* Word *)
