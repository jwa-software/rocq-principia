(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Types.Literal.All] by importing that umbrella and nothing else,
 * so anything it fails to re-export is a build failure here.
 *)
From Principia Require Import Types.Literal.All.

Example types_literal_all_delivers_numerals
  : Literal.Unsigned -> Literal.Signed -> Verum
  := fun (_ : Literal.Unsigned) (_ : Literal.Signed) . \verum.

Example types_literal_all_delivers_digits
  : Literal.DEC.Unsigned
  := Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End.
