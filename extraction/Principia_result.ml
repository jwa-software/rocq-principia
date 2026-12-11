(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The library's [Result E A], its error type first, as OCaml's [('a, 'e) result],
   whose value type comes first. *)
type ('e, 'a) t = ('a, 'e) Stdlib.result
