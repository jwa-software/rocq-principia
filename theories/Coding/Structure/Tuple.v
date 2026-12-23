(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Types.Collection.List.Heterogeneous.

Module Tuple. (* Tuple *)

(* [Tuple] is the name programs give [List.Heterogeneous]. Each name below is
 * that type's own given again, an abbreviation of its operation or an alias
 * of its module, so a law about the one is a law about the other.
 *)
#[export]
Abbreviation T := List.Heterogeneous.T.

#[export]
Abbreviation Tuple := T.

#[export]
Abbreviation Element := List.Heterogeneous.Element.

#[export]
Abbreviation get := List.Heterogeneous.get.

#[export]
Abbreviation concat := List.Heterogeneous.concat.

#[export]
Abbreviation split := List.Heterogeneous.split.

#[export]
Abbreviation first := List.Heterogeneous.first.

#[export]
Abbreviation rest := List.Heterogeneous.rest.

#[export]
Abbreviation set := List.Heterogeneous.set.

Module Law. (* Tuple.Law *)

Module conversion := List.Heterogeneous.Law.conversion. (* Tuple.Law.conversion *)

Module retrieval := List.Heterogeneous.Law.retrieval. (* Tuple.Law.retrieval *)

Module concatenation := List.Heterogeneous.Law.concatenation. (* Tuple.Law.concatenation *)

Module splitting := List.Heterogeneous.Law.splitting. (* Tuple.Law.splitting *)

Module projection := List.Heterogeneous.Law.projection. (* Tuple.Law.projection *)

Module setting := List.Heterogeneous.Law.setting. (* Tuple.Law.setting *)

End Law. (* Tuple.Law *)

End Tuple. (* Tuple *)

#[export]
Abbreviation Tuple := Tuple.T.
