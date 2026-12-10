(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Irreflexive. (* Irreflexive *)

(* Irreflexive.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { irreflexivity
    : \forall (x : A), \neg R x x }.

Abbreviation Irreflexive := T.

End Irreflexive. (* Irreflexive *)

Abbreviation Irreflexive := Irreflexive.T.
