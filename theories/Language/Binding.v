(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Increment.

Module Binding. (* Binding *)

Module De. (* Binding.De *)

(* A variable named by a number: the number of binders between it and the
 * binder it refers to, [0] for the nearest.
 *)
Module Bruijn. (* Binding.De.Bruijn *)

(* [a] at [0], and the value of [s] at [n] moved to [n \add 1]. *)
(* Binding.De.Bruijn.extend *)
(* [\forall {A : \Universe}, A -> (\Nat0 -> A) -> \Nat0 -> A] *)
Definition extend := \fun {A : \Universe} (a : A) (s : \Nat0 -> A) (n : \Nat0) .
  match n with
  | Nat0.Zero                     => a
  | Nat0.Positive Nat.One           => s Nat0.Zero
  | Nat0.Positive (Nat.Successor p) => s (Nat0.Positive p)
  end.

(* A renaming used under one more binder: [0] stays, and [n \add 1] goes where
 * [r] takes [n], one place further.
 *)
(* Binding.De.Bruijn.lift *)
(* [(\Nat0 -> \Nat0) -> \Nat0 -> \Nat0] *)
Definition lift := \fun (r : \Nat0 -> \Nat0) .
  extend Nat0.Zero (\fun (n : \Nat0) . \increment (r n)).

End Bruijn. (* Binding.De.Bruijn *)

End De. (* Binding.De *)

End Binding. (* Binding *)
