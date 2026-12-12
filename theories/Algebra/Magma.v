(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Magma. (* Magma *)

(* An operation on [A], the bottom of the hierarchy below [Semi.Group]. The
 * class states no law: [op] is closed on [A] by its type, so every
 * operation is a magma.
 *)
(* Magma.T *)
Class T {A : \Universe} (op : A -> A -> A) : \Prop := introduction {}.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Magma := T.

End Magma. (* Magma *)

#[export]
Abbreviation Magma := Magma.T.

(* Every operation is a magma. [ #[global] ], so that every file that builds a
 * [Semi.Group] finds it and need not give the field by hand.
 *)
#[global]
Instance Operation_magma
  : \forall {A : \Universe} (op : A -> A -> A), Magma op :=
  \fun (A : \Universe) (op : A -> A -> A) . @Magma.introduction A op.
