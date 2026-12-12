(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.IPSO.
From Principia Require Import Core.Deduction.Conjunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control.

(* conj <a>, <b>     <a> : A, <b> : B    closes |- A \Conjunction B
 * conj? <a>, <b>    as [conj], and the goal is left as it was when it is not
 *                   closed
 *
 * The goal must be a conjunction once its head is computed. Each proof is checked against its
 * side as [ipso] checks a goal, so a side that is an equation beneath any
 * number of negations also takes a proof of the equation flipped.
 *)

Ltac2 close (a : preterm) (b : preterm) :=
  Local.check_preterms "conj" [a; b];
  let (l, r) := Auxiliary.junction_sides "conj" "a conjunction" constr:(@Conjunction) in
  Auxiliary.close_holes
    (fun () => open_constr:(@Conjunction.introduction $l $r _ _)) IPSO.exact_preterm [a; b].

#[global]
Ltac2 Notation "conj" a(preterm) "," b(preterm) :=
  Control.enter (fun () => close a b).

#[global]
Ltac2 Notation "conj?" a(preterm) "," b(preterm) :=
  Control.enter (fun () => Control.once_plus (fun () => close a b) (fun _ => ())).
