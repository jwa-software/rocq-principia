(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.IPSO.
From Principia Require Import Core.Deduction.Abjunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control.

(* abj <a>, <nb>     <a> : A, <nb> : \neg B    closes |- A \Abjunction B
 * abj? <a>, <nb>    as [abj], and the goal is left as it was when it is not
 *                   closed
 *
 * The goal must be an abjunction once its head is computed. Each proof is checked against
 * its side as [ipso] checks a goal, so a side that is an equation beneath any
 * number of negations also takes a proof of the equation flipped.
 *)

Ltac2 close (a : preterm) (nb : preterm) :=
  Local.check_preterms "abj" [a; nb];
  let (l, r) := Auxiliary.junction_sides "abj" "an abjunction" constr:(@Abjunction) in
  Auxiliary.close_holes
    (fun () => open_constr:(@Abjunction.introduction $l $r _ _)) IPSO.exact_preterm [a; nb].

#[global]
Ltac2 Notation "abj" a(preterm) "," nb(preterm) :=
  Control.enter (fun () => close a nb).

#[global]
Ltac2 Notation "abj?" a(preterm) "," nb(preterm) :=
  Control.enter (fun () => Control.once_plus (fun () => close a nb) (fun _ => ())).
