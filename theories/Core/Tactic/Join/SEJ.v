(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.IPSO.
From Principia Require Import Core.Deduction.Sejunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Message.

(* sej <a>, <nb>     <a> : A, <nb> : \neg B    closes |- A \Sejunction B
 * sej <na>, <b>     <na> : \neg A, <b> : B    closes |- A \Sejunction B
 * sej? <a>, <b>     as [sej], and the goal is left as it was when it is not
 *                   closed
 *
 * The goal must be a sejunction once its head is computed. The left introduction is tried
 * first, then the right. Each proof is checked against its side as [ipso]
 * checks a goal, so a side that is an equation beneath any number of
 * negations also takes a proof of the equation flipped.
 *)

Ltac2 close (a : preterm) (b : preterm) :=
  Local.check_preterms "sej" [a; b];
  let (l, r) := Auxiliary.junction_sides "sej" "a sejunction" constr:(@Sejunction) in
  Control.once_plus
    (fun () =>
      Auxiliary.close_holes
        (fun () => open_constr:(@Sejunction.introduction_left $l $r _ _))
        IPSO.exact_preterm [a; b])
    (fun _ =>
      Control.once_plus
        (fun () =>
          Auxiliary.close_holes
            (fun () => open_constr:(@Sejunction.introduction_right $l $r _ _))
            IPSO.exact_preterm [a; b])
        (fun _ =>
          Local.refuse
            [Message.of_string "sej: the two proofs fit neither introduction of the sejunction"])).

#[global]
Ltac2 Notation "sej" a(preterm) "," b(preterm) :=
  Control.enter (fun () => close a b).

#[global]
Ltac2 Notation "sej?" a(preterm) "," b(preterm) :=
  Control.enter (fun () => Control.once_plus (fun () => close a b) (fun _ => ())).
