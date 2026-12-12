(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.IPSO.
From Principia Require Import Core.Deduction.Disjunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Message.

(* disj <c>          <c> : A or <c> : B    closes |- A \Disjunction B
 * disj <a>, _       <a> : A               closes |- A \Disjunction B
 * disj _, <b>       <b> : B               closes |- A \Disjunction B
 *
 * Each form takes a [?] after [disj] ([disj? <c>], [disj? <a>, _],
 * [disj? _, <b>]), which leaves the goal as it was when it is not closed.
 *
 * The goal must be a disjunction once its head is computed. [disj <c>] tries the left side
 * first, then the right; the forms with [_] try only the side written. The
 * proof is checked against its side as [ipso] checks a goal, so a side that
 * is an equation beneath any number of negations also takes a proof of the
 * equation flipped.
 *)

Ltac2 sides () : constr * constr :=
  Auxiliary.junction_sides "disj" "a disjunction" constr:(@Disjunction).

Ltac2 left_side (c : preterm) (l : constr) (r : constr) :=
  Auxiliary.close_holes
    (fun () => open_constr:(@Disjunction.introduction_left $l $r _)) IPSO.exact_preterm [c].

Ltac2 right_side (c : preterm) (l : constr) (r : constr) :=
  Auxiliary.close_holes
    (fun () => open_constr:(@Disjunction.introduction_right $l $r _)) IPSO.exact_preterm [c].

Ltac2 close_left (a : preterm) :=
  Local.check_preterms "disj" [a];
  let (l, r) := sides () in
  left_side a l r.

Ltac2 close_right (b : preterm) :=
  Local.check_preterms "disj" [b];
  let (l, r) := sides () in
  right_side b l r.

Ltac2 close_either (c : preterm) :=
  Local.check_preterms "disj" [c];
  let (l, r) := sides () in
  Control.once_plus
    (fun () => left_side c l r)
    (fun _ =>
      Control.once_plus
        (fun () => right_side c l r)
        (fun _ =>
          Local.refuse
            [Message.of_string "disj: the proof fits neither side of the disjunction"])).

#[global]
Ltac2 Notation "disj" a(preterm) "," "_" :=
  Control.enter (fun () => close_left a).

#[global]
Ltac2 Notation "disj" "_" "," b(preterm) :=
  Control.enter (fun () => close_right b).

#[global]
Ltac2 Notation "disj" c(preterm) :=
  Control.enter (fun () => close_either c).

#[global]
Ltac2 Notation "disj?" a(preterm) "," "_" :=
  Control.enter (fun () => Control.once_plus (fun () => close_left a) (fun _ => ())).

#[global]
Ltac2 Notation "disj?" "_" "," b(preterm) :=
  Control.enter (fun () => Control.once_plus (fun () => close_right b) (fun _ => ())).

#[global]
Ltac2 Notation "disj?" c(preterm) :=
  Control.enter (fun () => Control.once_plus (fun () => close_either c) (fun _ => ())).
