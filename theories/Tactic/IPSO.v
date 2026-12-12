(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Control Std.

(* ipso <H>    closes the goal with <H>, as Rocq's [exact <H>] does
 *
 * Latin for "by itself": the proof given is the whole of it. The preferred
 * use names the closing proof [facto], so the step reads [ipso facto], "by
 * the fact itself"; [facto] alone may be written without [&]. A tactic
 * notation, not a term notation, so [ipso] stays free as a name.
 *
 * <H> is a [preterm], typed against the goal only here, so that a hole or an
 * implicit argument in it is filled from the goal.
 *
 * A goal that is an equation beneath any number of negations also takes an
 * <H> proving it with the equation flipped, [b = a] from [a = b]; <H> is read
 * as written first, and when both readings fail the error is the first one.
 *)

Ltac2 typed (c : preterm) (t : constr) : constr :=
  Local.checked "ipso" (fun () =>
    Constr.Pretype.pretype
      Constr.Pretype.Flags.constr_flags
      (Constr.Pretype.expected_oftype t)
      c).

Ltac2 exact_preterm (c : preterm) :=
  Control.enter (fun () =>
    let goal := Control.goal () in
    match Control.case (fun () => typed c goal) with
    | Val result => let (proof, _) := result in Std.exact_no_check proof
    | Err first =>
        match Auxiliary.flipped goal with
        | Some pair =>
            let (other, depth) := pair in
            Control.once_plus
              (fun () =>
                let proof := typed c other in
                let f := Auxiliary.flipper depth in
                Control.refine (fun () => open_constr:($f $proof)))
              (fun _ => Control.zero first)
        | None => Control.zero first
        end
    end).

#[global]
Ltac2 Notation "ipso" c(preterm) :=
  exact_preterm c.

