(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* modus aequans <H1>, <H2>    A \Biconditional B, A |- B
 *                             A \Biconditional B, B |- A
 *
 * A fifth modus in the pattern of the four of traditional logic. Bare, it
 * is a term: [ipso (modus aequans e, a)], [let proof h := modus aequans e,
 * a], or one nested in another. Only [... |- <p>] is a tactic. The premises
 * are taken in the order written, the connective first and the term
 * second, and either side of the biconditional is read.
 *
 * A second premise that is an equation beneath any number of negations is
 * also taken flipped, [b = a] for [a = b], once every reading as written
 * has failed.
 *
 * Nothing anywhere may be named [modus] or [aequans]. In the term form and
 * in the tactic, a lemma's implicit arguments may be fixed by the other
 * premise.
 *)

Ltac2 aequans_forms () := "A <-> B with A, or A <-> B with B".

#[global]
Notation "'modus' 'aequans' H1 , H2"
    := (ltac2:(Auxiliary.first_branch
                (fun () => Auxiliary.refuse_premises "modus aequans" (aequans_forms ())
                              preterm:($preterm:H1) preterm:($preterm:H2))
                (Auxiliary.with_flipped preterm:($preterm:H2)
                  [ (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Biconditional.Law.forward.elimination
                                  $preterm:H1 $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Biconditional.Law.backward.elimination
                                  $preterm:H1 $preterm:m))) ])))
  (only parsing).

Ltac2 modus_aequans (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms "modus aequans" [h1; h2];
    Auxiliary.first_branch
      (fun () => Auxiliary.refuse_premises "modus aequans" (aequans_forms ()) h1 h2)
      (Auxiliary.with_flipped h2
        [ (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Biconditional.Law.forward.elimination
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Biconditional.Law.backward.elimination
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p)) ])).

#[global]
Ltac2 Notation "modus" "aequans" h1(preterm) "," h2(preterm) "|-" p(intropattern) :=
  modus_aequans h1 h2 p.

