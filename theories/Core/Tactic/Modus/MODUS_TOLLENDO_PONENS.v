(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* modus tollendo ponens <H1>, <H2>    A \Disjunction B, \neg A |- B
 *                                     A \Disjunction B, \neg B |- A
 *
 * Bare, it is a term: [ipso (modus tollendo ponens h, na)], or one nested
 * in another. Only [... |- <p>] is a tactic. The premises are taken in the
 * order written, the connective first and the term second, and either side
 * of the disjunction is read.
 *
 * A second premise that is an equation beneath any number of negations is
 * also taken flipped, [\neg (b = a)] for [\neg (a = b)], once every reading as
 * written has failed.
 *
 * Nothing anywhere may be named [modus], [tollendo] or [ponens]. In the
 * term form and in the tactic, a lemma's implicit arguments may be fixed by
 * the other premise.
 *)

Ltac2 tollendo_ponens_forms () := "A \/ B with ~ A, or A \/ B with ~ B".

#[global]
Notation "'modus' 'tollendo' 'ponens' H1 , H2"
    := (ltac2:(Auxiliary.first_branch
                (fun () =>
                  Auxiliary.refuse_premises "modus tollendo ponens" (tollendo_ponens_forms ())
                    preterm:($preterm:H1) preterm:($preterm:H2))
                (Auxiliary.with_flipped preterm:($preterm:H2)
                  [ (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.Law.elimination.left.disjunction
                                  $preterm:H1 $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.Law.elimination.right.disjunction
                                  $preterm:H1 $preterm:m))) ])))
  (only parsing).

Ltac2 modus_tollendo_ponens (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms "modus tollendo ponens" [h1; h2];
    Auxiliary.first_branch
      (fun () => Auxiliary.refuse_premises "modus tollendo ponens" (tollendo_ponens_forms ()) h1 h2)
      (Auxiliary.with_flipped h2
        [ (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.Law.elimination.left.disjunction
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.Law.elimination.right.disjunction
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p)) ])).

#[global]
Ltac2 Notation "modus" "tollendo" "ponens" h1(preterm) "," h2(preterm)
    "|-" p(intropattern) :=
  modus_tollendo_ponens h1 h2 p.
