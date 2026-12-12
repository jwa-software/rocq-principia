(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Deduction.Sejunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* modus ponendo tollens <H1>, <H2>    \neg (A \Conjunction B), A |- \neg B
 *                                     \neg (A \Conjunction B), B |- \neg A
 *
 * Bare, it is a term: [ipso (modus ponendo tollens h, a)], or one nested in
 * another. Only [... |- <p>] is a tactic. The premises are taken in the
 * order written, the connective first and the term second; either side of
 * the conjunction is read, and a sejunction [A \Sejunction B] is taken as well as
 * a negated conjunction.
 *
 * A second premise that is an equation beneath any number of negations is
 * also taken flipped, [b = a] for [a = b], once every reading as written
 * has failed.
 *
 * Nothing anywhere may be named [modus], [ponendo] or [tollens]. In the
 * term form and in the tactic, a lemma's implicit arguments may be fixed by
 * the other premise.
 *)

Ltac2 ponendo_tollens_forms () := "~ (A /\ B) or A _\/_ B, with A or with B".

#[global]
Notation "'modus' 'ponendo' 'tollens' H1 , H2"
    := (ltac2:(Auxiliary.first_branch
                (fun () =>
                  Auxiliary.refuse_premises "modus ponendo tollens" (ponendo_tollens_forms ())
                    preterm:($preterm:H1) preterm:($preterm:H2))
                (Auxiliary.with_flipped preterm:($preterm:H2)
                  [ (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.Law.exclusion.left.conjunction
                                  $preterm:H1 $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.Law.exclusion.right.conjunction
                                  $preterm:H1 $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.Law.exclusion.left.conjunction
                                  (Sejunction.Law.exclusion.conjunction $preterm:H1)
                                  $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.Law.exclusion.right.conjunction
                                  (Sejunction.Law.exclusion.conjunction $preterm:H1)
                                  $preterm:m))) ])))
  (only parsing).

Ltac2 modus_ponendo_tollens (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms "modus ponendo tollens" [h1; h2];
    Auxiliary.first_branch
      (fun () => Auxiliary.refuse_premises "modus ponendo tollens" (ponendo_tollens_forms ()) h1 h2)
      (Auxiliary.with_flipped h2
        [ (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.Law.exclusion.left.conjunction
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.Law.exclusion.right.conjunction
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.Law.exclusion.left.conjunction
                        (Sejunction.Law.exclusion.conjunction $preterm:h1)
                        $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.Law.exclusion.right.conjunction
                        (Sejunction.Law.exclusion.conjunction $preterm:h1)
                        $preterm:m), Std.NoBindings) (Some p)) ])).

#[global]
Ltac2 Notation "modus" "ponendo" "tollens" h1(preterm) "," h2(preterm)
    "|-" p(intropattern) :=
  modus_ponendo_tollens h1 h2 p.
