(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* modus tollens <H1>, <H2>              A -> B, \neg B |- \neg A
 * modus tollendo tollens <H1>, <H2>     the same rule, by its longer name
 *
 * Bare, it is a term: [ipso (modus tollens hab, hnb)], or one nested in
 * another. Only [... |- <p>] is a tactic. The premises are taken in the
 * order written, the connective first and the term second.
 *
 * A second premise that is an equation beneath any number of negations is
 * also taken flipped, [\neg (b = a)] for [\neg (a = b)], once the reading as
 * written has failed; when both fail, the error is the first one.
 *
 * Nothing anywhere may be named [modus], [tollens] or [tollendo]. The whole
 * application is typed at once, so a lemma's implicit arguments may be
 * fixed by the other premise.
 *)

#[global]
Notation "'modus' 'tollens' H1 , H2"
    := (ltac2:(Auxiliary.as_written_or_flipped preterm:($preterm:H2)
                (fun (m : preterm) => Control.refine (fun () =>
                    constr:(Negation.Law.contraposition $preterm:H1 $preterm:m)))))
  (only parsing).

Ltac2 modus_tollens (who : string) (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms who [h1; h2];
    Auxiliary.as_written_or_flipped h2
      (fun (m : preterm) => Std.specialize
          (Local.elaborate preterm:(Negation.Law.contraposition $preterm:h1 $preterm:m),
            Std.NoBindings)
          (Some p))).

#[global]
Ltac2 Notation "modus" "tollens" h1(preterm) "," h2(preterm) "|-" p(intropattern) :=
  modus_tollens "modus tollens" h1 h2 p.

#[global]
Notation "'modus' 'tollendo' 'tollens' H1 , H2"
    := (ltac2:(Auxiliary.as_written_or_flipped preterm:($preterm:H2)
                (fun (m : preterm) => Control.refine (fun () =>
                    constr:(Negation.Law.contraposition $preterm:H1 $preterm:m)))))
  (only parsing).

#[global]
Ltac2 Notation "modus" "tollendo" "tollens" h1(preterm) "," h2(preterm)
    "|-" p(intropattern) :=
  modus_tollens "modus tollendo tollens" h1 h2 p.
