(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* modus ponens <H1>, <H2>            A -> B, A |- B
 * modus ponendo ponens <H1>, <H2>    the same rule, by its longer name
 *
 * Bare, it is a term: [ipso (modus ponens hab, ha)], [let proof b := modus
 * ponens hab, ha], or one nested in another. Only [... |- <p>] is a tactic.
 * The premises are taken in the order written, the connective first and the
 * term second.
 *
 * A second premise that is an equation beneath any number of negations is
 * also taken flipped, [b = a] for [a = b], once the reading as written has
 * failed; when both fail, the error is the first one.
 *
 * Nothing anywhere may be named [modus], [ponens] or [ponendo]. The whole
 * application is typed at once, so a lemma's implicit arguments may be
 * fixed by the other premise.
 *)

(* The levels are reserved in [Core.Notations]; only the meanings belong
 * here. [ltac2:] is what lets a term try branches: it opens a goal, runs the
 * tactic, and the proof is the term. Inside it the notation's variables are
 * [preterm]s, typed with the whole application at once.
 *)
#[global]
Notation "'modus' 'ponens' H1 , H2"
    := (ltac2:(Auxiliary.as_written_or_flipped preterm:($preterm:H2)
                (fun (m : preterm) => Control.refine (fun () =>
                    constr:($preterm:H1 $preterm:m)))))
  (only parsing).

Ltac2 modus_ponens (who : string) (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms who [h1; h2];
    Auxiliary.as_written_or_flipped h2
      (fun (m : preterm) => Std.specialize
          (Local.elaborate preterm:($preterm:h1 $preterm:m), Std.NoBindings) (Some p))).

#[global]
Ltac2 Notation "modus" "ponens" h1(preterm) "," h2(preterm) "|-" p(intropattern) :=
  modus_ponens "modus ponens" h1 h2 p.

#[global]
Notation "'modus' 'ponendo' 'ponens' H1 , H2"
    := (ltac2:(Auxiliary.as_written_or_flipped preterm:($preterm:H2)
                (fun (m : preterm) => Control.refine (fun () =>
                    constr:($preterm:H1 $preterm:m)))))
  (only parsing).

#[global]
Ltac2 Notation "modus" "ponendo" "ponens" h1(preterm) "," h2(preterm)
    "|-" p(intropattern) :=
  modus_ponens "modus ponendo ponens" h1 h2 p.
