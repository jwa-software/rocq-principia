(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

(* Conditional is the conditional, [if A then B]. [->] is the kernel's
 * non-dependent [forall], which this line only gives a spelling.
 *)
Notation "A -> B" := (forall (_ : A), B)
  : principia_type_scope.

(* [A -> B] spelled by name, by the start of the name and as a word. Each side
 * is read as a proposition, so a type that is not one, such as a [Type] or
 * [Nat], is refused; what is built is the plain [A -> B].
 *)
Notation "A \Conditional B"
    := (ltac2:(Control.refine (fun () =>
                (fun (x : constr) (y : constr) => constr:(forall (_ : $x), $y))
                  (Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
                    (Constr.Pretype.expected_oftype constr:(Prop)) preterm:($preterm:A))
                  (Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
                    (Constr.Pretype.expected_oftype constr:(Prop)) preterm:($preterm:B)))))
  (only parsing)
  : principia_type_scope.
Notation "A \cond B"
    := (ltac2:(Control.refine (fun () =>
                (fun (x : constr) (y : constr) => constr:(forall (_ : $x), $y))
                  (Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
                    (Constr.Pretype.expected_oftype constr:(Prop)) preterm:($preterm:A))
                  (Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
                    (Constr.Pretype.expected_oftype constr:(Prop)) preterm:($preterm:B)))))
  (only parsing)
  : principia_type_scope.
Notation "A \implies B"
    := (ltac2:(Control.refine (fun () =>
                (fun (x : constr) (y : constr) => constr:(forall (_ : $x), $y))
                  (Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
                    (Constr.Pretype.expected_oftype constr:(Prop)) preterm:($preterm:A))
                  (Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
                    (Constr.Pretype.expected_oftype constr:(Prop)) preterm:($preterm:B)))))
  (only parsing)
  : principia_type_scope.

(* No type is declared for [->], so the module carries the connective's
 * name by itself; its laws read [Conditional.Law.transitivity].
 *)
Module Conditional. (* Conditional *)

Module Law. (* Conditional.Law *)

(* Conditional.Law.reflexivity *)
Theorem reflexivity : forall {A : Prop}, A -> A.
Proof.
  ut supra.
Qed.

(* Conditional.Law.transitivity *)
Theorem transitivity
  : forall {A : Prop} {B : Prop} {C : Prop}, (A -> B) -> (B -> C) -> (A -> C).
Proof.
  intros A B C.
  intro ab.
  intro bc.
  intro a.
  let proof b := ab a.
  let proof facto := bc b.
  ipso facto.
Qed.

(* The three structural rules of Gentzen's sequent calculus, as theorems
 * about [->]: weakening, contraction and exchange.
 *)

(* Conditional.Law.weakening *)
Theorem weakening : forall {A : Prop} {B : Prop}, A -> B -> A.
Proof.
  intros A B.
  intro a.
  intro b.
  ipso a.
Qed.

(* Conditional.Law.contraction *)
Theorem contraction
  : forall {A : Prop} {B : Prop}, (A -> A -> B) -> A -> B.
Proof.
  intros A B.
  intro f.
  intro a.
  ipso (f a a).
Qed.

(* Its own converse: applying it twice restores the order. *)
(* Conditional.Law.exchange *)
Theorem exchange
  : forall {A : Prop} {B : Prop} {C : Prop}, (A -> B -> C) -> B -> A -> C.
Proof.
  intros A B C.
  intro f.
  intro b.
  intro a.
  ipso (f a b).
Qed.

End Law. (* Conditional.Law *)

(* Two laws of [->] are stated higher up, each in a second module of this
 * name in the lowest file that knows both connectives:
 * [Conditional.Law.congruence] in [Core.Deduction.Biconditional] and
 * [Conditional.Law.exclusion.abjunction] in [Core.Deduction.Abjunction].
 *)

End Conditional. (* Conditional *)
