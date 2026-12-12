(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Deduction.Conjunction.
From Principia Require Import Core.Deduction.Disjunction.
From Principia Require Import Core.Deduction.Exists.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Import Notations.
From Ltac2 Require Constr Control List Message Std String.

(* De Morgan, unfolding a negated disjunction or a negated [\forsome].
 *
 *   de morgan <H>    \neg (A \Disjunction B) |- (\neg A) \Conjunction (\neg B)
 *                    \neg (\forsome x, P x) |- \forall x, \neg P x
 *
 * Only these two unfold. [\neg (A \Conjunction B)] and [\neg (\forall x, P x)] are refused
 * with an error saying why: [(\neg A) \Disjunction (\neg B)] would have to name which of [A] and
 * [B] fails, and [\forsome x, \neg P x] which [x] fails, and neither premise
 * says, so those directions are not constructive. Any other shape is
 * refused as well.
 *
 * Bare, it is a term: [ipso (de morgan h)], [let proof p := de morgan h].
 * [de morgan <H> |- <p>] is a tactic adding the result. Nothing anywhere
 * may be named [de] or [morgan].
 *
 *   de morgan in <hypotheses>          rewrites each in place
 *   de morgan in |- *                  rewrites the goal in place
 *   de morgan in <hypotheses> |- *     both
 *
 * <hypotheses> is a comma-separated list of names, one or more. These change
 * the targets themselves and add nothing. On the goal the same two shapes
 * are rewritten, each an equivalence, so a provable goal stays provable.
 * [\neg (A \Conjunction B)] and [\neg (\forall x, P x)] are refused there too: [(\neg A)
 * \Disjunction (\neg B)]
 * and [\forsome x, \neg P x] would prove them, but may not be provable where the
 * original is, as [\neg (A \Conjunction (\neg A))] shows.
 *
 * [Ltac2.Notations] is imported for [lazy_match!] inside this file; an
 * [Import] does not travel, so a file importing this one still sees none of
 * Rocq's tactic syntax.
 *)

(* Every form reads the shape first, so that a refusal carries its reason
 * instead of a unification error. An implication is a [\forall] too, so
 * [\neg (A -> B)] is caught first and gets the general message.
 *)
Ltac2 de_morgan_refuse (t : constr) :=
  lazy_match! t with
  | \neg (_ \Conjunction _) =>
      Local.refuse [Message.of_string "de morgan: ~ (A /\ B) does not split constructively,";
                    Message.of_string " since it does not say which of A and B fails"]
  | \neg (?_a -> ?_b) =>
      Local.refuse [Message.of_string "de morgan: expects a hypothesis of the shape";
                    Message.of_string " ~ (A \/ B) or ~ (forsome x, P x)"]
  | \neg (\forall _, _) =>
      Local.refuse [Message.of_string "de morgan: ~ (forall x, P x) does not split constructively,";
                    Message.of_string " since it does not say which x fails"]
  | _ =>
      Local.refuse [Message.of_string "de morgan: expects a hypothesis of the shape";
                    Message.of_string " ~ (A \/ B) or ~ (forsome x, P x)"]
  end.

(* [\forall x, \neg P x] for the predicate <p> over <a>. A <p> written as a
 * [fun] has its body put under the binder, as [exists] does in [EXISTS.v],
 * so the statement carries no beta-redex.
 *)
Ltac2 universal_negation (a : constr) (p : constr) : constr :=
  match Constr.Unsafe.kind p with
  | Constr.Unsafe.Lambda b body =>
      Constr.Unsafe.make
        (Constr.Unsafe.Prod b (Constr.Unsafe.make (Constr.Unsafe.App constr:(Negation) [| body |])))
  | _ => constr:(\forall (x : $a), \neg $p x)
  end.

(* The unfolded proof of what <h> proves. The law is cast to the statement
 * [universal_negation] builds, not the proof: [let proof] refuses a value
 * cast at its top.
 *)
Ltac2 de_morgan_of (h : constr) : constr :=
  let t := Constr.type h in
  lazy_match! t with
  | \neg (?a \Disjunction ?b) =>
      constr:(Biconditional.Law.forward.elimination (Negation.Law.De.Morgan.disjunction $a $b) $h)
  | \neg (@Exists ?a ?p) =>
      let after := universal_negation a p in
      constr:(Biconditional.Law.forward.elimination
        (Negation.Law.De.Morgan.existential $a $p : \neg (@Exists $a $p) \Biconditional $after) $h)
  | _ => de_morgan_refuse t
  end.

(* The level is reserved in [Core.Notations]; only the meaning belongs here.
 * Inside [ltac2:] the notation's variable is a [preterm], typed by the
 * [constr:] quotation.
 *)
#[global]
Notation "'de' 'morgan' H" :=
  (ltac2:(Control.refine (fun () => de_morgan_of constr:($preterm:H))))
  (only parsing).

#[global]
Ltac2 Notation "de" "morgan" h(thunk(constr)) "|-" p(intropattern) :=
  Control.enter (fun () =>
    Std.specialize (de_morgan_of (Local.checked "de morgan" h), Std.NoBindings) (Some p)).

Ltac2 de_morgan_in_hypothesis (h : ident) :=
  Auxiliary.replace_hypothesis h (de_morgan_of (Control.hyp h)).

(* The goal is rewritten backward, from the new statement to the old, which
 * is why only the two equivalences are allowed here.
 *)
Ltac2 de_morgan_in_goal () :=
  lazy_match! goal with
  | [ |- \neg (?a \Disjunction ?b) ] =>
      Control.refine (fun () =>
        open_constr:(Biconditional.Law.backward.elimination
          (Negation.Law.De.Morgan.disjunction $a $b)
          (_ : (\neg $a) \Conjunction (\neg $b))))
  | [ |- \neg (@Exists ?a ?p) ] =>
      let after := universal_negation a p in
      Control.refine (fun () =>
        open_constr:(Biconditional.Law.backward.elimination
          (Negation.Law.De.Morgan.existential $a $p)
          (_ : $after)))
  | [ |- \neg (_ \Conjunction _) ] =>
      Local.refuse [Message.of_string "de morgan: a goal ~ (A /\ B) is left alone,";
                    Message.of_string " since ~ A \/ ~ B may not be provable where it is"]
  | [ |- \neg (?_a -> ?_b) ] =>
      Local.refuse [Message.of_string "de morgan: expects a goal of the shape";
                    Message.of_string " ~ (A \/ B) or ~ (forsome x, P x)"]
  | [ |- \neg (\forall _, _) ] =>
      Local.refuse [Message.of_string "de morgan: a goal ~ (forall x, P x) is left alone,";
                    Message.of_string " since forsome x, ~ P x may not be provable where it is"]
  | [ |- _ ] =>
      Local.refuse [Message.of_string "de morgan: expects a goal of the shape";
                    Message.of_string " ~ (A \/ B) or ~ (forsome x, P x)"]
  end.

#[global]
Ltac2 Notation "de" "morgan" "in" hypotheses(list1(context_name, ",")) :=
  Control.enter (fun () =>
    List.iter de_morgan_in_hypothesis (Local.context_idents "de morgan" hypotheses)).

#[global]
Ltac2 Notation "de" "morgan" "in" "|-" "*" :=
  Control.enter de_morgan_in_goal.

#[global]
Ltac2 Notation "de" "morgan" "in" hypotheses(list1(context_name, ",")) "|-" "*" :=
  Control.enter (fun () =>
    List.iter de_morgan_in_hypothesis (Local.context_idents "de morgan" hypotheses);
    de_morgan_in_goal ()).

