(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Tactic.All.
From Principia Require Import Types.All.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From principia_test Require Import Refusal.

Ltac2 Notation "lazy_match!" t(tactic(6)) "with" m(constr_matching) "end" : 0 :=
  Pattern.lazy_match0 t m.

Ltac2 Notation "lazy_match!" "goal" "with" m(goal_matching) "end" : 0 :=
  Pattern.lazy_goal_match0 false m.

Example core_tactic_all_delivers_de_morgan
  : forall (A : Prop) (B : Prop), ~ (A \/ B) -> ~ A /\ ~ B.
Proof.
  intros A B h.
  ipso (de morgan h).
Qed.

Example core_tactic_all_delivers_de_morgan_destructured
  : forall (A : Prop) (B : Prop), ~ (A \/ B) -> ~ B.
Proof.
  intros A B h.
  de morgan h |- [na nb].
  ipso nb.
Qed.

Example core_tactic_all_delivers_de_morgan_turnstile
  : forall (A : Prop) (B : Prop), ~ (A \/ B) -> ~ A /\ ~ B.
Proof.
  intros A B h.
  de morgan h |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_de_morgan_refusing_a_conjunction
  : forall (A : Prop) (B : Prop), ~ (A /\ B) -> ~ (A /\ B).
Proof.
  intros A B h.
  refuses "de morgan: ~ (A /\ B) does not split constructively, since it does not say which of A
          and B fails"
    de morgan h |- x.
  refuses "de morgan: ~ (A /\ B) does not split constructively, since it does not say which of A
          and B fails"
    let proof x := de morgan h.
  ipso h.
Qed.

Example core_tactic_all_delivers_de_morgan_existential
  : forall (A : Type) (P : A -> Prop), ~ (forsome (x : A), P x) -> forall (x : A), ~ P x.
Proof.
  intros A P h.
  ipso (de morgan h).
Qed.

Example core_tactic_all_delivers_de_morgan_existential_turnstile
  : forall (A : Type) (P : A -> Prop) (a : A), ~ (forsome (x : A), P x) -> ~ P a.
Proof.
  intros A P a h.
  de morgan h |- facto.
  ipso (facto a).
Qed.

Example core_tactic_all_delivers_de_morgan_existential_let_proof
  : forall (A : Type) (Q : A -> Prop) (R : Prop) (a : A),
      ~ (forsome (x : A), Q x \/ R) -> ~ (Q a \/ R).
Proof.
  intros A Q R a h.
  let proof p := de morgan &h.
  ipso (&p &a).
Qed.

Example core_tactic_all_delivers_de_morgan_refusing_a_universal
  : forall (A : Type) (P : A -> Prop), ~ (forall (x : A), P x) -> ~ (forall (x : A), P x).
Proof.
  intros A P h.
  refuses "de morgan: ~ (forall x, P x) does not split constructively, since it does not say which
          x fails"
    de morgan h |- x.
  refuses "de morgan: ~ (forall x, P x) does not split constructively, since it does not say which
          x fails"
    let proof x := de morgan h.
  ipso h.
Qed.

Example core_tactic_all_delivers_de_morgan_in_hypothesis
  : forall (A : Prop) (B : Prop), ~ (A \/ B) -> ~ B.
Proof.
  intros A B h.
  de morgan in h.
  lazy_match! Constr.type &h with
  | ~ A /\ ~ B => match h with | na nb end
  end.
  ipso nb.
Qed.

Example core_tactic_all_delivers_de_morgan_in_goal
  : forall (A : Type) (P : A -> Prop), (forall (x : A), ~ P x) -> ~ (forsome (x : A), P x).
Proof.
  intros A P h.
  de morgan in |- *.
  lazy_match! goal with
  | [ |- forall (x : A), ~ P x ] => ipso h
  end.
Qed.

Example core_tactic_all_delivers_de_morgan_in_hypothesis_and_goal
  : forall (A : Prop) (B : Prop), ~ (A \/ B) -> ~ (A \/ B).
Proof.
  intros A B h.
  de morgan in h |- *.
  ipso h.
Qed.

Example core_tactic_all_delivers_de_morgan_in_two_hypotheses
  : forall (A : Prop) (B : Prop) (C : Prop) (D : Prop),
      ~ (A \/ B) -> ~ (C \/ D) -> (~ A /\ ~ B) /\ (~ C /\ ~ D).
Proof.
  intros A B C D h k.
  de morgan in &h, &k.
  conj &h, &k.
Qed.

Example core_tactic_all_delivers_de_morgan_in_existential_hypothesis
  : forall (A : Type) (Q : A -> Prop) (R : Prop),
      ~ (forsome (x : A), Q x \/ R) -> forall (x : A), ~ (Q x \/ R).
Proof.
  intros A Q R h.
  de morgan in &h.
  lazy_match! Constr.type &h with
  | forall (x : A), ~ (Q x \/ R) => ipso &h
  end.
Qed.

Example core_tactic_all_delivers_de_morgan_in_refusing_a_conjunction
  : forall (A : Prop) (B : Prop), ~ (A /\ B) -> ~ (A /\ B).
Proof.
  intros A B h.
  refuses "de morgan: ~ (A /\ B) does not split constructively, since it does not say which of A
          and B fails"
    de morgan in h.
  refuses "de morgan: a goal ~ (A /\ B) is left alone, since ~ A \/ ~ B may not be provable where
          it is"
    de morgan in |- *.
  ipso h.
Qed.

Example core_tactic_all_delivers_dni
  : forall (A : Prop), A -> ~ ~ A.
Proof.
  intros A a.
  ipso (dni a).
Qed.

Example core_tactic_all_delivers_dni_nested
  : forall (A : Prop), A -> ~ ~ ~ ~ A.
Proof.
  intros A a.
  ipso (dni (dni a)).
Qed.

Example core_tactic_all_delivers_dni_turnstile
  : forall (A : Prop), A -> ~ ~ A.
Proof.
  intros A a.
  dni a |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_tnr
  : forall (A : Prop), ~ ~ ~ A -> ~ A.
Proof.
  intros A nnna.
  ipso (tnr nnna).
Qed.

Example core_tactic_all_delivers_tnr_of_dni
  : forall (A : Prop), ~ A -> ~ A.
Proof.
  intros A na.
  ipso (tnr (dni na)).
Qed.

Example core_tactic_all_delivers_tnr_turnstile
  : forall (A : Prop), ~ ~ ~ A -> ~ A.
Proof.
  intros A nnna.
  tnr nnna |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_dni_in_hypothesis
  : forall (A : Prop), A -> ~ ~ A.
Proof.
  intros A a.
  dni in a.
  lazy_match! Constr.type &a with
  | ~ ~ A => ipso a
  end.
Qed.

Example core_tactic_all_delivers_dni_in_goal
  : forall (A : Prop), A -> ~ ~ A.
Proof.
  intros A a.
  dni in |- *.
  lazy_match! goal with
  | [ |- A ] => ipso a
  end.
Qed.

Example core_tactic_all_delivers_dni_in_hypothesis_and_goal
  : forall (A : Prop), A -> ~ ~ ~ ~ A.
Proof.
  intros A a.
  dni in a |- *.
  ipso a.
Qed.

Example core_tactic_all_delivers_dni_in_two_hypotheses
  : forall (A : Prop) (B : Prop), A -> B -> ~ ~ A /\ ~ ~ B.
Proof.
  intros A B a b.
  dni in &a, &b.
  conj &a, &b.
Qed.

Example core_tactic_all_delivers_tnr_in_hypothesis
  : forall (A : Prop), ~ ~ ~ A -> ~ A.
Proof.
  intros A nnna.
  tnr in nnna.
  lazy_match! Constr.type &nnna with
  | ~ A => ipso nnna
  end.
Qed.

Example core_tactic_all_delivers_tnr_in_goal
  : forall (A : Prop), ~ ~ ~ A -> ~ A.
Proof.
  intros A nnna.
  tnr in |- *.
  lazy_match! goal with
  | [ |- ~ ~ ~ A ] => ipso nnna
  end.
Qed.

Example core_tactic_all_delivers_tnr_in_hypothesis_and_goal
  : forall (A : Prop), ~ ~ ~ A -> ~ A.
Proof.
  intros A nnna.
  tnr in nnna |- *.
  ipso (dni nnna).
Qed.

Example core_tactic_all_delivers_tnr_in_two_hypotheses
  : forall (A : Prop) (B : Prop), ~ ~ ~ A -> ~ ~ ~ B -> ~ A /\ ~ B.
Proof.
  intros A B nnna nnnb.
  tnr in &nnna, &nnnb.
  conj &nnna, &nnnb.
Qed.

Example core_tactic_all_delivers_tnr_in_refusing_a_double_negation
  : forall (A : Prop), ~ ~ A -> ~ ~ A.
Proof.
  intros A nna.
  refuses "tnr: expects ~ ~ ~ A, since ~ ~ A |- A in general is not constructive" tnr in nna.
  ipso nna.
Qed.

Example core_tactic_all_delivers_let
  : forall (m : Nat), m = m.
Proof.
  intro m.
  let k := m.
  lazy_match! goal with
  | [ _ := m |- _ ] => quod idem est
  end.
Qed.

Example core_tactic_all_delivers_let_of_an_application
  : forall (m : Nat), Nat.add m m = Nat.add m m.
Proof.
  intro m.
  let k := Nat.add m m.
  lazy_match! goal with
  | [ _ := Nat.add m m |- _ ] => quod idem est
  end.
Qed.

Example core_tactic_all_delivers_let_with_a_type
  : forall (m : Nat), Nat.add m m = Nat.add m m.
Proof.
  intro m.
  let k : Nat := Nat.add m m.
  lazy_match! goal with
  | [ _ := Nat.add m m : Nat |- _ ] => quod idem est
  end.
Qed.

Example core_tactic_all_delivers_let_proof
  : forall (m : Nat) (n : Nat),
      (m < n -> Nat.add Nat.One m < Nat.add Nat.One n)%n.
Proof.
  intros m n h.
  let proof facto := Nat.Law.addition.order.monotonicity Nat.One m n h.
  ipso facto.
Qed.

Example core_tactic_all_delivers_let_proof_with_a_pattern
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B /\ C) -> A -> C.
Proof.
  intros A B C hab ha.
  let proof [b c] := hab ha.
  ipso c.
Qed.

Example core_tactic_all_delivers_let_proof_with_a_type
  : forall (A : Prop) (B : Prop), (A -> B) -> A -> B.
Proof.
  intros A B hab ha.
  let proof facto
    : B
    := hab ha.
  lazy_match! Constr.type &facto with
  | B => ipso facto
  end.
Qed.

Example core_tactic_all_delivers_let_with_an_arrow_type
  : forall (m : Nat), m = m.
Proof.
  intro m.
  let f : Nat -> Nat := Nat.add &m.
  lazy_match! goal with
  | [ _ := Nat.add m : Nat -> Nat |- _ ] => quod idem est
  end.
Qed.

Example core_tactic_all_delivers_let_proof_retyping_a_hypothesis
  : forall (A : Prop), ~ A -> ~ A.
Proof.
  intros A h.
  let proof h
    : A -> Falsum
    := h.
  lazy_match! Constr.type &h with
  | A -> Falsum => ipso h
  end.
Qed.

Example core_tactic_all_delivers_let_retyping_a_definition
  : forall (A : Prop) (na : ~ A), na = na.
Proof.
  intros A na.
  let k := na in |- *.
  let k : A -> Falsum := k.
  lazy_match! goal with
  | [ _ := na : A -> Falsum |- _ ] => quod idem est
  end.
Qed.

Example core_tactic_all_delivers_let_proof_shadowing
  : forall (A : Prop) (B : Prop), (A -> B) -> A -> B.
Proof.
  intros A B hab h.
  let proof h := hab h.
  lazy_match! goal with
  | [ _ : B |- _ ] => ipso h
  end.
Qed.

Example core_tactic_all_delivers_let_shadowing
  : forall (m : Nat), m = m.
Proof.
  intro m.
  let k := Nat.add m m.
  let k := Nat.add k k.
  lazy_match! goal with
  | [ _ := Nat.add (Nat.add m m) (Nat.add m m) |- _ ] => ()
  end.
  Fail lazy_match! goal with
  | [ _ := Nat.add m m |- _ ] => ()
  end.
  quod idem est.
Qed.

Example core_tactic_all_delivers_let_proof_dropping_a_body
  : forall (m : Nat), Nat.add m m = Nat.add m m.
Proof.
  intro m.
  let k := Nat.add m m.
  let proof k := k.
  Fail lazy_match! goal with
  | [ _ := _ |- _ ] => ()
  end.
  quod idem est.
Qed.

Example core_tactic_all_delivers_let_proof_dropping_a_body_with_a_type
  : forall (m : Nat), Nat.add m m = Nat.add m m.
Proof.
  intro m.
  let k := Nat.add m m.
  let proof k
    : Nat
    := k.
  Fail lazy_match! goal with
  | [ _ := _ |- _ ] => ()
  end.
  quod idem est.
Qed.

Example core_tactic_all_delivers_let_proof_of_a_definition_under_another_name
  : forall (m : Nat) (n : Nat),
      (m < n -> Nat.add Nat.One m < Nat.add Nat.One n)%n.
Proof.
  intros m n h.
  let k := Nat.add m m.
  let proof j := k.
  lazy_match! goal with
  | [ _ := Nat.add m m |- _ ] => ()
  end.
  lazy_match! Constr.type &j with
  | Nat => ipso (Nat.Law.addition.order.monotonicity Nat.One m n h)
  end.
Qed.

Example core_tactic_all_delivers_let_proof_dropping_a_body_others_mention
  : forall (m : Nat), Verum.
Proof.
  intro m.
  let k := Nat.add m m.
  lemma q : k = k.
  - quod idem est.
  - let proof k := k.
    Fail lazy_match! goal with
    | [ _ := _ |- _ ] => ()
    end.
    lazy_match! goal with
    | [ _ : k = k |- _ ] => ipso \verum
    end.
Qed.

Example core_tactic_all_delivers_let_proof_leaving_a_hypothesis_alone
  : forall (A : Prop), A -> A.
Proof.
  intros A H.
  let proof H := H.
  let proof H
    : A
    := H.
  ipso H.
Qed.

Example core_tactic_all_delivers_let_proof_refusing_what_another_depends_on
  : forall (n : Nat) (e : n = n) (P : n = n -> Prop), P e -> P e.
Proof.
  intros n e P p.
  Fail let proof e := Identity.symmetry e.
  ipso p.
Qed.

Example core_tactic_all_delivers_ipso
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  ipso a.
Qed.

Example core_tactic_all_delivers_ipso_with_a_term
  : forall (A : Prop) (B : Prop), (A -> B) -> A -> B.
Proof.
  intros A B hab ha.
  ipso (modus ponens hab, ha).
Qed.

Example core_tactic_all_delivers_ipso_as_a_name
  : forall (A : Prop), A -> A.
Proof.
  intros A ipso.
  ipso ipso.
Qed.

Example core_tactic_all_delivers_leibniz
  : forall (A : Type) (P : A -> Prop) (x : A) (y : A), x = y -> P y -> P x.
Proof.
  intros A P x y e p.
  leibniz e in |- *.
  ipso p.
Qed.

Example core_tactic_all_delivers_leibniz_backward
  : forall (A : Type) (P : A -> Prop) (x : A) (y : A), y = x -> P y -> P x.
Proof.
  intros A P x y e p.
  leibniz (symm e) in |- *.
  ipso p.
Qed.

Example core_tactic_all_delivers_leibniz_hypotheses
  : forall (A : Type) (P : A -> Prop) (Q : A -> Prop) (x : A) (y : A),
      x = y -> P x -> Q x -> P y /\ Q y.
Proof.
  intros A P Q x y e p q.
  leibniz e in p, q.
  ipso (p \conj q).
Qed.

Example core_tactic_all_delivers_leibniz_hypotheses_and_goal
  : forall (A : Type) (P : A -> Prop) (x : A) (y : A), y = x -> P x -> P x.
Proof.
  intros A P x y e p.
  leibniz (symm e) in p |- *.
  ipso p.
Qed.

Example core_tactic_all_delivers_leibniz_goal
  : forall (A : Type) (P : A -> Prop) (x : A) (y : A), x = y -> P y -> P x.
Proof.
  intros A P x y e p.
  leibniz e in |- *.
  ipso p.
Qed.

Example core_tactic_all_delivers_leibniz_everywhere
  : forall (A : Type) (P : A -> Prop) (x : A) (y : A), x = y -> P x -> P y.
Proof.
  intros A P x y e p.
  leibniz e in *.
  ipso p.
Qed.

Example core_tactic_all_delivers_leibniz_either_forward
  : forall (A : Type) (P : A -> Prop) (Q : A -> Prop) (x : A) (y : A) (u : A) (v : A),
      x = y -> u = v -> P y -> Q v -> P x /\ Q u.
Proof.
  intros A P Q x y u v e f p q.
  leibniz?
    &e,
    &f
    in |- *.
  conj &p, &q.
Qed.

Example core_tactic_all_delivers_leibniz_either_backward
  : forall (A : Type) (P : A -> Prop) (Q : A -> Prop) (x : A) (y : A) (u : A) (v : A),
      y = x -> v = u -> P y -> Q v -> P x /\ Q u.
Proof.
  intros A P Q x y u v e f p q.
  leibniz?
    &e,
    &f
    in |- *.
  conj &p, &q.
Qed.

Example core_tactic_all_delivers_leibniz_either_prefers_forward
  : forall (A : Type) (R : A -> A -> Prop) (Q : A -> Prop) (x : A) (y : A) (u : A) (v : A),
      x = y -> u = v -> R y y -> Q v -> R x y /\ Q u.
Proof.
  intros A R Q x y u v e f r q.
  leibniz?
    &e,
    &f
    in |- *.
  conj &r, &q.
Qed.

Example core_tactic_all_delivers_leibniz_either_hypotheses
  : forall (A : Type) (P : A -> A -> Prop) (Q : A -> A -> Prop) (x : A) (y : A) (u : A) (v : A),
      y = x -> v = u -> P x u -> Q x u -> P y v /\ Q y v.
Proof.
  intros A P Q x y u v e f p q.
  leibniz?
    &e,
    &f
    in &p, &q.
  conj &p, &q.
Qed.

Example core_tactic_all_delivers_leibniz_either_list
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A) (z : A),
      x = y -> z = y -> R y y -> R x z.
Proof.
  intros A R x y z e f r.
  leibniz?
    &e,
    &f
    in |- *.
  ipso &r.
Qed.

Example core_tactic_all_delivers_leibniz_either_everywhere
  : forall (A : Type) (P : A -> A -> Prop) (x : A) (y : A) (u : A) (v : A),
      y = x -> v = u -> P x u -> P y v.
Proof.
  intros A P x y u v e f p.
  leibniz?
    &e,
    &f
    in *.
  ipso &p.
Qed.

Example core_tactic_all_delivers_leibniz_either_refuses
  : forall (A : Type) (P : A -> Prop) (Q : A -> Prop) (x : A) (y : A) (z : A),
      x = y -> P z -> Q x -> P z.
Proof.
  intros A P Q x y z e p q.
  refuses "leibniz?: a single equation is written with leibniz, its direction shown"
    leibniz? &e in |- *.
  refuses "leibniz?: neither x nor y occurs in the goal" leibniz? &e, &e in |- *.
  refuses "leibniz?: x does not occur in p, and y does not occur in q" leibniz? &e, &e in &q, &p.
  refuses "leibniz: p proves (P z), which is not an equation" leibniz? &p, &e in |- *.
  ipso &p.
Qed.

Example core_tactic_all_delivers_leibniz_shape_refusals
  : forall (A : Type) (P : A -> Prop) (x : A) (y : A), x = y -> P y -> P x.
Proof.
  intros A P x y e p.
  refuses "leibniz: a single equation takes no arrow; its converse is written (symm <e>)"
    leibniz -> &e in |- *.
  refuses "leibniz: a single equation takes no arrow; its converse is written (symm <e>)"
    leibniz <- &e in |- *.
  refuses "leibniz: several equations take an arrow each, the same for all; leibniz? takes several whose directions differ"
    leibniz &e, &e in |- *.
  refuses "leibniz: several equations take an arrow each, the same for all; leibniz? takes several whose directions differ"
    leibniz -> &e, <- &e in |- *.
  leibniz &e in |- *.
  ipso &p.
Qed.

Example core_tactic_all_delivers_leibniz_as_a_name
  : forall (A : Prop), A -> A.
Proof.
  intros A leibniz.
  ipso leibniz.
Qed.

Example core_tactic_all_delivers_modus_ponens
  : forall (A : Prop) (B : Prop), (A -> B) -> A -> B.
Proof.
  intros A B hab ha.
  ipso (modus ponens hab, ha).
Qed.

Example core_tactic_all_delivers_modus_ponendo_ponens
  : forall (A : Prop) (B : Prop), (A -> B) -> A -> B.
Proof.
  intros A B hab ha.
  ipso (modus ponendo ponens hab, ha).
Qed.

Example core_tactic_all_delivers_modus_ponens_implicit_as_a_term
  : forall (m : Nat) (n : Nat), (m < n)%n -> (Nat.Successor m < Nat.Successor n)%n.
Proof.
  intros m n h.
  ipso (modus ponens Nat.Law.successor.order.monotonicity, h).
Qed.

Example core_tactic_all_delivers_hypothetical_syllogism_short
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B) -> (B -> C) -> (A -> C).
Proof.
  intros A B C hab hbc.
  ipso (hs hab, hbc).
Qed.

Example core_tactic_all_delivers_hypothetical_syllogism_short_nested
  : forall (A : Prop) (B : Prop) (C : Prop) (D : Prop),
      (A -> B) -> (B -> C) -> (C -> D) -> (A -> D).
Proof.
  intros A B C D hab hbc hcd.
  ipso (hs (hs hab, hbc), hcd).
Qed.

Example core_tactic_all_delivers_hypothetical_syllogism_short_turnstile
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B) -> (B -> C) -> (A -> C).
Proof.
  intros A B C hab hbc.
  hs hab, hbc |- hac.
  ipso hac.
Qed.

Example core_tactic_all_delivers_hypothetical_syllogism
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B) -> (B -> C) -> (A -> C).
Proof.
  intros A B C hab hbc.
  ipso (hypothetical syllogism hab, hbc).
Qed.

Example core_tactic_all_delivers_hypothetical_syllogism_turnstile
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B) -> (B -> C) -> (A -> C).
Proof.
  intros A B C hab hbc.
  hypothetical syllogism hab, hbc |- hac.
  ipso hac.
Qed.

Example core_tactic_all_delivers_hypothetical_syllogism_short_with_a_law_of_implicit_arguments
  : forall (A : Prop) (B : Prop) (C : Prop), (C -> A \/ B) -> C -> B \/ A.
Proof.
  intros A B C g.
  let proof k := hs &g, Disjunction.Law.commutativity.
  ipso &k.
Qed.

Example core_tactic_all_delivers_unfold_definition
  : forall (A : Prop), ~ A -> ~ A -> A -> Falsum.
Proof.
  intros A na1 na2 a.
  unfold (~ _) in na1, na2.
  ipso (na1 a).
Qed.

Example core_tactic_all_delivers_unfold_definition_and_goal
  : forall (A : Prop), ~ A -> ~ A.
Proof.
  intros A na.
  unfold (~ _) in na |- *.
  ipso na.
Qed.

Example core_tactic_all_delivers_unfold_goal
  : forall (A : Prop), A -> ~ ~ A.
Proof.
  intros A a.
  unfold (~ _) in |- *.
  intro na.
  ipso (na a).
Qed.

Example core_tactic_all_delivers_unfold_first_occurrence
  : forall (A : Prop), ~ A /\ ~ A -> (A -> Falsum) /\ ~ A.
Proof.
  intros A h.
  unfold (~ _) at 1 in h.
  lazy_match! Constr.type &h with
  | (A -> Falsum) /\ ~ A => ipso h
  end.
Qed.

Example core_tactic_all_delivers_unfold_second_occurrence
  : forall (A : Prop), ~ A /\ ~ A -> ~ A /\ (A -> Falsum).
Proof.
  intros A h.
  unfold (~ _) at 2 in h.
  lazy_match! Constr.type &h with
  | ~ A /\ (A -> Falsum) => ipso h
  end.
Qed.

Example core_tactic_all_delivers_unfold_occurrence_in_goal
  : forall (A : Prop), ~ A /\ ~ A -> ~ A /\ ~ A.
Proof.
  intros A h.
  unfold (~ _) at 2 in |- *.
  lazy_match! goal with
  | [ |- ~ A /\ (A -> Falsum) ] => ipso h
  end.
Qed.

Example core_tactic_all_delivers_unfold_four_definitions
  : forall (m : Nat0) (n : Nat0),
      Nat0.Proposition.Even m /\ Nat0.Proposition.Odd n
      /\ Nat0.Proposition.Divides m n /\ Nat0.Proposition.LessThan m n
      -> Nat0.Proposition.Even m /\ Nat0.Proposition.Odd n
        /\ Nat0.Proposition.Divides m n /\ Nat0.Proposition.LessThan m n.
Proof.
  intros m n e.
  unfold Nat0.Proposition.Even, Nat0.Proposition.Odd, Nat0.Proposition.Divides,
      Nat0.Proposition.LessThan in e.
  ipso e.
Qed.

Example core_tactic_all_delivers_unfold_ten_definitions
  : forall (m : Nat0) (n : Nat0),
      Nat0.Proposition.Even m /\ Nat0.Proposition.Odd n
      /\ Nat0.Proposition.Divides m n /\ Nat0.Proposition.LessThan m n
      /\ Nat0.Proposition.LessThanOrEqualTo m n /\ Nat0.add m n = Nat0.mul m n
      /\ Nat0.sub m n = None /\ (m \precedes_or_equal_to n) = true /\ \min m n = m
      -> Nat0.Proposition.Even m /\ Nat0.Proposition.Odd n
        /\ Nat0.Proposition.Divides m n /\ Nat0.Proposition.LessThan m n
        /\ Nat0.Proposition.LessThanOrEqualTo m n /\ Nat0.add m n = Nat0.mul m n
        /\ Nat0.sub m n = None /\ (m \precedes_or_equal_to n) = true /\ \min m n = m.
Proof.
  intros m n e.
  unfold Nat0.Proposition.Even, Nat0.Proposition.Odd, Nat0.Proposition.Divides,
      Nat0.Proposition.LessThan, Nat0.Proposition.LessThanOrEqualTo, Nat0.add,
      Nat0.mul, Nat0.sub, (\precedes_or_equal_to), (\min) in e.
  ipso e.
Qed.

Example core_tactic_all_delivers_unfold_everywhere
  : forall (A : Prop), ~ A -> A -> Falsum.
Proof.
  intros A na a.
  unfold (~ _) in *.
  ipso (na a).
Qed.

Example core_tactic_all_delivers_simpl_reduction_everywhere
  : forall (m : Nat) (n : Nat), Nat.add Nat.One m = n -> Nat.add Nat.One m = n.
Proof.
  intros m n e.
  simpl *.
  ipso e.
Qed.

Example core_tactic_all_delivers_simpl_reduction
  : forall (m : Nat) (n : Nat), Nat.add Nat.One m = n -> Nat.add Nat.One m = n.
Proof.
  intros m n e.
  simpl e |- *.
  ipso e.
Qed.

Example core_tactic_all_delivers_simpl_reduction_goal
  : forall (m : Nat), Nat.add Nat.One m = Nat.add Nat.One m.
Proof.
  intro m.
  simpl.
  quod idem est.
Qed.

Example core_tactic_all_delivers_simpl_term
  : forall (m : Nat) (n : Nat), Nat.add Nat.One m = n -> Nat.Successor m = n.
Proof.
  intros m n e.
  leibniz (symm (simpl &e)) in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_simpl_term_as_hypothesis
  : forall (m : Nat) (n : Nat), Nat.add Nat.One m = n -> Nat.Successor m = n.
Proof.
  intros m n e.
  let proof f := simpl &e.
  leibniz (symm &f) in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_barbara
  : forall (A : Type) (S : A -> Prop) (M : A -> Prop) (P : A -> Prop),
      (forall (x : A), M x -> P x) ->
      (forall (x : A), S x -> M x) ->
      (forall (x : A), S x -> P x).
Proof.
  intros A S M P mp sm.
  ipso (barbara mp, sm).
Qed.

Example core_tactic_all_delivers_barbara_turnstile
  : forall (A : Type) (S : A -> Prop) (M : A -> Prop) (P : A -> Prop),
      (forall (x : A), M x -> P x) ->
      (forall (x : A), S x -> M x) ->
      (forall (x : A), S x -> P x).
Proof.
  intros A S M P mp sm.
  barbara mp, sm |- sp.
  ipso sp.
Qed.

Example core_tactic_all_delivers_barbara_nested
  : forall (A : Type) (R : A -> Prop) (S : A -> Prop) (M : A -> Prop)
      (P : A -> Prop),
      (forall (x : A), M x -> P x) ->
      (forall (x : A), S x -> M x) ->
      (forall (x : A), R x -> S x) ->
      (forall (x : A), R x -> P x).
Proof.
  intros A R S M P mp sm rs.
  ipso (barbara (barbara mp, sm), rs).
Qed.

Example core_tactic_all_delivers_modus_tollens
  : forall (A : Prop) (B : Prop), (A -> B) -> ~ B -> ~ A.
Proof.
  intros A B hab hnb.
  ipso (modus tollens hab, hnb).
Qed.

Example core_tactic_all_delivers_modus_tollendo_tollens_as_a_term
  : forall (A : Prop) (B : Prop), (A -> B) -> ~ B -> ~ A.
Proof.
  intros A B hab hnb.
  ipso (modus tollendo tollens &hab, &hnb).
Qed.

Example core_tactic_all_delivers_modus_tollendo_ponens
  : forall (A : Prop) (B : Prop), A \/ B -> ~ A -> B.
Proof.
  intros A B hor hna.
  ipso (modus tollendo ponens hor, hna).
Qed.

Example core_tactic_all_delivers_modus_tollendo_ponens_left_turnstile
  : forall (A : Prop) (B : Prop), A \/ B -> ~ A -> B.
Proof.
  intros A B hor hna.
  modus tollendo ponens hor, hna |- b.
  ipso b.
Qed.

Example core_tactic_all_delivers_modus_tollendo_ponens_right
  : forall (A : Prop) (B : Prop), A \/ B -> ~ B -> A.
Proof.
  intros A B hor hnb.
  ipso (modus tollendo ponens hor, hnb).
Qed.

Example core_tactic_all_delivers_modus_ponendo_tollens
  : forall (A : Prop) (B : Prop), ~ (A /\ B) -> A -> ~ B.
Proof.
  intros A B hn ha.
  ipso (modus ponendo tollens hn, ha).
Qed.

Example core_tactic_all_delivers_modus_ponendo_tollens_right
  : forall (A : Prop) (B : Prop), ~ (A /\ B) -> B -> ~ A.
Proof.
  intros A B hn hb.
  ipso (modus ponendo tollens hn, hb).
Qed.

Example core_tactic_all_delivers_modus_ponendo_tollens_sejunction_right
  : forall (A : Prop) (B : Prop), A _\/_ B -> B -> ~ A.
Proof.
  intros A B exclusion hb.
  modus ponendo tollens exclusion, hb |- na.
  ipso na.
Qed.

Example core_tactic_all_delivers_modus_ponendo_tollens_sejunction
  : forall (A : Prop) (B : Prop), A _\/_ B -> A -> ~ B.
Proof.
  intros A B exclusion ha.
  modus ponendo tollens exclusion, ha |- nb.
  ipso nb.
Qed.

Example core_tactic_all_delivers_modus_aequans
  : forall (A : Prop) (B : Prop), (A <-> B) -> A -> B.
Proof.
  intros A B hab ha.
  ipso (modus aequans hab, ha).
Qed.

Example core_tactic_all_delivers_modus_aequans_backward
  : forall (A : Prop) (B : Prop), (A <-> B) -> B -> A.
Proof.
  intros A B hab hb.
  ipso (modus aequans hab, hb).
Qed.

Example core_tactic_all_delivers_modus_ponens_turnstile
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B /\ C) -> A -> B.
Proof.
  intros A B C hab ha.
  modus ponens hab, ha |- [b c].
  ipso b.
Qed.

Example core_tactic_all_delivers_modus_ponens_implicit_turnstile
  : forall (m : Nat) (n : Nat), (m < n)%n -> (Nat.Successor m < Nat.Successor n)%n.
Proof.
  intros m n h.
  modus ponens Nat.Law.successor.order.monotonicity, h |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_modus_ponendo_ponens_turnstile
  : forall (A : Prop) (B : Prop), (A -> B) -> A -> B.
Proof.
  intros A B hab ha.
  modus ponendo ponens hab, ha |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_modus_tollens_turnstile
  : forall (A : Prop) (B : Prop), (A -> B) -> ~ B -> ~ A.
Proof.
  intros A B hab hnb.
  modus tollens hab, hnb |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_modus_tollendo_tollens_turnstile
  : forall (A : Prop) (B : Prop), (A -> B) -> ~ B -> ~ A.
Proof.
  intros A B hab hnb.
  modus tollendo tollens hab, hnb |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_modus_tollendo_ponens_turnstile
  : forall (A : Prop) (B : Prop), A \/ B -> ~ B -> A.
Proof.
  intros A B hor hnb.
  modus tollendo ponens hor, hnb |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_modus_ponendo_tollens_turnstile
  : forall (A : Prop) (B : Prop), A _\/_ B -> B -> ~ A.
Proof.
  intros A B exclusion hb.
  modus ponendo tollens exclusion, hb |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_modus_aequans_turnstile
  : forall (A : Prop) (B : Prop), (A <-> B) -> B -> A.
Proof.
  intros A B hab hb.
  modus aequans hab, hb |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_modus_tollendo_ponens_refusing
  : forall (A : Prop) (B : Prop) (C : Prop), A \/ B -> C -> C.
Proof.
  intros A B C h c.
  refuses "modus tollendo ponens: h proves (A \/ B) and c proves C; the rule takes A \/ B with ~ A,
          or A \/ B with ~ B"
    modus tollendo ponens &h, &c |- d.
  refuses "modus tollendo ponens: h proves (A \/ B) and c proves C; the rule takes A \/ B with ~ A,
          or A \/ B with ~ B"
    let proof d := modus tollendo ponens &h, &c.
  ipso &c.
Qed.

Example core_tactic_all_delivers_modus_ponendo_tollens_refusing
  : forall (A : Prop) (B : Prop) (C : Prop), ~ (A /\ B) -> C -> C.
Proof.
  intros A B C h c.
  refuses "modus ponendo tollens: h proves (~ (A /\ B)) and c proves C; the rule takes ~ (A /\ B)
          or A _\/_ B, with A or with B"
    modus ponendo tollens &h, &c |- d.
  refuses "modus ponendo tollens: h proves (~ (A /\ B)) and c proves C; the rule takes ~ (A /\ B)
          or A _\/_ B, with A or with B"
    let proof d := modus ponendo tollens &h, &c.
  ipso &c.
Qed.

Example core_tactic_all_delivers_modus_aequans_refusing
  : forall (A : Prop) (B : Prop) (C : Prop), (A <-> B) -> C -> C.
Proof.
  intros A B C h c.
  refuses "modus aequans: h proves (A <-> B) and c proves C; the rule takes A <-> B with A, or A
          <-> B with B"
    modus aequans &h, &c |- d.
  refuses "modus aequans: h proves (A <-> B) and c proves C; the rule takes A <-> B with A, or A
          <-> B with B"
    let proof d := modus aequans &h, &c.
  ipso &c.
Qed.

Example core_tactic_all_delivers_ipso_flipped
  : forall (A : Type) (a : A) (b : A), a = b -> b = a.
Proof.
  intros A a b e.
  ipso &e.
Qed.

Example core_tactic_all_delivers_ipso_flipped_beneath_negations
  : forall (A : Type) (a : A) (b : A), ~ ~ (a = b) -> ~ ~ (b = a).
Proof.
  intros A a b e.
  ipso &e.
Qed.

Example core_tactic_all_delivers_ipso_flipped_refusing_another_depth
  : forall (A : Type) (a : A) (b : A), ~ ~ (a = b) -> ~ (b = a) -> ~ (b = a).
Proof.
  intros A a b e n.
  Fail ipso &e.
  ipso &n.
Qed.

Example core_tactic_all_delivers_ipso_flipped_refusing_another_equation
  : forall (A : Type) (a : A) (b : A) (c : A), a = b -> c = a -> c = a.
Proof.
  intros A a b c e f.
  Fail ipso &e.
  ipso &f.
Qed.

Example core_tactic_all_delivers_modus_ponens_flipped
  : forall (A : Type) (a : A) (b : A) (P : Prop), (a = b -> P) -> b = a -> P.
Proof.
  intros A a b P h e.
  modus ponens &h, &e |- p.
  ipso (modus ponens &h, &e).
Qed.

Example core_tactic_all_delivers_modus_tollens_flipped
  : forall (A : Type) (a : A) (b : A) (P : Prop), (P -> a = b) -> ~ (b = a) -> ~ P.
Proof.
  intros A a b P h n.
  modus tollens &h, &n |- np.
  ipso (modus tollens &h, &n).
Qed.

Example core_tactic_all_delivers_modus_tollendo_ponens_flipped
  : forall (A : Type) (a : A) (b : A) (P : Prop), (a = b) \/ P -> ~ (b = a) -> P.
Proof.
  intros A a b P h n.
  modus tollendo ponens &h, &n |- p.
  ipso (modus tollendo ponens &h, &n).
Qed.

Example core_tactic_all_delivers_modus_ponendo_tollens_flipped
  : forall (A : Type) (a : A) (b : A) (P : Prop), ~ ((a = b) /\ P) -> b = a -> ~ P.
Proof.
  intros A a b P h e.
  modus ponendo tollens &h, &e |- np.
  ipso (modus ponendo tollens &h, &e).
Qed.

Example core_tactic_all_delivers_modus_aequans_flipped
  : forall (A : Type) (a : A) (b : A) (P : Prop), (P <-> a = b) -> b = a -> P.
Proof.
  intros A a b P h e.
  modus aequans &h, &e |- p.
  ipso (modus aequans &h, &e).
Qed.

Example core_tactic_all_delivers_quod_idem_est
  : forall (m : Nat), m = m.
Proof.
  intro m.
  quod idem est.
Qed.

Example core_tactic_all_delivers_quod_idem_est_on_sides_that_compute_alike
  : Nat.add Nat.One Nat.One = Nat.Successor Nat.One.
Proof.
  quod idem est.
Qed.

Example core_tactic_all_delivers_quod_idem_est_on_a_side_behind_a_definition
  : forall (A : Prop), (~ A) = (A -> Falsum).
Proof.
  intro A.
  quod idem est.
Qed.

Example core_tactic_all_delivers_quod_idem_est_refusing_sides_that_differ
  : forall (m : Nat) (n : Nat), m = n -> n = m.
Proof.
  intros m n e.
  refuses "quod idem est: the two sides are not identical" quod idem est.
  ipso (symm &e).
Qed.

Example core_tactic_all_delivers_quod_idem_est_refusing_what_is_no_equation
  : Verum.
Proof.
  refuses "quod idem est: the goal is not an identity" quod idem est.
  ipso \verum.
Qed.

Example core_tactic_all_delivers_divide_et_impera
  : forall (A : Prop) (B : Prop), A -> B -> A /\ B.
Proof.
  intros A B a b.
  divide et impera.
  - ipso &a.
  - ipso &b.
Qed.

Example core_tactic_all_delivers_divide_et_impera_biconditional
  : forall (A : Prop), A <-> A.
Proof.
  intro A.
  divide et impera.
  - intro a.
    ipso &a.
  - intro a.
    ipso &a.
Qed.

Example core_tactic_all_delivers_ex_quodlibet
  : forall (A : Prop), Falsum -> A.
Proof.
  intros A f.
  ex &f quodlibet.
Qed.

Example core_tactic_all_delivers_ex_quodlibet_constructor_clash
  : forall (A : Prop), true = false -> A.
Proof.
  intros A e.
  ex &e quodlibet.
Qed.

Example core_tactic_all_delivers_ex_quodlibet_refusing_a_negation
  : forall (A : Prop) (B : Prop), ~ A -> A -> B.
Proof.
  intros A B na a.
  refuses "ex quodlibet: the premise is a function, to be applied first" ex &na quodlibet.
  ex (&na &a) quodlibet.
Qed.

Example core_tactic_all_delivers_ex_quodlibet_refusing_a_function
  : forall (A : Prop) (B : Prop), (A -> Falsum) -> A -> B.
Proof.
  intros A B f a.
  refuses "ex quodlibet: the premise is a function, to be applied first" ex &f quodlibet.
  ex (&f &a) quodlibet.
Qed.

Example core_tactic_all_delivers_ex_quodlibet_on_what_computes_to_a_clash
  : forall (A : Prop), \not true = true -> A.
Proof.
  intros A e.
  ex &e quodlibet.
Qed.

Example core_tactic_all_delivers_ex_quodlibet_on_what_computes_to_an_empty_type
  : forall (A : Prop), Assert false -> A.
Proof.
  intros A h.
  ex &h quodlibet.
Qed.

Example core_tactic_all_delivers_ex_quodlibet_on_a_clash_below_the_head
  : forall (A : Prop), Nat.Successor Nat.One = Nat.Successor (Nat.Successor Nat.One) -> A.
Proof.
  intros A e.
  ex &e quodlibet.
Qed.

Example core_tactic_all_delivers_ex_quodlibet_refusing_the_same_constructor
  : forall (A : Prop), true = true -> A -> A.
Proof.
  intros A e a.
  refuses "ex quodlibet: the premise is neither an empty type nor an identity between distinct
          constructors"
    ex &e quodlibet.
  ipso &a.
Qed.

Example core_tactic_all_delivers_ex_quodlibet_refusing_what_needs_a_case_analysis
  : forall (A : Prop) (n : Nat), Nat.add n Nat.One = Nat.One -> A.
Proof.
  intros A n e.
  refuses "ex quodlibet: the premise is neither an empty type nor an identity between distinct
          constructors"
    ex &e quodlibet.
  match &n with | One | Successor n' end; ex &e quodlibet.
Qed.

Example core_tactic_all_delivers_exue
  : forall (a : Nat) (b : Nat), Nat.Successor a = Nat.Successor b -> a = b.
Proof.
  intros a b e.
  exue &e |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_exue_one_layer_at_a_line
  : forall (a : Nat) (b : Nat),
      Nat.Successor (Nat.Successor a) = Nat.Successor (Nat.Successor b) -> a = b.
Proof.
  intros a b e.
  exue &e |- k.
  exue &k |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_exue_an_equation_for_each_argument
  : forall (a : Nat) (b : Nat) (l : List Nat) (m : List Nat),
      (a :: l)%list = (b :: m)%list -> a = b /\ l = m.
Proof.
  intros a b l m e.
  exue &e |- head tail.
  conj &head, &tail.
Qed.

Example core_tactic_all_delivers_exue_on_equal_arguments
  : forall (a : Nat) (b : Nat) (l : List Nat), (a :: l)%list = (b :: l)%list -> l = l.
Proof.
  intros a b l e.
  exue &e |- head tail.
  ipso &tail.
Qed.

Example core_tactic_all_delivers_exue_on_sides_that_compute_to_a_constructor
  : forall (a : Nat) (b : Nat), Nat.add Nat.One a = Nat.add Nat.One b -> a = b.
Proof.
  intros a b e.
  exue &e |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_exue_on_a_term
  : forall (a : Nat) (b : Nat), (Verum -> Some a = Some b) -> a = b.
Proof.
  intros a b f.
  exue (&f \verum) |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_exue_refusing_what_is_no_equation
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  refuses "exue: the premise is not an identity" exue &a |- k.
  ipso &a.
Qed.

Example core_tactic_all_delivers_exue_refusing_a_side_no_constructor_builds
  : forall (a : Nat) (b : Nat), Nat.Successor a = b -> Nat.Successor a = b.
Proof.
  intros a b e.
  refuses "exue: a side is not built by a constructor" exue &e |- k.
  ipso &e.
Qed.

Example core_tactic_all_delivers_exue_refusing_two_constructors
  : forall (a : Nat) (B : Prop), Nat.Successor a = Nat.One -> B.
Proof.
  intros a B e.
  refuses "exue: the two sides are not built by the same constructor" exue &e |- k.
  ex &e quodlibet.
Qed.

Example core_tactic_all_delivers_exue_refusing_a_constructor_without_an_argument
  : Nat.One = Nat.One -> Verum.
Proof.
  intros e.
  refuses "exue: the constructor takes no argument" exue &e |- k.
  ipso \verum.
Qed.

Example core_tactic_all_delivers_exue_refusing_a_wrong_number_of_names
  : forall (a : Nat) (b : Nat) (l : List Nat) (m : List Nat),
      (a :: l)%list = (b :: m)%list -> a = b.
Proof.
  intros a b l m e.
  refuses "exue: the constructor takes 2 arguments where 1 name is written" exue &e |- head.
  refuses "exue: the constructor takes 2 arguments where 3 names are written"
    exue &e |- head tail rest.
  exue &e |- head tail.
  ipso &head.
Qed.

Example core_tactic_all_delivers_exue_refusing_a_name_of_the_context
  : forall (a : Nat) (b : Nat), Nat.Successor a = Nat.Successor b -> a = b.
Proof.
  intros a b e.
  refuses "exue: e is already in the context" exue &e |- e.
  exue &e |- facto.
  ipso facto.
Qed.

Example core_tactic_all_delivers_exue_refusing_an_argument_of_a_dependent_type
  : forall (a : Nat) (b : Nat) (p : a = a) (q : b = b),
      Sigma.introduction (B := fun (n : Nat) . n = n) a p = Sigma.introduction b q -> Verum.
Proof.
  intros a b p q e.
  refuses "exue: the type of an argument depends on another argument" exue &e |- witness evidence.
  ipso \verum.
Qed.

Example core_tactic_all_delivers_ut_supra
  : forall (A : Prop) (B : Prop), A -> B -> A.
Proof.
  intros A B a b.
  ut supra.
Qed.

Example core_tactic_all_delivers_ut_supra_on_an_equation_the_other_way_round
  : forall (m : Nat) (n : Nat), m = n -> n = m.
Proof.
  intros m n e.
  ut supra.
Qed.

Example core_tactic_all_delivers_ut_supra_on_a_statement_that_computes_to_the_goal
  : forall (n : Nat),
      Nat.Successor n = Nat.Successor n -> Nat.add Nat.One n = Nat.Successor n.
Proof.
  intros n h.
  ut supra.
Qed.

Example core_tactic_all_delivers_ut_supra_on_each_goal
  : forall (A : Prop) (B : Prop), A -> B -> A /\ B.
Proof.
  intros A B a b.
  divide et impera; ut supra.
Qed.

Example core_tactic_all_delivers_ut_supra_refusing_a_goal_the_context_does_not_prove
  : forall (A : Prop) (B : Prop), A -> (A -> B) -> B.
Proof.
  intros A B a f.
  refuses "ut supra: the context holds no proof of the goal" ut supra.
  ipso (&f &a).
Qed.

Example core_tactic_all_delivers_ut_supra_lenient
  : forall (A : Prop) (B : Prop), A -> (A -> B) -> B.
Proof.
  intros A B a f.
  ut supra?.
  ipso (&f &a).
Qed.

Example core_tactic_all_delivers_quod_est_absurdum
  : forall (A : Prop) (B : Prop), A -> Falsum -> B.
Proof.
  intros A B a f.
  quod est absurdum.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_on_a_clash_of_constructors
  : forall (A : Prop), Nat.Successor Nat.One = Nat.One -> A.
Proof.
  intros A e.
  quod est absurdum.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_on_a_statement_that_computes
  : forall (A : Prop), Assert false -> A.
Proof.
  intros A h.
  quod est absurdum.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_on_each_goal
  : forall (A : Prop), Nat.Successor Nat.One = Nat.One \/ Falsum -> A.
Proof.
  intros A h.
  match &h with | e | f end; quod est absurdum.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_on_an_application_that_is_named
  : forall (A : Prop) (B : Prop), A -> ~ A -> B.
Proof.
  intros A B a n.
  refuses "quod est absurdum: the context holds no absurdity" quod est absurdum.
  let proof falso := &n &a.
  quod est absurdum.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_refusing_a_context_with_no_absurdity
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  refuses "quod est absurdum: the context holds no absurdity" quod est absurdum.
  ipso &a.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_lenient
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  quod est absurdum?.
  ipso &a.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_lenient_closing
  : forall (A : Prop) (B : Prop), A -> Falsum -> B.
Proof.
  intros A B a f.
  quod est absurdum?.
Qed.

Example core_tactic_all_delivers_ut_supra_lenient_closing
  : forall (A : Prop) (B : Prop), A -> B -> A.
Proof.
  intros A B a b.
  ut supra?.
Qed.

Example core_tactic_all_delivers_ut_supra_on_a_premise_of_the_goal
  : forall (A : Prop) (B : Prop), A -> B -> A.
Proof.
  ut supra.
Qed.

Example core_tactic_all_delivers_ut_supra_on_an_item_once_the_premises_are_moved
  : forall (A : Prop) (B : Prop), A -> B -> A.
Proof.
  intros A B a.
  ut supra.
Qed.

Example core_tactic_all_delivers_ut_supra_on_the_premise_of_a_negation
  : forall (A : Prop), Falsum -> ~ A.
Proof.
  ut supra.
Qed.

Example core_tactic_all_delivers_ut_supra_refusing_with_the_premises_taken_back
  : forall (A : Prop) (B : Prop), A -> (A -> B) -> B.
Proof.
  refuses "ut supra: the context holds no proof of the goal" ut supra.
  intros A B a f.
  ipso (&f &a).
Qed.

Example core_tactic_all_delivers_ut_supra_lenient_with_the_premises_taken_back
  : forall (A : Prop) (B : Prop), A -> (A -> B) -> B.
Proof.
  ut supra?.
  intros A B a f.
  ipso (&f &a).
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_on_a_premise_of_the_goal
  : forall (A : Prop), Nat.Successor Nat.One = Nat.One -> A.
Proof.
  quod est absurdum.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_on_a_negation
  : ~ (Nat.Successor Nat.One = Nat.One).
Proof.
  quod est absurdum.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_refusing_with_the_premises_taken_back
  : forall (A : Prop) (B : Prop), A -> ~ A -> B.
Proof.
  refuses "quod est absurdum: the context holds no absurdity" quod est absurdum.
  intros A B a n.
  let proof falso := &n &a.
  quod est absurdum.
Qed.

Example core_tactic_all_delivers_quod_est_absurdum_lenient_with_the_premises_taken_back
  : forall (A : Prop), A -> A.
Proof.
  quod est absurdum?.
  intros A a.
  ipso &a.
Qed.

Example core_tactic_all_delivers_lemma
  : forall (A : Prop) (B : Prop), A -> (A -> B) -> B.
Proof.
  intros A B a hab.
  lemma b : &B.
  {
    ipso (&hab &a).
  }
  ipso &b.
Qed.

Example core_tactic_all_delivers_lemma_refusing_a_name_in_use
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  refuses "lemma: a is already in the context" lemma a : &A.
  ipso &a.
Qed.

Example core_tactic_all_delivers_mv
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  mv &a b.
  ipso &b.
Qed.

Example core_tactic_all_delivers_mv_refusing
  : forall (A : Prop) (B : Prop), A -> B -> A.
Proof.
  intros A B a b.
  refuses "mv: c is not in the context" mv &c d.
  refuses "mv: b is already in the context, and mv never overwrites" mv &a b.
  ipso &a.
Qed.

Example core_tactic_all_delivers_rm
  : forall (A : Prop) (B : Prop) (C : Prop), A -> B -> C -> A.
Proof.
  intros A B C a b c.
  rm &b &c.
  refuses "rm: b is not in the context" rm &b.
  ipso &a.
Qed.

Example core_tactic_all_delivers_rm_refusing
  : forall (n : Nat), n = n -> n = n.
Proof.
  intros n e.
  refuses "rm: the goal depends on n, so it cannot be cleared" rm &n.
  refuses "rm: x is not in the context" rm &e &x.
  ipso &e.
Qed.

Example core_tactic_all_delivers_rm_refusing_a_dependent_left_behind
  : forall (n : Nat) (e : n = n) (A : Prop), A -> A.
Proof.
  intros n e A a.
  refuses "rm: e would be left depending on what is cleared; write rm &n &e, or rm -r &n" rm &n.
  rm &n &e.
  ipso &a.
Qed.

Example core_tactic_all_delivers_rm_force
  : forall (n : Nat) (e : n = n) (A : Prop), A -> A.
Proof.
  intros n e A a.
  rm -f &n.
  rm &e &n.
  ipso &a.
Qed.

Example core_tactic_all_delivers_rm_recursive
  : forall (n : Nat) (e : n = n) (A : Prop), A -> A.
Proof.
  intros n e A a.
  rm -r &n.
  refuses "rm: e is not in the context" rm &e.
  ipso &a.
Qed.

Example core_tactic_all_delivers_rm_recursive_refusing_what_the_goal_depends_on
  : forall (n : Nat), n = n.
Proof.
  intro n.
  refuses "rm -r: the goal depends on n, so it cannot be cleared" rm -r &n.
  quod idem est.
Qed.

Example core_tactic_all_delivers_extro
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  extro &a.
  lazy_match! goal with
  | [ |- A -> A ] => ()
  end.
  intro a.
  ipso &a.
Qed.

Example core_tactic_all_delivers_extros
  : forall (n : Nat), n = n -> n = n.
Proof.
  intros n e.
  extros &n &e.
  lazy_match! goal with
  | [ |- forall (m : Nat), m = m -> m = m ] => ()
  end.
  intros n e.
  ipso &e.
Qed.

Example core_tactic_all_delivers_extro_of_a_definition
  : forall (m : Nat), m = m.
Proof.
  intro m.
  let k := m.
  extro &k.
  lazy_match! goal with
  | [ |- let k := m in m = m ] => ()
  end.
  intro k.
  quod idem est.
Qed.

Example core_tactic_all_delivers_extros_refusing
  : forall (n : Nat), n = n -> n = n.
Proof.
  intros n e.
  refuses "extros: e depends on n, so n comes first" extros &e &n.
  refuses "extro: e would be left depending on what goes back; write extros &n &e" extro &n.
  refuses "extro: x is not in the context" extro &x.
  ipso &e.
Qed.

Example core_tactic_all_delivers_match
  : forall (A : Prop) (B : Prop), A \/ B -> B \/ A.
Proof.
  intros A B h.
  match &h with | a | b end.
  - disj _, &a.
  - disj &b, _.
Qed.

Example core_tactic_all_delivers_match_named
  : forall (n : Nat), n = n.
Proof.
  intro n.
  match &n with | One | Successor n' end.
  - quod idem est.
  - quod idem est.
Qed.

Example core_tactic_all_delivers_match_without_names
  : forall (b : Bool), b = b.
Proof.
  intro b.
  match &b with end.
  - quod idem est.
  - quod idem est.
Qed.

Example core_tactic_all_delivers_match_with_an_equation
  : forall (b : Bool), \not b = \not b.
Proof.
  intro b.
  match (\not &b) with | | end |- e.
  - lazy_match! Constr.type &e with
    | \not b = true => quod idem est
    end.
  - lazy_match! Constr.type &e with
    | \not b = false => quod idem est
    end.
Qed.

Example core_tactic_all_delivers_match_refusing
  : forall (A : Prop) (B : Prop) (C : Prop), A /\ (B /\ C) -> C.
Proof.
  intros A B C h.
  refuses "match: a branch takes names and _ only; name the part and match it again"
    match &h with | a [b c] end.
  refuses "match: the branch of introduction names 3 where it takes 2" match &h with | a bc d end.
  match &h with | a bc end.
  match &bc with | b c end.
  ipso &c.
Qed.

Example core_tactic_all_delivers_match_refusing_named_branches_out_of_order
  : forall (n : Nat), n = n.
Proof.
  intro n.
  refuses "match: the branches follow the constructors in order, so this one opens with One, not
          Successor"
    match &n with | Successor n' | One end.
  refuses "match: the branches follow the constructors in order, so this one opens with Successor,
          not n'"
    match &n with | One | n' end.
  quod idem est.
Qed.

Example core_tactic_all_delivers_match_per
  : forall (P : Nat -> Prop),
      P Nat.One -> (forall (n : Nat), P n -> P (Nat.Successor n)) -> forall (n : Nat), P n.
Proof.
  intros P base step n.
  match &n with | | n' by IH end by Nat.induction.
  - ipso &base.
  - ipso (&step &n' &IH).
Qed.

Example core_tactic_all_delivers_match_per_named
  : forall (P : Nat -> Prop),
      P Nat.One -> (forall (n : Nat), P n -> P (Nat.Successor n)) -> forall (n : Nat), P n.
Proof.
  intros P base step n.
  match &n with | One | Successor (n' by IH) end by Nat.induction.
  - ipso &base.
  - ipso (&step &n' &IH).
Qed.

Example core_tactic_all_delivers_match_per_dropping_the_hypothesis
  : forall (n : Nat), n = n.
Proof.
  intro n.
  match &n with | | n' by _ end by Nat.induction.
  - quod idem est.
  - quod idem est.
Qed.

Example core_tactic_all_delivers_match_per_for
  : forall (P : Nat -> Prop),
      P Nat.One -> (forall (n : Nat), P n -> P (Nat.Successor n)) -> forall (n : Nat), P n.
Proof.
  intros P base step n.
  match &n with | | n' by IH end by Nat.induction for (fun (m : Nat) . &P m).
  - ipso &base.
  - ipso (&step &n' &IH).
Qed.

Example core_tactic_all_delivers_match_per_refusing
  : forall (n : Nat), n = n.
Proof.
  intro n.
  refuses "match: n' is recursive; name its induction hypothesis, n' by <IH>, or drop it, n' by _"
    match &n with | | n' end by Nat.induction.
  refuses "match: n' by names an induction hypothesis; add by <eliminator> after end"
    match &n with | | n' by IH end.
  refuses "match: the motive applied to n is (n = 1%n), not the goal (n = n)"
    match &n with | | n' by IH end by Nat.induction for (fun (m : Nat) . m = Nat.One).
  refuses "match: an induction takes no equation; drop |- e"
    match &n with | | n' by IH end by Nat.induction |- e.
  quod idem est.
Qed.

Example core_tactic_all_delivers_match_per_refusing_by_on_a_value
  : forall (A : Type) (l : List A), l = l.
Proof.
  intros A l.
  refuses "match: a is not recursive, so it has no induction hypothesis to name"
    match &l with | | (a by IH) (l' by IH') end by List.induction.
  quod idem est.
Qed.

Example core_tactic_all_delivers_let_in
  : forall (m : Nat), Nat.add m m = Nat.add m m.
Proof.
  intro m.
  let k := Nat.add &m &m in |- *.
  lazy_match! goal with
  | [ |- k = k ] => quod idem est
  end.
Qed.

Example core_tactic_all_delivers_let_in_hypothesis_and_goal
  : forall (m : Nat) (P : Nat -> Prop), P (Nat.add m m) -> P (Nat.add m m).
Proof.
  intros m P p.
  let k := Nat.add &m &m in &p |- *.
  lazy_match! Constr.type &p with
  | P k => ipso &p
  end.
Qed.

Example core_tactic_all_delivers_let_in_everywhere
  : forall (m : Nat) (P : Nat -> Prop), P (Nat.add m m) -> P (Nat.add m m).
Proof.
  intros m P p.
  let k : Nat := Nat.add &m &m in *.
  lazy_match! goal with
  | [ _ : P k |- P k ] => ipso &p
  end.
Qed.

Example core_tactic_all_delivers_let_at
  : forall (m : Nat), Nat.add m m = Nat.add m m.
Proof.
  intro m.
  let k := Nat.add &m &m at 2 in |- *.
  lazy_match! goal with
  | [ |- Nat.add m m = k ] => ()
  end.
  unfold &k in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_let_fold
  : forall (m : Nat), Nat.add m m = Nat.add m m.
Proof.
  intro m.
  let k := Nat.add &m &m.
  let &k in |- *.
  lazy_match! goal with
  | [ |- k = k ] => quod idem est
  end.
Qed.

Example core_tactic_all_delivers_let_refusing
  : forall (m : Nat), m = m.
Proof.
  intro m.
  refuses "let: (Nat.add m m) does not occur in the goal" let k := Nat.add &m &m in |- *.
  refuses "let: m has no occurrence 3 in the goal" let k := &m at 3 in |- *.
  refuses "let: m is a hypothesis, not a definition; it has nothing to fold" let &m in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_let_refusing_a_type
  : forall (m : Nat) (n : Nat), Nat.add Nat.One m = n -> m = m.
Proof.
  intros m n e.
  refuses "let proof: e has type (Nat.add 1 m = n), which is not convertible with (m = n)"
    let proof f
      : m = n
      := &e.
  refuses "let: e has type (Nat.add 1 m = n), which is not convertible with (m = n)"
    let f : m = n := &e.
  refuses "let: e has type (Nat.add 1 m = n), which is not convertible with Nat"
    let k : Nat := &e in |- *.
  refuses "let proof: a type after the value is not taken; write it before :=, as let proof <x> :
          <T> := <e>"
    let proof f := &e : Nat.Successor m = n.
  refuses "let proof: a type after the value is not taken; write it before :=, as let proof <x> :
          <T> := <e>"
    let proof f := (&e : Nat.Successor m = n).
  refuses "let proof: a type after the value is not taken; write it before :=, as let proof <x> :
          <T> := <e>"
    let proof f
      : Nat.Successor m = n
      := &e : Nat.Successor m = n.
  refuses "let: a type after the value is not taken; write it before :=, as let <x> : <T> := <e>"
    let k := Nat.add Nat.One &m : Nat.
  refuses "let: a type after the value is not taken; write it before :=, as let <x> : <T> := <e>"
    let k := Nat.add Nat.One &m : Nat in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_let_refusing_a_proof
  : forall (m : Nat) (n : Nat), m = n -> m = m.
Proof.
  intros m n e.
  refuses "let: e proves (m = n); name a proof with let proof, or with let ... in where the goal
          holds it"
    let f := &e.
  refuses "let: e proves (m = n); name a proof with let proof, or with let ... in where the goal
          holds it"
    let f : m = n := &e.
  let k := &m.
  quod idem est.
Qed.

Example core_tactic_all_delivers_unfold_refusing
  : forall (A : Prop) (m : Nat), A -> m = m.
Proof.
  intros A m a.
  refuses "unfold: Negation does not occur in the goal" unfold (~ _) in |- *.
  refuses "unfold: Negation does not occur in a" unfold (~ _) in &a.
  let k := &m.
  refuses "unfold: k is a local definition; write &k to unfold it" unfold k in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_simpl_refusing
  : forall (A : Prop) (m : Nat), A -> m = m.
Proof.
  intros A m a.
  refuses "simpl: the goal has nothing to reduce" simpl.
  refuses "simpl: x is not in the context" simpl &x.
  refuses "simpl: a has nothing to reduce" let proof b := simpl &a.
  quod idem est.
Qed.

Example core_tactic_all_delivers_leibniz_list
  : forall (m : Nat) (n : Nat) (p : Nat), m = n -> n = p -> m = p.
Proof.
  intros m n p e f.
  leibniz?
    &e,
    &f
    in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_leibniz_refusing_a_law_waiting_for_arguments
  : forall (m : Nat) (n : Nat), m + n = n + m.
Proof.
  intros m n.
  refuses "leibniz: Nat.Law.addition.commutativity proves (forall m n : Nat, m + n = n + m), a law
          still waiting for arguments; write (Nat.Law.addition.commutativity <arguments>)"
    leibniz Nat.Law.addition.commutativity in |- *.
  leibniz (Nat.Law.addition.commutativity &m &n) in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_refl
  : forall (n : Nat), n = n.
Proof.
  intros n.
  ipso (refl &n).
Qed.

Example core_tactic_all_delivers_refl_turnstile
  : forall (n : Nat), n = n.
Proof.
  intros n.
  refl &n |- e.
  ipso &e.
Qed.

Example core_tactic_all_delivers_refl_refusing
  : forall (n : Nat), n = n -> n = n.
Proof.
  intros n e.
  refuses "refl: e is already in the context" refl &n |- e.
  ipso &e.
Qed.

Example core_tactic_all_delivers_symm
  : forall (m : Nat) (n : Nat), m = n -> n = m.
Proof.
  intros m n e.
  ipso (symm &e).
Qed.

Example core_tactic_all_delivers_symm_turnstile
  : forall (m : Nat) (n : Nat), m = n -> n = m.
Proof.
  intros m n e.
  symm &e |- f.
  ipso &f.
Qed.

Example core_tactic_all_delivers_symm_in_hypothesis
  : forall (m : Nat) (n : Nat), m = n -> n = m.
Proof.
  intros m n e.
  symm in &e.
  ipso &e.
Qed.

Example core_tactic_all_delivers_symm_in_goal
  : forall (m : Nat) (n : Nat), m = n -> n = m.
Proof.
  intros m n e.
  symm in |- *.
  ipso &e.
Qed.

Example core_tactic_all_delivers_symm_in_hypothesis_and_goal
  : forall (m : Nat) (n : Nat) (p : Nat), m = n -> n = p -> m = n.
Proof.
  intros m n p e f.
  symm in &e, &f |- *.
  ipso &e.
Qed.

Example core_tactic_all_delivers_symm_refusing
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  refuses "symm: a proves A, which is not an equation" symm in &a.
  refuses "symm: the goal is not an equation" symm in |- *.
  refuses "symm: a proves A, which is not an equation" symm &a |- b.
  ipso &a.
Qed.

Example core_tactic_all_delivers_trans
  : forall (m : Nat) (n : Nat) (p : Nat), m = n -> n = p -> m = p.
Proof.
  intros m n p e f.
  ipso (trans &e, &f).
Qed.

Example core_tactic_all_delivers_trans_turnstile
  : forall (m : Nat) (n : Nat) (p : Nat), m = n -> n = p -> m = p.
Proof.
  intros m n p e f.
  trans &e, &f |- g.
  ipso &g.
Qed.

Example core_tactic_all_delivers_trans_refusing
  : forall (m : Nat) (n : Nat) (p : Nat), m = n -> p = n -> m = n.
Proof.
  intros m n p e f.
  refuses "trans: (m = n) and (p = n) do not chain, the right side of the first not being the left
          side of the second"
    trans &e, &f |- g.
  ipso &e.
Qed.

Example core_tactic_all_delivers_congru
  : forall (A : Type) (B : Type) (f : A -> B) (x : A) (y : A), x = y -> f x = f y.
Proof.
  intros A B f x y e.
  ipso (congru &f, &e).
Qed.

Example core_tactic_all_delivers_congru_turnstile
  : forall (A : Type) (B : Type) (f : A -> B) (x : A) (y : A), x = y -> f x = f y.
Proof.
  intros A B f x y e.
  congru &f, &e |- g.
  ipso &g.
Qed.

Example core_tactic_all_delivers_congru_with_implicit_arguments
  : forall (A : Type) (B : Type) (p : Product A B) (q : Product A B),
      p = q -> \pi_1 p = \pi_1 q.
Proof.
  intros A B p q e.
  congru \pi_1, &e |- g.
  ipso &g.
Qed.

Example core_tactic_all_delivers_congru_refusing
  : forall (A : Type) (B : Type) (C : Prop) (f : A -> B) (x : A) (b : B),
      C -> x = x -> b = b -> C.
Proof.
  intros A B C f x b c ex eb.
  refuses "congru: c proves C, which is not an equation" congru &f, &c |- g.
  refuses "congru: f has type (A -> B), which does not take the sides of (b = b)"
    congru &f, &eb |- g.
  refuses "congru: c is already in the context" congru &f, &ex |- c.
  ipso &c.
Qed.

Example core_tactic_all_delivers_exists
  : forall (A : Type) (P : A -> Prop) (a : A), P a -> forsome (x : A), P x.
Proof.
  intros A P a p.
  exists &a.
  ipso &p.
Qed.

Example core_tactic_all_delivers_exists_two
  : forall (A : Type) (Q : A -> A -> Prop) (a : A) (b : A),
      Q a b -> forsome (x : A) (y : A), Q x y.
Proof.
  intros A Q a b q.
  exists &a, &b.
  ipso &q.
Qed.

Example core_tactic_all_delivers_exists_refusing
  : forall (A : Type) (P : A -> Prop) (a : A), P a -> forsome (x : A), P x.
Proof.
  intros A P a p.
  refuses "exists: 1%n has type Nat, but the goal quantifies over A" exists Nat.One.
  exists &a.
  refuses "exists: the goal is not forsome x, P x: (P a)" exists &a.
  ipso &p.
Qed.

Example core_tactic_all_delivers_sejunction_term_refusing
  : forall (A : Prop) (B : Prop), A -> B -> A.
Proof.
  intros A B a b.
  refuses "\sej: give a proof of one side and a refutation of the other, as in a \sej nb or
          na \sej b"
    let proof s := &a \sej &b.
  ipso &a.
Qed.

Example core_tactic_all_delivers_conj
  : forall (A : Prop) (B : Prop), A -> B -> A /\ B.
Proof.
  intros A B a b.
  conj &a, &b.
Qed.

Example core_tactic_all_delivers_conj_flipped
  : forall (m : Nat0) (n : Nat0), n = m -> m = n /\ n = m.
Proof.
  intros m n e.
  conj &e, &e.
Qed.

Example core_tactic_all_delivers_conj_through_its_head
  : forall (A : Prop) (B : Prop), A -> B -> (fun (P : Prop) . P /\ B) A.
Proof.
  intros A B a b.
  conj &a, &b.
Qed.

Example core_tactic_all_delivers_conj_refusing
  : forall (A : Prop) (B : Prop), A -> B -> A \/ B.
Proof.
  intros A B a b.
  refuses "conj: the goal is not a conjunction" conj &a, &b.
  disj &a.
Qed.

Example core_tactic_all_delivers_conj_lenient
  : forall (A : Prop) (B : Prop), A -> B -> A /\ B.
Proof.
  intros A B a b.
  Fail conj &b, &a.
  conj? &b, &a.
  conj? &a, &b.
Qed.

Example core_tactic_all_delivers_disj
  : forall (A : Prop) (B : Prop), B -> A \/ B.
Proof.
  intros A B b.
  disj &b.
Qed.

Example core_tactic_all_delivers_disj_left_first
  : forall (A : Prop), A -> A \/ A.
Proof.
  intros A a.
  disj &a.
Qed.

Example core_tactic_all_delivers_disj_flipped
  : forall (A : Prop) (m : Nat0) (n : Nat0), n = m -> A \/ ~ ~ (m = n).
Proof.
  intros A m n e.
  disj (dni &e).
Qed.

Example core_tactic_all_delivers_disj_left
  : forall (A : Prop) (B : Prop), A -> A \/ B.
Proof.
  intros A B a.
  disj &a, _.
Qed.

Example core_tactic_all_delivers_disj_right
  : forall (A : Prop) (B : Prop), B -> A \/ B.
Proof.
  intros A B b.
  disj _, &b.
Qed.

Example core_tactic_all_delivers_disj_refusing
  : forall (A : Prop) (B : Prop) (C : Prop), A -> C -> A \/ B.
Proof.
  intros A B C a c.
  refuses "disj: the proof fits neither side of the disjunction" disj &c.
  Fail disj _, &a.
  Fail disj &c, _.
  disj &a, _.
Qed.

Example core_tactic_all_delivers_disj_lenient
  : forall (A : Prop) (B : Prop) (C : Prop), A -> C -> A \/ B.
Proof.
  intros A B C a c.
  disj? &c.
  disj? _, &a.
  disj? &c, _.
  disj? &a, _.
Qed.

Example core_tactic_all_delivers_disj_lenient_after_a_case_analysis
  : forall (A : Prop) (B : Prop), A \/ B -> B \/ A.
Proof.
  intros A B h.
  match &h with | a | b end; disj? _, &a; disj &b, _.
Qed.

Example core_tactic_all_delivers_sej
  : forall (A : Prop) (B : Prop), A -> ~ B -> A _\/_ B.
Proof.
  intros A B a nb.
  sej &a, &nb.
Qed.

Example core_tactic_all_delivers_sej_right
  : forall (A : Prop) (B : Prop), ~ A -> B -> A _\/_ B.
Proof.
  intros A B na b.
  sej &na, &b.
Qed.

Example core_tactic_all_delivers_sej_flipped
  : forall (A : Prop) (m : Nat0) (n : Nat0), ~ A -> n = m -> A _\/_ m = n.
Proof.
  intros A m n na e.
  sej &na, &e.
Qed.

Example core_tactic_all_delivers_sej_refusing
  : forall (A : Prop) (B : Prop), A -> B -> ~ B -> A _\/_ B.
Proof.
  intros A B a b nb.
  refuses "sej: the two proofs fit neither introduction of the sejunction" sej &a, &b.
  sej? &a, &b.
  sej &a, &nb.
Qed.

Example core_tactic_all_delivers_abj
  : forall (A : Prop) (B : Prop), A -> ~ B -> A -/> B.
Proof.
  intros A B a nb.
  abj &a, &nb.
Qed.

Example core_tactic_all_delivers_abj_flipped
  : forall (A : Prop) (m : Nat0) (n : Nat0), A -> ~ (n = m) -> A -/> m = n.
Proof.
  intros A m n a ne.
  abj &a, &ne.
Qed.

Example core_tactic_all_delivers_abj_refusing
  : forall (A : Prop) (B : Prop), A -> ~ B -> A -/> B.
Proof.
  intros A B a nb.
  Fail abj &nb, &a.
  abj? &nb, &a.
  abj &a, &nb.
Qed.

Example core_tactic_all_delivers_junctions_refusing_another_goal
  : forall (A : Prop) (B : Prop), A -> B -> A /\ B.
Proof.
  intros A B a b.
  refuses "disj: the goal is not a disjunction" disj &a.
  refuses "sej: the goal is not a sejunction" sej &a, &b.
  refuses "abj: the goal is not an abjunction" abj &a, &b.
  conj &a, &b.
Qed.

Example core_tactic_all_keeps_the_closing_junctions_free_as_names
  : forall (conj : Prop) (disj : Prop) (sej : Prop) (abj : Prop), conj -> conj.
Proof.
  intros conj disj sej abj c.
  ipso &c.
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_in_the_goal
  : forall (c : Nat0.Fast) (s : Nat0.Fast), (c <= c + s)%nat0_fast.
Proof.
  intros c s.
  mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
  leibniz
    (Nat0.Law.addition.commutativity (&c \into \Nat0)
      (&s \into \Nat0))
    in |- *.
  ipso (Nat0.Law.addition.right.order.extensivity
          (&s \into \Nat0) (&c \into \Nat0)).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_in_a_hypothesis_and_the_goal
  : forall (a : Nat.Fast) (b : Nat.Fast) (c : Nat.Fast), (a + b = c -> b + a = c)%nat_fast.
Proof.
  intros a b c e.
  mutatis mutandis (Nat.Fast -> Nat) in &e |- *.
  leibniz
    (Nat.Law.addition.commutativity (&b \into \Nat) (&a \into \Nat))
    in |- *.
  ipso &e.
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_on_an_order
  : forall (a : Nat.Fast) (b : Nat.Fast), (a < b -> a <= b)%nat_fast.
Proof.
  intros a b h.
  mutatis mutandis (Nat.Fast -> Nat) in &h |- *.
  unfold Nat.Proposition.LessThanOrEqualTo in |- *.
  ipso (Closure.Reflexive.Step &h).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_through_several_operations
  : forall (m : Nat0.Fast) (n : Nat0.Fast) (k : Nat0.Fast), (m < n -> k + m < k + n)%nat0_fast.
Proof.
  intros m n k h.
  mutatis mutandis (Nat0.Fast -> Nat0) in &h |- *.
  ipso (Nat0.Law.addition.order.strict.monotonicity
          (&k \into \Nat0) (&m \into \Nat0)
          (&n \into \Nat0) &h).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_beneath_a_negation
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      ~ ((m * n)%nat0_fast = Nat0.Fast.Zero) -> ~ (m = Nat0.Fast.Zero).
Proof.
  intros m n h.
  mutatis mutandis (Nat0.Fast -> Nat0) in &h |- *.
  intro e.
  leibniz &e in &h.
  match (Nat0.Law.multiplication.annihilativity (&n \into \Nat0)) with | l _ end.
  ex (&h &l) quodlibet.
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_everywhere
  : forall (m : Nat0.Fast) (n : Nat0.Fast), m = n -> n = m.
Proof.
  intros m n e.
  mutatis mutandis (Nat0.Fast -> Nat0) in *.
  ipso (symm &e).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_through_the_bitwise_operations
  : forall (m : Nat0.Fast) (n : Nat0.Fast) (o : Nat0.Fast),
      ((m \and n) \or o)%nat0_fast = (o \or (n \and m))%nat0_fast.
Proof.
  intros m n o.
  mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
  leibniz
    (Nat0.Law.bitwise.and.commutativity
      (&m \into \Nat0) (&n \into \Nat0))
    in |- *.
  ipso (Nat0.Law.bitwise.or.commutativity
          (Nat0.and (&n \into \Nat0) (&m \into \Nat0))
          (&o \into \Nat0)).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_on_the_signed_order
  : forall (x : Bin.Signed) (y : Bin.Signed), (x < y -> - y < - x)%b.
Proof.
  intros x y h.
  mutatis mutandis (Bin.Signed -> Integer) in &h |- *.
  ipso (modus aequans (Integer.Law.order.negation.strict.reversal _ _), &h).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_through_the_signed_operations
  : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y)%b = x.
Proof.
  intros x y.
  mutatis mutandis (Bin.Signed -> Integer) in |- *.
  ipso (Integer.Law.addition.inversion.subtraction _ _).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_through_halving_and_appending
  : forall (b : Bool) (n : Nat0.Fast), Nat0.Fast.halve (Nat0.Fast.append.bit b n) = n.
Proof.
  intros b n.
  mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
  ipso (Nat0.Law.halving.retraction &b (&n \into \Nat0)).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_through_the_shifts
  : forall (n : Nat0.Fast) (k : Nat0.Fast),
      Nat0.Fast.shift.right (Nat0.Fast.shift.left n k) k = n.
Proof.
  intros n k.
  mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
  ipso
    (Nat0.Law.shifting.retraction (&n \into \Nat0)
      (&k \into \Nat0)).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_through_the_bit_test
  : forall (b : Bool) (n : Nat0.Fast),
      Nat0.Fast.test.bit (Nat0.Fast.append.bit b n) Nat0.Fast.Zero = b.
Proof.
  intros b n.
  mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
  ipso (Nat0.Law.bit.parity &b (&n \into \Nat0)).
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_through_squaring_and_appending
  : forall (a : Nat.Fast) (b : Nat.Fast),
      Nat.Fast.square (Nat.Fast.append.bit false a) = b
      -> Nat.square (Nat.append.bit false (a \into \Nat))
        = (b \into \Nat).
Proof.
  intros a b e.
  mutatis mutandis (Nat.Fast -> Nat) in &e.
  ipso &e.
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_keeping_a_term_with_no_law
  : forall (k : Nat.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.Euclid.avec.fuel k m n = Nat0.Fast.Euclid.avec.fuel k m n.
Proof.
  intros k m n.
  mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
  lazy_match! goal with
  | [ |- ((Nat0.Fast.Euclid.avec.fuel _ _ _) \into \Nat0) = _ ] => ()
  end.
  quod idem est.
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_refusing
  : forall (m : Nat0.Fast) (x : Nat0), x = x -> m = m.
Proof.
  intros m x e.
  refuses "mutatis mutandis: e has nothing to move" mutatis mutandis (Nat0.Fast -> Nat0) in &e.
  refuses "mutatis mutandis: z is not in the context" mutatis mutandis (Nat0.Fast -> Nat0) in &z.
  refuses "mutatis mutandis: m is not a proposition" mutatis mutandis (Nat0.Fast -> Nat0) in &m.
  let y := Nat0.add &x &x.
  refuses "mutatis mutandis: y is a local definition, which mutatis mutandis does not move"
    mutatis mutandis (Nat0.Fast -> Nat0) in &y.
  mutatis mutandis (Nat0.Fast -> Nat0) in |- *.
  refuses "mutatis mutandis: the goal has nothing to move" mutatis mutandis (Nat0.Fast -> Nat0) in
    |- *.
  refuses "mutatis mutandis: nothing moves, neither in the context nor in the goal"
    mutatis mutandis (Nat0.Fast -> Nat0) in *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_mutatis_mutandis_refusing_a_pair
  : forall (m : Nat0.Fast) (n : Nat0.Fast), m = n -> n = m.
Proof.
  intros m n e.
  refuses "mutatis mutandis: no registered conversion has the type (Nat0.Fast.T -> Nat)"
    mutatis mutandis (Nat0.Fast -> Nat) in |- *.
  refuses "mutatis mutandis: nothing moves along (Nat.Fast.T -> Nat)"
    mutatis mutandis (Nat0.Fast -> Nat0), (Nat.Fast -> Nat) in |- *.
  mutatis mutandis (Nat0.Fast -> Nat0) in &e |- *.
  symm &e |- f.
  ipso &f.
Qed.

Example core_tactic_all_delivers_euclid
  : forall (l : Nat) (m : Nat) (n : Nat), ((l + m) + n = n + (m + l))%n.
Proof.
  intros l m n.
  euclid ((&l + &m) + &n)%n
    = ((&m + &l) + &n)%n   per Nat.Law.addition.commutativity &l &m
    = (&n + (&m + &l))%n   per Nat.Law.addition.commutativity (&m + &l)%n &n.
Qed.

Example core_tactic_all_delivers_euclid_turnstile
  : forall (l : Nat) (m : Nat) (n : Nat), ((l + m) + n = n + (m + l))%n.
Proof.
  intros l m n.
  euclid ((&l + &m) + &n)%n
    = ((&m + &l) + &n)%n   per Nat.Law.addition.commutativity &l &m
    = (&n + (&m + &l))%n   per Nat.Law.addition.commutativity (&m + &l)%n &n
    |- e.
  ipso &e.
Qed.

Example core_tactic_all_delivers_euclid_as_a_term
  : forall (l : Nat) (m : Nat) (n : Nat), ((l + m) + n = n + (m + l))%n.
Proof.
  intros l m n.
  let proof e
    : ((&l + &m) + &n = (&m + &l) + &n)%n
    := euclid ((&l + &m) + &n)%n
      = ((&m + &l) + &n)%n   per Nat.Law.addition.commutativity &l &m.
  ipso (euclid ((&l + &m) + &n)%n
    = ((&m + &l) + &n)%n   per &e
    = (&n + (&m + &l))%n   per Nat.Law.addition.commutativity (&m + &l)%n &n).
Qed.

Example core_tactic_all_delivers_euclid_flipped
  : forall (l : Nat) (m : Nat) (n : Nat), (l + (m + n) = (l + m) + n)%n.
Proof.
  intros l m n.
  euclid (&l + (&m + &n))%n
    = ((&l + &m) + &n)%n   per Nat.Law.addition.associativity &l &m &n.
Qed.

Example core_tactic_all_delivers_euclid_flipped_where_both_sides_occur
  : forall (m : Nat) (n : Nat), m = n -> (m + n = m + m)%n.
Proof.
  intros m n e.
  euclid (&m + &n)%n
    = (&m + &m)%n   per &e.
Qed.

Example core_tactic_all_delivers_euclid_list
  : forall (l : Nat) (m : Nat) (n : Nat), ((l + m) + n = n + (m + l))%n.
Proof.
  intros l m n.
  euclid ((&l + &m) + &n)%n
    = (&n + (&m + &l))%n   per Nat.Law.addition.commutativity &l &m,
                              Nat.Law.addition.commutativity (&m + &l)%n &n.
Qed.

Example core_tactic_all_delivers_euclid_hypotheses
  : forall (m : Nat) (n : Nat) (p : Nat), m = n -> p = n -> (m + m = p + p)%n.
Proof.
  intros m n p e f.
  euclid (&m + &m)%n
    = (&n + &n)%n   per &e
    = (&p + &p)%n   per &f.
Qed.

Example core_tactic_all_delivers_euclid_step_as_written
  : forall (f : Nat -> Nat) (m : Nat) (n : Nat),
      (forall (k : Nat), f k = k) -> ((fun (k : Nat) . f k) m = m)%n.
Proof.
  intros f m n h.
  euclid ((fun (k : Nat) . &f k) &m)
    = &m   per &h &m.
Qed.

Example core_tactic_all_delivers_euclid_definitionem
  : forall (n : Nat), (Nat.One + n = Nat.Successor n)%n.
Proof.
  intros n.
  euclid (Nat.One + &n)%n
    = Nat.Successor &n   per definitionem.
Qed.

Example core_tactic_all_delivers_euclid_that_computes
  : (Nat.One + Nat.One = Nat.One + Nat.One)%n.
Proof.
  euclid (Nat.One + Nat.One)%n
    = Nat.Successor Nat.One     per definitionem
    = (Nat.One + Nat.One)%n     per definitionem.
Defined.

Example core_tactic_all_delivers_euclid_computed
  : core_tactic_all_delivers_euclid_that_computes = Identity.reflexivity (Nat.Successor Nat.One)
  := Identity.reflexivity _.

Example core_tactic_all_delivers_euclid_refusing
  : forall (m : Nat) (n : Nat), m = n -> (m + n = n + m)%n.
Proof.
  intros m n e.
  refuses "euclid, step 1: (Nat.Law.addition.associativity m n n) does not prove (m + n = n + m):
          neither side of (m + n + n = m + (n + n)) occurs in (m + n)"
    euclid (&m + &n)%n
    = (&n + &m)%n   per Nat.Law.addition.associativity &m &n &n.
  refuses "euclid, step 1: the reasons e, (Nat.Law.addition.commutativity m n) do not prove (m + n =
          n + m): neither side of (m + n = n + m) occurs in (n + n)"
    euclid (&m + &n)%n
    = (&n + &m)%n   per &e, Nat.Law.addition.commutativity &m &n.
  refuses "euclid, step 1: the formula (m + n) is the one before it" euclid (&m + &n)%n
    = (&m + &n)%n   per Nat.Law.addition.commutativity &m &n.
  refuses "euclid: the chain proves (m + n = n + n), but the goal is (m + n = n + m)"
    euclid (&m + &n)%n
    = (&n + &n)%n   per &e.
  refuses "euclid: e is already in the context" euclid (&m + &n)%n
    = (&n + &m)%n   per Nat.Law.addition.commutativity &m &n
    |- e.
  refuses "euclid, step 1: Nat.Law.addition.commutativity proves (forall m n : Nat, m + n = n + m),
          a law still waiting for arguments; write Nat.Law.addition.commutativity <arguments>"
    euclid (&m + &n)%n
    = (&n + &m)%n   per Nat.Law.addition.commutativity.
  refuses "euclid, step 1: definitionem stands alone, with no other reason" euclid (&m + &n)%n
    = (&n + &m)%n   per definitionem, &e.
  refuses "euclid, step 1: (m + n) does not compute to (n + m)" euclid (&m + &n)%n
    = (&n + &m)%n   per definitionem.
  refuses "euclid: the chain proves (m + n = n + n), but the goal is (m + n = n + m)"
    ipso (euclid (&m + &n)%n
    = (&n + &n)%n   per &e).
  euclid (&m + &n)%n
    = (&n + &m)%n   per Nat.Law.addition.commutativity &m &n.
Qed.

Example core_tactic_all_delivers_euclid_order
  : forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
      a = b -> (b <= c)%n0 -> (c < d)%n0 -> d = (d + 0)%n0 -> (a < d + 0)%n0.
Proof.
  intros a b c d e le lt f.
  euclid &a
    =  &b             per &e
    <= &c             per &le
    <  &d             per &lt
    =  (&d + 0)%n0    per &f.
Qed.

Example core_tactic_all_delivers_euclid_order_with_equality
  : forall (a : Nat0) (b : Nat0) (c : Nat0), (a <= b)%n0 -> (b <= c)%n0 -> (a <= c)%n0.
Proof.
  intros a b c h k.
  euclid &a
    <= &b   per &h
    <= &c   per &k.
Qed.

Example core_tactic_all_delivers_euclid_order_weakened
  : forall (a : Nat0) (b : Nat0) (c : Nat0), (a < b)%n0 -> (b <= c)%n0 -> (a <= c)%n0.
Proof.
  intros a b c h k.
  euclid &a
    <  &b   per &h
    <= &c   per &k.
Qed.

Example core_tactic_all_delivers_euclid_order_downward
  : forall (a : Nat0) (b : Nat0) (c : Nat0),
      (a > b)%n0 -> (b >= c)%n0 -> c = (c + 0)%n0 -> (a > c + 0)%n0.
Proof.
  intros a b c h k e.
  euclid &a
    >  &b            per &h
    >= &c            per &k
    =  (&c + 0)%n0   per &e.
Qed.

Example core_tactic_all_delivers_euclid_order_turnstile
  : forall (n : Nat0) (u : Nat0), (n < u * u)%n0 -> (u * u <= n)%n0 -> Falsum.
Proof.
  intros n u beyond le.
  euclid &n
    <  (&u * &u)%n0   per &beyond
    <= &n             per &le
    |- loop.
  ex (Nat0.Law.order.strict.irreflexivity &n &loop) quodlibet.
Qed.

Example core_tactic_all_delivers_euclid_order_as_a_term
  : forall (a : Nat0) (b : Nat0) (c : Nat0), (a < b)%n0 -> (b < c)%n0 -> (a < c)%n0.
Proof.
  intros a b c h k.
  let proof l
    : (&a < &c)%n0
    := euclid &a
      < &b   per &h
      < &c   per &k.
  ipso (euclid &a
    < &b   per &h
    < &c   per &k).
Qed.

Example core_tactic_all_delivers_euclid_order_of_integers
  : forall (x : Integer) (y : Integer) (z : Integer),
      (x < y)%z -> (y + 0 <= z)%z -> y = (y + 0)%z -> (x < z)%z.
Proof.
  intros x y z h k e.
  euclid &x
    <  &y           per &h
    =  (&y + 0)%z   per &e
    <= &z           per &k.
Qed.

Example core_tactic_all_delivers_euclid_order_refusing
  : forall (a : Nat0) (b : Nat0) (c : Nat0),
      (a < b)%n0 -> (b <= c)%n0 -> a = (a + 0)%n0 -> (c > a)%n0 -> (a < c)%n0.
Proof.
  intros a b c lt le e gt.
  refuses "euclid, step 2: the step turns the chain around; > and >= stand together, and with no
          other relation but ="
    euclid &a
    < &b   per &lt
    > &c   per &gt.
  refuses "euclid, step 1: lt proves (Nat0.Proposition.LessThan a b), a strict order; write the step with < or
          >"
    euclid &a
    <= &b   per &lt
    <= &c   per &le.
  refuses "euclid, step 2: le proves (Nat0.Proposition.LessThanOrEqualTo b c), an order with equality; write
          the step with <= or >="
    euclid &a
    < &b   per &lt
    < &c   per &le.
  refuses "euclid, step 1: a step with an order takes one reason, the proof of the step, and lt, le
          is not one"
    euclid &a
    <  &b   per &lt, &le
    <= &c   per &le.
  refuses "euclid, step 1: a step with an order takes one reason, the proof of the step, and
          definitionem is not one"
    euclid &a
    <  &b   per definitionem
    <= &c   per &le.
  refuses "euclid, step 1: lt proves (Nat0.Proposition.LessThan a b), which is not a < c" euclid &a
    < &c   per &lt.
  refuses "euclid, step 1: e proves (a = a + 0%n0), an equation; write the step with ="
    euclid &a
    < &b   per &e.
  refuses "euclid: lt is already in the context" euclid &a
    <  &b   per &lt
    <= &c   per &le
    |- lt.
  euclid &a
    <  &b   per &lt
    <= &c   per &le.
Qed.

Example core_tactic_all_delivers_euclid_conditional
  : forall (A : Prop) (B : Prop) (C : Prop) (D : Prop),
      (A -> B) -> (B -> C) -> (C -> D) -> A -> D.
Proof.
  intros A B C D f g h.
  euclid &A
    -> &B   per &f
    -> &C   per &g
    -> &D   per &h.
Qed.

Example core_tactic_all_delivers_euclid_biconditional
  : forall (A : Prop) (B : Prop) (C : Prop), (A <-> B) -> (B <-> C) -> (A <-> C).
Proof.
  intros A B C f g.
  euclid &A
    <-> &B   per &f
    <-> &C   per &g.
Qed.

Example core_tactic_all_delivers_euclid_conditional_with_biconditional
  : forall (A : Prop) (B : Prop) (C : Prop) (D : Prop),
      (A <-> B) -> (B -> C) -> (C <-> D) -> A -> D.
Proof.
  intros A B C D f g h.
  euclid &A
    <-> &B   per &f
    ->  &C   per &g
    <-> &D   per &h.
Qed.

Example core_tactic_all_delivers_euclid_biconditional_weakened
  : forall (A : Prop) (B : Prop) (C : Prop), (A <-> B) -> (B <-> C) -> A -> C.
Proof.
  intros A B C f g.
  euclid &A
    <-> &B   per &f
    <-> &C   per &g.
Qed.

Example core_tactic_all_delivers_euclid_conditional_of_relations
  : forall (m : Nat0) (n : Nat0),
      (m = n -> (m <= n)%n0) -> ((m <= n)%n0 -> n = n) -> m = n -> n = n.
Proof.
  intros m n f g.
  euclid &m = &n
    -> (&m <= &n)%n0   per &f
    -> (&n = &n)       per &g
    |- h.
  ipso &h.
Qed.

Example core_tactic_all_delivers_euclid_conditional_as_a_term
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B) -> (B -> C) -> A -> C.
Proof.
  intros A B C f g.
  let proof h
    : &A -> &C
    := euclid &A
      -> &B   per &f
      -> &C   per &g.
  ipso (euclid &A
    -> &B   per &f
    -> &C   per &g).
Qed.

Example core_tactic_all_delivers_euclid_conditional_refusing
  : forall (A : Prop) (B : Prop) (C : Prop) (m : Nat0) (n : Nat0),
      (A -> B) -> (B <-> C) -> (m < n)%n0 -> A -> C.
Proof.
  intros A B C m n f g lt.
  refuses "euclid, step 1: g proves (B <-> C), which is not (A -> B)" euclid &A
    -> &B   per &g.
  refuses "euclid, step 1: f proves (A -> B), which is not (A <-> B)" euclid &A
    <-> &B   per &f.
  refuses "euclid, step 1: this step takes one reason, the proof of the step, and f, g is not one"
    euclid &A
    -> &B   per &f, &g.
  refuses "euclid, step 3: f proves (A -> B), which is not (C -> A)" euclid &A
    ->  &B   per &f
    <-> &C   per &g
    ->  &A   per &f.
  refuses "euclid, step 1: -> stands between propositions, and the formulas here are of the type
          Nat0"
    euclid &m
    -> &n   per &lt.
  refuses "euclid, step 1: g proves (B <-> C), and Biconditional has no instance of
          @Order.Partial.Strict.T; write the step with the relation's own symbol"
    euclid &B
    < &C   per &g
    |- h.
  euclid &A
    ->  &B   per &f
    <-> &C   per &g.
Qed.

Example core_tactic_all_delivers_try_over_the_branches
  : forall (c : Comparison), c = Comparison.Equal -> Comparison.transpose c = Comparison.Equal.
Proof.
  intros c e.
  match &c with | | | end; unfold Comparison.transpose in |- *;
    try [ex &e quodlibet | quod idem est].
Qed.

Example core_tactic_all_delivers_try_with_a_sequence_over_the_branches
  : forall (c : Comparison), Comparison.transpose (Comparison.transpose c) = c.
Proof.
  intro c.
  match &c with | | | end; try [unfold Comparison.transpose in |- *; quod idem est].
Qed.

Example core_tactic_all_delivers_try_refusing_a_branch
  : forall (c : Comparison), c = Comparison.Equal -> Comparison.transpose c = Comparison.Equal.
Proof.
  intros c e.
  refuses "try: no tactic of the list closes the goal"
    (match &c with | | | end; unfold Comparison.transpose in |- *; try [ex &e quodlibet]).
  match &c with | | | end; unfold Comparison.transpose in |- *;
    try [ex &e quodlibet | quod idem est].
Qed.

Example core_tactic_all_delivers_try_lenient_leaving_a_branch
  : forall (c : Comparison), c = Comparison.Equal -> Comparison.transpose c = Comparison.Equal.
Proof.
  intros c e.
  match &c with | | | end; unfold Comparison.transpose in |- *; try? [ex &e quodlibet].
  quod idem est.
Qed.

Example core_tactic_all_delivers_try_lenient_restoring_a_branch
  : forall (c : Comparison), c = Comparison.Equal -> Comparison.transpose c = Comparison.Equal.
Proof.
  intros c e.
  match &c with | | | end; try? [unfold Comparison.transpose in |- * | ex &e quodlibet].
  unfold Comparison.transpose in |- *.
  quod idem est.
Qed.

Example core_tactic_all_delivers_per_reflexionem
  : Nat0.Proposition.Prime 7%n0.
Proof.
  per reflexionem Nat0.Fast.Law.conversion.primality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_on_a_negation
  : ~ Nat0.Proposition.Prime 6%n0.
Proof.
  per reflexionem Nat0.Fast.Law.conversion.primality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_on_a_prime_of_three_digits
  : Nat0.Proposition.Prime 997%n0 /\ ~ Nat0.Proposition.Prime 999%n0.
Proof.
  divide et impera; per reflexionem Nat0.Fast.Law.conversion.primality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_on_a_test_under_assert
  : List.Proposition.BelongsTo 2%n0 (1%n0 :: 2%n0 :: 3%n0 :: [])%list.
Proof.
  per reflexionem List.Law.membership.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_on_a_negation_with_a_test_under_assert
  : ~ (List.Proposition.BelongsTo 5%n0 (1%n0 :: 2%n0 :: 3%n0 :: [])%list).
Proof.
  per reflexionem List.Law.membership.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_on_each_goal
  : Nat0.Proposition.Divides 7%n0 91%n0 /\ ~ Nat0.Proposition.Coprime 6%n0 9%n0.
Proof.
  divide et impera.
  - per reflexionem Nat0.Law.divisibility.reflection.
  - per reflexionem Nat0.Law.coprimality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_on_evenness
  : Nat0.Proposition.Even 90%n0.
Proof.
  per reflexionem Nat0.Law.parity.even.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_refusing_a_false_statement
  : Nat0.Proposition.Prime 6%n0 -> Nat0.Proposition.Prime 6%n0.
Proof.
  intros h.
  refuses "per reflexionem: the statement is false"
    per reflexionem Nat0.Fast.Law.conversion.primality.reflection.
  ipso &h.
Qed.

Example core_tactic_all_delivers_per_reflexionem_refusing_a_negated_true_statement
  : ~ Nat0.Proposition.Prime 7%n0 -> ~ Nat0.Proposition.Prime 7%n0.
Proof.
  intros h.
  refuses "per reflexionem: the statement is true, so its negation is not provable"
    per reflexionem Nat0.Fast.Law.conversion.primality.reflection.
  ipso &h.
Qed.

Example core_tactic_all_delivers_per_reflexionem_refusing_a_test_that_does_not_compute
  : forall (n : Nat0), Nat0.Proposition.Prime n -> ~ Nat0.Proposition.Even n -> Nat0.Proposition.Prime n /\ ~ Nat0.Proposition.Even n.
Proof.
  intros n p o.
  divide et impera.
  - Fail per reflexionem Nat0.Fast.Law.conversion.primality.reflection.
    ipso &p.
  - Fail per reflexionem Nat0.Law.parity.even.reflection.
    ipso &o.
Qed.

Example core_tactic_all_delivers_per_reflexionem_refusing_a_law_whose_class_has_no_instance
  : forall (A : Type) (a : A),
      List.Proposition.BelongsTo a (a :: [])%list -> List.Proposition.BelongsTo a (a :: [])%list.
Proof.
  intros A a h.
  refuses "per reflexionem: the law does not reflect the goal"
    per reflexionem List.Law.membership.reflection.
  ipso &h.
Qed.

Example core_tactic_all_delivers_per_reflexionem_lenient
  : Nat0.Proposition.Prime 7%n0.
Proof.
  per reflexionem? Nat0.Fast.Law.conversion.primality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_lenient_leaving_what_it_refuses
  : forall (A : Prop) (n : Nat0),
      A -> Nat0.Proposition.Prime 6%n0 -> Nat0.Proposition.Prime n
      -> (A /\ Nat0.Proposition.Prime 6%n0) /\ (Nat0.Proposition.Prime n /\ Nat0.Proposition.Prime 7%n0).
Proof.
  intros A n a s p.
  divide et impera; divide et impera; per reflexionem?
    Nat0.Fast.Law.conversion.primality.reflection.
  - ipso &a.
  - ipso &s.
  - ipso &p.
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law
  : Nat0.Proposition.Prime 7%n0.
Proof.
  per reflexionem Nat0.Law.primality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law_on_a_negation
  : ~ Nat0.Proposition.Prime 6%n0.
Proof.
  per reflexionem Nat0.Law.primality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law_put_to_its_arguments
  : Nat0.Proposition.Prime 7%n0.
Proof.
  refuses "per reflexionem: the law does not reflect the goal"
    per reflexionem (Nat0.Law.primality.reflection 5%n0).
  per reflexionem (Nat0.Law.primality.reflection 7%n0).
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law_of_the_context
  : forall (P : Nat0 -> Prop) (r : forall (n : Nat0), Nat0.test.prime n = true <-> P n),
      P 7%n0 /\ ~ P 6%n0.
Proof.
  intros P r.
  divide et impera; per reflexionem &r.
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law_of_a_class
  : (3 < 5)%n0 /\ ~ (5 < 3)%n0.
Proof.
  divide et impera; per reflexionem (Ordered.reflection (A := Nat0)).
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law_stated_in_another_form
  : Nat0.Proposition.Even 90%n0.
Proof.
  per reflexionem Nat0.Law.divisibility.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law_refusing_a_false_statement
  : Nat0.Proposition.Prime 6%n0 -> Nat0.Proposition.Prime 6%n0.
Proof.
  intros h.
  refuses "per reflexionem: the statement is false" per reflexionem Nat0.Law.primality.reflection.
  ipso &h.
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law_refusing_a_negated_true_statement
  : ~ Nat0.Proposition.Prime 7%n0 -> ~ Nat0.Proposition.Prime 7%n0.
Proof.
  intros h.
  refuses "per reflexionem: the statement is true, so its negation is not provable"
    per reflexionem Nat0.Law.primality.reflection.
  ipso &h.
Qed.

Example core_tactic_all_delivers_per_reflexionem_with_a_law_refusing_a_test_that_does_not_compute
  : forall (n : Nat0), Nat0.Proposition.Prime n -> Nat0.Proposition.Prime n.
Proof.
  intros n p.
  refuses "per reflexionem: the test does not compute to true or to false"
    per reflexionem Nat0.Law.primality.reflection.
  ipso &p.
Qed.

Example core_tactic_all_delivers_per_reflexionem_refusing_a_law_that_does_not_reflect_the_goal
  : Nat0.Proposition.Prime 7%n0.
Proof.
  refuses "per reflexionem: the law does not reflect the goal"
    per reflexionem Nat0.Law.coprimality.reflection.
  per reflexionem Nat0.Law.primality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_refusing_a_law_that_is_not_a_biconditional
  : Nat0.Proposition.Prime 7%n0.
Proof.
  refuses "per reflexionem: the law is not a biconditional"
    per reflexionem Nat0.Law.addition.commutativity.
  per reflexionem Nat0.Law.primality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_by_a_law_that_takes_an_instance
  : Tree.Avl.Proposition.Ordered Nat0.Proposition.LessThan (Tree.Avl.insert 2%n0 Tree.Avl.Leaf).
Proof.
  per reflexionem Tree.Avl.Law.order.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_on_an_equation
  : Comparison.Less = Comparison.Less /\ ~ (Comparison.Less = Comparison.Equal).
Proof.
  divide et impera; per reflexionem Comparable.Law.equality.reflection.
Qed.

Example core_tactic_all_delivers_per_reflexionem_on_a_cardinality
  : Sized.cardinality ([] : List Nat0)%list = 0%nat0_fast.
Proof.
  per reflexionem Sized.Law.empty.reflection.
Qed.

Module strict.

Ltac2 Set Local.checking := Strict.

Example core_tactic_all_delivers_strict_checking
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  refuses "ipso: a is in the context; write &a" ipso a.
  refuses "let proof: A is in the context; write &A" let proof b : A := &a.
  let proof b
    : &A
    := &a.
  ipso &b.
Qed.

Example core_tactic_all_delivers_strict_checking_sparing_facto
  : forall (A : Prop), A -> A.
Proof.
  intros A a.
  lemma facto : &A.
  {
    ipso &a.
  }
  mv facto b.
  lemma facto : &A.
  {
    ipso &b.
  }
  ipso facto.
Qed.

Example core_tactic_all_delivers_strict_checking_of_mutatis_mutandis
  : forall (m : Nat0.Fast) (n : Nat0.Fast), m = n -> n = m.
Proof.
  intros m n e.
  refuses "mutatis mutandis: e is in the context; write &e" mutatis mutandis (Nat0.Fast -> Nat0) in
    e.
  mutatis mutandis (Nat0.Fast -> Nat0) in &e |- *.
  ipso (symm &e).
Qed.

Example core_tactic_all_delivers_strict_checking_of_euclid
  : forall (m : Nat) (n : Nat), (m + n = n + m)%n.
Proof.
  intros m n.
  refuses "euclid: m is in the context; write &m" euclid (m + n)%n
    = (n + m)%n   per Nat.Law.addition.commutativity m n.
  euclid (&m + &n)%n
    = (&n + &m)%n   per Nat.Law.addition.commutativity &m &n.
Qed.

Example core_tactic_all_delivers_strict_checking_of_per_reflexionem
  : forall (r : forall (n : Nat0), Nat0.test.prime n = true <-> Nat0.Proposition.Prime n), Nat0.Proposition.Prime 7%n0.
Proof.
  intros r.
  refuses "per reflexionem: r is in the context; write &r" per reflexionem r.
  per reflexionem &r.
Qed.

End strict.

Definition core_tactic_all_twice : Prop -> Prop := fun (P : Prop) . P /\ P.

Example core_tactic_all_delivers_beta_reduction
  : forall (A : Prop), (fun (P : Prop) . P) A -> (fun (P : Prop) . P) A.
Proof.
  intros A h.
  apply \beta-reduction to &h |- *.
  refuses "beta-reduction: no beta-redex occurs in h" (apply \beta-reduction to &h).
  refuses "beta-reduction: no beta-redex occurs anywhere" (apply \beta-reduction to *).
  apply \beta-reduction? to &h.
  ipso &h.
Qed.

Example core_tactic_all_delivers_delta_reduction
  : forall (A : Prop), core_tactic_all_twice A -> A /\ A.
Proof.
  intros A h.
  apply \delta-reduction core_tactic_all_twice to &h.
  refuses "delta-reduction: core_tactic_all_twice does not occur in h"
    (apply \delta-reduction core_tactic_all_twice to &h).
  apply \beta-reduction to &h.
  ipso &h.
Qed.

Example core_tactic_all_delivers_delta_reduction_at_an_occurrence
  : forall (A : Prop), core_tactic_all_twice A -> core_tactic_all_twice A.
Proof.
  intros A.
  apply \delta-reduction core_tactic_all_twice to |- * at 2.
  refuses "delta-reduction: core_tactic_all_twice has no occurrence 2 in the goal"
    (apply \delta-reduction core_tactic_all_twice to |- * at 2).
  refuses "delta-reduction: an occurrence needs one definition"
    (apply \delta-reduction core_tactic_all_twice, core_tactic_all_twice to |- * at 1).
  apply \delta-reduction core_tactic_all_twice to |- *.
  apply \beta-reduction to |- *.
  intro h.
  ipso &h.
Qed.

Example core_tactic_all_delivers_iota_reduction
  : forall (A : Prop), match \verum with | Verum.introduction => A end -> A.
Proof.
  intros A h.
  apply \iota-reduction to &h.
  refuses "iota-reduction: no iota-redex occurs in h" (apply \iota-reduction to &h).
  ipso &h.
Qed.

Example core_tactic_all_delivers_zeta_reduction
  : forall (A : Prop), (let P := A in P) -> A.
Proof.
  intros A h.
  apply \zeta-reduction to &h.
  refuses "zeta-reduction: no let occurs in h" (apply \zeta-reduction to &h).
  ipso &h.
Qed.

Example core_tactic_all_delivers_eta_expansion
  : forall (f : Prop -> Prop) (A : Prop), f A -> f A.
Proof.
  intros f A.
  apply \eta-expansion f to |- * at 1.
  apply \beta-reduction to |- *.
  apply \eta-expansion f to |- *.
  refuses "eta-expansion: A is no function" (apply \eta-expansion A to |- *).
  apply \beta-reduction to |- *.
  intro h.
  ipso &h.
Qed.
