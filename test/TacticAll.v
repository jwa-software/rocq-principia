(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Tactic.All.

Example tactic_all_delivers
  : forall (A : Prop) (B : Prop) (_ : (fun (X : Prop) => X) A) (_ : B), A.
Proof.
  intros A B a b.
  rm &b.
  simpl in &a.
  mv &a c.
  lemma d : &A.
  {
    ipso &c.
  }
  extro &d.
  intro d.
  let proof e := &d.
  ipso &e.
Qed.

Example tactic_all_delivers_try
  : forall (A : Prop) (B : Prop) (_ : A) (_ : B), A.
Proof.
  intros A B a b.
  try ipso &b, ipso &a.
Qed.

Example tactic_all_delivers_try_with_one_tactic
  : forall (A : Prop) (_ : A), A.
Proof.
  intros A a.
  try ipso &a.
Qed.

Example tactic_all_delivers_try_in_parentheses
  : forall (A : Prop) (B : Prop) (_ : A) (_ : B), A.
Proof.
  intros A B a b.
  try (ipso &b), (ipso &a).
Qed.

Example tactic_all_delivers_try_with_a_sequence
  : forall (A : Prop) (_ : A), A.
Proof.
  intro A.
  try (intro a; ipso &a).
Qed.

Example tactic_all_delivers_try_refusing
  : forall (A : Prop) (B : Prop) (_ : A) (_ : B), A.
Proof.
  intros A B a b.
  Fail try ipso &b.
  Fail try ipso &b, ipso &b.
  ipso &a.
Qed.

Example tactic_all_delivers_try_refusing_a_tactic_that_leaves_the_goal
  : forall (A : Prop) (_ : A), A.
Proof.
  intro A.
  Fail try intro a.
  intro a.
  ipso &a.
Qed.

Example tactic_all_delivers_try_lenient
  : forall (A : Prop) (B : Prop) (_ : A) (_ : B), A.
Proof.
  intros A B a b.
  try? ipso &b, ipso &a.
Qed.

Example tactic_all_delivers_try_lenient_leaving_the_goal
  : forall (A : Prop) (B : Prop) (_ : A) (_ : B), A.
Proof.
  intros A B a b.
  try? ipso &b.
  try? ipso &b, ipso &b.
  ipso &a.
Qed.

Example tactic_all_delivers_try_lenient_restoring_the_goal
  : forall (A : Prop) (_ : A), A.
Proof.
  intro A.
  try? intro a.
  intro a.
  ipso &a.
Qed.

Example tactic_all_delivers_try_verbose_refusing
  : forall (A : Prop) (B : Prop) (_ : A) (_ : B), A.
Proof.
  intros A B a b.
  Fail try verbose ipso &b.
  ipso &a.
Qed.

Example tactic_all_delivers_try_lenient_verbose_leaving_the_goal
  : forall (A : Prop) (B : Prop) (_ : A) (_ : B), A.
Proof.
  intros A B a b.
  try? verbose ipso &b.
  ipso &a.
Qed.
