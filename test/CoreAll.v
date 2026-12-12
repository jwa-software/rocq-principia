(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Example core_all_delivers
  : forall (A : Prop) (B : Prop),
      A /\ B -> B \/ A -> (A <-> B) -> ~ Falsum -> Verum
  := fun (A : Prop) (B : Prop)
      (_ : A /\ B) (_ : B \/ A)
      (_ : A <-> B)
      (_ : ~ Falsum) . \verum.

Example core_all_delivers_proof_mode
  : forall (A : Type) (x : A), x = x.
Proof.
  intros A x.
  quod idem est.
Qed.

Example core_all_delivers_identity_hedberg_uniqueness
  : forall (A : Type),
      (forall (x : A) (y : A), x = y \/ ~ (x = y))
      -> forall (x : A) (y : A) (p : x = y) (q : x = y), p = q
  := fun (A : Type) . @Identity.Law.Hedberg.uniqueness A.
