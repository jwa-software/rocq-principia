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

Example core_all_computes_combinator_identity
  : forall (A : Type) (x : A), \identity x = x
  := fun (A : Type) (x : A) . Identity.reflexivity x.

Example core_all_computes_combinator_compose
  : forall (A : Type) (B : Type) (C : Type) (f : B -> C) (g : A -> B) (x : A),
      (f \compose g) x = f (g x)
  := fun (A : Type) (B : Type) (C : Type) (f : B -> C) (g : A -> B) (x : A) .
    Identity.reflexivity (f (g x)).

Example core_all_computes_combinator_swap
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B -> C) (x : A) (y : B),
      (\swap f) y x = f x y
  := fun (A : Type) (B : Type) (C : Type) (f : A -> B -> C) (x : A) (y : B) .
    Identity.reflexivity (f x y).

Example core_all_computes_combinator_compose_strong
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B -> C) (g : A -> B) (x : A),
      (f \compose.strong g) x = f x (g x)
  := fun (A : Type) (B : Type) (C : Type) (f : A -> B -> C) (g : A -> B) (x : A) .
    Identity.reflexivity (f x (g x)).

Example core_all_delivers_combinator_sections
  : forall (A : Type) (B : Type) (C : Type) (f : B -> C) (g : A -> B)
      (h : A -> B -> C) (x : A),
      (\identity) x = \identity x
      /\ (\compose) f g = f \compose g
      /\ (\swap) h = \swap h
      /\ (\compose.strong) h g = h \compose.strong g
  := fun (A : Type) (B : Type) (C : Type) (f : B -> C) (g : A -> B)
      (h : A -> B -> C) (x : A) .
    Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example core_all_delivers_combinator_composition_associativity
  : forall (A : Type) (B : Type) (C : Type) (D : Type)
      (f : C -> D) (g : B -> C) (h : A -> B),
      (f \compose g) \compose h = f \compose (g \compose h)
  := fun (A : Type) (B : Type) (C : Type) (D : Type) .
    Combinator.Law.composition.associativity.

Example core_all_delivers_combinator_composition_left_identity
  : forall (A : Type) (B : Type) (f : A -> B), (\identity) \compose f = f
  := fun (A : Type) (B : Type) . Combinator.Law.composition.left.identity.

Example core_all_delivers_combinator_composition_right_identity
  : forall (A : Type) (B : Type) (f : A -> B), f \compose (\identity) = f
  := fun (A : Type) (B : Type) . Combinator.Law.composition.right.identity.

Example core_all_delivers_combinator_swapping_involution
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B -> C), \swap (\swap f) = f
  := fun (A : Type) (B : Type) (C : Type) . Combinator.Law.swapping.involution.
