(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.Hasher.

Module Hash. (* Hash *)

(* A hash on [A] reads each value of [A] into any hasher, bit by bit. It
 * names no hasher and no code: the reader of the code chooses both.
 *)
(* Hash.T *)
Class T (A : \Universe) : \Universe :=
  { absorb
    : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code}, A -> S -> S }.

#[global]
Hint Mode T ! : typeclass_instances.

#[export]
Abbreviation Hash := T.

(* The code the hasher of state [S] gives [a]: the bits of [a] read from
 * the initial state, then squeezed.
 *)
(* Hash.digest *)
(* [\forall {A : \Universe} (S : \Universe) {Code : \Universe}, Hash A -> Hasher S Code -> A ->
 *   Code]
 *)
Definition digest
  := \fun {A : \Universe} (S : \Universe) {Code : \Universe} {X : Hash A} {H : Hasher S Code}
    (a : A) .
  Hasher.squeeze (absorb a (Hasher.initial (S := S))).

Module Law. (* Hash.Law *)

Module digest. (* Hash.Law.digest *)

(* Equal values have equal codes, whatever the hasher. *)
(* Hash.Law.digest.congruence *)
Theorem congruence
  : \forall {A : \Universe} (S : \Universe) {Code : \Universe} {X : Hash A} {H : Hasher S Code}
    (a : A) (b : A),
      a = b -> digest S a = digest S b.
Proof.
  intros A S Code X H a b e.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* Values with different codes are different. *)
(* Hash.Law.digest.separation *)
Theorem separation
  : \forall {A : \Universe} (S : \Universe) {Code : \Universe} {X : Hash A} {H : Hasher S Code}
    (a : A) (b : A),
      \neg (digest S a = digest S b) -> \neg (a = b).
Proof.
  intros A S Code X H a b n.
  unfold (\neg _) in |- *.
  intro e.
  ex (&n (congruence &S &a &b &e)) quodlibet.
Qed.

End digest. (* Hash.Law.digest *)

End Law. (* Hash.Law *)

End Hash. (* Hash *)

#[export]
Abbreviation Hash := Hash.T.

(* A bit is read as itself. *)
#[export]
Instance Bool_hash
  : Hash \Bool :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . Hasher.absorb |}.
