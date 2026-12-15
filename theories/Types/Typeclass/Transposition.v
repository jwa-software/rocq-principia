(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Number.Nat.

(* A permutation of the arguments of a function that exchanges two of them and
 * leaves every other one in its place.
 *)
Module Transposition. (* Transposition *)

(* [transpose f] is [f] with its [i]-th and its [j]-th argument exchanged, the
 * first argument counted as one. For [i] two, [j] three and
 * [f : A -> B -> C -> R], it is of type [A -> C -> B -> R], and
 * [transpose f a c b] is [f a b c]. There [F] is the whole type of [f], and
 * [G] the whole type of [transpose f].
 *)
(* Transposition.T *)
Class T (i : \Nat) (j : \Nat) (F : \Universe) (G : \Universe) : \Universe :=
  { transpose : F -> G }.

#[global]
Arguments transpose : simpl never.

#[global]
Hint Mode T ! ! ! - : typeclass_instances.

#[export]
Abbreviation Transposition := T.

(* [\tau_{i, j} f] is [f] with its [i]-th and its [j]-th argument exchanged:
 * [\tau_{1, 3} f c b a] is [f a b c]. The indices are written in decimal
 * digits, and [f] has to have both arguments.
 *)
#[global]
Notation "\tau_{ i , j }" := (transpose (i := i%n) (j := j%n))
  (at level 0, i at level 200, j at level 200, format "\tau_{ i ,  j }")
  : principia_type_scope.

Module Instance. (* Transposition.Instance *)

(* An argument and itself: nothing moves. *)
Module identity. (* Transposition.Instance.identity *)

(* Transposition.Instance.identity.one *)
#[export]
Instance one
  : \forall {A : \Universe} {F : \Universe}, Transposition 1%n 1%n (A -> F) (A -> F) :=
  \fun (A : \Universe) (F : \Universe) . ({| transpose := (\identity) |}).

(* That [f] has the argument is known from its exchange with the first. *)
(* Transposition.Instance.identity.successor *)
#[export]
Instance successor
  : \forall {k : \Nat} {F : \Universe} {G : \Universe},
      Transposition 1%n (Nat.Successor k) F G
      -> Transposition (Nat.Successor k) (Nat.Successor k) F F :=
  \fun (k : \Nat) (F : \Universe) (G : \Universe) (S : Transposition 1%n (Nat.Successor k) F G) .
    ({| transpose := (\identity) |}).

End identity. (* Transposition.Instance.identity *)

(* The first argument and the second. *)
(* Transposition.Instance.adjacency *)
#[export]
Instance adjacency
  : \forall {A : \Universe} {B : \Universe} {R : \Universe},
      Transposition 1%n 2%n (A -> B -> R) (B -> A -> R) :=
  \fun (A : \Universe) (B : \Universe) (R : \Universe) . ({| transpose := (\swap) |}).

(* The first argument and one past the second: the second moves to the front,
 * the two are exchanged behind it, and it moves back.
 *)
(* Transposition.Instance.conjugation *)
#[export]
Instance conjugation
  : \forall {k : \Nat} {A : \Universe} {B : \Universe} {C : \Universe} {F : \Universe}
      {G : \Universe},
      Transposition 1%n (Nat.Successor k) (A -> F) (B -> G)
      -> Transposition 1%n (Nat.Successor (Nat.Successor k)) (A -> C -> F) (B -> C -> G) :=
  \fun (k : \Nat) (A : \Universe) (B : \Universe) (C : \Universe) (F : \Universe) (G : \Universe)
      (S : Transposition 1%n (Nat.Successor k) (A -> F) (B -> G)) .
    ({| transpose := \fun (f : A -> C -> F) . \swap (\tau_{1, Nat.Successor k} \compose \swap f) |}).

(* A later argument and the first: the same as the first and the later one. *)
(* Transposition.Instance.symmetry *)
#[export]
Instance symmetry
  : \forall {k : \Nat} {F : \Universe} {G : \Universe},
      Transposition 1%n (Nat.Successor k) F G -> Transposition (Nat.Successor k) 1%n F G :=
  \fun (k : \Nat) (F : \Universe) (G : \Universe) (S : Transposition 1%n (Nat.Successor k) F G) .
    ({| transpose := \tau_{1, Nat.Successor k} |}).

(* Two arguments after the first, which stays in its place. *)
(* Transposition.Instance.recurrence *)
#[export]
Instance recurrence
  : \forall {i : \Nat} {j : \Nat} {A : \Universe} {F : \Universe} {G : \Universe},
      Transposition i j F G
      -> Transposition (Nat.Successor i) (Nat.Successor j) (A -> F) (A -> G) :=
  \fun (i : \Nat) (j : \Nat) (A : \Universe) (F : \Universe) (G : \Universe)
      (S : Transposition i j F G) .
    ({| transpose := ((\compose) \tau_{i, j}) |}).

End Instance. (* Transposition.Instance *)
Import Instance.
Import Instance.identity.

(* Each law says what the instance of its name computes. *)
Module Law. (* Transposition.Law *)

Module identity. (* Transposition.Law.identity *)

(* Transposition.Law.identity.one *)
Theorem one
  : \forall {A : \Universe} {F : \Universe} (f : A -> F), \tau_{1, 1} f = f.
Proof.
  intros A F f.
  quod idem est.
Qed.

(* Transposition.Law.identity.successor *)
Theorem successor
  : \forall {k : \Nat} {F : \Universe} {G : \Universe} {S : Transposition 1%n (Nat.Successor k) F G}
      (f : F),
      \tau_{Nat.Successor k, Nat.Successor k} f = f.
Proof.
  intros k F G S f.
  quod idem est.
Qed.

End identity. (* Transposition.Law.identity *)

(* Transposition.Law.adjacency *)
Theorem adjacency
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C),
      \tau_{1, 2} f = \swap f.
Proof.
  intros A B C f.
  quod idem est.
Qed.

(* Transposition.Law.conjugation *)
Theorem conjugation
  : \forall {k : \Nat} {A : \Universe} {B : \Universe} {C : \Universe} {F : \Universe}
      {G : \Universe} {S : Transposition 1%n (Nat.Successor k) (A -> F) (B -> G)}
      (f : A -> C -> F),
      \tau_{1, Nat.Successor (Nat.Successor k)} f
      = \swap (\tau_{1, Nat.Successor k} \compose \swap f).
Proof.
  intros k A B C F G S f.
  quod idem est.
Qed.

(* Transposition.Law.symmetry *)
Theorem symmetry
  : \forall {k : \Nat} {F : \Universe} {G : \Universe} {S : Transposition 1%n (Nat.Successor k) F G}
      (f : F),
      \tau_{Nat.Successor k, 1} f = \tau_{1, Nat.Successor k} f.
Proof.
  intros k F G S f.
  quod idem est.
Qed.

(* Transposition.Law.recurrence *)
Theorem recurrence
  : \forall {i : \Nat} {j : \Nat} {A : \Universe} {F : \Universe} {G : \Universe}
      {S : Transposition i j F G} (f : A -> F),
      \tau_{Nat.Successor i, Nat.Successor j} f = \tau_{i, j} \compose f.
Proof.
  intros i j A F G S f.
  quod idem est.
Qed.

End Law. (* Transposition.Law *)

End Transposition. (* Transposition *)

#[export]
Abbreviation Transposition := Transposition.T.

#[export]
Existing Instance Transposition.Instance.identity.one.
#[export]
Existing Instance Transposition.Instance.identity.successor.
#[export]
Existing Instance Transposition.Instance.adjacency.
#[export]
Existing Instance Transposition.Instance.conjugation.
#[export]
Existing Instance Transposition.Instance.symmetry.
#[export]
Existing Instance Transposition.Instance.recurrence.

Export (notations) Transposition.
