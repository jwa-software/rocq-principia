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

(* The first argument and itself: nothing moves. *)
#[export]
Instance Nat_One_identity_transposition
  : \forall {A : \Universe} {F : \Universe}, Transposition 1%n 1%n (A -> F) (A -> F) :=
  \fun (A : \Universe) (F : \Universe) . ({| transpose := (\identity) |}).

#[export]
Instance Nat_One_transposition
  : \forall {A : \Universe} {B : \Universe} {R : \Universe},
      Transposition 1%n 2%n (A -> B -> R) (B -> A -> R) :=
  \fun (A : \Universe) (B : \Universe) (R : \Universe) . ({| transpose := (\swap) |}).

(* The first argument and one past the second: the second moves to the front,
 * the two are exchanged behind it, and it moves back.
 *)
#[export]
Instance Nat_One_successor_transposition
  : \forall {k : \Nat} {A : \Universe} {B : \Universe} {C : \Universe} {F : \Universe}
      {G : \Universe},
      Transposition 1%n (Nat.Successor k) (A -> F) (B -> G)
      -> Transposition 1%n (Nat.Successor (Nat.Successor k)) (A -> C -> F) (B -> C -> G) :=
  \fun (k : \Nat) (A : \Universe) (B : \Universe) (C : \Universe) (F : \Universe) (G : \Universe)
      (S : Transposition 1%n (Nat.Successor k) (A -> F) (B -> G)) .
    ({| transpose := \fun (f : A -> C -> F) . \swap (\tau_{1, Nat.Successor k} \compose \swap f) |}).

(* The same two arguments, the later one named first. *)
#[export]
Instance Transposition_converse
  : \forall {k : \Nat} {F : \Universe} {G : \Universe},
      Transposition 1%n (Nat.Successor k) F G -> Transposition (Nat.Successor k) 1%n F G :=
  \fun (k : \Nat) (F : \Universe) (G : \Universe) (S : Transposition 1%n (Nat.Successor k) F G) .
    ({| transpose := \tau_{1, Nat.Successor k} |}).

(* Two arguments after the first, which stays in its place. *)
#[export]
Instance Nat_Successor_transposition
  : \forall {i : \Nat} {j : \Nat} {A : \Universe} {F : \Universe} {G : \Universe},
      Transposition i j F G
      -> Transposition (Nat.Successor i) (Nat.Successor j) (A -> F) (A -> G) :=
  \fun (i : \Nat) (j : \Nat) (A : \Universe) (F : \Universe) (G : \Universe)
      (S : Transposition i j F G) .
    ({| transpose := ((\compose) \tau_{i, j}) |}).

(* A later argument and itself: nothing moves either. That [f] has the argument
 * is known from its exchange with the first, and this instance is found before
 * the one above.
 *)
#[export]
Instance Nat_Successor_identity_transposition
  : \forall {k : \Nat} {F : \Universe} {G : \Universe},
      Transposition 1%n (Nat.Successor k) F G
      -> Transposition (Nat.Successor k) (Nat.Successor k) F F | 0 :=
  \fun (k : \Nat) (F : \Universe) (G : \Universe) (S : Transposition 1%n (Nat.Successor k) F G) .
    ({| transpose := (\identity) |}).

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

(* Transposition.Law.specification *)
Theorem specification
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B -> C),
      \tau_{1, 2} f = \swap f.
Proof.
  intros A B C f.
  quod idem est.
Qed.

(* Transposition.Law.symmetry *)
Theorem symmetry
  : \forall {k : \Nat} {F : \Universe} {G : \Universe} {S : Transposition 1%n (Nat.Successor k) F G}
      (f : F),
      \tau_{1, Nat.Successor k} f = \tau_{Nat.Successor k, 1} f.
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
Existing Instance Transposition.Nat_One_identity_transposition.
#[export]
Existing Instance Transposition.Nat_One_transposition.
#[export]
Existing Instance Transposition.Nat_One_successor_transposition.
#[export]
Existing Instance Transposition.Transposition_converse.
#[export]
Existing Instance Transposition.Nat_Successor_transposition.
#[export]
Existing Instance Transposition.Nat_Successor_identity_transposition | 0.

Export (notations) Transposition.
