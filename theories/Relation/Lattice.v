(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Absorptive.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Export Relation.Order.

Module Lattice. (* Lattice *)

(* A preorder [le] in which [meet a b] is the greatest lower bound and
 * [join a b] the least upper bound of [a] and [b].
 *)
(* Lattice.T *)
Class T {A : \Universe} (le : A -> A -> \Prop) (meet : A -> A -> A) (join : A -> A -> A) : \Prop :=
  { pre_order
    :: Order.Pre le
  ; infimum
    : \forall (a : A) (b : A) (c : A), le c (meet a b) \Biconditional (le c a \Conjunction le c b)
  ; supremum
    : \forall (a : A) (b : A) (c : A),
      le (join a b) c \Biconditional (le a c \Conjunction le b c) }.

#[global]
Hint Mode T ! - - - : typeclass_instances.

#[export]
Abbreviation Lattice := T.

Module Proposition. (* Lattice.Proposition *)

(* The order [le] of the lattice found for [A]. *)
(* Lattice.Proposition.Below *)
(* [\forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> A -> A -> \Prop]
 *)
Definition Below :=
  \fun {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (a : A) (b : A) .
    le a b.

(* [a] is below [b], and [b] is not below [a]. *)
(* Lattice.Proposition.StrictlyBelow *)
(* [\forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> A -> A -> \Prop]
 *)
Definition StrictlyBelow :=
  \fun {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (a : A) (b : A) .
    Proposition.Below a b \Conjunction (\neg (Proposition.Below b a)).

(* [a] and [b] are each below the other. *)
(* Lattice.Proposition.Equivalent *)
(* [\forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> A -> A -> \Prop]
 *)
Definition Equivalent :=
  \fun {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (a : A) (b : A) .
    Proposition.Below a b \Conjunction Proposition.Below b a.

(* [m] is a greatest lower bound of the set [S]: a value is below [m] exactly when it is
 * below every member of [S].
 *)
(* Lattice.Proposition.Infimum *)
(* [\forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> (A -> \Prop) -> A -> \Prop]
 *)
Definition Infimum :=
  \fun {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (S : A -> \Prop) (m : A) .
    \forall (c : A), Proposition.Below c m \Biconditional (\forall (a : A), S a -> Proposition.Below c a).

(* [m] is a least upper bound of the set [S]: [m] is below a value exactly when every
 * member of [S] is.
 *)
(* Lattice.Proposition.Supremum *)
(* [\forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> (A -> \Prop) -> A -> \Prop]
 *)
Definition Supremum :=
  \fun {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (S : A -> \Prop) (m : A) .
    \forall (c : A), Proposition.Below m c \Biconditional (\forall (a : A), S a -> Proposition.Below a c).

(* [f] keeps the order. *)
(* Lattice.Proposition.Monotone *)
(* [\forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> (A -> A) -> \Prop]
 *)
Definition Monotone :=
  \fun {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (f : A -> A) .
    \forall (a : A) (b : A), Proposition.Below a b -> Proposition.Below (f a) (f b).

(* [f] sends [x] to a value equivalent to [x]. *)
(* Lattice.Proposition.Fixed *)
(* [\forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> (A -> A) -> A -> \Prop]
 *)
Definition Fixed :=
  \fun {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (f : A -> A) (x : A) .
    Proposition.Equivalent (f x) x.

End Proposition. (* Lattice.Proposition *)

#[global]
Notation "a [= b" := (Proposition.Below a b) (only parsing)
  : principia_lattice_scope.
#[global]
Notation "( [= )" := Proposition.Below (only parsing)
  : principia_lattice_scope.

#[local]
Open Scope principia_lattice_scope.

#[global]
Notation "a [[ b" := (Proposition.StrictlyBelow a b) (only parsing)
  : principia_lattice_scope.
#[global]
Notation "( [[ )" := Proposition.StrictlyBelow (only parsing)
  : principia_lattice_scope.

(* A step of a chain of [euclid] that opens with [ [= ] or [ [[ ]: the first step
 * of the chain, and a step after another.
 *)
#[global]
Notation "x [= y 'per' t" := (EUCLID.Start x (EUCLID.Related Proposition.Below) y t)
  (only parsing).
#[global]
Notation "x [[ y 'per' t" := (EUCLID.Start x (EUCLID.Related Proposition.StrictlyBelow) y t)
  (only parsing).
#[global]
Notation "r [= b 'per' t" := (EUCLID.Step r (EUCLID.Related Proposition.Below) b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 69, t custom euclid_tail at level 100, only parsing).
#[global]
Notation "r [[ b 'per' t" := (EUCLID.Step r (EUCLID.Related Proposition.StrictlyBelow) b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 69, t custom euclid_tail at level 100, only parsing).

Module Law. (* Lattice.Law *)

Module equivalence. (* Lattice.Law.equivalence *)

(* Lattice.Law.equivalence.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A),
      Proposition.Equivalent a a.
Proof.
  intros A le meet join L a.
  unfold Proposition.Equivalent in |- *.
  ipso ((Reflexive.reflexivity a) \conj (Reflexive.reflexivity a)).
Qed.

(* Lattice.Law.equivalence.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Proposition.Equivalent a b -> Proposition.Equivalent b a.
Proof.
  intros A le meet join L a b h.
  unfold Proposition.Equivalent in h |- *.
  match h with | ab ba end.
  conj ba, ab.
Qed.

(* Lattice.Law.equivalence.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      Proposition.Equivalent a b -> Proposition.Equivalent b c -> Proposition.Equivalent a c.
Proof.
  intros A le meet join L a b c h1 h2.
  unfold Proposition.Equivalent in h1, h2 |- *.
  match h1 with | ab ba end.
  match h2 with | bc cb end.
  ipso
    ((Transitive.transitivity a b c ab bc) \conj
      (Transitive.transitivity c b a cb ba)).
Qed.

(* Under a partial order, equivalent values are equal. *)
(* Lattice.Law.equivalence.antisymmetry *)
Theorem antisymmetry
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} {P : Order.Partial le} (a : A) (b : A),
      Proposition.Equivalent a b -> a = b.
Proof.
  intros A le meet join L P a b h.
  unfold Proposition.Equivalent in h.
  match h with | ab ba end.
  ipso (Antisymmetric.antisymmetry a b ab ba).
Qed.

End equivalence. (* Lattice.Law.equivalence *)

Module order. (* Lattice.Law.order *)

Module strict. (* Lattice.Law.order.strict *)

(* Lattice.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      a [[ b -> b [[ c -> a [[ c.
Proof.
  intros A le meet join L a b c h k.
  unfold Proposition.StrictlyBelow in h, k |- *.
  match h with | ab nba end.
  match k with | bc _ end.
  divide et impera.
  - ipso (Transitive.transitivity a b c ab bc).
  - intro ca.
    ex (nba (Transitive.transitivity b c a bc ca)) quodlibet.
Qed.

Module left. (* Lattice.Law.order.strict.left *)

(* The order in the left premise is absorbed: [a [= b] and [b [[ c] give
 * [a [[ c].
 *)
(* Lattice.Law.order.strict.left.absorption *)
Theorem absorption
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} {a : A} {b : A} {c : A},
      a [= b -> b [[ c -> a [[ c.
Proof.
  intros A le meet join L a b c ab k.
  unfold Proposition.StrictlyBelow in k |- *.
  match k with | bc ncb end.
  divide et impera.
  - ipso (Transitive.transitivity a b c ab bc).
  - intro ca.
    ex (ncb (Transitive.transitivity c a b ca ab)) quodlibet.
Qed.

End left. (* Lattice.Law.order.strict.left *)

Module right. (* Lattice.Law.order.strict.right *)

(* The order in the right premise is absorbed: [a [[ b] and [b [= c] give
 * [a [[ c].
 *)
(* Lattice.Law.order.strict.right.absorption *)
Theorem absorption
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} {a : A} {b : A} {c : A},
      a [[ b -> b [= c -> a [[ c.
Proof.
  intros A le meet join L a b c h bc.
  unfold Proposition.StrictlyBelow in h |- *.
  match h with | ab nba end.
  divide et impera.
  - ipso (Transitive.transitivity a b c ab bc).
  - intro ca.
    ex (nba (Transitive.transitivity b c a bc ca)) quodlibet.
Qed.

End right. (* Lattice.Law.order.strict.right *)

End strict. (* Lattice.Law.order.strict *)

End order. (* Lattice.Law.order *)

Module meeting. (* Lattice.Law.meeting *)

Module left. (* Lattice.Law.meeting.left *)

(* Lattice.Law.meeting.left.intensivity *)
Theorem intensivity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      meet a b [= a.
Proof.
  intros A le meet join L a b.
  let proof bounds
    := modus aequans (Lattice.infimum a b (meet a b)), (Reflexive.reflexivity (meet a b)).
  match bounds with | below_a _ end.
  ipso below_a.
Qed.

End left. (* Lattice.Law.meeting.left *)

Module right. (* Lattice.Law.meeting.right *)

(* Lattice.Law.meeting.right.intensivity *)
Theorem intensivity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      meet a b [= b.
Proof.
  intros A le meet join L a b.
  let proof bounds
    := modus aequans (Lattice.infimum a b (meet a b)), (Reflexive.reflexivity (meet a b)).
  match bounds with | _ below_b end.
  ipso below_b.
Qed.

End right. (* Lattice.Law.meeting.right *)

(* Lattice.Law.meeting.universality *)
Theorem universality
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      c [= a -> c [= b -> c [= meet a b.
Proof.
  intros A le meet join L a b c ca cb.
  ipso (modus aequans (Lattice.infimum a b c), (ca \conj cb)).
Qed.

(* Lattice.Law.meeting.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Proposition.Equivalent (meet a b) (meet b a).
Proof.
  intros A le meet join L a b.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - ipso
      (meeting.universality b a (meet a b)
        (meeting.right.intensivity a b) (meeting.left.intensivity a b)).
  - ipso
      (meeting.universality a b (meet b a)
        (meeting.right.intensivity b a) (meeting.left.intensivity b a)).
Qed.

(* Lattice.Law.meeting.associativity *)
Theorem associativity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      Proposition.Equivalent (meet (meet a b) c) (meet a (meet b c)).
Proof.
  intros A le meet join L a b c.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - let proof below_a
      : meet (meet a b) c [= a
      := euclid meet (meet a b) c
        [= meet a b   per meeting.left.intensivity (meet a b) c
        [= a            per meeting.left.intensivity a b.
    let proof below_b
      : meet (meet a b) c [= b
      := euclid meet (meet a b) c
        [= meet a b   per meeting.left.intensivity (meet a b) c
        [= b            per meeting.right.intensivity a b.
    let proof below_c := meeting.right.intensivity (meet a b) c.
    ipso
      (meeting.universality a (meet b c) (meet (meet a b) c)
        below_a (meeting.universality b c (meet (meet a b) c) below_b below_c)).
  - let proof below_a := meeting.left.intensivity a (meet b c).
    let proof below_b
      : meet a (meet b c) [= b
      := euclid meet a (meet b c)
        [= meet b c   per meeting.right.intensivity a (meet b c)
        [= b            per meeting.left.intensivity b c.
    let proof below_c
      : meet a (meet b c) [= c
      := euclid meet a (meet b c)
        [= meet b c   per meeting.right.intensivity a (meet b c)
        [= c            per meeting.right.intensivity b c.
    ipso
      (meeting.universality (meet a b) c (meet a (meet b c))
        (meeting.universality a b (meet a (meet b c)) below_a below_b) below_c).
Qed.

(* Lattice.Law.meeting.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A),
      Proposition.Equivalent (meet a a) a.
Proof.
  intros A le meet join L a.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - ipso (meeting.left.intensivity a a).
  - ipso (meeting.universality a a a (Reflexive.reflexivity a) (Reflexive.reflexivity a)).
Qed.

(* Lattice.Law.meeting.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (a' : A) (b : A) (b' : A),
      a [= a' -> b [= b' -> meet a b [= meet a' b'.
Proof.
  intros A le meet join L a a' b b' ha hb.
  let proof below_a
    : meet a b [= a'
    := euclid meet a b
      [= a    per meeting.left.intensivity a b
      [= a'   per ha.
  let proof below_b
    : meet a b [= b'
    := euclid meet a b
      [= b    per meeting.right.intensivity a b
      [= b'   per hb.
  ipso (meeting.universality a' b' (meet a b) below_a below_b).
Qed.

(* Lattice.Law.meeting.absorption *)
Theorem absorption
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Proposition.Equivalent (meet a (join a b)) a.
Proof.
  intros A le meet join L a b.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - ipso (meeting.left.intensivity a (join a b)).
  - let proof bounds
      := modus aequans (Lattice.supremum a b (join a b)),
        (Reflexive.reflexivity (join a b)).
    match bounds with | above_a _ end.
    ipso (meeting.universality a (join a b) a (Reflexive.reflexivity a) above_a).
Qed.

End meeting. (* Lattice.Law.meeting *)

(* The dual of a lattice is a lattice: the order turned round, with [join]
 * for the meet and [meet] for the join. A law of [meeting] at the dual is a
 * law of [joining].
 *)
(* Lattice.Law.duality *)
Theorem duality
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
      Lattice le meet join -> Lattice (\swap le) join meet.
Proof.
  intros A le meet join L.
  ipso
    {| Lattice.pre_order :=
        {| Order.Pre.reflexivity :=
            {| Reflexive.reflexivity := \fun (a : A) . Reflexive.reflexivity (R := le) a |}
         ; Order.Pre.transitivity :=
            {| Transitive.transitivity :=
                \fun (a : A) (b : A) (c : A) .
                  \swap (Transitive.transitivity (R := le) c b a) |} |}
     ; Lattice.infimum := \fun (a : A) (b : A) (c : A) . Lattice.supremum (T := L) a b c
     ; Lattice.supremum := \fun (a : A) (b : A) (c : A) . Lattice.infimum (T := L) a b c |}.
Qed.

Module joining. (* Lattice.Law.joining *)

Module left. (* Lattice.Law.joining.left *)

(* Lattice.Law.joining.left.extensivity *)
Theorem extensivity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      a [= join a b.
Proof.
  intros A le meet join L a b.
  ipso (meeting.left.intensivity (L := duality L) a b).
Qed.

End left. (* Lattice.Law.joining.left *)

Module right. (* Lattice.Law.joining.right *)

(* Lattice.Law.joining.right.extensivity *)
Theorem extensivity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      b [= join a b.
Proof.
  intros A le meet join L a b.
  ipso (meeting.right.intensivity (L := duality L) a b).
Qed.

End right. (* Lattice.Law.joining.right *)

(* Lattice.Law.joining.universality *)
Theorem universality
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      a [= c -> b [= c -> join a b [= c.
Proof.
  intros A le meet join L a b c ac bc.
  ipso (meeting.universality (L := duality L) a b c ac bc).
Qed.

(* Lattice.Law.joining.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Proposition.Equivalent (join a b) (join b a).
Proof.
  intros A le meet join L a b.
  ipso (meeting.commutativity (L := duality L) b a).
Qed.

(* [Proposition.Equivalent] at the dual is the same two bounds the other way round, so
 * [equivalence.symmetry] turns it.
 *)
(* Lattice.Law.joining.associativity *)
Theorem associativity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      Proposition.Equivalent (join (join a b) c) (join a (join b c)).
Proof.
  intros A le meet join L a b c.
  ipso
    (equivalence.symmetry (join a (join b c)) (join (join a b) c)
      (meeting.associativity (L := duality L) a b c)).
Qed.

(* Lattice.Law.joining.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A),
      Proposition.Equivalent (join a a) a.
Proof.
  intros A le meet join L a.
  ipso
    (equivalence.symmetry a (join a a) (meeting.idempotence (L := duality L) a)).
Qed.

(* Lattice.Law.joining.monotonicity *)
Theorem monotonicity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (a' : A) (b : A) (b' : A),
      a [= a' -> b [= b' -> join a b [= join a' b'.
Proof.
  intros A le meet join L a a' b b' ha hb.
  ipso (meeting.monotonicity (L := duality L) a' a b' b ha hb).
Qed.

(* Lattice.Law.joining.absorption *)
Theorem absorption
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Proposition.Equivalent (join a (meet a b)) a.
Proof.
  intros A le meet join L a b.
  ipso
    (equivalence.symmetry a (join a (meet a b))
      (meeting.absorption (L := duality L) a b)).
Qed.

End joining. (* Lattice.Law.joining *)

End Law. (* Lattice.Law *)

Module Bounded. (* Lattice.Bounded *)

Module Below. (* Lattice.Bounded.Below *)

(* A lattice in which [bottom] is below every value. *)
(* Lattice.Bounded.Below.T *)
Class T {A : \Universe} (le : A -> A -> \Prop) (meet : A -> A -> A) (join : A -> A -> A)
  (bottom : A) : \Prop :=
  { lattice
    :: Lattice le meet join
  ; bottom
    : \forall (a : A), le bottom a }.

#[global]
Hint Mode T ! - - - - : typeclass_instances.

#[export]
Abbreviation Below := T.

Module Law. (* Lattice.Bounded.Below.Law *)

Module meeting. (* Lattice.Bounded.Below.Law.meeting *)

Module right. (* Lattice.Bounded.Below.Law.meeting.right *)

(* Lattice.Bounded.Below.Law.meeting.right.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {bottom : A} {B : Below le meet join bottom} (a : A),
      Proposition.Equivalent (meet a bottom) bottom.
Proof.
  intros A le meet join bottom B a.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - ipso (Lattice.Law.meeting.right.intensivity a &bottom).
  - ipso
      (Lattice.Law.meeting.universality a &bottom &bottom
        (Lattice.Bounded.Below.bottom a) (Reflexive.reflexivity &bottom)).
Qed.

End right. (* Lattice.Bounded.Below.Law.meeting.right *)

End meeting. (* Lattice.Bounded.Below.Law.meeting *)

Module joining. (* Lattice.Bounded.Below.Law.joining *)

Module right. (* Lattice.Bounded.Below.Law.joining.right *)

(* Lattice.Bounded.Below.Law.joining.right.identity *)
Theorem identity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {bottom : A} {B : Below le meet join bottom} (a : A),
      Proposition.Equivalent (join a bottom) a.
Proof.
  intros A le meet join bottom B a.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - ipso
      (Lattice.Law.joining.universality a &bottom a
        (Reflexive.reflexivity a) (Lattice.Bounded.Below.bottom a)).
  - ipso (Lattice.Law.joining.left.extensivity a &bottom).
Qed.

End right. (* Lattice.Bounded.Below.Law.joining.right *)

End joining. (* Lattice.Bounded.Below.Law.joining *)

End Law. (* Lattice.Bounded.Below.Law *)

End Below. (* Lattice.Bounded.Below *)

#[export]
Abbreviation Below := Below.T.

Module Above. (* Lattice.Bounded.Above *)

(* A lattice in which every value is below [top]. *)
(* Lattice.Bounded.Above.T *)
Class T {A : \Universe} (le : A -> A -> \Prop) (meet : A -> A -> A) (join : A -> A -> A)
  (top : A) : \Prop :=
  { lattice
    :: Lattice le meet join
  ; top
    : \forall (a : A), le a top }.

#[global]
Hint Mode T ! - - - - : typeclass_instances.

#[export]
Abbreviation Above := T.

Module Law. (* Lattice.Bounded.Above.Law *)

Module meeting. (* Lattice.Bounded.Above.Law.meeting *)

Module right. (* Lattice.Bounded.Above.Law.meeting.right *)

(* Lattice.Bounded.Above.Law.meeting.right.identity *)
Theorem identity
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {top : A} {B : Above le meet join top} (a : A),
      Proposition.Equivalent (meet a top) a.
Proof.
  intros A le meet join top B a.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - ipso (Lattice.Law.meeting.left.intensivity a &top).
  - ipso
      (Lattice.Law.meeting.universality a &top a
        (Reflexive.reflexivity a) (Lattice.Bounded.Above.top a)).
Qed.

End right. (* Lattice.Bounded.Above.Law.meeting.right *)

End meeting. (* Lattice.Bounded.Above.Law.meeting *)

Module joining. (* Lattice.Bounded.Above.Law.joining *)

Module right. (* Lattice.Bounded.Above.Law.joining.right *)

(* Lattice.Bounded.Above.Law.joining.right.annihilation *)
Theorem annihilation
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {top : A} {B : Above le meet join top} (a : A),
      Proposition.Equivalent (join a top) top.
Proof.
  intros A le meet join top B a.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - ipso
      (Lattice.Law.joining.universality a &top &top
        (Lattice.Bounded.Above.top a) (Reflexive.reflexivity &top)).
  - ipso (Lattice.Law.joining.right.extensivity a &top).
Qed.

End right. (* Lattice.Bounded.Above.Law.joining.right *)

End joining. (* Lattice.Bounded.Above.Law.joining *)

End Law. (* Lattice.Bounded.Above.Law *)

End Above. (* Lattice.Bounded.Above *)

#[export]
Abbreviation Above := Above.T.

(* A lattice with both a least value [bottom] and a greatest value [top]. *)
(* Lattice.Bounded.T *)
Class T {A : \Universe} (le : A -> A -> \Prop) (meet : A -> A -> A) (join : A -> A -> A)
  (bottom : A) (top : A) : \Prop :=
  { bounded_below_lattice
    :: Lattice.Bounded.Below le meet join bottom
  ; bounded_above_lattice
    :: Lattice.Bounded.Above le meet join top }.

#[global]
Hint Mode T ! - - - - - : typeclass_instances.

#[export]
Abbreviation Bounded := T.

End Bounded. (* Lattice.Bounded *)

#[export]
Abbreviation Bounded := Bounded.T.

Module Distributive. (* Lattice.Distributive *)

(* A lattice in which [meet] distributes over [join]. *)
(* Lattice.Distributive.T *)
Class T {A : \Universe} (le : A -> A -> \Prop) (meet : A -> A -> A) (join : A -> A -> A) : \Prop :=
  { lattice
    :: Lattice le meet join
  ; distributivity
    : \forall (a : A) (b : A) (c : A),
      Proposition.Equivalent (meet a (join b c)) (join (meet a b) (meet a c)) }.

#[global]
Hint Mode T ! - - - : typeclass_instances.

#[export]
Abbreviation Distributive := T.

Module Law. (* Lattice.Distributive.Law *)

Module meeting. (* Lattice.Distributive.Law.meeting *)

Module left. (* Lattice.Distributive.Law.meeting.left *)

Module distributivity. (* Lattice.Distributive.Law.meeting.left.distributivity *)

Module over. (* Lattice.Distributive.Law.meeting.left.distributivity.over *)

(* Lattice.Distributive.Law.meeting.left.distributivity.over.joining *)
Theorem joining
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {D : Distributive le meet join} (a : A) (b : A) (c : A),
      Proposition.Equivalent (meet a (join b c)) (join (meet a b) (meet a c)).
Proof.
  intros A le meet join D a b c.
  ipso (Lattice.Distributive.distributivity a b c).
Qed.

End over. (* Lattice.Distributive.Law.meeting.left.distributivity.over *)

End distributivity. (* Lattice.Distributive.Law.meeting.left.distributivity *)

End left. (* Lattice.Distributive.Law.meeting.left *)

End meeting. (* Lattice.Distributive.Law.meeting *)

Module joining. (* Lattice.Distributive.Law.joining *)

Module left. (* Lattice.Distributive.Law.joining.left *)

Module distributivity. (* Lattice.Distributive.Law.joining.left.distributivity *)

Module over. (* Lattice.Distributive.Law.joining.left.distributivity.over *)

(* [join a (meet b c)] is below the right side in every lattice. The way back
 * distributes [meet (join a b)] over [join a c], then [meet c] over [join a b].
 *)
(* Lattice.Distributive.Law.joining.left.distributivity.over.meeting *)
Theorem meeting
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {D : Distributive le meet join} (a : A) (b : A) (c : A),
      Proposition.Equivalent (join a (meet b c)) (meet (join a b) (join a c)).
Proof.
  intros A le meet join D a b c.
  unfold Proposition.Equivalent in |- *.
  divide et impera.
  - ipso
      (Lattice.Law.joining.universality a (meet b c) (meet (join a b) (join a c))
        (Lattice.Law.meeting.universality (join a b) (join a c) a
          (Lattice.Law.joining.left.extensivity a b) (Lattice.Law.joining.left.extensivity a c))
        (Lattice.Law.meeting.monotonicity b (join a b) c (join a c)
          (Lattice.Law.joining.right.extensivity a b)
            (Lattice.Law.joining.right.extensivity a c))).
  - let proof outer
      := meeting.left.distributivity.over.joining (join a b) a c.
    unfold Proposition.Equivalent in outer.
    match outer with | outer_below _ end.
    let proof inner := meeting.left.distributivity.over.joining c a b.
    unfold Proposition.Equivalent in inner.
    match inner with | inner_below _ end.
    let proof term_a
      : meet (join a b) a [= join a (meet b c)
      := euclid meet (join a b) a
        [= a                       per Lattice.Law.meeting.right.intensivity (join a b) a
        [= join a (meet b c)   per Lattice.Law.joining.left.extensivity a (meet b c).
    let proof swap
      : meet (join a b) c [= meet c (join a b)
      := Lattice.Law.meeting.universality c (join a b) (meet (join a b) c)
        (Lattice.Law.meeting.right.intensivity (join a b) c)
        (Lattice.Law.meeting.left.intensivity (join a b) c).
    let proof narrow
      : join (meet c a) (meet c b) [= join a (meet b c)
      := Lattice.Law.joining.monotonicity (meet c a) a (meet c b) (meet b c)
        (Lattice.Law.meeting.right.intensivity c a)
        (Lattice.Law.meeting.universality b c (meet c b)
          (Lattice.Law.meeting.right.intensivity c b)
            (Lattice.Law.meeting.left.intensivity c b)).
    let proof term_c
      : meet (join a b) c [= join a (meet b c)
      := euclid meet (join a b) c
        [= meet c (join a b)              per swap
        [= join (meet c a) (meet c b)   per inner_below
        [= join a (meet b c)              per narrow.
    euclid meet (join a b) (join a c)
      [= join (meet (join a b) a) (meet (join a b) c)   per outer_below
      [= join a (meet b c)
          per Lattice.Law.joining.universality (meet (join a b) a) (meet (join a b) c)
                (join a (meet b c)) term_a term_c.
Qed.

End over. (* Lattice.Distributive.Law.joining.left.distributivity.over *)

End distributivity. (* Lattice.Distributive.Law.joining.left.distributivity *)

End left. (* Lattice.Distributive.Law.joining.left *)

End joining. (* Lattice.Distributive.Law.joining *)

End Law. (* Lattice.Distributive.Law *)

End Distributive. (* Lattice.Distributive *)

#[export]
Abbreviation Distributive := Distributive.T.

Module Complete. (* Lattice.Complete *)

(* A lattice in which every set has an infimum and a supremum. *)
(* Lattice.Complete.T *)
Class T {A : \Universe} (le : A -> A -> \Prop) (meet : A -> A -> A) (join : A -> A -> A) : \Prop :=
  { lattice
    :: Lattice le meet join
  ; infimum
    : \forall (S : A -> \Prop), \forsome (m : A), Proposition.Infimum S m
  ; supremum
    : \forall (S : A -> \Prop), \forsome (m : A), Proposition.Supremum S m }.

#[global]
Hint Mode T ! - - - : typeclass_instances.

#[export]
Abbreviation Complete := T.

Module Law. (* Lattice.Complete.Law *)

(* The dual of a complete lattice is complete: an infimum at the dual is a
 * supremum, and a supremum an infimum.
 *)
(* Lattice.Complete.Law.duality *)
Theorem duality
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A},
      Complete le meet join -> Complete (\swap le) join meet.
Proof.
  intros A le meet join C.
  ipso
    {| Lattice.Complete.lattice := Lattice.Law.duality (Lattice.Complete.lattice (T := C))
     ; Lattice.Complete.infimum :=
        \fun (S : A -> \Prop) . Lattice.Complete.supremum (T := C) S
     ; Lattice.Complete.supremum :=
        \fun (S : A -> \Prop) . Lattice.Complete.infimum (T := C) S |}.
Qed.

Module Knaster. (* Lattice.Complete.Law.Knaster *)

Module Tarski. (* Lattice.Complete.Law.Knaster.Tarski *)

(* The Knaster-Tarski fixed-point theorem: a monotone [f] has a least fixed point, an
 * infimum of the values [a] with [f a [= a].
 *)
(* Lattice.Complete.Law.Knaster.Tarski.minimum *)
Theorem minimum
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {C : Complete le meet join} (f : A -> A),
      Proposition.Monotone f
      -> \forsome (x : A),
          Proposition.Fixed f x \Conjunction (\forall (y : A), Proposition.Fixed f y -> x [= y).
Proof.
  intros A le meet join C f monotone.
  match (Lattice.Complete.infimum (\fun (a : A) . f a [= a)) with | m h end.
  unfold Proposition.Infimum in h.
  lemma lower : \forall (a : A), f a [= a -> m [= a.
  {
    ipso (modus aequans (h m), (Reflexive.reflexivity m)).
  }
  lemma descent : f m [= m.
  {
    lemma bound : \forall (a : A), f a [= a -> f m [= a.
    {
      intros a below.
      euclid f m
        [= f a   per monotone m a (lower a below)
        [= a      per below.
    }
    ipso (modus aequans (h (f m)), bound).
  }
  lemma ascent : m [= f m.
  {
    ipso (lower (f m) (monotone (f m) m descent)).
  }
  exists m.
  divide et impera.
  - unfold Proposition.Fixed, Proposition.Equivalent in |- *.
    conj descent, ascent.
  - intros y fixed.
    unfold Proposition.Fixed, Proposition.Equivalent in fixed.
    match fixed with | below _ end.
    ipso (lower y below).
Qed.

(* The Knaster-Tarski fixed-point theorem, dually: a monotone [f] has a greatest fixed
 * point, a supremum of the values [a] with [a [= f a].
 *)
(* Lattice.Complete.Law.Knaster.Tarski.maximum *)
Theorem maximum
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {C : Complete le meet join} (f : A -> A),
      Proposition.Monotone f
      -> \forsome (x : A),
          Proposition.Fixed f x \Conjunction (\forall (y : A), Proposition.Fixed f y -> y [= x).
Proof.
  intros A le meet join C f monotone.
  lemma dual
    : Proposition.Monotone (L := Lattice.Law.duality (Lattice.Complete.lattice (T := C))) f.
  {
    unfold Proposition.Monotone, Proposition.Below in |- *.
    intros a b h.
    ipso (monotone b a h).
  }
  match
    (Knaster.Tarski.minimum (C := duality C) f dual)
    with | x h end.
  match h with | fixed least end.
  exists x.
  divide et impera.
  - ipso (Lattice.Law.equivalence.symmetry x (f x) fixed).
  - intros y fy.
    ipso (least y (Lattice.Law.equivalence.symmetry (f y) y fy)).
Qed.

End Tarski. (* Lattice.Complete.Law.Knaster.Tarski *)

End Knaster. (* Lattice.Complete.Law.Knaster *)

End Law. (* Lattice.Complete.Law *)

End Complete. (* Lattice.Complete *)

#[export]
Abbreviation Complete := Complete.T.

End Lattice. (* Lattice *)

#[export]
Abbreviation Lattice := Lattice.T.

Export (notations) Lattice.

#[export]
Existing Instance Lattice.pre_order.
#[export]
Existing Instance Lattice.Bounded.Below.lattice.
#[export]
Existing Instance Lattice.Bounded.Above.lattice.
#[export]
Existing Instance Lattice.Bounded.bounded_below_lattice.
#[export]
Existing Instance Lattice.Bounded.bounded_above_lattice.
#[export]
Existing Instance Lattice.Distributive.lattice.
#[export]
Existing Instance Lattice.Complete.lattice.

#[export]
Instance Lattice_strictly_below_transitive
  : \forall {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join},
      Transitive (@Lattice.Proposition.StrictlyBelow A le meet join L) :=
  \fun {A : \Universe} {le : A -> A -> \Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} .
    ({| Transitive.transitivity := Lattice.Law.order.strict.transitivity |}).

(* The laws by which [euclid] joins a step of [ [= ] with a step of [ [[ ]. *)
#[global]
Ltac2 Set EUCLID.joins as known := fun () =>
  (fun (p : constr) (q : constr) => constr:(Lattice.Law.order.strict.left.absorption $p $q))
  :: (fun (p : constr) (q : constr) => constr:(Lattice.Law.order.strict.right.absorption $p $q))
  :: known ().

(* Over a partial order, [meet] and [join] are associative, commutative and idempotent,
 * and each absorbs the other.
 *)
Section Operations.

Context
  {A : \Universe}
  {le : A -> A -> \Prop}
  {meet : A -> A -> A}
  {join : A -> A -> A}
  {L : Lattice le meet join}
  {P : Order.Partial le}.

#[export]
Instance Lattice_meet_semi_group
  : Semi.Group meet :=
  {| Semi.Group.associativity :=
      {| Associative.associativity :=
          \fun (a : A) (b : A) (c : A) .
            Lattice.Law.equivalence.antisymmetry (meet (meet a b) c) (meet a (meet b c))
              (Lattice.Law.meeting.associativity a b c) |} |}.

#[export]
Instance Lattice_meet_commutative
  : Commutative meet :=
  {| Commutative.commutativity :=
      \fun (a : A) (b : A) .
        Lattice.Law.equivalence.antisymmetry (meet a b) (meet b a)
          (Lattice.Law.meeting.commutativity a b) |}.

#[export]
Instance Lattice_meet_idempotent
  : Idempotent meet :=
  {| Idempotent.idempotence :=
      \fun (a : A) .
        Lattice.Law.equivalence.antisymmetry (meet a a) a (Lattice.Law.meeting.idempotence a) |}.

#[export]
Instance Lattice_join_semi_group
  : Semi.Group join :=
  {| Semi.Group.associativity :=
      {| Associative.associativity :=
          \fun (a : A) (b : A) (c : A) .
            Lattice.Law.equivalence.antisymmetry (join (join a b) c) (join a (join b c))
              (Lattice.Law.joining.associativity a b c) |} |}.

#[export]
Instance Lattice_join_commutative
  : Commutative join :=
  {| Commutative.commutativity :=
      \fun (a : A) (b : A) .
        Lattice.Law.equivalence.antisymmetry (join a b) (join b a)
          (Lattice.Law.joining.commutativity a b) |}.

#[export]
Instance Lattice_join_idempotent
  : Idempotent join :=
  {| Idempotent.idempotence :=
      \fun (a : A) .
        Lattice.Law.equivalence.antisymmetry (join a a) a (Lattice.Law.joining.idempotence a) |}.

#[export]
Instance Lattice_meet_join_absorptive
  : Absorptive meet join :=
  {| Absorptive.absorptivity :=
      \fun (a : A) (b : A) .
        (Lattice.Law.equivalence.antisymmetry (meet a (join a b)) a
             (Lattice.Law.meeting.absorption a b)) \conj
          (Lattice.Law.equivalence.antisymmetry (join a (meet a b)) a
             (Lattice.Law.joining.absorption a b)) |}.

End Operations.
