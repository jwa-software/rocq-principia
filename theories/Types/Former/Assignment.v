(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.

#[local]
Unset Elimination Schemes.

Module Assignment. (* Assignment *)

(* An assignment gives the key [k] the value [v], written [k \assignment v]. *)
(* Assignment.T *)
Inductive T (K : \Universe) (V : \Universe) : \Universe :=
  | introduction : K -> V -> T K V.

#[global]
Arguments Assignment.introduction {K} {V} k v.

#[export]
Abbreviation Assignment := T.

#[global]
Notation "K \Assignment V" := (T K V)
  : principia_type_scope.
#[global]
Notation "( \Assignment )" := T (only parsing)
  : principia_type_scope.

#[global]
Notation "k \assignment v" := (Assignment.introduction k v)
  : principia_type_scope.
#[global]
Notation "( \assignment )" := Assignment.introduction (only parsing)
  : principia_type_scope.

(* Assignment.key *)
(* [\forall {K : \Universe} {V : \Universe}, K \Assignment V -> K] *)
Definition key := \fun {K : \Universe} {V : \Universe} (a : K \Assignment V) .
  match a with
  | Assignment.introduction k _ => k
  end.

(* Assignment.value *)
(* [\forall {K : \Universe} {V : \Universe}, K \Assignment V -> V] *)
Definition value := \fun {K : \Universe} {V : \Universe} (a : K \Assignment V) .
  match a with
  | Assignment.introduction _ v => v
  end.

(* The same key and the same value. *)
(* Assignment.equal_to *)
(* [\forall {K : \Universe} {V : \Universe} {CK : Comparable K} {CV : Comparable V},
 *    K \Assignment V -> K \Assignment V -> \Bool]
 *)
Definition equal_to := \fun {K : \Universe} {V : \Universe} {CK : Comparable K} {CV : Comparable V}
                        (a : K \Assignment V) (b : K \Assignment V) .
  (((key a) == (key b)) \and ((value a) == (value b))).

Module hash. (* Assignment.hash *)

(* [a] read into a hasher: its key, then its value. *)
(* Assignment.hash.absorb *)
(* [\forall {K : \Universe} {V : \Universe} {XK : Hash K} {XV : Hash V} {S : \Universe}
      {Code : \Universe},
 *    Hasher S Code -> K \Assignment V -> S -> S]
 *)
Definition absorb := \fun {K : \Universe} {V : \Universe} {XK : Hash K} {XV : Hash V}
                    {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (a : K \Assignment V) (s : S) .
  Hash.absorb (value a) (Hash.absorb (key a) s).

End hash. (* Assignment.hash *)

(* [select] and [store] of McCarthy's theory of arrays, on functions. Rocq
 * cannot prove two functions equal from their agreeing at every key, so the
 * laws that compare two functions compare them key by key.
 *)
Module McCarthy. (* Assignment.McCarthy *)

(* [select f k] reads [f] at [k]. *)
(* Assignment.McCarthy.select *)
(* [\forall {K : \Universe} {V : \Universe}, (K -> V) -> K -> V] *)
Definition select := \fun {K : \Universe} {V : \Universe} (f : K -> V) (k : K) . f k.

(* [ store f (k \assignment v) ] is [f] with [v] at [k]. *)
(* Assignment.McCarthy.store *)
(* [\forall {K : \Universe} {V : \Universe} {C : Comparable K},
 *    (K -> V) -> K \Assignment V -> K -> V]
 *)
Definition store := \fun {K : \Universe} {V : \Universe} {C : Comparable K}
                      (f : K -> V) (a : K \Assignment V) (j : K) .
  match (j == (key a)) with
  | true  => value a
  | false => f j
  end.

Module Law. (* Assignment.McCarthy.Law *)

(* Reading [k] after a store at [k] gives the value stored. *)
(* Assignment.McCarthy.Law.inverse *)
Theorem inverse
  : \forall {K : \Universe} {V : \Universe} {C : Comparable K} (f : K -> V) (k : K) (v : V),
      select (store f (k \assignment v)) k = v.
Proof.
  intros K V C f k v.
  unfold select, store, key, value in |- *.
  leibniz (modus aequans (Setoid.Decidable.reflection &k &k), (Identity.reflexivity &k)) in |- *.
  quod idem est.
Qed.

(* Storing at [k] leaves every other key as it was. *)
(* Assignment.McCarthy.Law.preservation *)
Theorem preservation
  : \forall {K : \Universe} {V : \Universe} {C : Comparable K} (f : K -> V) (k : K) (v : V) (j : K),
      \neg (j = k) -> select (store f (k \assignment v)) j = select f j.
Proof.
  intros K V C f k v j h.
  unfold select, store, key, value in |- *.
  let proof r
    : (&j == &k) = true \Biconditional &j = &k
    := Setoid.Decidable.reflection &j &k.
  match (&j == &k) with | | end.
  - let proof e := modus aequans &r, (Identity.reflexivity true).
    ex (&h &e) quodlibet.
  - quod idem est.
Qed.

(* A second store at the same key absorbs the first. *)
(* Assignment.McCarthy.Law.absorption *)
Theorem absorption
  : \forall {K : \Universe} {V : \Universe} {C : Comparable K} (f : K -> V) (k : K) (a : V)
    (b : V) (j : K),
      select (store (store f (k \assignment a)) (k \assignment b)) j
        = select (store f (k \assignment b)) j.
Proof.
  intros K V C f k a b j.
  unfold select, store, key, value in |- *.
  match (&j == &k) with | | end; quod idem est.
Qed.

(* Stores at two different keys can be made in either order. *)
(* Assignment.McCarthy.Law.commutativity *)
Theorem commutativity
  : \forall {K : \Universe} {V : \Universe} {C : Comparable K}
      (f : K -> V) (k1 : K) (v1 : V) (k2 : K) (v2 : V) (j : K),
      \neg (k1 = k2) ->
      select (store (store f (k1 \assignment v1)) (k2 \assignment v2)) j
      = select (store (store f (k2 \assignment v2)) (k1 \assignment v1)) j.
Proof.
  intros K V C f k1 v1 k2 v2 j h.
  unfold select, store, key, value in |- *.
  let proof r1
    : (&j == &k1) = true \Biconditional &j = &k1
    := Setoid.Decidable.reflection &j &k1.
  let proof r2
    : (&j == &k2) = true \Biconditional &j = &k2
    := Setoid.Decidable.reflection &j &k2.
  match (&j == &k1) with | | end;
    match (&j == &k2) with | | end.
  - let proof e1 := modus aequans &r1, (Identity.reflexivity true).
    let proof e2 := modus aequans &r2, (Identity.reflexivity true).
    leibniz &e1 in &e2.
    ex (&h &e2) quodlibet.
  - quod idem est.
  - quod idem est.
  - quod idem est.
Qed.

(* Storing at [k] the value already there changes nothing. *)
(* Assignment.McCarthy.Law.identity *)
Theorem identity
  : \forall {K : \Universe} {V : \Universe} {C : Comparable K} (f : K -> V) (k : K) (j : K),
      select (store f (k \assignment select f k)) j = select f j.
Proof.
  intros K V C f k j.
  unfold select, store, key, value in |- *.
  let proof r
    : (&j == &k) = true \Biconditional &j = &k
    := Setoid.Decidable.reflection &j &k.
  match (&j == &k) with | | end.
  - let proof e := modus aequans &r, (Identity.reflexivity true).
    leibniz &e in |- *.
    quod idem est.
  - quod idem est.
Qed.

End Law. (* Assignment.McCarthy.Law *)

End McCarthy. (* Assignment.McCarthy *)

Module Law. (* Assignment.Law *)

Module equality. (* Assignment.Law.equality *)

(* Assignment.Law.equality.reflection *)
Theorem reflection
  : \forall {K : \Universe} {V : \Universe} {CK : Comparable K} {CV : Comparable V}
      (a : K \Assignment V) (b : K \Assignment V),
      equal_to a b = true \Biconditional a = b.
Proof.
  intros K V CK CV a b.
  divide et impera.
  - intro e.
    match &a with | k1 v1 end.
    match &b with | k2 v2 end.
    unfold equal_to, key, value in &e.
    modus aequans (Bool.Law.and.truth.specification _ _), &e |- s.
    match &s with | ek ev end.
    leibniz
      -> (modus aequans (Setoid.Decidable.reflection &k1 &k2), &ek),
      -> (modus aequans (Setoid.Decidable.reflection &v1 &v2), &ev)
      in |- *.
    quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    match &a with | k v end.
    unfold equal_to, key, value in |- *.
    leibniz
      -> (modus aequans (Setoid.Decidable.reflection &k &k), (Identity.reflexivity &k)),
      -> (modus aequans (Setoid.Decidable.reflection &v &v), (Identity.reflexivity &v))
      in |- *.
    quod idem est.
Qed.

End equality. (* Assignment.Law.equality *)

End Law. (* Assignment.Law *)

(* Assignments can be told apart when their keys and their values can. *)
#[export]
Instance Assignment_comparable
  : \forall {K : \Universe} {V : \Universe} {CK : Comparable K} {CV : Comparable V},
      Comparable (K \Assignment V) :=
  \fun (K : \Universe) (V : \Universe) (CK : Comparable K) (CV : Comparable V) .
    ({| Setoid.Decidable.equal_to := equal_to
      ; Setoid.Decidable.reflection := Assignment.Law.equality.reflection |}).

#[export]
Instance Assignment_hash
  : \forall {K : \Universe} {V : \Universe} {XK : Hash K} {XV : Hash V}, Hash (K \Assignment V) :=
  \fun (K : \Universe) (V : \Universe) (XK : Hash K) (XV : Hash V) .
    ({| Hash.absorb
      := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}).

End Assignment. (* Assignment *)

#[export]
Abbreviation Assignment := Assignment.T.

#[export]
Existing Instance Assignment.Assignment_comparable.
#[export]
Existing Instance Assignment.Assignment_hash.

Export (notations) Assignment.
