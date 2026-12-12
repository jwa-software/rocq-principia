(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Typeclass.Container.

Module Menge. (* Menge *)

(* A set given by the proposition its members satisfy: it may be infinite, and nothing
 * decides whether a value is a member.
 *)
Module Predicate. (* Menge.Predicate *)

(* Menge.Predicate.T *)
(* [\Universe -> \Universe] *)
Definition T := \fun (A : \Universe) . A -> \Prop.

#[export]
Abbreviation Predicate := T.

(* [a] is in [s]. *)
(* Menge.Predicate.Contains *)
(* [\forall {A : \Universe}, A -> Predicate A -> \Prop] *)
Definition Contains := \fun {A : \Universe} (a : A) (s : Predicate A) . s a.

(* Every member of [s] is in [t]. *)
(* Menge.Predicate.Included *)
(* [\forall {A : \Universe}, Predicate A -> Predicate A -> \Prop] *)
Definition Included := \fun {A : \Universe} (s : Predicate A) (t : Predicate A) .
  \forall (a : A), Contains a s -> Contains a t.

(* The elements in [s] or in [t]. *)
(* Menge.Predicate.union *)
(* [\forall {A : \Universe}, Predicate A -> Predicate A -> Predicate A] *)
Definition union
  : \forall {A : \Universe}, Predicate A -> Predicate A -> Predicate A
  := \fun {A : \Universe} (s : Predicate A) (t : Predicate A) (a : A) . Contains a s
    \Disjunction Contains a t.

(* The elements in both [s] and [t]. *)
(* Menge.Predicate.intersection *)
(* [\forall {A : \Universe}, Predicate A -> Predicate A -> Predicate A] *)
Definition intersection
  : \forall {A : \Universe}, Predicate A -> Predicate A -> Predicate A
  := \fun {A : \Universe} (s : Predicate A) (t : Predicate A) (a : A) . Contains a s
    \Conjunction Contains a t.

Module Law. (* Menge.Predicate.Law *)

Module union. (* Menge.Predicate.Law.union *)

(* Menge.Predicate.Law.union.membership *)
Theorem membership
  : \forall {A : \Universe} (b : A) (s : Predicate A) (t : Predicate A),
      Contains b (union s t) \Biconditional Contains b s \Disjunction Contains b t.
Proof.
  intros A b s t.
  unfold union in |- *.
  ipso (Biconditional.Law.reflexivity (Contains &b &s \Disjunction Contains &b &t)).
Qed.

(* Menge.Predicate.Law.union.supremum *)
Theorem supremum
  : \forall {A : \Universe} (s : Predicate A) (t : Predicate A) (u : Predicate A),
      Included (union s t) u \Biconditional (Included s u \Conjunction Included t u).
Proof.
  intros A s t u.
  unfold Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intros a m.
      ipso (&h &a (modus aequans (union.membership &a &s &t), (&m \disj _))).
    + intros a m.
      ipso (&h &a (modus aequans (union.membership &a &s &t), (_ \disj &m))).
  - intro h.
    match &h with | su tu end.
    intros a m.
    modus aequans (union.membership &a &s &t), &m |- d.
    match &d with | ms | mt end.
    + ipso (&su &a &ms).
    + ipso (&tu &a &mt).
Qed.

End union. (* Menge.Predicate.Law.union *)

Module intersection. (* Menge.Predicate.Law.intersection *)

(* Menge.Predicate.Law.intersection.membership *)
Theorem membership
  : \forall {A : \Universe} (b : A) (s : Predicate A) (t : Predicate A),
      Contains b (intersection s t) \Biconditional Contains b s \Conjunction Contains b t.
Proof.
  intros A b s t.
  unfold intersection in |- *.
  ipso (Biconditional.Law.reflexivity (Contains &b &s \Conjunction Contains &b &t)).
Qed.

(* Menge.Predicate.Law.intersection.infimum *)
Theorem infimum
  : \forall {A : \Universe} (s : Predicate A) (t : Predicate A) (u : Predicate A),
      Included u (intersection s t) \Biconditional (Included u s \Conjunction Included u t).
Proof.
  intros A s t u.
  unfold Included in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intros a m.
      modus aequans (intersection.membership &a &s &t), (&h &a &m) |- both.
      match &both with | ms _ end.
      ipso &ms.
    + intros a m.
      modus aequans (intersection.membership &a &s &t), (&h &a &m) |- both.
      match &both with | _ mt end.
      ipso &mt.
  - intro h.
    match &h with | us ut end.
    intros a m.
    ipso (modus aequans (intersection.membership &a &s &t), ((&us &a &m) \conj (&ut &a &m))).
Qed.

End intersection. (* Menge.Predicate.Law.intersection *)

Module inclusion. (* Menge.Predicate.Law.inclusion *)

(* Menge.Predicate.Law.inclusion.reflexivity *)
Theorem reflexivity : \forall {A : \Universe} (s : Predicate A), Included s s.
Proof.
  intros A s.
  unfold Included in |- *.
  ut supra.
Qed.

(* Menge.Predicate.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} (s : Predicate A) (t : Predicate A) (u : Predicate A),
      Included s t -> Included t u -> Included s u.
Proof.
  intros A s t u st tu.
  unfold Included in &st, &tu |- *.
  intros a m.
  ipso (&tu &a (&st &a &m)).
Qed.

End inclusion. (* Menge.Predicate.Law.inclusion *)

End Law. (* Menge.Predicate.Law *)

End Predicate. (* Menge.Predicate *)

#[export]
Abbreviation Predicate := Predicate.T.

End Menge. (* Menge *)

#[export]
Instance Menge_Predicate_container
  : \forall {A : \Universe}, Container (Menge.Predicate A) A :=
  \fun (A : \Universe) . ({| Container.Contains := @Menge.Predicate.Contains A |}).

(* Under [Included], [intersection] is the greatest lower bound and [union] the least upper
 * bound. Two sets with the same members are equivalent, not equal.
 *)
#[export]
Instance Menge_Predicate_intersection_union_lattice
  : \forall {A : \Universe},
      Lattice (@Menge.Predicate.Included A) (@Menge.Predicate.intersection A)
        (@Menge.Predicate.union A) :=
  \fun (A : \Universe) .
    ({| Lattice.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Menge.Predicate.Law.inclusion.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Menge.Predicate.Law.inclusion.transitivity |} |}
      ; Lattice.infimum := Menge.Predicate.Law.intersection.infimum
      ; Lattice.supremum := Menge.Predicate.Law.union.supremum |}).

(* The infimum of a set of sets holds the elements in every member, and the supremum those
 * in some member.
 *)
#[export]
Instance Menge_Predicate_intersection_union_complete_lattice
  : \forall {A : \Universe},
      Lattice.Complete (@Menge.Predicate.Included A) (@Menge.Predicate.intersection A)
        (@Menge.Predicate.union A) :=
  \fun (A : \Universe) .
    ({| Lattice.Complete.lattice := Menge_Predicate_intersection_union_lattice
      ; Lattice.Complete.infimum :=
          \fun (S : Menge.Predicate A -> \Prop) .
            Exists.introduction (P := \fun (m : Menge.Predicate A) . Lattice.Infimum S m)
              (\fun (a : A) . \forall (s : Menge.Predicate A), S s -> Menge.Predicate.Contains a s)
              (\fun (c : Menge.Predicate A) .
                  (\fun (h : \forall (a : A), Menge.Predicate.Contains a c
                          -> \forall (s : Menge.Predicate A), S s -> Menge.Predicate.Contains a s)
                      (s : Menge.Predicate A) (e : S s) (a : A) (m : Menge.Predicate.Contains a c) .
                    h a m s e) \iff
                  (\fun (h : \forall (s : Menge.Predicate A), S s -> Menge.Predicate.Included c s)
                      (a : A) (m : Menge.Predicate.Contains a c) (s : Menge.Predicate A) (e : S s) .
                    h s e a m))
      ; Lattice.Complete.supremum :=
          \fun (S : Menge.Predicate A -> \Prop) .
            Exists.introduction (P := \fun (m : Menge.Predicate A) . Lattice.Supremum S m)
              (\fun (a : A) . \forsome (s : Menge.Predicate A), S s
                \Conjunction Menge.Predicate.Contains a s)
              (\fun (c : Menge.Predicate A) .
                  (\fun (h : \forall (a : A),
                          (\forsome (s : Menge.Predicate A), S s
                            \Conjunction Menge.Predicate.Contains a s)
                          -> Menge.Predicate.Contains a c)
                      (s : Menge.Predicate A) (e : S s) (a : A) (m : Menge.Predicate.Contains a s) .
                    h a (Exists.introduction s (e \conj m))) \iff
                  (\fun (h : \forall (s : Menge.Predicate A), S s -> Menge.Predicate.Included s c)
                      (a : A)
                      (m : \forsome (s : Menge.Predicate A), S s
                        \Conjunction Menge.Predicate.Contains a s) .
                    match m with
                    | Exists.introduction s (Conjunction.introduction e n) => h s e a n
                    end)) |}).
