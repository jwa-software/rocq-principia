(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.Not.

Module Setoid. (* Setoid *)

(* A setoid is a type together with an equivalence [R] on it. *)
(* Setoid.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Prop :=
  { reflexivity  :: Reflexive  R
  ; symmetry     :: Symmetric  R
  ; transitivity :: Transitive R }.

#[global]
Hint Mode T ! - : typeclass_instances.

Module Decidable. (* Setoid.Decidable *)

(* A setoid is decidable when [equal_to] answers [true] exactly on values
 * that [R] relates.
 *)
(* Setoid.Decidable.T *)
Class T {A : \Universe} (R : A -> A -> \Prop) : \Universe :=
  { setoid
    :: Setoid.T R
  ; equal_to
    : A -> A -> Bool
  ; reflection
    : \forall (a : A) (b : A),
      equal_to a b = true \Biconditional R a b }.

#[global]
Arguments equal_to : simpl never.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Decidable := T.

(* The type written as a word. *)
#[global]
Notation "\Setoid.Decidable" := T (only parsing)
  : principia_type_scope.

(* [true] when [equal_to] finds the values apart. *)
(* Setoid.Decidable.not_equal_to *)
(* [\forall {A : \Universe} {R : A -> A -> \Prop}, Decidable R -> A -> A -> \Bool] *)
Definition not_equal_to
  := \fun {A : \Universe} {R : A -> A -> \Prop} {S : Decidable R} (a : A) (b : A) .
  \not (equal_to a b).

Module Law. (* Setoid.Decidable.Law *)

Module equality. (* Setoid.Decidable.Law.equality *)

(* Setoid.Decidable.Law.equality.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Decidable R} (a : A),
      Setoid.Decidable.equal_to a a = true.
Proof.
  intros A R S a.
  ipso (modus aequans (Setoid.Decidable.reflection &a &a), (Reflexive.reflexivity &a)).
Qed.

(* Setoid.Decidable.Law.equality.refutation *)
Theorem refutation
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Decidable R} (a : A) (b : A),
      Setoid.Decidable.equal_to a b = false \Biconditional \neg (R a b).
Proof.
  intros A R S a b.
  let proof r := Setoid.Decidable.reflection &a &b.
  match (Setoid.Decidable.equal_to &a &b) with | | end.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      ex (&n (modus aequans &r, (Identity.reflexivity true))) quodlibet.
  - divide et impera.
    + intro e.
      intro h.
      let proof t := modus aequans &r, &h.
      ex &t quodlibet.
    + intro n.
      quod idem est.
Qed.

(* Setoid.Decidable.Law.equality.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Decidable R} (a : A) (b : A),
      Setoid.Decidable.equal_to a b = Setoid.Decidable.equal_to b a.
Proof.
  intros A R S a b.
  let proof forth := Setoid.Decidable.reflection &a &b.
  let proof back := Setoid.Decidable.reflection &b &a.
  match (Setoid.Decidable.equal_to &a &b) with | | end;
    match (Setoid.Decidable.equal_to &b &a) with | | end.
  - quod idem est.
  - let proof ab := modus aequans &forth, (Identity.reflexivity true).
    let proof t := modus aequans &back, (Symmetric.symmetry &a &b &ab).
    ex &t quodlibet.
  - let proof ba := modus aequans &back, (Identity.reflexivity true).
    let proof t := modus aequans &forth, (Symmetric.symmetry &b &a &ba).
    ex &t quodlibet.
  - quod idem est.
Qed.

(* Setoid.Decidable.Law.equality.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Decidable R} (a : A) (b : A) (c : A),
      Setoid.Decidable.equal_to a b = true ->
      Setoid.Decidable.equal_to b c = true ->
      Setoid.Decidable.equal_to a c = true.
Proof.
  intros A R S a b c h k.
  let proof ab := modus aequans (Setoid.Decidable.reflection &a &b), &h.
  let proof bc := modus aequans (Setoid.Decidable.reflection &b &c), &k.
  ipso (modus aequans (Setoid.Decidable.reflection &a &c),
    (Transitive.transitivity &a &b &c &ab &bc)).
Qed.

(* A value related to [b] is told apart from the same values as [b]. *)
(* Setoid.Decidable.Law.equality.respect *)
Theorem respect
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Decidable R} (b : A) (c : A) (a : A),
      R b c -> Setoid.Decidable.equal_to b a = Setoid.Decidable.equal_to c a.
Proof.
  intros A R S b c a r.
  let proof bc := modus aequans (Setoid.Decidable.reflection &b &c), &r.
  let proof cb := trans (symm (equality.symmetry &b &c)), &bc.
  lemma forward
    : Setoid.Decidable.equal_to &b &a = true -> Setoid.Decidable.equal_to &c &a = true.
  {
    intro h.
    ipso (equality.transitivity &c &b &a &cb &h).
  }
  lemma backward
    : Setoid.Decidable.equal_to &c &a = true -> Setoid.Decidable.equal_to &b &a = true.
  {
    intro h.
    ipso (equality.transitivity &b &c &a &bc &h).
  }
  ipso (Bool.Law.truth.extensionality _ _ (&forward \iff &backward)).
Qed.

End equality. (* Setoid.Decidable.Law.equality *)

Module inequality. (* Setoid.Decidable.Law.inequality *)

(* [not_equal_to] answers [true] exactly on values that [R] does not relate. *)
(* Setoid.Decidable.Law.inequality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Decidable R} (a : A) (b : A),
      not_equal_to a b = true \Biconditional \neg (R a b).
Proof.
  intros A R S a b.
  unfold not_equal_to in |- *.
  let proof r := Setoid.Decidable.Law.equality.refutation &a &b.
  match (Setoid.Decidable.equal_to &a &b) with | | end.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      ex (modus aequans &r, &n) quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans &r, (Identity.reflexivity false)).
    + intro n.
      quod idem est.
Qed.

End inequality. (* Setoid.Decidable.Law.inequality *)

End Law. (* Setoid.Decidable.Law *)

End Decidable. (* Setoid.Decidable *)

#[export]
Abbreviation Decidable := Decidable.T.

End Setoid. (* Setoid *)

Export (notations) Setoid.Decidable.

#[export]
Abbreviation Setoid := Setoid.T.

#[export]
Existing Instance Setoid.reflexivity.
#[export]
Existing Instance Setoid.symmetry.
#[export]
Existing Instance Setoid.transitivity.
#[export]
Existing Instance Setoid.Decidable.setoid.

(* The instances for the two relations of [Core] sit here, since [Core] sees
 * no class.
 *)

#[export]
Instance Biconditional_setoid
  : Setoid Biconditional :=
  {| Setoid.reflexivity :=
      {| Reflexive.reflexivity := Biconditional.Law.reflexivity |}
   ; Setoid.symmetry :=
      {| Symmetric.symmetry := @Biconditional.Law.symmetry |}
   ; Setoid.transitivity :=
      {| Transitive.transitivity := @Biconditional.Law.transitivity |} |}.

#[export]
Instance Identity_setoid
  : \forall (A : \Universe), Setoid (@Identity A) :=
  \fun (A : \Universe) .
    ({| Setoid.reflexivity :=
          {| Reflexive.reflexivity := @Identity.reflexivity A |}
      ; Setoid.symmetry :=
          {| Symmetric.symmetry := @Identity.symmetry A |}
      ; Setoid.transitivity :=
          {| Transitive.transitivity := @Identity.transitivity A |} |}).

(* [a == b] asks whether [a] and [b] are equivalent and [a =/= b] whether they
 * are not, for every decidable setoid; for a [Comparable] type, equivalent
 * means equal. Each test by itself is in parentheses, [(==)], declared before
 * its infix form so that both are read and printed.
 *)
#[global]
Notation "( == )" := Setoid.Decidable.equal_to
  : principia_type_scope.

#[global]
Notation "( =/= )" := Setoid.Decidable.not_equal_to
  : principia_type_scope.

#[global]
Notation "a == b" := (Setoid.Decidable.equal_to a b)
  : principia_type_scope.

#[global]
Notation "a =/= b" := (Setoid.Decidable.not_equal_to a b)
  : principia_type_scope.
