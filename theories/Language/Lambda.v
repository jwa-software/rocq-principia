(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Language.Binding.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.

Local Unset Elimination Schemes.

Module Lambda. (* Lambda *)

(* A term of the lambda calculus without types. [Index n] is the variable
 * bound [n] binders out: [fun x . fun y . x y], written
 * [lambda . lambda . 1 0] with indices, is
 * [Abstraction (Abstraction (Application (Index 1) (Index 0)))].
 *)
(* Lambda.T *)
Inductive T : Type :=
  | Index       : Nat0 -> T
  | Application : T -> T -> T
  | Abstraction : T -> T.

Abbreviation Lambda := T.

(* The eliminator that [match ... per] takes, written out. An application has
 * two subterms, so its step takes two hypotheses, each stated right after the
 * subterm it is about.
 *)
(* Lambda.induction *)
Definition induction
  : forall (P : Lambda -> Prop),
      (forall (n : Nat0), P (Lambda.Index n)) ->
      (forall (f : Lambda), P f ->
        forall (u : Lambda), P u -> P (Lambda.Application f u)) ->
      (forall (b : Lambda), P b -> P (Lambda.Abstraction b)) ->
      (forall (t : Lambda), P t)
  := fun (P : Lambda -> Prop)
      (index : forall (n : Nat0), P (Lambda.Index n))
      (application : forall (f : Lambda), P f ->
        forall (u : Lambda), P u -> P (Lambda.Application f u))
      (abstraction : forall (b : Lambda), P b -> P (Lambda.Abstraction b)) .
      fix go (t : Lambda) : P t :=
        match t with
        | Lambda.Index n         => index n
        | Lambda.Application f u => application f (go f) u (go u)
        | Lambda.Abstraction b   => abstraction b (go b)
        end.

(* Each free variable [n] becomes [r n]; under a binder [r] is lifted, so the
 * variables the binder binds stay.
 *)
(* Lambda.rename *)
(* [(Nat0 -> Nat0) -> Lambda -> Lambda] *)
Fixpoint rename (r : Nat0 -> Nat0) (t : Lambda) : Lambda :=
  match t with
  | Lambda.Index n         => Lambda.Index (r n)
  | Lambda.Application f u => Lambda.Application (rename r f) (rename r u)
  | Lambda.Abstraction b   => Lambda.Abstraction (rename (Binding.De.Bruijn.lift r) b)
  end.

(* A substitution used under one more binder: [0] stays a variable, and the
 * term for [n + 1] is the term for [n] with its free variables one further.
 *)
(* Lambda.lift *)
(* [(Nat0 -> Lambda) -> Nat0 -> Lambda] *)
Definition lift := fun (s : Nat0 -> Lambda) .
  Binding.De.Bruijn.extend
    (Lambda.Index Nat0.Zero) (fun (n : Nat0) . rename Nat0.increment (s n)).

(* Every free variable [n] replaced by [s n] at once; under a binder [s] is
 * lifted.
 *)
(* Lambda.substitute *)
(* [(Nat0 -> Lambda) -> Lambda -> Lambda] *)
Fixpoint substitute (s : Nat0 -> Lambda) (t : Lambda) : Lambda :=
  match t with
  | Lambda.Index n         => s n
  | Lambda.Application f u => Lambda.Application (substitute s f) (substitute s u)
  | Lambda.Abstraction b   => Lambda.Abstraction (substitute (lift s) b)
  end.

(* [extend] at an index one more than [n] reads its second argument at [n],
 * whatever [n] is.
 *)
(* Lambda.extension_increment *)
Local Lemma extension_increment
  : forall {A : Type} (a : A) (s : Nat0 -> A) (n : Nat0),
      Binding.De.Bruijn.extend a s (Nat0.increment n) = s n.
Proof.
  intros A a s n.
  match &n with | | p end; quod idem est.
Qed.

(* Binding.De.Bruijn.lift at an index one more than [n]. *)
(* Lambda.renaming_lift_increment *)
Local Lemma renaming_lift_increment
  : forall (r : Nat0 -> Nat0) (n : Nat0),
      Binding.De.Bruijn.lift r (Nat0.increment n) = Nat0.increment (r n).
Proof.
  intros r n.
  ipso (extension_increment Nat0.Zero (fun (j : Nat0) . Nat0.increment (&r j)) &n).
Qed.

(* [lift] at an index one more than [n]. *)
(* Lambda.lift_increment *)
Local Lemma lift_increment
  : forall (s : Nat0 -> Lambda) (n : Nat0),
      lift s (Nat0.increment n) = rename Nat0.increment (s n).
Proof.
  intros s n.
  ipso
    (extension_increment
      (Lambda.Index Nat0.Zero) (fun (j : Nat0) . rename Nat0.increment (&s j)) &n).
Qed.

Module renaming. (* Lambda.renaming *)

(* Lambda.renaming.extensionality *)
Theorem extensionality
  : forall (r : Nat0 -> Nat0) (r' : Nat0 -> Nat0),
      (forall (n : Nat0), r n = r' n) -> forall (t : Lambda), rename r t = rename r' t.
Proof.
  intros r r' e t.
  extros &r &r' &e.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - intros r r' e.
    ipso (congru Lambda.Index, (&e &n)).
  - intros r r' e.
    simpl in |- *.
    leibniz (&IHf &r &r' &e), (&IHu &r &r' &e) in |- *.
    quod idem est.
  - intros r r' e.
    lemma lifted
      : forall (n : Nat0), Binding.De.Bruijn.lift &r n = Binding.De.Bruijn.lift &r' n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end.
        + ipso (congru Nat0.increment, (&e Nat0.Zero)).
        + ipso (congru Nat0.increment, (&e (Nat0.Positive &q))).
    }
    ipso
      (congru Lambda.Abstraction,
        (&IHb (Binding.De.Bruijn.lift &r) (Binding.De.Bruijn.lift &r') &lifted)).
Qed.

(* Lambda.renaming.identity *)
Theorem identity : forall (t : Lambda), rename (fun (n : Nat0) . n) t = t.
Proof.
  intros t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHf, &IHu in |- *.
    quod idem est.
  - lemma lifted
      : forall (n : Nat0), Binding.De.Bruijn.lift (fun (m : Nat0) . m) n = n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end; quod idem est.
    }
    simpl in |- *.
    leibniz
      (renaming.extensionality
        (Binding.De.Bruijn.lift (fun (m : Nat0) . m)) (fun (m : Nat0) . m) &lifted &b),
      &IHb
      in |- *.
    quod idem est.
Qed.

(* Lambda.renaming.composition *)
Theorem composition
  : forall (r : Nat0 -> Nat0) (r' : Nat0 -> Nat0) (t : Lambda),
      rename r (rename r' t) = rename (fun (n : Nat0) . r (r' n)) t.
Proof.
  intros r r' t.
  extros &r &r'.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - intros r r'.
    quod idem est.
  - intros r r'.
    simpl in |- *.
    leibniz (&IHf &r &r'), (&IHu &r &r') in |- *.
    quod idem est.
  - intros r r'.
    lemma lifted
      : forall (n : Nat0),
          Binding.De.Bruijn.lift &r (Binding.De.Bruijn.lift &r' n)
          = Binding.De.Bruijn.lift (fun (m : Nat0) . &r (&r' m)) n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end.
        + ipso (renaming_lift_increment &r (&r' Nat0.Zero)).
        + ipso (renaming_lift_increment &r (&r' (Nat0.Positive &q))).
    }
    simpl in |- *.
    leibniz
      (&IHb (Binding.De.Bruijn.lift &r) (Binding.De.Bruijn.lift &r')),
      (renaming.extensionality
        (fun (n : Nat0) . Binding.De.Bruijn.lift &r (Binding.De.Bruijn.lift &r' n))
        (Binding.De.Bruijn.lift (fun (m : Nat0) . &r (&r' m)))
        &lifted &b)
      in |- *.
    quod idem est.
Qed.

Module composition. (* Lambda.renaming.composition *)

(* Lambda.renaming.composition.substitution *)
Theorem substitution
  : forall (r : Nat0 -> Nat0) (s : Nat0 -> Lambda) (t : Lambda),
      rename r (substitute s t) = substitute (fun (n : Nat0) . rename r (s n)) t.
Proof.
  lemma general
    : forall (t : Lambda) (r : Nat0 -> Nat0) (s : Nat0 -> Lambda) (z : Nat0 -> Lambda),
        (forall (n : Nat0), z n = rename r (s n)) -> rename r (substitute s t) = substitute z t.
  {
    intros t.
    match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
      per Lambda.induction.
    - intros r s z e.
      ipso (&e &n).
    - intros r s z e.
      simpl in |- *.
      leibniz (&IHf &r &s &z &e), (&IHu &r &s &z &e) in |- *.
      quod idem est.
    - intros r s z e.
      lemma moved
        : forall (k : Nat0),
            Nat0.increment (&r k) = Binding.De.Bruijn.lift &r (Nat0.increment k).
      {
        intros k.
        ipso (renaming_lift_increment &r &k).
      }
      lemma step
        : forall (m : Nat0),
            lift &z (Nat0.increment m)
            = rename (Binding.De.Bruijn.lift &r) (lift &s (Nat0.increment m)).
      {
        intros m.
        euclid lift &z (Nat0.increment &m)
          = rename Nat0.increment (&z &m)
              per lift_increment &z &m
          = rename Nat0.increment (rename &r (&s &m))
              per &e &m
          = rename (fun (j : Nat0) . Nat0.increment (&r j)) (&s &m)
              per renaming.composition Nat0.increment &r (&s &m)
          = rename (fun (j : Nat0) . Binding.De.Bruijn.lift &r (Nat0.increment j)) (&s &m)
              per renaming.extensionality
                    (fun (j : Nat0) . Nat0.increment (&r j))
                    (fun (j : Nat0) . Binding.De.Bruijn.lift &r (Nat0.increment j))
                    &moved (&s &m)
          = rename (Binding.De.Bruijn.lift &r) (rename Nat0.increment (&s &m))
              per renaming.composition (Binding.De.Bruijn.lift &r) Nat0.increment (&s &m)
          = rename (Binding.De.Bruijn.lift &r) (lift &s (Nat0.increment &m))
              per lift_increment &s &m.
      }
      lemma lifted
        : forall (n : Nat0), lift &z n = rename (Binding.De.Bruijn.lift &r) (lift &s n).
      {
        intros n.
        match &n with | | p end.
        - quod idem est.
        - match &p with | | q end.
          + ipso (&step Nat0.Zero).
          + ipso (&step (Nat0.Positive &q)).
      }
      ipso
        (congru Lambda.Abstraction,
          (&IHb (Binding.De.Bruijn.lift &r) (lift &s) (lift &z) &lifted)).
  }
  intros r s t.
  ipso (&general &t &r &s (fun (n : Nat0) . rename &r (&s n)) (fun (n : Nat0) . refl _)).
Qed.

End composition. (* Lambda.renaming.composition *)

End renaming. (* Lambda.renaming *)

Module substitution. (* Lambda.substitution *)

(* Lambda.substitution.extensionality *)
Theorem extensionality
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda),
      (forall (n : Nat0), s n = s' n) -> forall (t : Lambda), substitute s t = substitute s' t.
Proof.
  intros s s' e t.
  extros &s &s' &e.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - intros s s' e.
    ipso (&e &n).
  - intros s s' e.
    simpl in |- *.
    leibniz (&IHf &s &s' &e), (&IHu &s &s' &e) in |- *.
    quod idem est.
  - intros s s' e.
    lemma lifted : forall (n : Nat0), lift &s n = lift &s' n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end.
        + ipso (congru (rename Nat0.increment), (&e Nat0.Zero)).
        + ipso (congru (rename Nat0.increment), (&e (Nat0.Positive &q))).
    }
    ipso (congru Lambda.Abstraction, (&IHb (lift &s) (lift &s') &lifted)).
Qed.

(* Lambda.substitution.identity *)
Theorem identity : forall (t : Lambda), substitute Lambda.Index t = t.
Proof.
  intros t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - quod idem est.
  - simpl in |- *.
    leibniz &IHf, &IHu in |- *.
    quod idem est.
  - lemma lifted : forall (n : Nat0), lift Lambda.Index n = Lambda.Index n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end; quod idem est.
    }
    simpl in |- *.
    leibniz
      (substitution.extensionality (lift Lambda.Index) Lambda.Index &lifted &b), &IHb
      in |- *.
    quod idem est.
Qed.

Module composition. (* Lambda.substitution.composition *)

(* Lambda.substitution.composition.renaming *)
Theorem renaming
  : forall (s : Nat0 -> Lambda) (r : Nat0 -> Nat0) (t : Lambda),
      substitute s (rename r t) = substitute (fun (n : Nat0) . s (r n)) t.
Proof.
  lemma general
    : forall (t : Lambda) (s : Nat0 -> Lambda) (r : Nat0 -> Nat0) (z : Nat0 -> Lambda),
        (forall (n : Nat0), z n = s (r n)) -> substitute s (rename r t) = substitute z t.
  {
    intros t.
    match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
      per Lambda.induction.
    - intros s r z e.
      ipso (&e &n).
    - intros s r z e.
      simpl in |- *.
      leibniz (&IHf &s &r &z &e), (&IHu &s &r &z &e) in |- *.
      quod idem est.
    - intros s r z e.
      lemma step
        : forall (m : Nat0),
            lift &z (Nat0.increment m) = lift &s (Binding.De.Bruijn.lift &r (Nat0.increment m)).
      {
        intros m.
        euclid lift &z (Nat0.increment &m)
          = rename Nat0.increment (&z &m)
              per lift_increment &z &m
          = rename Nat0.increment (&s (&r &m))
              per &e &m
          = lift &s (Nat0.increment (&r &m))
              per lift_increment &s (&r &m)
          = lift &s (Binding.De.Bruijn.lift &r (Nat0.increment &m))
              per renaming_lift_increment &r &m.
      }
      lemma lifted
        : forall (n : Nat0), lift &z n = lift &s (Binding.De.Bruijn.lift &r n).
      {
        intros n.
        match &n with | | p end.
        - quod idem est.
        - match &p with | | q end.
          + ipso (&step Nat0.Zero).
          + ipso (&step (Nat0.Positive &q)).
      }
      ipso
        (congru Lambda.Abstraction,
          (&IHb (lift &s) (Binding.De.Bruijn.lift &r) (lift &z) &lifted)).
  }
  intros s r t.
  ipso (&general &t &s &r (fun (n : Nat0) . &s (&r n)) (fun (n : Nat0) . refl _)).
Qed.

End composition. (* Lambda.substitution.composition *)

(* Lambda.substitution.composition *)
Theorem composition
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda) (t : Lambda),
      substitute s (substitute s' t) = substitute (fun (n : Nat0) . substitute s (s' n)) t.
Proof.
  lemma general
    : forall (t : Lambda) (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda) (z : Nat0 -> Lambda),
        (forall (n : Nat0), z n = substitute s (s' n))
        -> substitute s (substitute s' t) = substitute z t.
  {
    intros t.
    match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
      per Lambda.induction.
    - intros s s' z e.
      ipso (&e &n).
    - intros s s' z e.
      simpl in |- *.
      leibniz (&IHf &s &s' &z &e), (&IHu &s &s' &z &e) in |- *.
      quod idem est.
    - intros s s' z e.
      lemma moved
        : forall (k : Nat0), rename Nat0.increment (&s k) = lift &s (Nat0.increment k).
      {
        intros k.
        ipso (lift_increment &s &k).
      }
      lemma step
        : forall (m : Nat0),
            lift &z (Nat0.increment m) = substitute (lift &s) (lift &s' (Nat0.increment m)).
      {
        intros m.
        euclid lift &z (Nat0.increment &m)
          = rename Nat0.increment (&z &m)
              per lift_increment &z &m
          = rename Nat0.increment (substitute &s (&s' &m))
              per &e &m
          = substitute (fun (j : Nat0) . rename Nat0.increment (&s j)) (&s' &m)
              per renaming.composition.substitution Nat0.increment &s (&s' &m)
          = substitute (fun (j : Nat0) . lift &s (Nat0.increment j)) (&s' &m)
              per substitution.extensionality
                    (fun (j : Nat0) . rename Nat0.increment (&s j))
                    (fun (j : Nat0) . lift &s (Nat0.increment j))
                    &moved (&s' &m)
          = substitute (lift &s) (rename Nat0.increment (&s' &m))
              per substitution.composition.renaming (lift &s) Nat0.increment (&s' &m)
          = substitute (lift &s) (lift &s' (Nat0.increment &m))
              per lift_increment &s' &m.
      }
      lemma lifted
        : forall (n : Nat0), lift &z n = substitute (lift &s) (lift &s' n).
      {
        intros n.
        match &n with | | p end.
        - quod idem est.
        - match &p with | | q end.
          + ipso (&step Nat0.Zero).
          + ipso (&step (Nat0.Positive &q)).
      }
      ipso (congru Lambda.Abstraction, (&IHb (lift &s) (lift &s') (lift &z) &lifted)).
  }
  intros s s' t.
  ipso
    (&general &t &s &s' (fun (n : Nat0) . substitute &s (&s' n)) (fun (n : Nat0) . refl _)).
Qed.

End substitution. (* Lambda.substitution *)

End Lambda. (* Lambda *)

Abbreviation Lambda := Lambda.T.
