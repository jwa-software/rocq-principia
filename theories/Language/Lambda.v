(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Language.Binding.
From Principia Require Import Relation.Closure.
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

(* [b] with [u] put for its variable [0], and every other free variable of
 * [b] one nearer: what [(fun . b) u] computes to.
 *)
(* Lambda.instantiate *)
(* [Lambda -> Lambda -> Lambda] *)
Definition instantiate := fun (u : Lambda) (b : Lambda) .
  substitute (Binding.De.Bruijn.extend u Lambda.Index) b.

(* One step of computation, at any place in a term: an abstraction applied to
 * an argument becomes its body with the argument put for its variable.
 *)
Module Step. (* Lambda.Step *)

(* Lambda.Step.T *)
Inductive T : Lambda -> Lambda -> Prop :=
  | contraction
      : forall (b : Lambda) (u : Lambda),
          T (Lambda.Application (Lambda.Abstraction b) u) (instantiate u b)
  | function
      : forall (f : Lambda) (f' : Lambda) (u : Lambda),
          T f f' -> T (Lambda.Application f u) (Lambda.Application f' u)
  | argument
      : forall (f : Lambda) (u : Lambda) (u' : Lambda),
          T u u' -> T (Lambda.Application f u) (Lambda.Application f u')
  | body
      : forall (b : Lambda) (b' : Lambda),
          T b b' -> T (Lambda.Abstraction b) (Lambda.Abstraction b').

(* The eliminator that [match ... per] takes, written out. Each step inside
 * a term is followed by the hypothesis about it.
 *)
(* Lambda.Step.induction *)
Definition induction
  : forall (P : Lambda -> Lambda -> Prop),
      (forall (b : Lambda) (u : Lambda),
        P (Lambda.Application (Lambda.Abstraction b) u) (instantiate u b)) ->
      (forall (f : Lambda) (f' : Lambda) (u : Lambda), T f f' -> P f f' ->
        P (Lambda.Application f u) (Lambda.Application f' u)) ->
      (forall (f : Lambda) (u : Lambda) (u' : Lambda), T u u' -> P u u' ->
        P (Lambda.Application f u) (Lambda.Application f u')) ->
      (forall (b : Lambda) (b' : Lambda), T b b' -> P b b' ->
        P (Lambda.Abstraction b) (Lambda.Abstraction b')) ->
      forall (t : Lambda) (t' : Lambda), T t t' -> P t t'
  := fun (P : Lambda -> Lambda -> Prop)
      (contracting : forall (b : Lambda) (u : Lambda),
        P (Lambda.Application (Lambda.Abstraction b) u) (instantiate u b))
      (in_function : forall (f : Lambda) (f' : Lambda) (u : Lambda), T f f' -> P f f' ->
        P (Lambda.Application f u) (Lambda.Application f' u))
      (in_argument : forall (f : Lambda) (u : Lambda) (u' : Lambda), T u u' -> P u u' ->
        P (Lambda.Application f u) (Lambda.Application f u'))
      (in_body : forall (b : Lambda) (b' : Lambda), T b b' -> P b b' ->
        P (Lambda.Abstraction b) (Lambda.Abstraction b')) .
      fix go (t : Lambda) (t' : Lambda) (h : T t t') {struct h} : P t t' :=
        match h in T a c return P a c with
        | contraction b u    => contracting b u
        | function f f' u s  => in_function f f' u s (go f f' s)
        | argument f u u' s  => in_argument f u u' s (go u u' s)
        | body b b' s        => in_body b b' s (go b b' s)
        end.

End Step. (* Lambda.Step *)

Abbreviation Step := Step.T.

(* Zero steps of computation or more. *)
(* Lambda.Reduction *)
(* [Lambda -> Lambda -> Prop] *)
Definition Reduction := fun (t : Lambda) (u : Lambda) .
  Closure.Reflexive (Closure.Transitive Step) t u.

(* A parallel step: any of the redexes a term has at the start contracted at
 * once, each in its own place, and none that a contraction makes.
 *)
Module Parallel. (* Lambda.Parallel *)

(* Lambda.Parallel.T *)
Inductive T : Lambda -> Lambda -> Prop :=
  | index : forall (n : Nat0), T (Lambda.Index n) (Lambda.Index n)
  | application
      : forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
          T f f' -> T u u' -> T (Lambda.Application f u) (Lambda.Application f' u')
  | abstraction
      : forall (b : Lambda) (b' : Lambda),
          T b b' -> T (Lambda.Abstraction b) (Lambda.Abstraction b')
  | contraction
      : forall (b : Lambda) (b' : Lambda) (u : Lambda) (u' : Lambda),
          T b b' -> T u u' -> T (Lambda.Application (Lambda.Abstraction b) u) (instantiate u' b').

(* The eliminator that [match ... per] takes, written out. Each parallel step
 * of a part is followed by the hypothesis about it.
 *)
(* Lambda.Parallel.induction *)
Definition induction
  : forall (P : Lambda -> Lambda -> Prop),
      (forall (n : Nat0), P (Lambda.Index n) (Lambda.Index n)) ->
      (forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
        T f f' -> P f f' -> T u u' -> P u u' ->
        P (Lambda.Application f u) (Lambda.Application f' u')) ->
      (forall (b : Lambda) (b' : Lambda), T b b' -> P b b' ->
        P (Lambda.Abstraction b) (Lambda.Abstraction b')) ->
      (forall (b : Lambda) (b' : Lambda) (u : Lambda) (u' : Lambda),
        T b b' -> P b b' -> T u u' -> P u u' ->
        P (Lambda.Application (Lambda.Abstraction b) u) (instantiate u' b')) ->
      forall (t : Lambda) (t' : Lambda), T t t' -> P t t'
  := fun (P : Lambda -> Lambda -> Prop)
      (at_index : forall (n : Nat0), P (Lambda.Index n) (Lambda.Index n))
      (at_application : forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
        T f f' -> P f f' -> T u u' -> P u u' ->
        P (Lambda.Application f u) (Lambda.Application f' u'))
      (at_abstraction : forall (b : Lambda) (b' : Lambda), T b b' -> P b b' ->
        P (Lambda.Abstraction b) (Lambda.Abstraction b'))
      (at_contraction : forall (b : Lambda) (b' : Lambda) (u : Lambda) (u' : Lambda),
        T b b' -> P b b' -> T u u' -> P u u' ->
        P (Lambda.Application (Lambda.Abstraction b) u) (instantiate u' b')) .
      fix go (t : Lambda) (t' : Lambda) (h : T t t') {struct h} : P t t' :=
        match h in T a c return P a c with
        | index n                  => at_index n
        | application f f' u u' p q => at_application f f' u u' p (go f f' p) q (go u u' q)
        | abstraction b b' p       => at_abstraction b b' p (go b b' p)
        | contraction b b' u u' p q => at_contraction b b' u u' p (go b b' p) q (go u u' q)
        end.

End Parallel. (* Lambda.Parallel *)

Abbreviation Parallel := Parallel.T.

(* Every redex of [t] contracted at once, inner ones first: Takahashi's
 * complete development.
 *)
(* Lambda.develop *)
(* [Lambda -> Lambda] *)
Fixpoint develop (t : Lambda) : Lambda :=
  match t with
  | Lambda.Index n         => Lambda.Index n
  | Lambda.Application f u =>
      match f with
      | Lambda.Abstraction b => instantiate (develop u) (develop b)
      | _                    => Lambda.Application (develop f) (develop u)
      end
  | Lambda.Abstraction b   => Lambda.Abstraction (develop b)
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

Module instantiation. (* Lambda.instantiation *)

(* Lambda.instantiation.renaming *)
Theorem renaming
  : forall (r : Nat0 -> Nat0) (u : Lambda) (b : Lambda),
      rename r (instantiate u b)
      = instantiate (rename r u) (rename (Binding.De.Bruijn.lift r) b).
Proof.
  intros r u b.
  lemma step
    : forall (m : Nat0),
        rename &r (Binding.De.Bruijn.extend &u Lambda.Index (Nat0.increment m))
        = Binding.De.Bruijn.extend (rename &r &u) Lambda.Index
            (Binding.De.Bruijn.lift &r (Nat0.increment m)).
  {
    intros m.
    euclid rename &r (Binding.De.Bruijn.extend &u Lambda.Index (Nat0.increment &m))
      = rename &r (Lambda.Index &m)
          per extension_increment &u Lambda.Index &m
      = Binding.De.Bruijn.extend (rename &r &u) Lambda.Index (Nat0.increment (&r &m))
          per extension_increment (rename &r &u) Lambda.Index (&r &m)
      = Binding.De.Bruijn.extend (rename &r &u) Lambda.Index
          (Binding.De.Bruijn.lift &r (Nat0.increment &m))
          per renaming_lift_increment &r &m.
  }
  lemma pointwise
    : forall (n : Nat0),
        rename &r (Binding.De.Bruijn.extend &u Lambda.Index n)
        = Binding.De.Bruijn.extend (rename &r &u) Lambda.Index (Binding.De.Bruijn.lift &r n).
  {
    intros n.
    match &n with | | p end.
    - quod idem est.
    - match &p with | | q end.
      + ipso (&step Nat0.Zero).
      + ipso (&step (Nat0.Positive &q)).
  }
  euclid rename &r (instantiate &u &b)
    = rename &r (substitute (Binding.De.Bruijn.extend &u Lambda.Index) &b)
        per definitionem
    = substitute (fun (n : Nat0) . rename &r (Binding.De.Bruijn.extend &u Lambda.Index n)) &b
        per renaming.composition.substitution &r (Binding.De.Bruijn.extend &u Lambda.Index) &b
    = substitute
        (fun (n : Nat0) .
          Binding.De.Bruijn.extend (rename &r &u) Lambda.Index (Binding.De.Bruijn.lift &r n))
        &b
        per substitution.extensionality
              (fun (n : Nat0) . rename &r (Binding.De.Bruijn.extend &u Lambda.Index n))
              (fun (n : Nat0) .
                Binding.De.Bruijn.extend (rename &r &u) Lambda.Index (Binding.De.Bruijn.lift &r n))
              &pointwise &b
    = substitute (Binding.De.Bruijn.extend (rename &r &u) Lambda.Index)
        (rename (Binding.De.Bruijn.lift &r) &b)
        per substitution.composition.renaming
              (Binding.De.Bruijn.extend (rename &r &u) Lambda.Index)
              (Binding.De.Bruijn.lift &r) &b
    = instantiate (rename &r &u) (rename (Binding.De.Bruijn.lift &r) &b)
        per definitionem.
Qed.

(* Lambda.instantiation.substitution *)
Theorem substitution
  : forall (s : Nat0 -> Lambda) (u : Lambda) (b : Lambda),
      substitute s (instantiate u b) = instantiate (substitute s u) (substitute (lift s) b).
Proof.
  intros s u b.
  lemma back
    : forall (k : Nat0),
        Lambda.Index k
        = Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index (Nat0.increment k).
  {
    intros k.
    ipso (extension_increment (substitute &s &u) Lambda.Index &k).
  }
  lemma step
    : forall (m : Nat0),
        substitute &s (Binding.De.Bruijn.extend &u Lambda.Index (Nat0.increment m))
        = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
            (lift &s (Nat0.increment m)).
  {
    intros m.
    euclid substitute &s (Binding.De.Bruijn.extend &u Lambda.Index (Nat0.increment &m))
      = substitute &s (Lambda.Index &m)
          per extension_increment &u Lambda.Index &m
      = substitute Lambda.Index (&s &m)
          per substitution.identity (&s &m)
      = substitute
          (fun (k : Nat0) .
            Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index (Nat0.increment k))
          (&s &m)
          per substitution.extensionality
                Lambda.Index
                (fun (k : Nat0) .
                  Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index (Nat0.increment k))
                &back (&s &m)
      = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
          (rename Nat0.increment (&s &m))
          per substitution.composition.renaming
                (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
                Nat0.increment (&s &m)
      = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
          (lift &s (Nat0.increment &m))
          per lift_increment &s &m.
  }
  lemma pointwise
    : forall (n : Nat0),
        substitute &s (Binding.De.Bruijn.extend &u Lambda.Index n)
        = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index) (lift &s n).
  {
    intros n.
    match &n with | | p end.
    - quod idem est.
    - match &p with | | q end.
      + ipso (&step Nat0.Zero).
      + ipso (&step (Nat0.Positive &q)).
  }
  euclid substitute &s (instantiate &u &b)
    = substitute &s (substitute (Binding.De.Bruijn.extend &u Lambda.Index) &b)
        per definitionem
    = substitute
        (fun (n : Nat0) . substitute &s (Binding.De.Bruijn.extend &u Lambda.Index n)) &b
        per substitution.composition &s (Binding.De.Bruijn.extend &u Lambda.Index) &b
    = substitute
        (fun (n : Nat0) .
          substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index) (lift &s n))
        &b
        per substitution.extensionality
              (fun (n : Nat0) . substitute &s (Binding.De.Bruijn.extend &u Lambda.Index n))
              (fun (n : Nat0) .
                substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index) (lift &s n))
              &pointwise &b
    = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
        (substitute (lift &s) &b)
        per substitution.composition
              (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index) (lift &s) &b
    = instantiate (substitute &s &u) (substitute (lift &s) &b)
        per definitionem.
Qed.

End instantiation. (* Lambda.instantiation *)

Module parallel. (* Lambda.parallel *)

(* Lambda.parallel.reflexivity *)
Theorem reflexivity : forall (t : Lambda), Parallel t t.
Proof.
  intros t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - ipso (Parallel.index &n).
  - ipso (Parallel.application &f &f &u &u &IHf &IHu).
  - ipso (Parallel.abstraction &b &b &IHb).
Qed.

(* Lambda.parallel.inclusion *)
Theorem inclusion : forall (t : Lambda) (u : Lambda), Step t u -> Parallel t u.
Proof.
  intros t u h.
  lemma contracting
    : forall (b : Lambda) (u : Lambda),
        Parallel (Lambda.Application (Lambda.Abstraction b) u) (instantiate u b).
  {
    intros b a.
    ipso (Parallel.contraction &b &b &a &a (parallel.reflexivity &b) (parallel.reflexivity &a)).
  }
  lemma in_function
    : forall (f : Lambda) (f' : Lambda) (u : Lambda),
        Step f f' -> Parallel f f'
        -> Parallel (Lambda.Application f u) (Lambda.Application f' u).
  {
    intros f f' a s IH.
    ipso (Parallel.application &f &f' &a &a &IH (parallel.reflexivity &a)).
  }
  lemma in_argument
    : forall (f : Lambda) (u : Lambda) (u' : Lambda),
        Step u u' -> Parallel u u'
        -> Parallel (Lambda.Application f u) (Lambda.Application f u').
  {
    intros f a a' s IH.
    ipso (Parallel.application &f &f &a &a' (parallel.reflexivity &f) &IH).
  }
  lemma in_body
    : forall (b : Lambda) (b' : Lambda),
        Step b b' -> Parallel b b' -> Parallel (Lambda.Abstraction b) (Lambda.Abstraction b').
  {
    intros b b' s IH.
    ipso (Parallel.abstraction &b &b' &IH).
  }
  ipso (Step.induction Parallel &contracting &in_function &in_argument &in_body &t &u &h).
Qed.

(* Lambda.parallel.renaming *)
Theorem renaming
  : forall (r : Nat0 -> Nat0) (t : Lambda) (t' : Lambda),
      Parallel t t' -> Parallel (rename r t) (rename r t').
Proof.
  intros r t t' h.
  lemma at_index
    : forall (n : Nat0) (r : Nat0 -> Nat0),
        Parallel (rename r (Lambda.Index n)) (rename r (Lambda.Index n)).
  {
    intros n q.
    ipso (Parallel.index (&q &n)).
  }
  lemma at_application
    : forall (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel f f' -> (forall (r : Nat0 -> Nat0), Parallel (rename r f) (rename r f'))
        -> Parallel a a' -> (forall (r : Nat0 -> Nat0), Parallel (rename r a) (rename r a'))
        -> forall (r : Nat0 -> Nat0),
             Parallel
               (rename r (Lambda.Application f a)) (rename r (Lambda.Application f' a')).
  {
    intros f f' a a' p IHf o IHa q.
    ipso (Parallel.application _ _ _ _ (&IHf &q) (&IHa &q)).
  }
  lemma at_abstraction
    : forall (b : Lambda) (b' : Lambda),
        Parallel b b' -> (forall (r : Nat0 -> Nat0), Parallel (rename r b) (rename r b'))
        -> forall (r : Nat0 -> Nat0),
             Parallel (rename r (Lambda.Abstraction b)) (rename r (Lambda.Abstraction b')).
  {
    intros b b' p IHb q.
    ipso (Parallel.abstraction _ _ (&IHb (Binding.De.Bruijn.lift &q))).
  }
  lemma at_contraction
    : forall (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel b b' -> (forall (r : Nat0 -> Nat0), Parallel (rename r b) (rename r b'))
        -> Parallel a a' -> (forall (r : Nat0 -> Nat0), Parallel (rename r a) (rename r a'))
        -> forall (r : Nat0 -> Nat0),
             Parallel
               (rename r (Lambda.Application (Lambda.Abstraction b) a))
               (rename r (instantiate a' b')).
  {
    intros b b' a a' p IHb o IHa q.
    leibniz (instantiation.renaming &q &a' &b') in |- *.
    ipso (Parallel.contraction _ _ _ _ (&IHb (Binding.De.Bruijn.lift &q)) (&IHa &q)).
  }
  ipso
    (Parallel.induction
      (fun (c : Lambda) (c' : Lambda) .
        forall (q : Nat0 -> Nat0), Parallel (rename q c) (rename q c'))
      &at_index &at_application &at_abstraction &at_contraction &t &t' &h &r).
Qed.

(* Lambda.parallel.substitution *)
Theorem substitution
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda) (t : Lambda) (t' : Lambda),
      Parallel t t' -> (forall (n : Nat0), Parallel (s n) (s' n))
      -> Parallel (substitute s t) (substitute s' t').
Proof.
  intros s s' t t' h e.
  lemma lifting
    : forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
        (forall (n : Nat0), Parallel (z n) (z' n))
        -> forall (n : Nat0), Parallel (lift z n) (lift z' n).
  {
    intros z z' k n.
    lemma step
      : forall (m : Nat0), Parallel (lift &z (Nat0.increment m)) (lift &z' (Nat0.increment m)).
    {
      intros m.
      leibniz (lift_increment &z &m), (lift_increment &z' &m) in |- *.
      ipso (parallel.renaming Nat0.increment _ _ (&k &m)).
    }
    match &n with | | p end.
    - ipso (Parallel.index Nat0.Zero).
    - match &p with | | q end.
      + ipso (&step Nat0.Zero).
      + ipso (&step (Nat0.Positive &q)).
  }
  lemma at_index
    : forall (n : Nat0) (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
        (forall (m : Nat0), Parallel (z m) (z' m))
        -> Parallel (substitute z (Lambda.Index n)) (substitute z' (Lambda.Index n)).
  {
    intros n z z' k.
    ipso (&k &n).
  }
  lemma at_application
    : forall (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel f f'
        -> (forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
              (forall (m : Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z f) (substitute z' f'))
        -> Parallel a a'
        -> (forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
              (forall (m : Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z a) (substitute z' a'))
        -> forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
             (forall (m : Nat0), Parallel (z m) (z' m))
             -> Parallel
                  (substitute z (Lambda.Application f a))
                  (substitute z' (Lambda.Application f' a')).
  {
    intros f f' a a' p IHf o IHa z z' k.
    ipso (Parallel.application _ _ _ _ (&IHf &z &z' &k) (&IHa &z &z' &k)).
  }
  lemma at_abstraction
    : forall (b : Lambda) (b' : Lambda),
        Parallel b b'
        -> (forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
              (forall (m : Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z b) (substitute z' b'))
        -> forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
             (forall (m : Nat0), Parallel (z m) (z' m))
             -> Parallel
                  (substitute z (Lambda.Abstraction b)) (substitute z' (Lambda.Abstraction b')).
  {
    intros b b' p IHb z z' k.
    ipso (Parallel.abstraction _ _ (&IHb (lift &z) (lift &z') (&lifting &z &z' &k))).
  }
  lemma at_contraction
    : forall (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel b b'
        -> (forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
              (forall (m : Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z b) (substitute z' b'))
        -> Parallel a a'
        -> (forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
              (forall (m : Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z a) (substitute z' a'))
        -> forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
             (forall (m : Nat0), Parallel (z m) (z' m))
             -> Parallel
                  (substitute z (Lambda.Application (Lambda.Abstraction b) a))
                  (substitute z' (instantiate a' b')).
  {
    intros b b' a a' p IHb o IHa z z' k.
    leibniz (instantiation.substitution &z' &a' &b') in |- *.
    ipso
      (Parallel.contraction _ _ _ _
        (&IHb (lift &z) (lift &z') (&lifting &z &z' &k)) (&IHa &z &z' &k)).
  }
  ipso
    (Parallel.induction
      (fun (c : Lambda) (c' : Lambda) .
        forall (z : Nat0 -> Lambda) (z' : Nat0 -> Lambda),
          (forall (m : Nat0), Parallel (z m) (z' m))
          -> Parallel (substitute z c) (substitute z' c'))
      &at_index &at_application &at_abstraction &at_contraction &t &t' &h &s &s' &e).
Qed.

(* Any parallel step from [t] can be followed by one to [develop t]. *)
(* Lambda.parallel.triangle *)
Theorem triangle : forall (t : Lambda) (u : Lambda), Parallel t u -> Parallel u (develop t).
Proof.
  intros t u h.
  (* A parallel step from an abstraction ends at an abstraction, by a
   * parallel step of the body.
   *)
  lemma inversion
    : forall (x : Lambda) (y : Lambda), Parallel x y
        -> match x with
           | Lambda.Abstraction b =>
               match y with
               | Lambda.Abstraction b' => Parallel b b'
               | _                     => Falsum
               end
           | _ => Verum
           end.
  {
    intros x y p.
    ipso
      (Parallel.induction
        (fun (c : Lambda) (c' : Lambda) .
          match c with
          | Lambda.Abstraction b =>
              match c' with
              | Lambda.Abstraction b' => Parallel b b'
              | _                     => Falsum
              end
          | _ => Verum
          end)
        (fun (n : Nat0) . I)
        (fun (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda) _ _ _ _ . I)
        (fun (b : Lambda) (b' : Lambda) (q : Parallel b b') _ . q)
        (fun (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda) _ _ _ _ . I)
        &x &y &p).
  }
  lemma at_index : forall (n : Nat0), Parallel (Lambda.Index n) (develop (Lambda.Index n)).
  {
    intros n.
    ipso (Parallel.index &n).
  }
  lemma at_application
    : forall (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel f f' -> Parallel f' (develop f) -> Parallel a a' -> Parallel a' (develop a)
        -> Parallel (Lambda.Application f' a') (develop (Lambda.Application f a)).
  {
    intros f f' a a' p IHf o IHa.
    match &f with | k | g v | c end.
    - ipso (Parallel.application _ _ _ _ &IHf &IHa).
    - ipso (Parallel.application _ _ _ _ &IHf &IHa).
    - let proof i1 := &inversion _ _ &p.
      match &f' with | k | g v | c' end.
      + ex &i1 quodlibet.
      + ex &i1 quodlibet.
      + let proof i2 := &inversion _ _ &IHf.
        ipso (Parallel.contraction &c' (develop &c) &a' (develop &a) &i2 &IHa).
  }
  lemma at_abstraction
    : forall (b : Lambda) (b' : Lambda),
        Parallel b b' -> Parallel b' (develop b)
        -> Parallel (Lambda.Abstraction b') (develop (Lambda.Abstraction b)).
  {
    intros b b' p IHb.
    ipso (Parallel.abstraction _ _ &IHb).
  }
  lemma at_contraction
    : forall (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel b b' -> Parallel b' (develop b) -> Parallel a a' -> Parallel a' (develop a)
        -> Parallel (instantiate a' b') (develop (Lambda.Application (Lambda.Abstraction b) a)).
  {
    intros b b' a a' p IHb o IHa.
    lemma pointwise
      : forall (n : Nat0),
          Parallel
            (Binding.De.Bruijn.extend &a' Lambda.Index n)
            (Binding.De.Bruijn.extend (develop &a) Lambda.Index n).
    {
      intros n.
      match &n with | | m end.
      - ipso &IHa.
      - match &m with | | q end.
        + ipso (Parallel.index Nat0.Zero).
        + ipso (Parallel.index (Nat0.Positive &q)).
    }
    ipso (parallel.substitution _ _ _ _ &IHb &pointwise).
  }
  ipso
    (Parallel.induction
      (fun (c : Lambda) (c' : Lambda) . Parallel c' (develop c))
      &at_index &at_application &at_abstraction &at_contraction &t &u &h).
Qed.

(* Lambda.parallel.diamond *)
Theorem diamond
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Parallel t u -> Parallel t v -> forsome (w : Lambda), Parallel u w /\ Parallel v w.
Proof.
  intros t u v h k.
  exists (develop &t).
  divide et impera.
  - ipso (parallel.triangle &t &u &h).
  - ipso (parallel.triangle &t &v &k).
Qed.

End parallel. (* Lambda.parallel *)

Module reduction. (* Lambda.reduction *)

(* Lambda.reduction.reflexivity *)
Theorem reflexivity : forall (t : Lambda), Reduction t t.
Proof.
  intros t.
  ipso (Closure.Reflexive.reflexivity &t).
Qed.

(* Lambda.reduction.inclusion *)
Theorem inclusion : forall (t : Lambda) (u : Lambda), Step t u -> Reduction t u.
Proof.
  intros t u h.
  ipso (Closure.Reflexive.inclusion &t &u (Closure.Transitive.inclusion &t &u &h)).
Qed.

(* Lambda.reduction.transitivity *)
Theorem transitivity
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Reduction t u -> Reduction u v -> Reduction t v.
Proof.
  intros t u v h k.
  ipso (Closure.Reflexive.transitivity &t &u &v &h &k).
Qed.

(* A context that takes a step to a step takes a reduction to a reduction. *)
(* Lambda.reduction.context *)
Local Lemma context
  : forall (F : Lambda -> Lambda),
      (forall (x : Lambda) (y : Lambda), Step x y -> Step (F x) (F y))
      -> forall (x : Lambda) (y : Lambda), Reduction x y -> Reduction (F x) (F y).
Proof.
  intros F c x y h.
  simpl Reduction, Closure.Reflexive.T in &h |- *.
  match &h with | e | chain end.
  - ipso (disjoin (congru &F, &e), _).
  - ipso
      (disjoin _,
        (Closure.Transitive.induction Lambda Step
          (fun (a : Lambda) (b : Lambda) . Closure.Transitive Step (&F a) (&F b))
          (fun (a : Lambda) (b : Lambda) (s : Step a b) .
            Closure.Transitive.inclusion (&F a) (&F b) (&c a b s))
          (fun (a : Lambda) (b : Lambda) (d : Lambda) (s : Step a b) _
              (IH : Closure.Transitive Step (&F b) (&F d)) .
            Closure.Transitive.extension Step (&F a) (&F b) (&F d) (&c a b s) IH)
          &x &y &chain)).
Qed.

Module congruence. (* Lambda.reduction.congruence *)

(* Lambda.reduction.congruence.application *)
Theorem application
  : forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
      Reduction f f' -> Reduction u u'
      -> Reduction (Lambda.Application f u) (Lambda.Application f' u').
Proof.
  intros f f' u u' hf hu.
  ipso
    (reduction.transitivity _ (Lambda.Application &f' &u) _
      (reduction.context (fun (x : Lambda) . Lambda.Application x &u)
        (fun (x : Lambda) (y : Lambda) (s : Step x y) . Step.function x y &u s)
        &f &f' &hf)
      (reduction.context (fun (x : Lambda) . Lambda.Application &f' x)
        (fun (x : Lambda) (y : Lambda) (s : Step x y) . Step.argument &f' x y s)
        &u &u' &hu)).
Qed.

(* Lambda.reduction.congruence.abstraction *)
Theorem abstraction
  : forall (b : Lambda) (b' : Lambda),
      Reduction b b' -> Reduction (Lambda.Abstraction b) (Lambda.Abstraction b').
Proof.
  intros b b' h.
  ipso (reduction.context Lambda.Abstraction Step.body &b &b' &h).
Qed.

End congruence. (* Lambda.reduction.congruence *)

(* Lambda.reduction.parallel *)
Theorem parallel : forall (t : Lambda) (u : Lambda), Parallel t u -> Reduction t u.
Proof.
  intros t u h.
  ipso
    (Parallel.induction Reduction
      (fun (n : Nat0) . reduction.reflexivity (Lambda.Index n))
      (fun (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda)
          _ (IHf : Reduction f f') _ (IHa : Reduction a a') .
        reduction.congruence.application f f' a a' IHf IHa)
      (fun (b : Lambda) (b' : Lambda) _ (IHb : Reduction b b') .
        reduction.congruence.abstraction b b' IHb)
      (fun (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda)
          _ (IHb : Reduction b b') _ (IHa : Reduction a a') .
        reduction.transitivity
          _ (Lambda.Application (Lambda.Abstraction b') a') _
          (reduction.congruence.application _ _ _ _
            (reduction.congruence.abstraction b b' IHb) IHa)
          (reduction.inclusion _ _ (Step.contraction b' a')))
      &t &u &h).
Qed.

(* The Church-Rosser theorem: two reductions from one term can always be
 * joined again.
 *)
(* Lambda.reduction.confluence *)
Theorem confluence
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Reduction t u -> Reduction t v -> forsome (w : Lambda), Reduction u w /\ Reduction v w.
Proof.
  intros t u v h k.
  (* A reduction and a parallel step from one term join, the parallel step
   * kept on the far side.
   *)
  lemma strip
    : forall (x : Lambda) (z : Lambda), Reduction x z
        -> forall (y : Lambda), Parallel x y
        -> forsome (w : Lambda), Reduction y w /\ Parallel z w.
  {
    intros x z r.
    simpl Reduction, Closure.Reflexive.T in &r.
    match &r with | e | chain end.
    - intros y p.
      exists &y.
      divide et impera.
      + ipso (reduction.reflexivity &y).
      + leibniz <- &e in |- *.
        ipso &p.
    - lemma base
        : forall (a : Lambda) (c : Lambda), Step a c
            -> forall (y : Lambda), Parallel a y
            -> forsome (w : Lambda), Reduction y w /\ Parallel c w.
      {
        intros a c s y p.
        let proof d := parallel.diamond &a &y &c &p (parallel.inclusion &a &c &s).
        match &d with | w j end.
        match &j with | j1 j2 end.
        exists &w.
        divide et impera.
        + ipso (reduction.parallel &y &w &j1).
        + ipso &j2.
      }
      lemma more
        : forall (a : Lambda) (b : Lambda) (c : Lambda),
            Step a b -> Closure.Transitive Step b c
            -> (forall (y : Lambda), Parallel b y
                  -> forsome (w : Lambda), Reduction y w /\ Parallel c w)
            -> forall (y : Lambda), Parallel a y
            -> forsome (w : Lambda), Reduction y w /\ Parallel c w.
      {
        intros a b c s rest IH y p.
        let proof d := parallel.diamond &a &y &b &p (parallel.inclusion &a &b &s).
        match &d with | w1 j end.
        match &j with | j1 j2 end.
        let proof g := &IH &w1 &j2.
        match &g with | w l end.
        match &l with | l1 l2 end.
        exists &w.
        divide et impera.
        + ipso (reduction.transitivity &y &w1 &w (reduction.parallel &y &w1 &j1) &l1).
        + ipso &l2.
      }
      ipso
        (Closure.Transitive.induction Lambda Step
          (fun (a : Lambda) (c : Lambda) .
            forall (y : Lambda), Parallel a y
              -> forsome (w : Lambda), Reduction y w /\ Parallel c w)
          &base &more &x &z &chain).
  }
  simpl Reduction, Closure.Reflexive.T in &h.
  match &h with | e | chain end.
  - exists &v.
    divide et impera.
    + leibniz <- &e in |- *.
      ipso &k.
    + ipso (reduction.reflexivity &v).
  - lemma base
      : forall (a : Lambda) (c : Lambda), Step a c
          -> forall (y : Lambda), Reduction a y
          -> forsome (w : Lambda), Reduction c w /\ Reduction y w.
    {
      intros a c s y r.
      let proof d := &strip &a &y &r &c (parallel.inclusion &a &c &s).
      match &d with | w j end.
      match &j with | j1 j2 end.
      exists &w.
      divide et impera.
      + ipso &j1.
      + ipso (reduction.parallel &y &w &j2).
    }
    lemma more
      : forall (a : Lambda) (b : Lambda) (c : Lambda),
          Step a b -> Closure.Transitive Step b c
          -> (forall (y : Lambda), Reduction b y
                -> forsome (w : Lambda), Reduction c w /\ Reduction y w)
          -> forall (y : Lambda), Reduction a y
          -> forsome (w : Lambda), Reduction c w /\ Reduction y w.
    {
      intros a b c s rest IH y r.
      let proof d := &strip &a &y &r &b (parallel.inclusion &a &b &s).
      match &d with | w1 j end.
      match &j with | j1 j2 end.
      let proof g := &IH &w1 &j1.
      match &g with | w l end.
      match &l with | l1 l2 end.
      exists &w.
      divide et impera.
      + ipso &l1.
      + ipso (reduction.transitivity &y &w1 &w (reduction.parallel &y &w1 &j2) &l2).
    }
    ipso
      (Closure.Transitive.induction Lambda Step
        (fun (a : Lambda) (c : Lambda) .
          forall (y : Lambda), Reduction a y
            -> forsome (w : Lambda), Reduction c w /\ Reduction y w)
        &base &more &t &u &chain &v &k).
Qed.

End reduction. (* Lambda.reduction *)

End Lambda. (* Lambda *)

Abbreviation Lambda := Lambda.T.
