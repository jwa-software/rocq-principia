(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Language.Binding.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Induction.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Increment.

#[local]
Unset Elimination Schemes.

(* The grammar of a term written between [\lambda<{] and [}>], and of a simple
 * type written between [\simple<{] and [}>].
 *)
Declare Custom Entry lambda.
Declare Custom Entry lambda_type.

Module Lambda. (* Lambda *)

(* A term of the lambda calculus without types. [Index n] is the variable
 * bound [n] binders out: [fun x . fun y . x y], written
 * [lambda . lambda . 1 0] with indices, is
 * [Abstraction (Abstraction (Application (Index 1) (Index 0)))].
 *)
(* Lambda.T *)
Inductive T : \Universe :=
  | Index       : \Nat0 -> T
  | Application : T -> T -> T
  | Abstraction : T -> T.

#[export]
Abbreviation Lambda := T.

(* [fun x . fun y . x y] is written [\lambda<{ lambda . lambda . 1 0 }>]: the body
 * of [lambda .] reaches as far right as it can, and an application groups to
 * the left. [lambda] becomes a keyword.
 *)

#[global]
Notation "\lambda<{ t }>" := t (t custom lambda at level 99)
  : principia_type_scope.

#[global]
Notation "( t )" := t (in custom lambda at level 0, t custom lambda at level 99).

#[global]
Notation "n" := (Lambda.Index n%n0) (in custom lambda at level 0, n bigint).

#[global]
Notation "f u" := (Lambda.Application f u) (in custom lambda at level 10, left associativity).

#[global]
Notation "'lambda' '.' b" := (Lambda.Abstraction b)
  (in custom lambda at level 90, b custom lambda at level 99).

(* The eliminator that [match ... per] takes, written out. An application has
 * two subterms, so its step takes two hypotheses, each stated right after the
 * subterm it is about.
 *)
(* Lambda.induction *)
Definition induction
  : \forall (P : Lambda -> \Prop),
      (\forall (n : \Nat0), P (Lambda.Index n)) ->
      (\forall (f : Lambda), P f ->
        \forall (u : Lambda), P u -> P (Lambda.Application f u)) ->
      (\forall (b : Lambda), P b -> P (Lambda.Abstraction b)) ->
      (\forall (t : Lambda), P t)
  := \fun (P : Lambda -> \Prop)
      (index : \forall (n : \Nat0), P (Lambda.Index n))
      (application : \forall (f : Lambda), P f ->
        \forall (u : Lambda), P u -> P (Lambda.Application f u))
      (abstraction : \forall (b : Lambda), P b -> P (Lambda.Abstraction b)) .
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
(* [(\Nat0 -> \Nat0) -> Lambda -> Lambda] *)
Definition rename := \fun (r : \Nat0 -> \Nat0) (t : Lambda) .
  (fix go (r : \Nat0 -> \Nat0) (t : Lambda) (k : Lambda -> Lambda) : Lambda :=
    match t with
    | Lambda.Index n         => k (Lambda.Index (r n))
    | Lambda.Application f u =>
        go r f (\fun (f' : Lambda) . go r u (\fun (u' : Lambda) . k (Lambda.Application f' u')))
    | Lambda.Abstraction b   =>
        go (Binding.De.Bruijn.lift r) b (\fun (b' : Lambda) . k (Lambda.Abstraction b'))
    end)
    r t (\fun (t' : Lambda) . t').

#[global]
Arguments rename : simpl never.

(* A substitution used under one more binder: [0] stays a variable, and the
 * term for [n \add 1] is the term for [n] with its free variables one further.
 *)
(* Lambda.lift *)
(* [(\Nat0 -> Lambda) -> \Nat0 -> Lambda] *)
Definition lift := \fun (s : \Nat0 -> Lambda) .
  Binding.De.Bruijn.extend
    (Lambda.Index Nat0.Zero) (\fun (n : \Nat0) . rename (\increment) (s n)).

(* Every free variable [n] replaced by [s n] at once; under a binder [s] is
 * lifted.
 *)
(* Lambda.substitute *)
(* [(\Nat0 -> Lambda) -> Lambda -> Lambda] *)
Definition substitute := \fun (s : \Nat0 -> Lambda) (t : Lambda) .
  (fix go (s : \Nat0 -> Lambda) (t : Lambda) (k : Lambda -> Lambda) : Lambda :=
    match t with
    | Lambda.Index n         => k (s n)
    | Lambda.Application f u =>
        go s f (\fun (f' : Lambda) . go s u (\fun (u' : Lambda) . k (Lambda.Application f' u')))
    | Lambda.Abstraction b   => go (lift s) b (\fun (b' : Lambda) . k (Lambda.Abstraction b'))
    end)
    s t (\fun (t' : Lambda) . t').

#[global]
Arguments substitute : simpl never.

(* [b] with [u] put for its variable [0], and every other free variable of
 * [b] one nearer: what [(fun . b) u] computes to.
 *)
(* Lambda.instantiate *)
(* [Lambda -> Lambda -> Lambda] *)
Definition instantiate := \fun (u : Lambda) (b : Lambda) .
  substitute (Binding.De.Bruijn.extend u Lambda.Index) b.

(* One step of computation, at any place in a term: an abstraction applied to
 * an argument becomes its body with the argument put for its variable.
 *)
Module Step. (* Lambda.Step *)

(* Lambda.Step.T *)
Inductive T : Lambda -> Lambda -> \Prop :=
  | contraction
      : \forall (b : Lambda) (u : Lambda),
          T (Lambda.Application (Lambda.Abstraction b) u) (instantiate u b)
  | function
      : \forall (f : Lambda) (f' : Lambda) (u : Lambda),
          T f f' -> T (Lambda.Application f u) (Lambda.Application f' u)
  | argument
      : \forall (f : Lambda) (u : Lambda) (u' : Lambda),
          T u u' -> T (Lambda.Application f u) (Lambda.Application f u')
  | body
      : \forall (b : Lambda) (b' : Lambda),
          T b b' -> T (Lambda.Abstraction b) (Lambda.Abstraction b').

(* The eliminator that [match ... per] takes, written out. Each step inside
 * a term is followed by the hypothesis about it.
 *)
(* Lambda.Step.induction *)
Definition induction
  : \forall (P : Lambda -> Lambda -> \Prop),
      (\forall (b : Lambda) (u : Lambda),
        P (Lambda.Application (Lambda.Abstraction b) u) (instantiate u b)) ->
      (\forall (f : Lambda) (f' : Lambda) (u : Lambda), T f f' -> P f f' ->
        P (Lambda.Application f u) (Lambda.Application f' u)) ->
      (\forall (f : Lambda) (u : Lambda) (u' : Lambda), T u u' -> P u u' ->
        P (Lambda.Application f u) (Lambda.Application f u')) ->
      (\forall (b : Lambda) (b' : Lambda), T b b' -> P b b' ->
        P (Lambda.Abstraction b) (Lambda.Abstraction b')) ->
      \forall (t : Lambda) (t' : Lambda), T t t' -> P t t'
  := \fun (P : Lambda -> Lambda -> \Prop)
      (contracting : \forall (b : Lambda) (u : Lambda),
        P (Lambda.Application (Lambda.Abstraction b) u) (instantiate u b))
      (in_function : \forall (f : Lambda) (f' : Lambda) (u : Lambda), T f f' -> P f f' ->
        P (Lambda.Application f u) (Lambda.Application f' u))
      (in_argument : \forall (f : Lambda) (u : Lambda) (u' : Lambda), T u u' -> P u u' ->
        P (Lambda.Application f u) (Lambda.Application f u'))
      (in_body : \forall (b : Lambda) (b' : Lambda), T b b' -> P b b' ->
        P (Lambda.Abstraction b) (Lambda.Abstraction b')) .
      fix go (t : Lambda) (t' : Lambda) (h : T t t') {struct h} : P t t' :=
        match h in T a c return P a c with
        | contraction b u    => contracting b u
        | function f f' u s  => in_function f f' u s (go f f' s)
        | argument f u u' s  => in_argument f u u' s (go u u' s)
        | body b b' s        => in_body b b' s (go b b' s)
        end.

End Step. (* Lambda.Step *)

#[export]
Abbreviation Step := Step.T.

(* Zero steps of computation or more. *)
(* Lambda.Reduction *)
(* [Lambda -> Lambda -> \Prop] *)
Definition Reduction := \fun (t : Lambda) (u : Lambda) .
  Closure.Reflexive (Closure.Transitive Step) t u.

(* A parallel step: any of the redexes a term has at the start contracted at
 * once, each in its own place, and none that a contraction makes.
 *)
Module Parallel. (* Lambda.Parallel *)

(* Lambda.Parallel.T *)
Inductive T : Lambda -> Lambda -> \Prop :=
  | index : \forall (n : \Nat0), T (Lambda.Index n) (Lambda.Index n)
  | application
      : \forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
          T f f' -> T u u' -> T (Lambda.Application f u) (Lambda.Application f' u')
  | abstraction
      : \forall (b : Lambda) (b' : Lambda),
          T b b' -> T (Lambda.Abstraction b) (Lambda.Abstraction b')
  | contraction
      : \forall (b : Lambda) (b' : Lambda) (u : Lambda) (u' : Lambda),
          T b b' -> T u u' -> T (Lambda.Application (Lambda.Abstraction b) u) (instantiate u' b').

(* The eliminator that [match ... per] takes, written out. Each parallel step
 * of a part is followed by the hypothesis about it.
 *)
(* Lambda.Parallel.induction *)
Definition induction
  : \forall (P : Lambda -> Lambda -> \Prop),
      (\forall (n : \Nat0), P (Lambda.Index n) (Lambda.Index n)) ->
      (\forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
        T f f' -> P f f' -> T u u' -> P u u' ->
        P (Lambda.Application f u) (Lambda.Application f' u')) ->
      (\forall (b : Lambda) (b' : Lambda), T b b' -> P b b' ->
        P (Lambda.Abstraction b) (Lambda.Abstraction b')) ->
      (\forall (b : Lambda) (b' : Lambda) (u : Lambda) (u' : Lambda),
        T b b' -> P b b' -> T u u' -> P u u' ->
        P (Lambda.Application (Lambda.Abstraction b) u) (instantiate u' b')) ->
      \forall (t : Lambda) (t' : Lambda), T t t' -> P t t'
  := \fun (P : Lambda -> Lambda -> \Prop)
      (at_index : \forall (n : \Nat0), P (Lambda.Index n) (Lambda.Index n))
      (at_application : \forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
        T f f' -> P f f' -> T u u' -> P u u' ->
        P (Lambda.Application f u) (Lambda.Application f' u'))
      (at_abstraction : \forall (b : Lambda) (b' : Lambda), T b b' -> P b b' ->
        P (Lambda.Abstraction b) (Lambda.Abstraction b'))
      (at_contraction : \forall (b : Lambda) (b' : Lambda) (u : Lambda) (u' : Lambda),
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

#[export]
Abbreviation Parallel := Parallel.T.

(* Every redex of [t] contracted at once, inner ones first: Takahashi's
 * complete development. The development of an abstraction is an abstraction,
 * so a redex finds its developed body in [f'].
 *)
(* Lambda.develop *)
(* [Lambda -> Lambda] *)
Definition develop := \fun (t : Lambda) .
  (fix go (t : Lambda) (k : Lambda -> Lambda) : Lambda :=
    match t with
    | Lambda.Index n         => k (Lambda.Index n)
    | Lambda.Application f u =>
        go f (\fun (f' : Lambda) . go u (\fun (u' : Lambda) .
          k (match f, f' with
             | Lambda.Abstraction _, Lambda.Abstraction b' => instantiate u' b'
             | _,                    _                     => Lambda.Application f' u'
             end)))
    | Lambda.Abstraction b   => go b (\fun (b' : Lambda) . k (Lambda.Abstraction b'))
    end)
    t (\fun (t' : Lambda) . t').

#[global]
Arguments develop : simpl never.

Module Normalizing. (* Lambda.Normalizing *)

(* Every reduction from [t] ends: no chain of steps from [t] goes on for ever. *)
(* Lambda.Normalizing.Strong *)
(* [Lambda -> \Prop] *)
Definition Strong := \fun (t : Lambda) .
  Accessible (\fun (u : Lambda) (v : Lambda) . Step v u) t.

End Normalizing. (* Lambda.Normalizing *)

(* A term that is not an abstraction: applied to an argument, it makes no
 * redex at the top.
 *)
(* Lambda.Neutral *)
(* [Lambda -> \Prop] *)
Definition Neutral := \fun (t : Lambda) .
  match t with
  | Lambda.Abstraction _ => \Falsum
  | _                    => \Verum
  end.

Module Law. (* Lambda.Law *)

(* [extend] at an index one more than [n] reads its second argument at [n],
 * whatever [n] is.
 *)
(* Lambda.Law.extension_increment *)
#[local]
Lemma extension_increment
  : \forall {A : \Universe} (a : A) (s : \Nat0 -> A) (n : \Nat0),
      Binding.De.Bruijn.extend a s (\increment n) = s n.
Proof.
  intros A a s n.
  match &n with | | p end; quod idem est.
Qed.

(* Binding.De.Bruijn.lift at an index one more than [n]. *)
(* Lambda.Law.renaming_lift_increment *)
#[local]
Lemma renaming_lift_increment
  : \forall (r : \Nat0 -> \Nat0) (n : \Nat0),
      Binding.De.Bruijn.lift r (\increment n) = (\increment (r n)).
Proof.
  intros r n.
  ipso (extension_increment Nat0.Zero (\fun (j : \Nat0) . \increment (&r j)) &n).
Qed.

(* [lift] at an index one more than [n]. *)
(* Lambda.Law.lift_increment *)
#[local]
Lemma lift_increment
  : \forall (s : \Nat0 -> Lambda) (n : \Nat0),
      lift s (\increment n) = rename (\increment) (s n).
Proof.
  intros s n.
  let proof facto
    := extension_increment
      (Lambda.Index Nat0.Zero) (\fun (j : \Nat0) . rename (\increment) (&s j)) &n.
  ipso facto.
Qed.

(* A fact at every index follows from the fact at [0] and at every [n \add 1]. *)
(* Lambda.Law.index_cases *)
#[local]
Lemma index_cases
  : \forall (P : \Nat0 -> \Prop),
      P Nat0.Zero -> (\forall (m : \Nat0), P (\increment m)) -> \forall (n : \Nat0), P n.
Proof.
  intros P zero step n.
  match &n with | | p end.
  - ipso &zero.
  - match &p with | | q end.
    + ipso (&step Nat0.Zero).
    + ipso (&step (Nat0.Positive &q)).
Qed.

Module substitution1. (* Lambda.Law.substitution *)

(* The loop of [substitute] hands the term [substitute] gives to its continuation. *)
#[local]
Lemma loop
  : \forall (t : Lambda) (s : \Nat0 -> Lambda) (k : Lambda -> Lambda),
      (fix go (s : \Nat0 -> Lambda) (t : Lambda) (k : Lambda -> Lambda) : Lambda :=
        match t with
        | Lambda.Index n         => k (s n)
        | Lambda.Application f u =>
            go s f (\fun (f' : Lambda) . go s u (\fun (u' : Lambda) . k (Lambda.Application f' u')))
        | Lambda.Abstraction b   => go (lift s) b (\fun (b' : Lambda) . k (Lambda.Abstraction b'))
        end)
        s t k
      = k (substitute s t).
Proof.
  intro t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction;
    intros s k.
  - quod idem est.
  - ipso (trans (trans (&IHf _ _), (&IHu _ _)), (symm (congru &k, (trans (&IHf _ _), (&IHu _ _))))).
  - ipso (trans (&IHb _ _), (symm (congru &k, (&IHb _ _)))).
Qed.

Module case. (* Lambda.Law.substitution.case *)

(* Lambda.Law.substitution.case.base *)
Theorem base : \forall (s : \Nat0 -> Lambda) (n : \Nat0), substitute s (Lambda.Index n) = s n.
Proof.
  intros s n.
  quod idem est.
Qed.

Module recurrence. (* Lambda.Law.substitution.case.recurrence *)

(* Lambda.Law.substitution.case.recurrence.application *)
Theorem application
  : \forall (s : \Nat0 -> Lambda) (f : Lambda) (u : Lambda),
      substitute s (Lambda.Application f u)
      = Lambda.Application (substitute s f) (substitute s u).
Proof.
  intros s f u.
  ipso (trans (substitution1.loop &f &s _), (substitution1.loop &u &s _)).
Qed.

(* Lambda.Law.substitution.case.recurrence.abstraction *)
Theorem abstraction
  : \forall (s : \Nat0 -> Lambda) (b : Lambda),
      substitute s (Lambda.Abstraction b) = Lambda.Abstraction (substitute (lift s) b).
Proof.
  intros s b.
  ipso (substitution1.loop &b (lift &s) _).
Qed.

End recurrence. (* Lambda.Law.substitution.case.recurrence *)

End case. (* Lambda.Law.substitution.case *)

End substitution1. (* Lambda.Law.substitution *)

Module renaming. (* Lambda.Law.renaming *)

(* The loop of [rename] hands the term [rename] gives to its continuation. *)
#[local]
Lemma loop
  : \forall (t : Lambda) (r : \Nat0 -> \Nat0) (k : Lambda -> Lambda),
      (fix go (r : \Nat0 -> \Nat0) (t : Lambda) (k : Lambda -> Lambda) : Lambda :=
        match t with
        | Lambda.Index n         => k (Lambda.Index (r n))
        | Lambda.Application f u =>
            go r f (\fun (f' : Lambda) . go r u (\fun (u' : Lambda) . k (Lambda.Application f' u')))
        | Lambda.Abstraction b   =>
            go (Binding.De.Bruijn.lift r) b (\fun (b' : Lambda) . k (Lambda.Abstraction b'))
        end)
        r t k
      = k (rename r t).
Proof.
  intro t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction;
    intros r k.
  - quod idem est.
  - ipso (trans (trans (&IHf _ _), (&IHu _ _)), (symm (congru &k, (trans (&IHf _ _), (&IHu _ _))))).
  - ipso (trans (&IHb _ _), (symm (congru &k, (&IHb _ _)))).
Qed.

Module case. (* Lambda.Law.renaming.case *)

(* Lambda.Law.renaming.case.base *)
Theorem base
  : \forall (r : \Nat0 -> \Nat0) (n : \Nat0), rename r (Lambda.Index n) = Lambda.Index (r n).
Proof.
  intros r n.
  quod idem est.
Qed.

Module recurrence. (* Lambda.Law.renaming.case.recurrence *)

(* Lambda.Law.renaming.case.recurrence.application *)
Theorem application
  : \forall (r : \Nat0 -> \Nat0) (f : Lambda) (u : Lambda),
      rename r (Lambda.Application f u) = Lambda.Application (rename r f) (rename r u).
Proof.
  intros r f u.
  ipso (trans (renaming.loop &f &r _), (renaming.loop &u &r _)).
Qed.

(* Lambda.Law.renaming.case.recurrence.abstraction *)
Theorem abstraction
  : \forall (r : \Nat0 -> \Nat0) (b : Lambda),
      rename r (Lambda.Abstraction b)
      = Lambda.Abstraction (rename (Binding.De.Bruijn.lift r) b).
Proof.
  intros r b.
  ipso (renaming.loop &b (Binding.De.Bruijn.lift &r) _).
Qed.

End recurrence. (* Lambda.Law.renaming.case.recurrence *)

End case. (* Lambda.Law.renaming.case *)

(* Lambda.Law.renaming.extensionality *)
Theorem extensionality
  : \forall (r : \Nat0 -> \Nat0) (r' : \Nat0 -> \Nat0),
      (\forall (n : \Nat0), r n = r' n) -> \forall (t : Lambda), rename r t = rename r' t.
Proof.
  intros r r' e t.
  extros &r &r' &e.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - intros r r' e.
    ipso (congru Lambda.Index, (&e &n)).
  - intros r r' e.
    leibniz
      -> (renaming.case.recurrence.application &r &f &u),
      -> (renaming.case.recurrence.application &r' &f &u)
      in |- *.
    leibniz
      -> (&IHf &r &r' &e),
      -> (&IHu &r &r' &e)
      in |- *.
    quod idem est.
  - intros r r' e.
    lemma lifted
      : \forall (n : \Nat0), Binding.De.Bruijn.lift &r n = Binding.De.Bruijn.lift &r' n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end.
        + ipso (congru (\increment), (&e Nat0.Zero)).
        + ipso (congru (\increment), (&e (Nat0.Positive &q))).
    }
    let proof facto
      := congru Lambda.Abstraction,
        (&IHb (Binding.De.Bruijn.lift &r) (Binding.De.Bruijn.lift &r') &lifted).
    leibniz
      -> (renaming.case.recurrence.abstraction &r &b),
      -> (renaming.case.recurrence.abstraction &r' &b)
      in |- *.
    ipso facto.
Qed.

(* Lambda.Law.renaming.identity *)
Theorem identity : \forall (t : Lambda), rename (\fun (n : \Nat0) . n) t = t.
Proof.
  intros t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - quod idem est.
  - leibniz (renaming.case.recurrence.application (\fun (n : \Nat0) . n) &f &u) in |- *.
    leibniz
      -> &IHf,
      -> &IHu
      in |- *.
    quod idem est.
  - lemma lifted
      : \forall (n : \Nat0), Binding.De.Bruijn.lift (\fun (m : \Nat0) . m) n = n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end; quod idem est.
    }
    leibniz (renaming.case.recurrence.abstraction (\fun (n : \Nat0) . n) &b) in |- *.
    leibniz
      -> (renaming.extensionality
        (Binding.De.Bruijn.lift (\fun (m : \Nat0) . m)) (\fun (m : \Nat0) . m) &lifted &b),
      -> &IHb
      in |- *.
    quod idem est.
Qed.

(* Lambda.Law.renaming.composition *)
Theorem composition
  : \forall (r : \Nat0 -> \Nat0) (r' : \Nat0 -> \Nat0) (t : Lambda),
      rename r (rename r' t) = rename (\fun (n : \Nat0) . r (r' n)) t.
Proof.
  intros r r' t.
  extros &r &r'.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - intros r r'.
    quod idem est.
  - intros r r'.
    leibniz
      -> (renaming.case.recurrence.application &r' &f &u),
      -> (renaming.case.recurrence.application &r (rename &r' &f) (rename &r' &u)),
      -> (renaming.case.recurrence.application (\fun (n : \Nat0) . &r (&r' n)) &f &u)
      in |- *.
    leibniz
      -> (&IHf &r &r'),
      -> (&IHu &r &r')
      in |- *.
    quod idem est.
  - intros r r'.
    lemma lifted
      : \forall (n : \Nat0),
          Binding.De.Bruijn.lift &r (Binding.De.Bruijn.lift &r' n)
          = Binding.De.Bruijn.lift (\fun (m : \Nat0) . &r (&r' m)) n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end.
        + ipso (renaming_lift_increment &r (&r' Nat0.Zero)).
        + ipso (renaming_lift_increment &r (&r' (Nat0.Positive &q))).
    }
    leibniz
      -> (renaming.case.recurrence.abstraction &r' &b),
      -> (renaming.case.recurrence.abstraction &r (rename (Binding.De.Bruijn.lift &r') &b)),
      -> (renaming.case.recurrence.abstraction (\fun (n : \Nat0) . &r (&r' n)) &b)
      in |- *.
    leibniz
      -> (&IHb (Binding.De.Bruijn.lift &r) (Binding.De.Bruijn.lift &r')),
      -> (renaming.extensionality
        (\fun (n : \Nat0) . Binding.De.Bruijn.lift &r (Binding.De.Bruijn.lift &r' n))
        (Binding.De.Bruijn.lift (\fun (m : \Nat0) . &r (&r' m)))
        &lifted &b)
      in |- *.
    quod idem est.
Qed.

Module composition. (* Lambda.Law.renaming.composition *)

(* Lambda.Law.renaming.composition.substitution *)
Theorem substitution
  : \forall (r : \Nat0 -> \Nat0) (s : \Nat0 -> Lambda) (t : Lambda),
      rename r (substitute s t) = substitute (\fun (n : \Nat0) . rename r (s n)) t.
Proof.
  lemma general
    : \forall (t : Lambda) (r : \Nat0 -> \Nat0) (s : \Nat0 -> Lambda) (z : \Nat0 -> Lambda),
        (\forall (n : \Nat0), z n = rename r (s n)) -> rename r (substitute s t) = substitute z t.
  {
    intros t.
    match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
      per Lambda.induction.
    - intros r s z e.
      ipso (&e &n).
    - intros r s z e.
      leibniz
        -> (substitution1.case.recurrence.application &s &f &u),
        -> (renaming.case.recurrence.application &r (substitute &s &f) (substitute &s &u)),
        -> (substitution1.case.recurrence.application &z &f &u)
        in |- *.
      leibniz
        -> (&IHf &r &s &z &e),
        -> (&IHu &r &s &z &e)
        in |- *.
      quod idem est.
    - intros r s z e.
      lemma moved
        : \forall (k : \Nat0),
            \increment (&r k) = Binding.De.Bruijn.lift &r (\increment k).
      {
        intros k.
        ipso (renaming_lift_increment &r &k).
      }
      lemma step
        : \forall (m : \Nat0),
            lift &z (\increment m)
            = rename (Binding.De.Bruijn.lift &r) (lift &s (\increment m)).
      {
        intros m.
        euclid lift &z (\increment &m)
          = rename (\increment) (&z &m)
              per lift_increment &z &m
          = rename (\increment) (rename &r (&s &m))
              per &e &m
          = rename (\fun (j : \Nat0) . \increment (&r j)) (&s &m)
              per renaming.composition (\increment) &r (&s &m)
          = rename (\fun (j : \Nat0) . Binding.De.Bruijn.lift &r (\increment j)) (&s &m)
              per renaming.extensionality
                    (\fun (j : \Nat0) . \increment (&r j))
                    (\fun (j : \Nat0) . Binding.De.Bruijn.lift &r (\increment j))
                    &moved (&s &m)
          = rename (Binding.De.Bruijn.lift &r) (rename (\increment) (&s &m))
              per renaming.composition (Binding.De.Bruijn.lift &r) (\increment) (&s &m)
          = rename (Binding.De.Bruijn.lift &r) (lift &s (\increment &m))
              per lift_increment &s &m.
      }
      lemma lifted
        : \forall (n : \Nat0), lift &z n = rename (Binding.De.Bruijn.lift &r) (lift &s n).
      {
        ipso (index_cases _ (refl _) &step).
      }
      let proof facto
        := congru Lambda.Abstraction,
          (&IHb (Binding.De.Bruijn.lift &r) (lift &s) (lift &z) &lifted).
      leibniz
        -> (substitution1.case.recurrence.abstraction &s &b),
        -> (renaming.case.recurrence.abstraction &r (substitute (lift &s) &b)),
        -> (substitution1.case.recurrence.abstraction &z &b)
        in |- *.
      ipso facto.
  }
  intros r s t.
  ipso (&general &t &r &s (\fun (n : \Nat0) . rename &r (&s n)) (\fun (n : \Nat0) . refl _)).
Qed.

End composition. (* Lambda.Law.renaming.composition *)

End renaming. (* Lambda.Law.renaming *)

Module substitution2. (* Lambda.Law.substitution *)

(* Lambda.Law.substitution.extensionality *)
Theorem extensionality
  : \forall (s : \Nat0 -> Lambda) (s' : \Nat0 -> Lambda),
      (\forall (n : \Nat0), s n = s' n) -> \forall (t : Lambda), substitute s t = substitute s' t.
Proof.
  intros s s' e t.
  extros &s &s' &e.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - intros s s' e.
    ipso (&e &n).
  - intros s s' e.
    leibniz
      -> (substitution1.case.recurrence.application &s &f &u),
      -> (substitution1.case.recurrence.application &s' &f &u)
      in |- *.
    leibniz
      -> (&IHf &s &s' &e),
      -> (&IHu &s &s' &e)
      in |- *.
    quod idem est.
  - intros s s' e.
    lemma lifted : \forall (n : \Nat0), lift &s n = lift &s' n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end.
        + ipso (congru (rename (\increment)), (&e Nat0.Zero)).
        + ipso (congru (rename (\increment)), (&e (Nat0.Positive &q))).
    }
    leibniz
      -> (substitution1.case.recurrence.abstraction &s &b),
      -> (substitution1.case.recurrence.abstraction &s' &b)
      in |- *.
    ipso (congru Lambda.Abstraction, (&IHb (lift &s) (lift &s') &lifted)).
Qed.

(* Lambda.Law.substitution.identity *)
Theorem identity : \forall (t : Lambda), substitute Lambda.Index t = t.
Proof.
  intros t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - quod idem est.
  - leibniz (substitution1.case.recurrence.application Lambda.Index &f &u) in |- *.
    leibniz
      -> &IHf,
      -> &IHu
      in |- *.
    quod idem est.
  - lemma lifted : \forall (n : \Nat0), lift Lambda.Index n = Lambda.Index n.
    {
      intros n.
      match &n with | | p end.
      - quod idem est.
      - match &p with | | q end; quod idem est.
    }
    leibniz (substitution1.case.recurrence.abstraction Lambda.Index &b) in |- *.
    leibniz
      -> (substitution2.extensionality (lift Lambda.Index) Lambda.Index &lifted &b),
      -> &IHb
      in |- *.
    quod idem est.
Qed.

Module composition. (* Lambda.Law.substitution.composition *)

(* Lambda.Law.substitution.composition.renaming *)
Theorem renaming
  : \forall (s : \Nat0 -> Lambda) (r : \Nat0 -> \Nat0) (t : Lambda),
      substitute s (rename r t) = substitute (\fun (n : \Nat0) . s (r n)) t.
Proof.
  lemma general
    : \forall (t : Lambda) (s : \Nat0 -> Lambda) (r : \Nat0 -> \Nat0) (z : \Nat0 -> Lambda),
        (\forall (n : \Nat0), z n = s (r n)) -> substitute s (rename r t) = substitute z t.
  {
    intros t.
    match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
      per Lambda.induction.
    - intros s r z e.
      ipso (&e &n).
    - intros s r z e.
      leibniz
        -> (renaming.case.recurrence.application &r &f &u),
        -> (substitution1.case.recurrence.application &s (rename &r &f) (rename &r &u)),
        -> (substitution1.case.recurrence.application &z &f &u)
        in |- *.
      leibniz
        -> (&IHf &s &r &z &e),
        -> (&IHu &s &r &z &e)
        in |- *.
      quod idem est.
    - intros s r z e.
      lemma step
        : \forall (m : \Nat0),
            lift &z (\increment m) = lift &s (Binding.De.Bruijn.lift &r (\increment m)).
      {
        intros m.
        euclid lift &z (\increment &m)
          = rename (\increment) (&z &m)
              per lift_increment &z &m
          = rename (\increment) (&s (&r &m))
              per &e &m
          = lift &s (\increment (&r &m))
              per lift_increment &s (&r &m)
          = lift &s (Binding.De.Bruijn.lift &r (\increment &m))
              per renaming_lift_increment &r &m.
      }
      lemma lifted
        : \forall (n : \Nat0), lift &z n = lift &s (Binding.De.Bruijn.lift &r n).
      {
        ipso (index_cases _ (refl _) &step).
      }
      let proof facto
        := congru Lambda.Abstraction,
          (&IHb (lift &s) (Binding.De.Bruijn.lift &r) (lift &z) &lifted).
      leibniz
        -> (renaming.case.recurrence.abstraction &r &b),
        -> (substitution1.case.recurrence.abstraction &s (rename (Binding.De.Bruijn.lift &r) &b)),
        -> (substitution1.case.recurrence.abstraction &z &b)
        in |- *.
      ipso facto.
  }
  intros s r t.
  ipso (&general &t &s &r (\fun (n : \Nat0) . &s (&r n)) (\fun (n : \Nat0) . refl _)).
Qed.

End composition. (* Lambda.Law.substitution.composition *)

(* Lambda.Law.substitution.composition *)
Theorem composition
  : \forall (s : \Nat0 -> Lambda) (s' : \Nat0 -> Lambda) (t : Lambda),
      substitute s (substitute s' t) = substitute (\fun (n : \Nat0) . substitute s (s' n)) t.
Proof.
  lemma general
    : \forall (t : Lambda) (s : \Nat0 -> Lambda) (s' : \Nat0 -> Lambda) (z : \Nat0 -> Lambda),
        (\forall (n : \Nat0), z n = substitute s (s' n))
        -> substitute s (substitute s' t) = substitute z t.
  {
    intros t.
    match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
      per Lambda.induction.
    - intros s s' z e.
      ipso (&e &n).
    - intros s s' z e.
      leibniz
        -> (substitution1.case.recurrence.application &s' &f &u),
        -> (substitution1.case.recurrence.application &s (substitute &s' &f) (substitute &s' &u)),
        -> (substitution1.case.recurrence.application &z &f &u)
        in |- *.
      leibniz
        -> (&IHf &s &s' &z &e),
        -> (&IHu &s &s' &z &e)
        in |- *.
      quod idem est.
    - intros s s' z e.
      lemma moved
        : \forall (k : \Nat0), rename (\increment) (&s k) = lift &s (\increment k).
      {
        intros k.
        ipso (lift_increment &s &k).
      }
      lemma step
        : \forall (m : \Nat0),
            lift &z (\increment m) = substitute (lift &s) (lift &s' (\increment m)).
      {
        intros m.
        euclid lift &z (\increment &m)
          = rename (\increment) (&z &m)
              per lift_increment &z &m
          = rename (\increment) (substitute &s (&s' &m))
              per &e &m
          = substitute (\fun (j : \Nat0) . rename (\increment) (&s j)) (&s' &m)
              per renaming.composition.substitution (\increment) &s (&s' &m)
          = substitute (\fun (j : \Nat0) . lift &s (\increment j)) (&s' &m)
              per substitution2.extensionality
                    (\fun (j : \Nat0) . rename (\increment) (&s j))
                    (\fun (j : \Nat0) . lift &s (\increment j))
                    &moved (&s' &m)
          = substitute (lift &s) (rename (\increment) (&s' &m))
              per substitution2.composition.renaming (lift &s) (\increment) (&s' &m)
          = substitute (lift &s) (lift &s' (\increment &m))
              per lift_increment &s' &m.
      }
      lemma lifted
        : \forall (n : \Nat0), lift &z n = substitute (lift &s) (lift &s' n).
      {
        ipso (index_cases _ (refl _) &step).
      }
      leibniz
        -> (substitution1.case.recurrence.abstraction &s' &b),
        -> (substitution1.case.recurrence.abstraction &s (substitute (lift &s') &b)),
        -> (substitution1.case.recurrence.abstraction &z &b)
        in |- *.
      ipso (congru Lambda.Abstraction, (&IHb (lift &s) (lift &s') (lift &z) &lifted)).
  }
  intros s s' t.
  let proof facto
    := &general &t &s &s' (\fun (n : \Nat0) . substitute &s (&s' n)) (\fun (n : \Nat0) . refl _).
  ipso facto.
Qed.

End substitution2. (* Lambda.Law.substitution *)

Module substitution := substitution1 <+ substitution2. (* Lambda.Law.substitution *)

Module instantiation. (* Lambda.Law.instantiation *)

(* Lambda.Law.instantiation.renaming *)
Theorem renaming
  : \forall (r : \Nat0 -> \Nat0) (u : Lambda) (b : Lambda),
      rename r (instantiate u b)
      = instantiate (rename r u) (rename (Binding.De.Bruijn.lift r) b).
Proof.
  intros r u b.
  lemma step
    : \forall (m : \Nat0),
        rename &r (Binding.De.Bruijn.extend &u Lambda.Index (\increment m))
        = Binding.De.Bruijn.extend (rename &r &u) Lambda.Index
            (Binding.De.Bruijn.lift &r (\increment m)).
  {
    intros m.
    euclid rename &r (Binding.De.Bruijn.extend &u Lambda.Index (\increment &m))
      = rename &r (Lambda.Index &m)
          per extension_increment &u Lambda.Index &m
      = Binding.De.Bruijn.extend (rename &r &u) Lambda.Index (\increment (&r &m))
          per extension_increment (rename &r &u) Lambda.Index (&r &m)
      = Binding.De.Bruijn.extend (rename &r &u) Lambda.Index
          (Binding.De.Bruijn.lift &r (\increment &m))
          per renaming_lift_increment &r &m.
  }
  lemma pointwise
    : \forall (n : \Nat0),
        rename &r (Binding.De.Bruijn.extend &u Lambda.Index n)
        = Binding.De.Bruijn.extend (rename &r &u) Lambda.Index (Binding.De.Bruijn.lift &r n).
  {
    ipso (index_cases _ (refl _) &step).
  }
  euclid rename &r (instantiate &u &b)
    = rename &r (substitute (Binding.De.Bruijn.extend &u Lambda.Index) &b)
        per definitionem
    = substitute (\fun (n : \Nat0) . rename &r (Binding.De.Bruijn.extend &u Lambda.Index n)) &b
        per renaming.composition.substitution &r (Binding.De.Bruijn.extend &u Lambda.Index) &b
    = substitute
        (\fun (n : \Nat0) .
          Binding.De.Bruijn.extend (rename &r &u) Lambda.Index (Binding.De.Bruijn.lift &r n))
        &b
        per substitution.extensionality
              (\fun (n : \Nat0) . rename &r (Binding.De.Bruijn.extend &u Lambda.Index n))
              (\fun (n : \Nat0) .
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

(* Lambda.Law.instantiation.substitution *)
Theorem substitution
  : \forall (s : \Nat0 -> Lambda) (u : Lambda) (b : Lambda),
      substitute s (instantiate u b) = instantiate (substitute s u) (substitute (lift s) b).
Proof.
  intros s u b.
  lemma back
    : \forall (k : \Nat0),
        Lambda.Index k
        = Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index (\increment k).
  {
    intros k.
    ipso (extension_increment (substitute &s &u) Lambda.Index &k).
  }
  lemma step
    : \forall (m : \Nat0),
        substitute &s (Binding.De.Bruijn.extend &u Lambda.Index (\increment m))
        = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
            (lift &s (\increment m)).
  {
    intros m.
    euclid substitute &s (Binding.De.Bruijn.extend &u Lambda.Index (\increment &m))
      = substitute &s (Lambda.Index &m)
          per extension_increment &u Lambda.Index &m
      = substitute Lambda.Index (&s &m)
          per substitution.identity (&s &m)
      = substitute
          (\fun (k : \Nat0) .
            Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index (\increment k))
          (&s &m)
          per substitution.extensionality
                Lambda.Index
                (\fun (k : \Nat0) .
                  Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index (\increment k))
                &back (&s &m)
      = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
          (rename (\increment) (&s &m))
          per substitution.composition.renaming
                (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
                (\increment) (&s &m)
      = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
          (lift &s (\increment &m))
          per lift_increment &s &m.
  }
  lemma pointwise
    : \forall (n : \Nat0),
        substitute &s (Binding.De.Bruijn.extend &u Lambda.Index n)
        = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index) (lift &s n).
  {
    ipso (index_cases _ (refl _) &step).
  }
  euclid substitute &s (instantiate &u &b)
    = substitute &s (substitute (Binding.De.Bruijn.extend &u Lambda.Index) &b)
        per definitionem
    = substitute
        (\fun (n : \Nat0) . substitute &s (Binding.De.Bruijn.extend &u Lambda.Index n)) &b
        per substitution.composition &s (Binding.De.Bruijn.extend &u Lambda.Index) &b
    = substitute
        (\fun (n : \Nat0) .
          substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index) (lift &s n))
        &b
        per substitution.extensionality
              (\fun (n : \Nat0) . substitute &s (Binding.De.Bruijn.extend &u Lambda.Index n))
              (\fun (n : \Nat0) .
                substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index) (lift &s n))
              &pointwise &b
    = substitute (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index)
        (substitute (lift &s) &b)
        per substitution.composition
              (Binding.De.Bruijn.extend (substitute &s &u) Lambda.Index) (lift &s) &b
    = instantiate (substitute &s &u) (substitute (lift &s) &b)
        per definitionem.
Qed.

(* An instantiation after a lifted substitution is one substitution, with [u]
 * at [0].
 *)
(* Lambda.Law.instantiation.lifted_substitution *)
#[local]
Lemma lifted_substitution
  : \forall (s : \Nat0 -> Lambda) (u : Lambda) (t : Lambda),
      instantiate u (substitute (lift s) t) = substitute (Binding.De.Bruijn.extend u s) t.
Proof.
  intros s u t.
  lemma back
    : \forall (k : \Nat0),
        Lambda.Index k = Binding.De.Bruijn.extend &u Lambda.Index (\increment k).
  {
    intros k.
    ipso (extension_increment &u Lambda.Index &k).
  }
  lemma step
    : \forall (m : \Nat0),
        substitute (Binding.De.Bruijn.extend &u Lambda.Index) (lift &s (\increment m))
        = Binding.De.Bruijn.extend &u &s (\increment m).
  {
    intros m.
    euclid substitute (Binding.De.Bruijn.extend &u Lambda.Index) (lift &s (\increment &m))
      = substitute (Binding.De.Bruijn.extend &u Lambda.Index) (rename (\increment) (&s &m))
          per lift_increment &s &m
      = substitute
          (\fun (k : \Nat0) . Binding.De.Bruijn.extend &u Lambda.Index (\increment k))
          (&s &m)
          per substitution.composition.renaming
                (Binding.De.Bruijn.extend &u Lambda.Index) (\increment) (&s &m)
      = substitute Lambda.Index (&s &m)
          per substitution.extensionality
                Lambda.Index
                (\fun (k : \Nat0) . Binding.De.Bruijn.extend &u Lambda.Index (\increment k))
                &back (&s &m)
      = &s &m
          per substitution.identity (&s &m)
      = Binding.De.Bruijn.extend &u &s (\increment &m)
          per extension_increment &u &s &m.
  }
  lemma pointwise
    : \forall (n : \Nat0),
        substitute (Binding.De.Bruijn.extend &u Lambda.Index) (lift &s n)
        = Binding.De.Bruijn.extend &u &s n.
  {
    ipso (index_cases _ (refl _) &step).
  }
  euclid instantiate &u (substitute (lift &s) &t)
    = substitute (Binding.De.Bruijn.extend &u Lambda.Index) (substitute (lift &s) &t)
        per definitionem
    = substitute
        (\fun (n : \Nat0) . substitute (Binding.De.Bruijn.extend &u Lambda.Index) (lift &s n)) &t
        per substitution.composition (Binding.De.Bruijn.extend &u Lambda.Index) (lift &s) &t
    = substitute (Binding.De.Bruijn.extend &u &s) &t
        per substitution.extensionality
              (\fun (n : \Nat0) . substitute (Binding.De.Bruijn.extend &u Lambda.Index) (lift &s n))
              (Binding.De.Bruijn.extend &u &s)
              &pointwise &t.
Qed.

End instantiation. (* Lambda.Law.instantiation *)

Module step. (* Lambda.Law.step *)

(* No step starts at an index. *)
(* Lambda.Law.step.from_index *)
#[local]
Lemma from_index : \forall (n : \Nat0) (u : Lambda), \neg Step (Lambda.Index n) u.
Proof.
  intros n u h.
  let proof facto
    := Step.induction
      (\fun (x : Lambda) (y : Lambda) .
        match x with
        | Lambda.Index _ => \Falsum
        | _              => \Verum
        end)
      (\fun (b : Lambda) (a : Lambda) . \verum)
      (\fun (f : Lambda) (f' : Lambda) (a : Lambda) _ _ . \verum)
      (\fun (f : Lambda) (a : Lambda) (a' : Lambda) _ _ . \verum)
      (\fun (b : Lambda) (b' : Lambda) _ _ . \verum)
      (Lambda.Index &n) &u &h.
  ipso facto.
Qed.

(* A step from an application contracts it, or steps in its function, or
 * steps in its argument.
 *)
(* Lambda.Law.step.from_application *)
#[local]
Lemma from_application
  : \forall (f : Lambda) (u : Lambda) (v : Lambda),
      Step (Lambda.Application f u) v
      -> (\forsome (b : Lambda), f = Lambda.Abstraction b \Conjunction v = instantiate u b)
        \Disjunction (\forsome (f' : Lambda), Step f f' \Conjunction v = Lambda.Application f' u)
        \Disjunction (\forsome (u' : Lambda), Step u u' \Conjunction v = Lambda.Application f u').
Proof.
  intros f u v h.
  let proof facto
    := Step.induction
      (\fun (x : Lambda) (y : Lambda) .
        match x with
        | Lambda.Application g a =>
            (\forsome (b : Lambda), g = Lambda.Abstraction b \Conjunction y = instantiate a b)
            \Disjunction
              (\forsome (g' : Lambda), Step g g' \Conjunction y = Lambda.Application g' a)
            \Disjunction
              (\forsome (a' : Lambda), Step a a' \Conjunction y = Lambda.Application g a')
        | _ => \Verum
        end)
      (\fun (b : Lambda) (a : Lambda) .
        (Exists.introduction b ((refl _) \conj (refl _))) \disj _)
      (\fun (g : Lambda) (g' : Lambda) (a : Lambda) (s : Step g g') _ .
        _ \disj ((Exists.introduction g' (s \conj (refl _))) \disj _))
      (\fun (g : Lambda) (a : Lambda) (a' : Lambda) (s : Step a a') _ .
        _ \disj (_ \disj (Exists.introduction a' (s \conj (refl _)))))
      (\fun (b : Lambda) (b' : Lambda) _ _ . \verum)
      (Lambda.Application &f &u) &v &h.
  ipso facto.
Qed.

(* A step from an abstraction is a step in its body. *)
(* Lambda.Law.step.from_abstraction *)
#[local]
Lemma from_abstraction
  : \forall (b : Lambda) (v : Lambda),
      Step (Lambda.Abstraction b) v
      -> \forsome (b' : Lambda), Step b b' \Conjunction v = Lambda.Abstraction b'.
Proof.
  intros b v h.
  let proof facto
    := Step.induction
      (\fun (x : Lambda) (y : Lambda) .
        match x with
        | Lambda.Abstraction c =>
            \forsome (c' : Lambda), Step c c' \Conjunction y = Lambda.Abstraction c'
        | _                    => \Verum
        end)
      (\fun (c : Lambda) (a : Lambda) . \verum)
      (\fun (f : Lambda) (f' : Lambda) (a : Lambda) _ _ . \verum)
      (\fun (f : Lambda) (a : Lambda) (a' : Lambda) _ _ . \verum)
      (\fun (c : Lambda) (c' : Lambda) (s : Step c c') _ .
        Exists.introduction c' (s \conj (refl _)))
      (Lambda.Abstraction &b) &v &h.
  ipso facto.
Qed.

(* Lambda.Law.step.renaming *)
Theorem renaming
  : \forall (r : \Nat0 -> \Nat0) (t : Lambda) (u : Lambda),
      Step t u -> Step (rename r t) (rename r u).
Proof.
  intros r t u h.
  lemma contracting
    : \forall (b : Lambda) (a : Lambda) (r : \Nat0 -> \Nat0),
        Step (rename r (Lambda.Application (Lambda.Abstraction b) a)) (rename r (instantiate a b)).
  {
    intros b a q.
    leibniz
      -> (renaming.case.recurrence.application &q (Lambda.Abstraction &b) &a),
      -> (renaming.case.recurrence.abstraction &q &b)
      in |- *.
    leibniz (instantiation.renaming &q &a &b) in |- *.
    ipso (Step.contraction (rename (Binding.De.Bruijn.lift &q) &b) (rename &q &a)).
  }
  lemma function
    : \forall (f : Lambda) (f' : Lambda) (a : Lambda),
        Step f f'
        -> (\forall (q : \Nat0 -> \Nat0), Step (rename q f) (rename q f'))
        -> \forall (q : \Nat0 -> \Nat0),
          Step (rename q (Lambda.Application f a)) (rename q (Lambda.Application f' a)).
  {
    intros f f' a step IH q.
    leibniz
      -> (renaming.case.recurrence.application &q &f &a),
      -> (renaming.case.recurrence.application &q &f' &a)
      in |- *.
    ipso (Step.function (rename &q &f) (rename &q &f') (rename &q &a) (&IH &q)).
  }
  lemma argument
    : \forall (f : Lambda) (a : Lambda) (a' : Lambda),
        Step a a'
        -> (\forall (q : \Nat0 -> \Nat0), Step (rename q a) (rename q a'))
        -> \forall (q : \Nat0 -> \Nat0),
          Step (rename q (Lambda.Application f a)) (rename q (Lambda.Application f a')).
  {
    intros f a a' step IH q.
    leibniz
      -> (renaming.case.recurrence.application &q &f &a),
      -> (renaming.case.recurrence.application &q &f &a')
      in |- *.
    ipso (Step.argument (rename &q &f) (rename &q &a) (rename &q &a') (&IH &q)).
  }
  lemma body
    : \forall (b : Lambda) (b' : Lambda),
        Step b b'
        -> (\forall (q : \Nat0 -> \Nat0), Step (rename q b) (rename q b'))
        -> \forall (q : \Nat0 -> \Nat0),
          Step (rename q (Lambda.Abstraction b)) (rename q (Lambda.Abstraction b')).
  {
    intros b b' step IH q.
    leibniz
      -> (renaming.case.recurrence.abstraction &q &b),
      -> (renaming.case.recurrence.abstraction &q &b')
      in |- *.
    let proof facto
      := Step.body
          (rename (Binding.De.Bruijn.lift &q) &b) (rename (Binding.De.Bruijn.lift &q) &b')
          (&IH (Binding.De.Bruijn.lift &q)).
    ipso facto.
  }
  let proof facto
    := Step.induction
      (\fun (x : Lambda) (y : Lambda) . \forall (q : \Nat0 -> \Nat0),
        Step (rename q x) (rename q y))
      &contracting &function &argument &body &t &u &h &r.
  ipso facto.
Qed.

(* Lambda.Law.step.substitution *)
Theorem substitution
  : \forall (s : \Nat0 -> Lambda) (t : Lambda) (u : Lambda),
      Step t u -> Step (substitute s t) (substitute s u).
Proof.
  intros s t u h.
  lemma contracting
    : \forall (b : Lambda) (a : Lambda) (s : \Nat0 -> Lambda),
        Step
          (substitute s (Lambda.Application (Lambda.Abstraction b) a))
          (substitute s (instantiate a b)).
  {
    intros b a z.
    leibniz
      -> (substitution.case.recurrence.application &z (Lambda.Abstraction &b) &a),
      -> (substitution.case.recurrence.abstraction &z &b)
      in |- *.
    leibniz (instantiation.substitution &z &a &b) in |- *.
    ipso (Step.contraction (substitute (lift &z) &b) (substitute &z &a)).
  }
  lemma function
    : \forall (f : Lambda) (f' : Lambda) (a : Lambda),
        Step f f'
        -> (\forall (z : \Nat0 -> Lambda), Step (substitute z f) (substitute z f'))
        -> \forall (z : \Nat0 -> Lambda),
          Step (substitute z (Lambda.Application f a)) (substitute z (Lambda.Application f' a)).
  {
    intros f f' a step IH z.
    leibniz
      -> (substitution.case.recurrence.application &z &f &a),
      -> (substitution.case.recurrence.application &z &f' &a)
      in |- *.
    ipso (Step.function (substitute &z &f) (substitute &z &f') (substitute &z &a) (&IH &z)).
  }
  lemma argument
    : \forall (f : Lambda) (a : Lambda) (a' : Lambda),
        Step a a'
        -> (\forall (z : \Nat0 -> Lambda), Step (substitute z a) (substitute z a'))
        -> \forall (z : \Nat0 -> Lambda),
          Step (substitute z (Lambda.Application f a)) (substitute z (Lambda.Application f a')).
  {
    intros f a a' step IH z.
    leibniz
      -> (substitution.case.recurrence.application &z &f &a),
      -> (substitution.case.recurrence.application &z &f &a')
      in |- *.
    ipso (Step.argument (substitute &z &f) (substitute &z &a) (substitute &z &a') (&IH &z)).
  }
  lemma body
    : \forall (b : Lambda) (b' : Lambda),
        Step b b'
        -> (\forall (z : \Nat0 -> Lambda), Step (substitute z b) (substitute z b'))
        -> \forall (z : \Nat0 -> Lambda),
          Step (substitute z (Lambda.Abstraction b)) (substitute z (Lambda.Abstraction b')).
  {
    intros b b' step IH z.
    leibniz
      -> (substitution.case.recurrence.abstraction &z &b),
      -> (substitution.case.recurrence.abstraction &z &b')
      in |- *.
    ipso (Step.body (substitute (lift &z) &b) (substitute (lift &z) &b') (&IH (lift &z))).
  }
  let proof facto
    := Step.induction
      (\fun (x : Lambda) (y : Lambda) .
        \forall (z : \Nat0 -> Lambda), Step (substitute z x) (substitute z y))
      &contracting &function &argument &body &t &u &h &s.
  ipso facto.
Qed.

End step. (* Lambda.Law.step *)

Module normalization. (* Lambda.Law.normalization *)

(* A step from a strongly normalizing term ends at one. *)
(* Lambda.Law.normalization.strong_step *)
#[local]
Lemma strong_step
  : \forall (t : Lambda) (u : Lambda), Normalizing.Strong t -> Step t u -> Normalizing.Strong u.
Proof.
  intros t u h s.
  ipso (Accessible.descend &h &s).
Qed.

(* An application is strongly normalizing only if its function is. *)
(* Lambda.Law.normalization.strong_function *)
#[local]
Lemma strong_function
  : \forall (t : Lambda) (u : Lambda),
      Normalizing.Strong (Lambda.Application t u) -> Normalizing.Strong t.
Proof.
  intros t u h.
  lemma descent
    : Induction.Step (\fun (y : Lambda) (x : Lambda) . Step x y)
        (\fun (x : Lambda) .
          match x with
          | Lambda.Application f _ => Normalizing.Strong f
          | _                      => \Verum
          end).
  {
    intros x recurse.
    match &x with | n | f v | b end.
    - ipso \verum.
    - let proof facto
        := Accessible.introduction
          (\fun (f' : Lambda) (s : Step &f f') .
            &recurse (Lambda.Application f' &v) (Step.function &f f' &v s)).
      ipso facto.
    - ipso \verum.
  }
  ipso (Accessible.recursion &descent (Lambda.Application &t &u) &h).
Qed.

(* A term whose substitution is strongly normalizing is strongly normalizing. *)
(* Lambda.Law.normalization.strong_substitution *)
#[local]
Lemma strong_substitution
  : \forall (s : \Nat0 -> Lambda) (t : Lambda),
      Normalizing.Strong (substitute s t) -> Normalizing.Strong t.
Proof.
  intros s t h.
  lemma descent
    : Induction.Step (\fun (y : Lambda) (x : Lambda) . Step x y)
        (\fun (x : Lambda) . \forall (t : Lambda), substitute &s t = x -> Normalizing.Strong t).
  {
    intros x recurse t' e.
    leibniz (symm &e) in &recurse.
    let proof facto
      := Accessible.introduction
        (\fun (t'' : Lambda) (k : Step &t' t'') .
          &recurse (substitute &s t'') (step.substitution &s &t' t'' &k) t'' (refl _)).
    ipso facto.
  }
  ipso (Accessible.recursion &descent (substitute &s &t) &h &t (refl _)).
Qed.

End normalization. (* Lambda.Law.normalization *)

Module development. (* Lambda.Law.development *)

(* The loop of [develop] hands the term [develop] gives to its continuation. *)
#[local]
Lemma loop
  : \forall (t : Lambda) (k : Lambda -> Lambda),
      (fix go (t : Lambda) (k : Lambda -> Lambda) : Lambda :=
        match t with
        | Lambda.Index n         => k (Lambda.Index n)
        | Lambda.Application f u =>
            go f (\fun (f' : Lambda) . go u (\fun (u' : Lambda) .
              k (match f, f' with
                 | Lambda.Abstraction _, Lambda.Abstraction b' => instantiate u' b'
                 | _,                    _                     => Lambda.Application f' u'
                 end)))
        | Lambda.Abstraction b   => go b (\fun (b' : Lambda) . k (Lambda.Abstraction b'))
        end)
        t k
      = k (develop t).
Proof.
  intro t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction;
    intro k.
  - quod idem est.
  - ipso (trans (trans (&IHf _), (&IHu _)), (symm (congru &k, (trans (&IHf _), (&IHu _))))).
  - ipso (trans (&IHb _), (symm (congru &k, (&IHb _)))).
Qed.

Module case. (* Lambda.Law.development.case *)

(* Lambda.Law.development.case.base *)
Theorem base : \forall (n : \Nat0), develop (Lambda.Index n) = Lambda.Index n.
Proof.
  intro n.
  quod idem est.
Qed.

Module recurrence. (* Lambda.Law.development.case.recurrence *)

(* Lambda.Law.development.case.recurrence.abstraction *)
Theorem abstraction
  : \forall (b : Lambda), develop (Lambda.Abstraction b) = Lambda.Abstraction (develop b).
Proof.
  intro b.
  ipso (development.loop &b _).
Qed.

(* Lambda.Law.development.case.recurrence.application *)
Theorem application
  : \forall (f : Lambda) (u : Lambda),
      develop (Lambda.Application f u)
      = match f with
        | Lambda.Abstraction b => instantiate (develop u) (develop b)
        | _                    => Lambda.Application (develop f) (develop u)
        end.
Proof.
  intros f u.
  lemma split
    : develop (Lambda.Application &f &u)
      = match &f, develop &f with
        | Lambda.Abstraction _, Lambda.Abstraction b' => instantiate (develop &u) b'
        | _,                    _                     => Lambda.Application (develop &f) (develop &u)
        end.
  {
    ipso (trans (development.loop &f _), (development.loop &u _)).
  }
  leibniz &split in |- *.
  match &f with | Index n | Application g v | Abstraction b end; try? [quod idem est].
  leibniz (development.case.recurrence.abstraction &b) in |- *.
  quod idem est.
Qed.

End recurrence. (* Lambda.Law.development.case.recurrence *)

End case. (* Lambda.Law.development.case *)

End development. (* Lambda.Law.development *)

Module parallel. (* Lambda.Law.parallel *)

(* Lambda.Law.parallel.reflexivity *)
Theorem reflexivity : \forall (t : Lambda), Parallel t t.
Proof.
  intros t.
  match &t with | Index n | Application (f by IHf) (u by IHu) | Abstraction (b by IHb) end
    per Lambda.induction.
  - ipso (Parallel.index &n).
  - ipso (Parallel.application &f &f &u &u &IHf &IHu).
  - ipso (Parallel.abstraction &b &b &IHb).
Qed.

(* Lambda.Law.parallel.inclusion *)
Theorem inclusion : \forall (t : Lambda) (u : Lambda), Step t u -> Parallel t u.
Proof.
  intros t u h.
  lemma contracting
    : \forall (b : Lambda) (u : Lambda),
        Parallel (Lambda.Application (Lambda.Abstraction b) u) (instantiate u b).
  {
    intros b a.
    ipso (Parallel.contraction &b &b &a &a (parallel.reflexivity &b) (parallel.reflexivity &a)).
  }
  lemma in_function
    : \forall (f : Lambda) (f' : Lambda) (u : Lambda),
        Step f f' -> Parallel f f'
        -> Parallel (Lambda.Application f u) (Lambda.Application f' u).
  {
    intros f f' a s IH.
    ipso (Parallel.application &f &f' &a &a &IH (parallel.reflexivity &a)).
  }
  lemma in_argument
    : \forall (f : Lambda) (u : Lambda) (u' : Lambda),
        Step u u' -> Parallel u u'
        -> Parallel (Lambda.Application f u) (Lambda.Application f u').
  {
    intros f a a' s IH.
    ipso (Parallel.application &f &f &a &a' (parallel.reflexivity &f) &IH).
  }
  lemma in_body
    : \forall (b : Lambda) (b' : Lambda),
        Step b b' -> Parallel b b' -> Parallel (Lambda.Abstraction b) (Lambda.Abstraction b').
  {
    intros b b' s IH.
    ipso (Parallel.abstraction &b &b' &IH).
  }
  ipso (Step.induction Parallel &contracting &in_function &in_argument &in_body &t &u &h).
Qed.

(* Lambda.Law.parallel.renaming *)
Theorem renaming
  : \forall (r : \Nat0 -> \Nat0) (t : Lambda) (t' : Lambda),
      Parallel t t' -> Parallel (rename r t) (rename r t').
Proof.
  intros r t t' h.
  lemma at_index
    : \forall (n : \Nat0) (r : \Nat0 -> \Nat0),
        Parallel (rename r (Lambda.Index n)) (rename r (Lambda.Index n)).
  {
    intros n q.
    ipso (Parallel.index (&q &n)).
  }
  lemma at_application
    : \forall (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel f f' -> (\forall (r : \Nat0 -> \Nat0), Parallel (rename r f) (rename r f'))
        -> Parallel a a' -> (\forall (r : \Nat0 -> \Nat0), Parallel (rename r a) (rename r a'))
        -> \forall (r : \Nat0 -> \Nat0),
            Parallel
              (rename r (Lambda.Application f a)) (rename r (Lambda.Application f' a')).
  {
    intros f f' a a' p IHf o IHa q.
    leibniz
      -> (renaming.case.recurrence.application &q &f &a),
      -> (renaming.case.recurrence.application &q &f' &a')
      in |- *.
    ipso (Parallel.application _ _ _ _ (&IHf &q) (&IHa &q)).
  }
  lemma at_abstraction
    : \forall (b : Lambda) (b' : Lambda),
        Parallel b b' -> (\forall (r : \Nat0 -> \Nat0), Parallel (rename r b) (rename r b'))
        -> \forall (r : \Nat0 -> \Nat0),
            Parallel (rename r (Lambda.Abstraction b)) (rename r (Lambda.Abstraction b')).
  {
    intros b b' p IHb q.
    leibniz
      -> (renaming.case.recurrence.abstraction &q &b),
      -> (renaming.case.recurrence.abstraction &q &b')
      in |- *.
    ipso (Parallel.abstraction _ _ (&IHb (Binding.De.Bruijn.lift &q))).
  }
  lemma at_contraction
    : \forall (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel b b' -> (\forall (r : \Nat0 -> \Nat0), Parallel (rename r b) (rename r b'))
        -> Parallel a a' -> (\forall (r : \Nat0 -> \Nat0), Parallel (rename r a) (rename r a'))
        -> \forall (r : \Nat0 -> \Nat0),
            Parallel
              (rename r (Lambda.Application (Lambda.Abstraction b) a))
              (rename r (instantiate a' b')).
  {
    intros b b' a a' p IHb o IHa q.
    leibniz
      -> (renaming.case.recurrence.application &q (Lambda.Abstraction &b) &a),
      -> (renaming.case.recurrence.abstraction &q &b)
      in |- *.
    leibniz (instantiation.renaming &q &a' &b') in |- *.
    ipso (Parallel.contraction _ _ _ _ (&IHb (Binding.De.Bruijn.lift &q)) (&IHa &q)).
  }
  let proof facto
    := Parallel.induction
      (\fun (c : Lambda) (c' : Lambda) .
        \forall (q : \Nat0 -> \Nat0), Parallel (rename q c) (rename q c'))
      &at_index &at_application &at_abstraction &at_contraction &t &t' &h &r.
  ipso facto.
Qed.

(* Lambda.Law.parallel.substitution *)
Theorem substitution
  : \forall (s : \Nat0 -> Lambda) (s' : \Nat0 -> Lambda) (t : Lambda) (t' : Lambda),
      Parallel t t' -> (\forall (n : \Nat0), Parallel (s n) (s' n))
      -> Parallel (substitute s t) (substitute s' t').
Proof.
  intros s s' t t' h e.
  lemma lifting
    : \forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
        (\forall (n : \Nat0), Parallel (z n) (z' n))
        -> \forall (n : \Nat0), Parallel (lift z n) (lift z' n).
  {
    intros z z' k.
    lemma step
      : \forall (m : \Nat0), Parallel (lift &z (\increment m)) (lift &z' (\increment m)).
    {
      intros m.
      leibniz
        -> (lift_increment &z &m),
        -> (lift_increment &z' &m)
        in |- *.
      ipso (parallel.renaming (\increment) _ _ (&k &m)).
    }
    ipso (index_cases _ (Parallel.index Nat0.Zero) &step).
  }
  lemma at_index
    : \forall (n : \Nat0) (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
        (\forall (m : \Nat0), Parallel (z m) (z' m))
        -> Parallel (substitute z (Lambda.Index n)) (substitute z' (Lambda.Index n)).
  {
    intros n z z' k.
    ipso (&k &n).
  }
  lemma at_application
    : \forall (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel f f'
        -> (\forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
              (\forall (m : \Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z f) (substitute z' f'))
        -> Parallel a a'
        -> (\forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
              (\forall (m : \Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z a) (substitute z' a'))
        -> \forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
            (\forall (m : \Nat0), Parallel (z m) (z' m))
            -> Parallel
                (substitute z (Lambda.Application f a))
                (substitute z' (Lambda.Application f' a')).
  {
    intros f f' a a' p IHf o IHa z z' k.
    leibniz
      -> (substitution.case.recurrence.application &z &f &a),
      -> (substitution.case.recurrence.application &z' &f' &a')
      in |- *.
    ipso (Parallel.application _ _ _ _ (&IHf &z &z' &k) (&IHa &z &z' &k)).
  }
  lemma at_abstraction
    : \forall (b : Lambda) (b' : Lambda),
        Parallel b b'
        -> (\forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
              (\forall (m : \Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z b) (substitute z' b'))
        -> \forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
            (\forall (m : \Nat0), Parallel (z m) (z' m))
            -> Parallel
                (substitute z (Lambda.Abstraction b)) (substitute z' (Lambda.Abstraction b')).
  {
    intros b b' p IHb z z' k.
    leibniz
      -> (substitution.case.recurrence.abstraction &z &b),
      -> (substitution.case.recurrence.abstraction &z' &b')
      in |- *.
    ipso (Parallel.abstraction _ _ (&IHb (lift &z) (lift &z') (&lifting &z &z' &k))).
  }
  lemma at_contraction
    : \forall (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel b b'
        -> (\forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
              (\forall (m : \Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z b) (substitute z' b'))
        -> Parallel a a'
        -> (\forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
              (\forall (m : \Nat0), Parallel (z m) (z' m))
              -> Parallel (substitute z a) (substitute z' a'))
        -> \forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
            (\forall (m : \Nat0), Parallel (z m) (z' m))
            -> Parallel
                (substitute z (Lambda.Application (Lambda.Abstraction b) a))
                (substitute z' (instantiate a' b')).
  {
    intros b b' a a' p IHb o IHa z z' k.
    leibniz
      -> (substitution.case.recurrence.application &z (Lambda.Abstraction &b) &a),
      -> (substitution.case.recurrence.abstraction &z &b)
      in |- *.
    leibniz (instantiation.substitution &z' &a' &b') in |- *.
    let proof facto
      := Parallel.contraction _ _ _ _
        (&IHb (lift &z) (lift &z') (&lifting &z &z' &k)) (&IHa &z &z' &k).
    ipso facto.
  }
  let proof facto
    := Parallel.induction
      (\fun (c : Lambda) (c' : Lambda) .
        \forall (z : \Nat0 -> Lambda) (z' : \Nat0 -> Lambda),
          (\forall (m : \Nat0), Parallel (z m) (z' m))
          -> Parallel (substitute z c) (substitute z' c'))
      &at_index &at_application &at_abstraction &at_contraction &t &t' &h &s &s' &e.
  ipso facto.
Qed.

(* Any parallel step from [t] can be followed by one to [develop t]. *)
(* Lambda.Law.parallel.triangle *)
Theorem triangle : \forall (t : Lambda) (u : Lambda), Parallel t u -> Parallel u (develop t).
Proof.
  intros t u h.
  (* A parallel step from an abstraction ends at an abstraction, by a
   * parallel step of the body.
   *)
  lemma inversion
    : \forall (x : Lambda) (y : Lambda), Parallel x y
        -> match x with
           | Lambda.Abstraction b =>
              match y with
              | Lambda.Abstraction b' => Parallel b b'
              | _                     => \Falsum
              end
           | _ => \Verum
           end.
  {
    intros x y p.
    let proof facto
      := Parallel.induction
        (\fun (c : Lambda) (c' : Lambda) .
          match c with
          | Lambda.Abstraction b =>
              match c' with
              | Lambda.Abstraction b' => Parallel b b'
              | _                     => \Falsum
              end
          | _ => \Verum
          end)
        (\fun (n : \Nat0) . \verum)
        (\fun (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda) _ _ _ _ . \verum)
        (\fun (b : Lambda) (b' : Lambda) (q : Parallel b b') _ . q)
        (\fun (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda) _ _ _ _ . \verum)
        &x &y &p.
    ipso facto.
  }
  lemma at_index : \forall (n : \Nat0), Parallel (Lambda.Index n) (develop (Lambda.Index n)).
  {
    intros n.
    ipso (Parallel.index &n).
  }
  lemma at_application
    : \forall (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel f f' -> Parallel f' (develop f) -> Parallel a a' -> Parallel a' (develop a)
        -> Parallel (Lambda.Application f' a') (develop (Lambda.Application f a)).
  {
    intros f f' a a' p IHf o IHa.
    leibniz (development.case.recurrence.application &f &a) in |- *.
    match &f with | k | g v | c end.
    - ipso (Parallel.application _ _ _ _ &IHf &IHa).
    - ipso (Parallel.application _ _ _ _ &IHf &IHa).
    - let proof i1 := &inversion _ _ &p.
      match &f' with | k | g v | c' end.
      + ex &i1 quodlibet.
      + ex &i1 quodlibet.
      + leibniz (development.case.recurrence.abstraction &c) in &IHf.
        let proof i2 := &inversion _ _ &IHf.
        ipso (Parallel.contraction &c' (develop &c) &a' (develop &a) &i2 &IHa).
  }
  lemma at_abstraction
    : \forall (b : Lambda) (b' : Lambda),
        Parallel b b' -> Parallel b' (develop b)
        -> Parallel (Lambda.Abstraction b') (develop (Lambda.Abstraction b)).
  {
    intros b b' p IHb.
    leibniz (development.case.recurrence.abstraction &b) in |- *.
    ipso (Parallel.abstraction _ _ &IHb).
  }
  lemma at_contraction
    : \forall (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda),
        Parallel b b' -> Parallel b' (develop b) -> Parallel a a' -> Parallel a' (develop a)
        -> Parallel (instantiate a' b') (develop (Lambda.Application (Lambda.Abstraction b) a)).
  {
    intros b b' a a' p IHb o IHa.
    leibniz (development.case.recurrence.application (Lambda.Abstraction &b) &a) in |- *.
    lemma pointwise
      : \forall (n : \Nat0),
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
  let proof facto
    := Parallel.induction
      (\fun (c : Lambda) (c' : Lambda) . Parallel c' (develop c))
      &at_index &at_application &at_abstraction &at_contraction &t &u &h.
  ipso facto.
Qed.

(* Lambda.Law.parallel.diamond *)
Theorem diamond
  : \forall (t : Lambda) (u : Lambda) (v : Lambda),
      Parallel t u -> Parallel t v -> \forsome (w : Lambda), Parallel u w \Conjunction Parallel v w.
Proof.
  intros t u v h k.
  exists (develop &t).
  divide et impera.
  - ipso (parallel.triangle &t &u &h).
  - ipso (parallel.triangle &t &v &k).
Qed.

End parallel. (* Lambda.Law.parallel *)

Module reduction. (* Lambda.Law.reduction *)

(* Lambda.Law.reduction.reflexivity *)
Theorem reflexivity : \forall (t : Lambda), Reduction t t.
Proof.
  intros t.
  ipso (Closure.Reflexive.Law.reflexivity &t).
Qed.

(* Lambda.Law.reduction.inclusion *)
Theorem inclusion : \forall (t : Lambda) (u : Lambda), Step t u -> Reduction t u.
Proof.
  intros t u h.
  ipso (Closure.Reflexive.Law.inclusion &t &u (Closure.Transitive.Law.inclusion &t &u &h)).
Qed.

(* Lambda.Law.reduction.transitivity *)
Theorem transitivity
  : \forall (t : Lambda) (u : Lambda) (v : Lambda),
      Reduction t u -> Reduction u v -> Reduction t v.
Proof.
  intros t u v h k.
  ipso (Closure.Reflexive.Law.transitivity &t &u &v &h &k).
Qed.

(* A context that takes a step to a step takes a reduction to a reduction. *)
(* Lambda.Law.reduction.context *)
#[local]
Lemma context
  : \forall (F : Lambda -> Lambda),
      (\forall (x : Lambda) (y : Lambda), Step x y -> Step (F x) (F y))
      -> \forall (x : Lambda) (y : Lambda), Reduction x y -> Reduction (F x) (F y).
Proof.
  intros F c x y h.
  apply \delta-reduction Reduction, Closure.Reflexive to &h |- *.
  apply \beta-reduction to &h |- *.
  match &h with | e | chain end.
  - ipso ((congru &F, &e) \disj _).
  - let proof facto
      := Closure.Transitive.induction Lambda Step
        (\fun (a : Lambda) (b : Lambda) . Closure.Transitive Step (&F a) (&F b))
        (\fun (a : Lambda) (b : Lambda) (s : Step a b) .
          Closure.Transitive.Law.inclusion (&F a) (&F b) (&c a b s))
        (\fun (a : Lambda) (b : Lambda) (d : Lambda) (s : Step a b) _
            (IH : Closure.Transitive Step (&F b) (&F d)) .
          Closure.Transitive.extension Step (&F a) (&F b) (&F d) (&c a b s) IH)
        &x &y &chain.
    disj _, facto.
Qed.

Module congruence. (* Lambda.Law.reduction.congruence *)

(* Lambda.Law.reduction.congruence.application *)
Theorem application
  : \forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
      Reduction f f' -> Reduction u u'
      -> Reduction (Lambda.Application f u) (Lambda.Application f' u').
Proof.
  intros f f' u u' hf hu.
  let proof facto
    := reduction.transitivity _ (Lambda.Application &f' &u) _
      (reduction.context (\fun (x : Lambda) . Lambda.Application x &u)
        (\fun (x : Lambda) (y : Lambda) (s : Step x y) . Step.function x y &u s)
        &f &f' &hf)
      (reduction.context (\fun (x : Lambda) . Lambda.Application &f' x)
        (\fun (x : Lambda) (y : Lambda) (s : Step x y) . Step.argument &f' x y s)
        &u &u' &hu).
  ipso facto.
Qed.

(* Lambda.Law.reduction.congruence.abstraction *)
Theorem abstraction
  : \forall (b : Lambda) (b' : Lambda),
      Reduction b b' -> Reduction (Lambda.Abstraction b) (Lambda.Abstraction b').
Proof.
  intros b b' h.
  ipso (reduction.context Lambda.Abstraction Step.body &b &b' &h).
Qed.

End congruence. (* Lambda.Law.reduction.congruence *)

(* Lambda.Law.reduction.parallel *)
Theorem parallel : \forall (t : Lambda) (u : Lambda), Parallel t u -> Reduction t u.
Proof.
  intros t u h.
  let proof facto
    := Parallel.induction Reduction
      (\fun (n : \Nat0) . reduction.reflexivity (Lambda.Index n))
      (\fun (f : Lambda) (f' : Lambda) (a : Lambda) (a' : Lambda)
          _ (IHf : Reduction f f') _ (IHa : Reduction a a') .
        reduction.congruence.application f f' a a' IHf IHa)
      (\fun (b : Lambda) (b' : Lambda) _ (IHb : Reduction b b') .
        reduction.congruence.abstraction b b' IHb)
      (\fun (b : Lambda) (b' : Lambda) (a : Lambda) (a' : Lambda)
          _ (IHb : Reduction b b') _ (IHa : Reduction a a') .
        reduction.transitivity
          _ (Lambda.Application (Lambda.Abstraction b') a') _
          (reduction.congruence.application _ _ _ _
            (reduction.congruence.abstraction b b' IHb) IHa)
          (reduction.inclusion _ _ (Step.contraction b' a')))
      &t &u &h.
  ipso facto.
Qed.

(* The Church-Rosser theorem: two reductions from one term can always be
 * joined again.
 *)
(* Lambda.Law.reduction.confluence *)
Theorem confluence
  : \forall (t : Lambda) (u : Lambda) (v : Lambda),
      Reduction t u -> Reduction t v -> \forsome (w : Lambda),
        Reduction u w \Conjunction Reduction v w.
Proof.
  intros t u v h k.
  (* A reduction and a parallel step from one term join, the parallel step
   * kept on the far side.
   *)
  lemma strip
    : \forall (x : Lambda) (z : Lambda), Reduction x z
        -> \forall (y : Lambda), Parallel x y
        -> \forsome (w : Lambda), Reduction y w \Conjunction Parallel z w.
  {
    intros x z r.
    apply \delta-reduction Reduction, Closure.Reflexive to &r.
    apply \beta-reduction to &r.
    match &r with | e | chain end.
    - intros y p.
      exists &y.
      divide et impera.
      + ipso (reduction.reflexivity &y).
      + leibniz (symm &e) in |- *.
        ipso &p.
    - lemma base
        : \forall (a : Lambda) (c : Lambda), Step a c
            -> \forall (y : Lambda), Parallel a y
            -> \forsome (w : Lambda), Reduction y w \Conjunction Parallel c w.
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
        : \forall (a : Lambda) (b : Lambda) (c : Lambda),
            Step a b -> Closure.Transitive Step b c
            -> (\forall (y : Lambda), Parallel b y
                  -> \forsome (w : Lambda), Reduction y w \Conjunction Parallel c w)
            -> \forall (y : Lambda), Parallel a y
            -> \forsome (w : Lambda), Reduction y w \Conjunction Parallel c w.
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
      let proof facto
        := Closure.Transitive.induction Lambda Step
          (\fun (a : Lambda) (c : Lambda) .
            \forall (y : Lambda), Parallel a y
              -> \forsome (w : Lambda), Reduction y w \Conjunction Parallel c w)
          &base &more &x &z &chain.
      ipso facto.
  }
  apply \delta-reduction Reduction, Closure.Reflexive to &h.
  apply \beta-reduction to &h.
  match &h with | e | chain end.
  - exists &v.
    divide et impera.
    + leibniz (symm &e) in |- *.
      ipso &k.
    + ipso (reduction.reflexivity &v).
  - lemma base
      : \forall (a : Lambda) (c : Lambda), Step a c
          -> \forall (y : Lambda), Reduction a y
          -> \forsome (w : Lambda), Reduction c w \Conjunction Reduction y w.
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
      : \forall (a : Lambda) (b : Lambda) (c : Lambda),
          Step a b -> Closure.Transitive Step b c
          -> (\forall (y : Lambda), Reduction b y
                -> \forsome (w : Lambda), Reduction c w \Conjunction Reduction y w)
          -> \forall (y : Lambda), Reduction a y
          -> \forsome (w : Lambda), Reduction c w \Conjunction Reduction y w.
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
    let proof facto
      := Closure.Transitive.induction Lambda Step
        (\fun (a : Lambda) (c : Lambda) .
          \forall (y : Lambda), Reduction a y
            -> \forsome (w : Lambda), Reduction c w \Conjunction Reduction y w)
        &base &more &t &u &chain &v &k.
    ipso facto.
Qed.

End reduction. (* Lambda.Law.reduction *)

End Law. (* Lambda.Law *)

Module Simple. (* Lambda.Simple *)

(* A simple type: a base type, or the type of a function. [fun x . fun y . x y]
 * has the type [(o -> o) -> o -> o], with [o] the base type 0, which is
 * [Arrow (Arrow (Base 0) (Base 0)) (Arrow (Base 0) (Base 0))].
 *)
(* Lambda.Simple.T *)
Inductive T : \Universe :=
  | Base  : \Nat0 -> T
  | Arrow : T -> T -> T.

#[export]
Abbreviation Simple := T.

(* [(o -> o) -> o -> o] is written [\simple<{ (0 -> 0) -> 0 -> 0 }>], each base
 * type as its number.
 *)

#[global]
Notation "\simple<{ a }>" := a (a custom lambda_type at level 99)
  : principia_type_scope.

#[global]
Notation "( a )" := a (in custom lambda_type at level 0, a custom lambda_type at level 99).

#[global]
Notation "n" := (Lambda.Simple.Base n%n0) (in custom lambda_type at level 0, n bigint).

#[global]
Notation "a -> b" := (Lambda.Simple.Arrow a b)
  (in custom lambda_type at level 99, right associativity).

(* The eliminator that [match ... per] takes, written out. *)
(* Lambda.Simple.induction *)
Definition induction
  : \forall (P : Simple -> \Prop),
      (\forall (n : \Nat0), P (Lambda.Simple.Base n)) ->
      (\forall (a : Simple), P a ->
        \forall (b : Simple), P b -> P (Lambda.Simple.Arrow a b)) ->
      (\forall (a : Simple), P a)
  := \fun (P : Simple -> \Prop)
      (base : \forall (n : \Nat0), P (Lambda.Simple.Base n))
      (arrow : \forall (a : Simple), P a ->
        \forall (b : Simple), P b -> P (Lambda.Simple.Arrow a b)) .
      fix go (x : Simple) : P x :=
        match x with
        | Lambda.Simple.Base n    => base n
        | Lambda.Simple.Arrow a b => arrow a (go a) b (go b)
        end.

(* The type of each index, [None] for an index without one. *)
(* Lambda.Simple.Context *)
(* [\Universe] *)
Definition Context := \Nat0 -> Option Simple.

(* [Typing c t a]: the term [t] has the type [a] when each index [n] with
 * [c n = Some b] has the type [b]. [fun x . x], which is
 * [Abstraction (Index 0)], has the type [Arrow a a] for every [a];
 * [fun x . x x] has no type.
 *)
Module Typing. (* Lambda.Simple.Typing *)

(* Lambda.Simple.Typing.T *)
Inductive T : Context -> Lambda -> Simple -> \Prop :=
  | index
      : \forall (c : Context) (n : \Nat0) (a : Simple),
          c n = Some a -> T c (Lambda.Index n) a
  | application
      : \forall (c : Context) (f : Lambda) (u : Lambda) (a : Simple) (b : Simple),
          T c f (Lambda.Simple.Arrow a b) -> T c u a -> T c (Lambda.Application f u) b
  | abstraction
      : \forall (c : Context) (t : Lambda) (a : Simple) (b : Simple),
          T (Binding.De.Bruijn.extend (Some a) c) t b
          -> T c (Lambda.Abstraction t) (Lambda.Simple.Arrow a b).

(* The eliminator that [match ... per] takes, written out. Each typing of a
 * part is followed by the hypothesis about it.
 *)
(* Lambda.Simple.Typing.induction *)
Definition induction
  : \forall (P : Context -> Lambda -> Simple -> \Prop),
      (\forall (c : Context) (n : \Nat0) (a : Simple),
        c n = Some a -> P c (Lambda.Index n) a) ->
      (\forall (c : Context) (f : Lambda) (u : Lambda) (a : Simple) (b : Simple),
        T c f (Lambda.Simple.Arrow a b) -> P c f (Lambda.Simple.Arrow a b) ->
        T c u a -> P c u a -> P c (Lambda.Application f u) b) ->
      (\forall (c : Context) (t : Lambda) (a : Simple) (b : Simple),
        T (Binding.De.Bruijn.extend (Some a) c) t b ->
        P (Binding.De.Bruijn.extend (Some a) c) t b ->
        P c (Lambda.Abstraction t) (Lambda.Simple.Arrow a b)) ->
      \forall (c : Context) (t : Lambda) (a : Simple), T c t a -> P c t a
  := \fun (P : Context -> Lambda -> Simple -> \Prop)
      (at_index : \forall (c : Context) (n : \Nat0) (a : Simple),
        c n = Some a -> P c (Lambda.Index n) a)
      (at_application
        : \forall (c : Context) (f : Lambda) (u : Lambda) (a : Simple) (b : Simple),
            T c f (Lambda.Simple.Arrow a b) -> P c f (Lambda.Simple.Arrow a b) ->
            T c u a -> P c u a -> P c (Lambda.Application f u) b)
      (at_abstraction : \forall (c : Context) (t : Lambda) (a : Simple) (b : Simple),
        T (Binding.De.Bruijn.extend (Some a) c) t b ->
        P (Binding.De.Bruijn.extend (Some a) c) t b ->
        P c (Lambda.Abstraction t) (Lambda.Simple.Arrow a b)) .
      fix go (c : Context) (t : Lambda) (a : Simple) (h : T c t a) {struct h} : P c t a :=
        match h in T c' t' a' return P c' t' a' with
        | index c n a e             => at_index c n a e
        | application c f u a b p q =>
            at_application c f u a b p (go c f (Lambda.Simple.Arrow a b) p) q (go c u a q)
        | abstraction c t a b p     =>
            at_abstraction c t a b p (go (Binding.De.Bruijn.extend (Some a) c) t b p)
        end.

End Typing. (* Lambda.Simple.Typing *)

#[export]
Abbreviation Typing := Typing.T.

(* Tait's reducibility of a term at a type, defined by the type. *)
(* Lambda.Simple.Reducible *)
(* [Simple -> Lambda -> \Prop] *)
Fixpoint Reducible (a : Simple) (t : Lambda) : \Prop :=
  match a with
  | Lambda.Simple.Base _    => Normalizing.Strong t
  | Lambda.Simple.Arrow b c =>
      \forall (u : Lambda), Reducible b u -> Reducible c (Lambda.Application t u)
  end.

Module Law. (* Lambda.Simple.Law *)

Module arrow. (* Lambda.Simple.Law.arrow *)

Module left. (* Lambda.Simple.Law.arrow.left *)

(* Lambda.Simple.Law.arrow.left.acyclicity *)
Theorem acyclicity : \forall (a : Simple) (b : Simple), \neg (Lambda.Simple.Arrow a b = a).
Proof.
  intros a.
  match &a with | Base n | Arrow (a1 by IH1) (a2 by IH2) end per Lambda.Simple.induction.
  - quod est absurdum.
  - intros b e.
    exue &e |- e1 e2.
    ex (&IH1 &a2 &e1) quodlibet.
Qed.

End left. (* Lambda.Simple.Law.arrow.left *)

End arrow. (* Lambda.Simple.Law.arrow *)

Module reducibility. (* Lambda.Simple.Law.reducibility *)

(* Lambda.Simple.Law.reducibility.step *)
Theorem step
  : \forall (a : Simple) (t : Lambda) (u : Lambda), Reducible a t -> Step t u -> Reducible a u.
Proof.
  intros a.
  match &a with | Base n | Arrow (b by IHb) (c by IHc) end per Lambda.Simple.induction.
  - intros t u h s.
    ipso (Lambda.Law.normalization.strong_step &t &u &h &s).
  - intros t u h s v r.
    let proof facto
      := &IHc (Lambda.Application &t &v) (Lambda.Application &u &v) (&h &v &r)
        (Step.function &t &u &v &s).
    ipso facto.
Qed.

(* Reducibility gives strong normalization, and a neutral term whose steps
 * all end at reducible terms is reducible; the two hold together, by the type.
 *)
(* Lambda.Simple.Law.reducibility.normalization_neutrality *)
#[local]
Lemma normalization_neutrality
  : \forall (a : Simple),
      (\forall (t : Lambda), Reducible a t -> Normalizing.Strong t)
      \Conjunction (\forall (t : Lambda),
                      Neutral t -> (\forall (u : Lambda), Step t u -> Reducible a u)
                        -> Reducible a t).
Proof.
  intros a.
  match &a with | Base n | Arrow (b by IHb) (c by IHc) end per Lambda.Simple.induction.
  - divide et impera.
    + ut supra.
    + intros t g k.
      ipso (Accessible.introduction &k).
  - match &IHb with | normalizing_b neutral_b end.
    match &IHc with | normalizing_c neutral_c end.
    lemma none : \forall (u : Lambda), Step (Lambda.Index Nat0.Zero) u -> Reducible &b u.
    {
      intros u s.
      ex (Lambda.Law.step.from_index Nat0.Zero &u &s) quodlibet.
    }
    let proof zero := &neutral_b (Lambda.Index Nat0.Zero) \verum &none.
    divide et impera.
    + intros t h.
      let proof facto
        := Lambda.Law.normalization.strong_function &t (Lambda.Index Nat0.Zero)
          (&normalizing_c _ (&h (Lambda.Index Nat0.Zero) &zero)).
      ipso facto.
    + intros t g k v r.
      lemma descent
        : Induction.Step (\fun (y : Lambda) (x : Lambda) . Step x y)
            (\fun (x : Lambda) . Reducible &b x -> Reducible &c (Lambda.Application &t x)).
      {
        intros x recurse q.
        lemma reducts
          : \forall (w : Lambda), Step (Lambda.Application &t &x) w -> Reducible &c w.
        {
          intros w s.
          let proof d := Lambda.Law.step.from_application &t &x &w &s.
          match &d with | d1 | d2 end.
          - match &d1 with | e j end.
            match &j with | j1 j2 end.
            leibniz &j1 in &g.
            ex &g quodlibet.
          - match &d2 with | d3 | d4 end.
            + match &d3 with | t' j end.
              match &j with | j1 j2 end.
              leibniz &j2 in |- *.
              ipso (&k &t' &j1 &x &q).
            + match &d4 with | x' j end.
              match &j with | j1 j2 end.
              leibniz &j2 in |- *.
              ipso (&recurse &x' &j1 (reducibility.step &b &x &x' &q &j1)).
        }
        ipso (&neutral_c (Lambda.Application &t &x) \verum &reducts).
      }
      ipso (Accessible.recursion &descent &v (&normalizing_b &v &r) &r).
Qed.

(* Lambda.Simple.Law.reducibility.normalization *)
Theorem normalization
  : \forall (a : Simple) (t : Lambda), Reducible a t -> Normalizing.Strong t.
Proof.
  intros a.
  let proof j := reducibility.normalization_neutrality &a.
  match &j with | j1 j2 end.
  ipso &j1.
Qed.

(* Lambda.Simple.Law.reducibility.neutrality *)
Theorem neutrality
  : \forall (a : Simple) (t : Lambda),
      Neutral t -> (\forall (u : Lambda), Step t u -> Reducible a u) -> Reducible a t.
Proof.
  intros a.
  let proof j := reducibility.normalization_neutrality &a.
  match &j with | j1 j2 end.
  ipso &j2.
Qed.

(* An index is reducible at every type. *)
(* Lambda.Simple.Law.reducibility.index_reducible *)
#[local]
Lemma index_reducible : \forall (a : Simple) (n : \Nat0), Reducible a (Lambda.Index n).
Proof.
  intros a n.
  lemma none : \forall (u : Lambda), Step (Lambda.Index &n) u -> Reducible &a u.
  {
    intros u s.
    ex (Lambda.Law.step.from_index &n &u &s) quodlibet.
  }
  ipso (reducibility.neutrality &a (Lambda.Index &n) \verum &none).
Qed.

(* An abstraction is reducible at [Arrow a b] when its body, with any term
 * reducible at [a] put for its index [0], is reducible at [b].
 *)
(* Lambda.Simple.Law.reducibility.abstraction_reducible *)
#[local]
Lemma abstraction_reducible
  : \forall (a : Simple) (b : Simple) (t : Lambda),
      (\forall (u : Lambda), Reducible a u -> Reducible b (instantiate u t))
      -> Reducible (Lambda.Simple.Arrow a b) (Lambda.Abstraction t).
Proof.
  intros a b t h.
  lemma inner
    : \forall (t : Lambda),
        (\forall (t' : Lambda), Step t t'
          -> (\forall (u : Lambda), Reducible &a u -> Reducible &b (instantiate u t'))
          -> \forall (u : Lambda), Reducible &a u
          -> Reducible &b (Lambda.Application (Lambda.Abstraction t') u))
        -> (\forall (u : Lambda), Reducible &a u -> Reducible &b (instantiate u t))
        -> \forall (u : Lambda), Normalizing.Strong u -> Reducible &a u
        -> Reducible &b (Lambda.Application (Lambda.Abstraction t) u).
  {
    intros t' outer k u nu.
    lemma descent
      : Induction.Step (\fun (y : Lambda) (x : Lambda) . Step x y)
          (\fun (x : Lambda) .
            Reducible &a x -> Reducible &b (Lambda.Application (Lambda.Abstraction &t') x)).
    {
      intros x recurse q.
      lemma reducts
        : \forall (w : Lambda),
            Step (Lambda.Application (Lambda.Abstraction &t') &x) w -> Reducible &b w.
      {
        intros w s.
        let proof d := Lambda.Law.step.from_application (Lambda.Abstraction &t') &x &w &s.
        match &d with | d1 | d2 end.
        - match &d1 with | e j end.
          match &j with | j1 j2 end.
          exue &j1 |- j3.
          leibniz?
            &j2,
            &j3
            in |- *.
          ipso (&k &x &q).
        - match &d2 with | d3 | d4 end.
          + match &d3 with | f' j end.
            match &j with | j1 j2 end.
            let proof l := Lambda.Law.step.from_abstraction &t' &f' &j1.
            match &l with | t'' i end.
            match &i with | i1 i2 end.
            leibniz
              -> &j2,
              -> &i2
              in |- *.
            lemma later
              : \forall (v : Lambda), Reducible &a v -> Reducible &b (instantiate v &t'').
            {
              intros v r.
              let proof facto
                := reducibility.step &b (instantiate &v &t') (instantiate &v &t'') (&k &v &r)
                  (Lambda.Law.step.substitution (Binding.De.Bruijn.extend &v Lambda.Index) &t' &t''
                    &i1).
              ipso facto.
            }
            ipso (&outer &t'' &i1 &later &x &q).
          + match &d4 with | x' j end.
            match &j with | j1 j2 end.
            leibniz &j2 in |- *.
            ipso (&recurse &x' &j1 (reducibility.step &a &x &x' &q &j1)).
      }
      ipso
        (reducibility.neutrality &b (Lambda.Application (Lambda.Abstraction &t') &x) \verum
          &reducts).
    }
    ipso (Accessible.recursion &descent &u &nu).
  }
  lemma descent
    : Induction.Step (\fun (y : Lambda) (x : Lambda) . Step x y)
        (\fun (x : Lambda) .
          (\forall (u : Lambda), Reducible &a u -> Reducible &b (instantiate u x))
          -> \forall (u : Lambda), Reducible &a u
          -> Reducible &b (Lambda.Application (Lambda.Abstraction x) u)).
  {
    intros x recurse k u r.
    ipso (&inner &x &recurse &k &u (reducibility.normalization &a &u &r) &r).
  }
  lemma body : Normalizing.Strong &t.
  {
    let proof r := &h (Lambda.Index Nat0.Zero) (reducibility.index_reducible &a Nat0.Zero).
    let proof n := reducibility.normalization &b _ &r.
    let proof facto
      := Lambda.Law.normalization.strong_substitution
        (Binding.De.Bruijn.extend (Lambda.Index Nat0.Zero) Lambda.Index) &t &n.
    ipso facto.
  }
  ipso (Accessible.recursion &descent &t &body &h).
Qed.

End reducibility. (* Lambda.Simple.Law.reducibility *)

Module typing. (* Lambda.Simple.Law.typing *)

(* A typing of an index reads its type off the context. *)
(* Lambda.Simple.Law.typing.index_inversion *)
#[local]
Lemma index_inversion
  : \forall (c : Context) (n : \Nat0) (a : Simple),
      Typing c (Lambda.Index n) a -> c n = Some a.
Proof.
  intros c n a h.
  let proof facto
    := Typing.induction
      (\fun (c' : Context) (x : Lambda) (d : Simple) .
        match x with
        | Lambda.Index m => c' m = Some d
        | _              => \Verum
        end)
      (\fun (c' : Context) (m : \Nat0) (d : Simple) (e : c' m = Some d) . e)
      (\fun (c' : Context) (g : Lambda) (v : Lambda) (e : Simple) (d : Simple) _ _ _ _ . \verum)
      (\fun (c' : Context) (t : Lambda) (e : Simple) (d : Simple) _ _ . \verum)
      &c (Lambda.Index &n) &a &h.
  ipso facto.
Qed.

(* A typing of an application gives its function an arrow type that ends in
 * the type of the application.
 *)
(* Lambda.Simple.Law.typing.application_inversion *)
#[local]
Lemma application_inversion
  : \forall (c : Context) (f : Lambda) (u : Lambda) (b : Simple),
      Typing c (Lambda.Application f u) b
      -> \forsome (a : Simple), Typing c f (Lambda.Simple.Arrow a b) \Conjunction Typing c u a.
Proof.
  intros c f u b h.
  let proof facto
    := Typing.induction
      (\fun (c' : Context) (x : Lambda) (d : Simple) .
        match x with
        | Lambda.Application g v =>
            \forsome (a : Simple), Typing c' g (Lambda.Simple.Arrow a d) \Conjunction Typing c' v a
        | _ => \Verum
        end)
      (\fun (c' : Context) (m : \Nat0) (d : Simple) _ . \verum)
      (\fun (c' : Context) (g : Lambda) (v : Lambda) (a : Simple) (d : Simple)
          (p : Typing c' g (Lambda.Simple.Arrow a d)) _ (q : Typing c' v a) _ .
        Exists.introduction a (p \conj q))
      (\fun (c' : Context) (t : Lambda) (a : Simple) (d : Simple) _ _ . \verum)
      &c (Lambda.Application &f &u) &b &h.
  ipso facto.
Qed.

(* A typing of an abstraction is at an arrow type [Arrow a b], and types its
 * body at [b] with [a] at the index [0]; a base type is impossible.
 *)
(* Lambda.Simple.Law.typing.abstraction_inversion *)
#[local]
Lemma abstraction_inversion
  : \forall (c : Context) (t : Lambda) (d : Simple),
      Typing c (Lambda.Abstraction t) d
      -> match d with
         | Lambda.Simple.Arrow a b => Typing (Binding.De.Bruijn.extend (Some a) c) t b
         | Lambda.Simple.Base _    => \Falsum
         end.
Proof.
  intros c t d h.
  let proof facto
    := Typing.induction
      (\fun (c' : Context) (x : Lambda) (e : Simple) .
        match x with
        | Lambda.Abstraction t' =>
            match e with
            | Lambda.Simple.Arrow a b => Typing (Binding.De.Bruijn.extend (Some a) c') t' b
            | Lambda.Simple.Base _    => \Falsum
            end
        | _ => \Verum
        end)
      (\fun (c' : Context) (m : \Nat0) (e : Simple) _ . \verum)
      (\fun (c' : Context) (g : Lambda) (v : Lambda) (a : Simple) (e : Simple) _ _ _ _ . \verum)
      (\fun (c' : Context) (t' : Lambda) (a : Simple) (b : Simple)
          (p : Typing (Binding.De.Bruijn.extend (Some a) c') t' b) _ .
        p)
      &c (Lambda.Abstraction &t) &d &h.
  ipso facto.
Qed.

(* Lambda.Simple.Law.typing.renaming *)
Theorem renaming
  : \forall (r : \Nat0 -> \Nat0) (c : Context) (d : Context) (t : Lambda) (a : Simple),
      (\forall (n : \Nat0) (b : Simple), c n = Some b -> d (r n) = Some b)
      -> Typing c t a -> Typing d (rename r t) a.
Proof.
  intros r c d t a k h.
  lemma at_index
    : \forall (c : Context) (n : \Nat0) (a : Simple), c n = Some a
        -> \forall (r : \Nat0 -> \Nat0) (d : Context),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> d (r m) = Some z)
            -> Typing d (rename r (Lambda.Index n)) a.
  {
    intros c' n a' e r' d' k'.
    ipso (Typing.index &d' (&r' &n) &a' (&k' &n &a' &e)).
  }
  lemma at_application
    : \forall (c : Context) (f : Lambda) (u : Lambda) (a : Simple) (b : Simple),
        Typing c f (Lambda.Simple.Arrow a b)
        -> (\forall (r : \Nat0 -> \Nat0) (d : Context),
              (\forall (m : \Nat0) (z : Simple), c m = Some z -> d (r m) = Some z)
              -> Typing d (rename r f) (Lambda.Simple.Arrow a b))
        -> Typing c u a
        -> (\forall (r : \Nat0 -> \Nat0) (d : Context),
              (\forall (m : \Nat0) (z : Simple), c m = Some z -> d (r m) = Some z)
              -> Typing d (rename r u) a)
        -> \forall (r : \Nat0 -> \Nat0) (d : Context),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> d (r m) = Some z)
            -> Typing d (rename r (Lambda.Application f u)) b.
  {
    intros c' f u a' b p IHf o IHu r' d' k'.
    leibniz (Lambda.Law.renaming.case.recurrence.application &r' &f &u) in |- *.
    ipso (Typing.application _ _ _ _ _ (&IHf &r' &d' &k') (&IHu &r' &d' &k')).
  }
  lemma at_abstraction
    : \forall (c : Context) (t : Lambda) (a : Simple) (b : Simple),
        Typing (Binding.De.Bruijn.extend (Some a) c) t b
        -> (\forall (r : \Nat0 -> \Nat0) (d : Context),
              (\forall (m : \Nat0) (z : Simple),
                Binding.De.Bruijn.extend (Some a) c m = Some z -> d (r m) = Some z)
              -> Typing d (rename r t) b)
        -> \forall (r : \Nat0 -> \Nat0) (d : Context),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> d (r m) = Some z)
            -> Typing d (rename r (Lambda.Abstraction t)) (Lambda.Simple.Arrow a b).
  {
    intros c' t' a' b p IHt r' d' k'.
    lemma step
      : \forall (m : \Nat0) (z : Simple),
          Binding.De.Bruijn.extend (Some &a') &c' (\increment m) = Some z
          -> Binding.De.Bruijn.extend (Some &a') &d'
              (Binding.De.Bruijn.lift &r' (\increment m))
            = Some z.
    {
      intros m z g.
      leibniz (Lambda.Law.extension_increment (Some &a') &c' &m) in &g.
      leibniz
        -> (Lambda.Law.renaming_lift_increment &r' &m),
        -> (Lambda.Law.extension_increment (Some &a') &d' (&r' &m))
        in |- *.
      ipso (&k' &m &z &g).
    }
    lemma zero
      : \forall (z : Simple),
          Binding.De.Bruijn.extend (Some &a') &c' Nat0.Zero = Some z
          -> Binding.De.Bruijn.extend (Some &a') &d' (Binding.De.Bruijn.lift &r' Nat0.Zero)
            = Some z.
    {
      ut supra.
    }
    lemma lifted
      : \forall (m : \Nat0) (z : Simple),
          Binding.De.Bruijn.extend (Some &a') &c' m = Some z
          -> Binding.De.Bruijn.extend (Some &a') &d' (Binding.De.Bruijn.lift &r' m) = Some z.
    {
      ipso (Lambda.Law.index_cases _ &zero &step).
    }
    let proof facto
      := Typing.abstraction _ _ _ _
        (&IHt (Binding.De.Bruijn.lift &r') (Binding.De.Bruijn.extend (Some &a') &d') &lifted).
    leibniz (Lambda.Law.renaming.case.recurrence.abstraction &r' &t') in |- *.
    ipso facto.
  }
  let proof facto
    := Typing.induction
      (\fun (c' : Context) (x : Lambda) (a' : Simple) .
        \forall (r' : \Nat0 -> \Nat0) (d' : Context),
          (\forall (m : \Nat0) (z : Simple), c' m = Some z -> d' (r' m) = Some z)
          -> Typing d' (rename r' x) a')
      &at_index &at_application &at_abstraction &c &t &a &h &r &d &k.
  ipso facto.
Qed.

(* Lambda.Simple.Law.typing.weakening *)
Theorem weakening
  : \forall (c : Context) (t : Lambda) (a : Simple) (b : Simple),
      Typing c t a
      -> Typing (Binding.De.Bruijn.extend (Some b) c) (rename (\increment) t) a.
Proof.
  intros c t a b h.
  lemma shifted
    : \forall (n : \Nat0) (z : Simple),
        &c n = Some z -> Binding.De.Bruijn.extend (Some &b) &c (\increment n) = Some z.
  {
    intros n z e.
    leibniz (Lambda.Law.extension_increment (Some &b) &c &n) in |- *.
    ipso &e.
  }
  let proof facto
    := typing.renaming
      (\increment) &c (Binding.De.Bruijn.extend (Some &b) &c) &t &a &shifted &h.
  ipso facto.
Qed.

(* Lambda.Simple.Law.typing.substitution *)
Theorem substitution
  : \forall (s : \Nat0 -> Lambda) (c : Context) (d : Context) (t : Lambda) (a : Simple),
      (\forall (n : \Nat0) (b : Simple), c n = Some b -> Typing d (s n) b)
      -> Typing c t a -> Typing d (substitute s t) a.
Proof.
  intros s c d t a k h.
  lemma at_index
    : \forall (c : Context) (n : \Nat0) (a : Simple), c n = Some a
        -> \forall (s : \Nat0 -> Lambda) (d : Context),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> Typing d (s m) z)
            -> Typing d (substitute s (Lambda.Index n)) a.
  {
    intros c' n a' e s' d' k'.
    ipso (&k' &n &a' &e).
  }
  lemma at_application
    : \forall (c : Context) (f : Lambda) (u : Lambda) (a : Simple) (b : Simple),
        Typing c f (Lambda.Simple.Arrow a b)
        -> (\forall (s : \Nat0 -> Lambda) (d : Context),
              (\forall (m : \Nat0) (z : Simple), c m = Some z -> Typing d (s m) z)
              -> Typing d (substitute s f) (Lambda.Simple.Arrow a b))
        -> Typing c u a
        -> (\forall (s : \Nat0 -> Lambda) (d : Context),
              (\forall (m : \Nat0) (z : Simple), c m = Some z -> Typing d (s m) z)
              -> Typing d (substitute s u) a)
        -> \forall (s : \Nat0 -> Lambda) (d : Context),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> Typing d (s m) z)
            -> Typing d (substitute s (Lambda.Application f u)) b.
  {
    intros c' f u a' b p IHf o IHu s' d' k'.
    leibniz (Lambda.Law.substitution.case.recurrence.application &s' &f &u) in |- *.
    ipso (Typing.application _ _ _ _ _ (&IHf &s' &d' &k') (&IHu &s' &d' &k')).
  }
  lemma at_abstraction
    : \forall (c : Context) (t : Lambda) (a : Simple) (b : Simple),
        Typing (Binding.De.Bruijn.extend (Some a) c) t b
        -> (\forall (s : \Nat0 -> Lambda) (d : Context),
              (\forall (m : \Nat0) (z : Simple),
                Binding.De.Bruijn.extend (Some a) c m = Some z -> Typing d (s m) z)
              -> Typing d (substitute s t) b)
        -> \forall (s : \Nat0 -> Lambda) (d : Context),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> Typing d (s m) z)
            -> Typing d (substitute s (Lambda.Abstraction t)) (Lambda.Simple.Arrow a b).
  {
    intros c' t' a' b p IHt s' d' k'.
    lemma step
      : \forall (m : \Nat0) (z : Simple),
          Binding.De.Bruijn.extend (Some &a') &c' (\increment m) = Some z
          -> Typing (Binding.De.Bruijn.extend (Some &a') &d') (lift &s' (\increment m)) z.
    {
      intros m z g.
      leibniz (Lambda.Law.extension_increment (Some &a') &c' &m) in &g.
      leibniz (Lambda.Law.lift_increment &s' &m) in |- *.
      ipso (typing.weakening &d' (&s' &m) &z &a' (&k' &m &z &g)).
    }
    lemma zero
      : \forall (z : Simple),
          Binding.De.Bruijn.extend (Some &a') &c' Nat0.Zero = Some z
          -> Typing (Binding.De.Bruijn.extend (Some &a') &d') (lift &s' Nat0.Zero) z.
    {
      intros z g.
      ipso (Typing.index (Binding.De.Bruijn.extend (Some &a') &d') Nat0.Zero &z &g).
    }
    lemma lifted
      : \forall (m : \Nat0) (z : Simple),
          Binding.De.Bruijn.extend (Some &a') &c' m = Some z
          -> Typing (Binding.De.Bruijn.extend (Some &a') &d') (lift &s' m) z.
    {
      ipso (Lambda.Law.index_cases _ &zero &step).
    }
    let proof facto
      := Typing.abstraction _ _ _ _
        (&IHt (lift &s') (Binding.De.Bruijn.extend (Some &a') &d') &lifted).
    leibniz (Lambda.Law.substitution.case.recurrence.abstraction &s' &t') in |- *.
    ipso facto.
  }
  let proof facto
    := Typing.induction
      (\fun (c' : Context) (x : Lambda) (a' : Simple) .
        \forall (s' : \Nat0 -> Lambda) (d' : Context),
          (\forall (m : \Nat0) (z : Simple), c' m = Some z -> Typing d' (s' m) z)
          -> Typing d' (substitute s' x) a')
      &at_index &at_application &at_abstraction &c &t &a &h &s &d &k.
  ipso facto.
Qed.

(* Lambda.Simple.Law.typing.instantiation *)
Theorem instantiation
  : \forall (c : Context) (t : Lambda) (u : Lambda) (a : Simple) (b : Simple),
      Typing (Binding.De.Bruijn.extend (Some a) c) t b -> Typing c u a
      -> Typing c (instantiate u t) b.
Proof.
  intros c t u a b h k.
  lemma step
    : \forall (m : \Nat0) (z : Simple),
        Binding.De.Bruijn.extend (Some &a) &c (\increment m) = Some z
        -> Typing &c (Binding.De.Bruijn.extend &u Lambda.Index (\increment m)) z.
  {
    intros m z g.
    leibniz (Lambda.Law.extension_increment (Some &a) &c &m) in &g.
    leibniz (Lambda.Law.extension_increment &u Lambda.Index &m) in |- *.
    ipso (Typing.index &c &m &z &g).
  }
  lemma zero
    : \forall (z : Simple),
        Binding.De.Bruijn.extend (Some &a) &c Nat0.Zero = Some z
        -> Typing &c (Binding.De.Bruijn.extend &u Lambda.Index Nat0.Zero) z.
  {
    intros z g.
    let proof e := Option.Law.some.injectivity &g.
    leibniz (symm &e) in |- *.
    ipso &k.
  }
  lemma pointwise
    : \forall (n : \Nat0) (z : Simple),
        Binding.De.Bruijn.extend (Some &a) &c n = Some z
        -> Typing &c (Binding.De.Bruijn.extend &u Lambda.Index n) z.
  {
    ipso (Lambda.Law.index_cases _ &zero &step).
  }
  let proof facto
    := typing.substitution
      (Binding.De.Bruijn.extend &u Lambda.Index) (Binding.De.Bruijn.extend (Some &a) &c) &c
      &t &b &pointwise &h.
  ipso facto.
Qed.

Module preservation. (* Lambda.Simple.Law.typing.preservation *)

(* A step keeps the type of a term: subject reduction. *)
(* Lambda.Simple.Law.typing.preservation.step *)
Theorem step
  : \forall (c : Context) (t : Lambda) (u : Lambda) (a : Simple),
      Typing c t a -> Step t u -> Typing c u a.
Proof.
  intros c t u a h s.
  lemma contracting
    : \forall (b : Lambda) (u : Lambda) (c : Context) (a : Simple),
        Typing c (Lambda.Application (Lambda.Abstraction b) u) a
        -> Typing c (instantiate u b) a.
  {
    intros b v c' a' k.
    let proof i := typing.application_inversion &c' (Lambda.Abstraction &b) &v &a' &k.
    match &i with | e j end.
    match &j with | j1 j2 end.
    let proof l := typing.abstraction_inversion &c' &b (Lambda.Simple.Arrow &e &a') &j1.
    ipso (typing.instantiation &c' &b &v &e &a' &l &j2).
  }
  lemma in_function
    : \forall (f : Lambda) (f' : Lambda) (u : Lambda),
        Step f f'
        -> (\forall (c : Context) (a : Simple), Typing c f a -> Typing c f' a)
        -> \forall (c : Context) (a : Simple),
            Typing c (Lambda.Application f u) a -> Typing c (Lambda.Application f' u) a.
  {
    intros f f' v s' IH c' a' k.
    let proof i := typing.application_inversion &c' &f &v &a' &k.
    match &i with | e j end.
    match &j with | j1 j2 end.
    ipso (Typing.application &c' &f' &v &e &a' (&IH &c' (Lambda.Simple.Arrow &e &a') &j1) &j2).
  }
  lemma in_argument
    : \forall (f : Lambda) (u : Lambda) (u' : Lambda),
        Step u u'
        -> (\forall (c : Context) (a : Simple), Typing c u a -> Typing c u' a)
        -> \forall (c : Context) (a : Simple),
            Typing c (Lambda.Application f u) a -> Typing c (Lambda.Application f u') a.
  {
    intros f v v' s' IH c' a' k.
    let proof i := typing.application_inversion &c' &f &v &a' &k.
    match &i with | e j end.
    match &j with | j1 j2 end.
    ipso (Typing.application &c' &f &v' &e &a' &j1 (&IH &c' &e &j2)).
  }
  lemma in_body
    : \forall (b : Lambda) (b' : Lambda),
        Step b b'
        -> (\forall (c : Context) (a : Simple), Typing c b a -> Typing c b' a)
        -> \forall (c : Context) (a : Simple),
            Typing c (Lambda.Abstraction b) a -> Typing c (Lambda.Abstraction b') a.
  {
    intros b b' s' IH c' d k.
    let proof l := typing.abstraction_inversion &c' &b &d &k.
    match &d with | n | e z end.
    - ex &l quodlibet.
    - let proof facto
        := Typing.abstraction &c' &b' &e &z
          (&IH (Binding.De.Bruijn.extend (Some &e) &c') &z &l).
      ipso facto.
  }
  let proof facto
    := Step.induction
      (\fun (x : Lambda) (y : Lambda) .
        \forall (c' : Context) (a' : Simple), Typing c' x a' -> Typing c' y a')
      &contracting &in_function &in_argument &in_body &t &u &s &c &a &h.
  ipso facto.
Qed.

(* Lambda.Simple.Law.typing.preservation.reduction *)
Theorem reduction
  : \forall (c : Context) (t : Lambda) (u : Lambda) (a : Simple),
      Typing c t a -> Reduction t u -> Typing c u a.
Proof.
  intros c t u a h k.
  apply \delta-reduction Reduction, Closure.Reflexive to &k.
  apply \beta-reduction to &k.
  match &k with | e | chain end.
  - leibniz (symm &e) in |- *.
    ipso &h.
  - let proof facto
      := Closure.Transitive.induction Lambda Step
        (\fun (x : Lambda) (y : Lambda) . Typing &c x &a -> Typing &c y &a)
        (\fun (x : Lambda) (y : Lambda) (s : Step x y) (g : Typing &c x &a) .
          typing.preservation.step &c x y &a g s)
        (\fun (x : Lambda) (y : Lambda) (z : Lambda) (s : Step x y) _
            (IH : Typing &c y &a -> Typing &c z &a) (g : Typing &c x &a) .
          IH (typing.preservation.step &c x y &a g s))
        &t &u &chain &h.
    ipso facto.
Qed.

End preservation. (* Lambda.Simple.Law.typing.preservation *)

(* A term with a type where no index has one, so a closed term, is an
 * abstraction or takes a step.
 *)
(* Lambda.Simple.Law.typing.progress *)
Theorem progress
  : \forall (t : Lambda) (a : Simple),
      Typing (\fun (n : \Nat0) . None) t a
      -> (\forsome (b : Lambda), t = Lambda.Abstraction b)
        \Disjunction (\forsome (u : Lambda), Step t u).
Proof.
  intros t a h.
  lemma at_index
    : \forall (c : Context) (n : \Nat0) (a : Simple), c n = Some a
        -> (\forall (m : \Nat0), c m = None)
        -> (\forsome (b : Lambda), Lambda.Index n = Lambda.Abstraction b)
          \Disjunction (\forsome (u : Lambda), Step (Lambda.Index n) u).
  {
    intros c n a' e k.
    leibniz (&k &n) in &e.
    ex &e quodlibet.
  }
  lemma at_application
    : \forall (c : Context) (f : Lambda) (u : Lambda) (a : Simple) (b : Simple),
        Typing c f (Lambda.Simple.Arrow a b)
        -> ((\forall (m : \Nat0), c m = None)
            -> (\forsome (g : Lambda), f = Lambda.Abstraction g)
              \Disjunction (\forsome (f' : Lambda), Step f f'))
        -> Typing c u a
        -> ((\forall (m : \Nat0), c m = None)
            -> (\forsome (g : Lambda), u = Lambda.Abstraction g)
              \Disjunction (\forsome (u' : Lambda), Step u u'))
        -> (\forall (m : \Nat0), c m = None)
        -> (\forsome (g : Lambda), Lambda.Application f u = Lambda.Abstraction g)
          \Disjunction (\forsome (v : Lambda), Step (Lambda.Application f u) v).
  {
    intros c f u a' b p IHf o IHu k.
    match (&IHf &k) with | l | r end.
    - match &l with | g e end.
      leibniz &e in |- *.
      ipso (_ \disj (Exists.introduction (instantiate &u &g) (Step.contraction &g &u))).
    - match &r with | f' s end.
      let proof facto := Step.function &f &f' &u &s.
      ipso (_ \disj (Exists.introduction (Lambda.Application &f' &u) facto)).
  }
  lemma at_abstraction
    : \forall (c : Context) (t : Lambda) (a : Simple) (b : Simple),
        Typing (Binding.De.Bruijn.extend (Some a) c) t b
        -> ((\forall (m : \Nat0), Binding.De.Bruijn.extend (Some a) c m = None)
            -> (\forsome (g : Lambda), t = Lambda.Abstraction g)
              \Disjunction (\forsome (t' : Lambda), Step t t'))
        -> (\forall (m : \Nat0), c m = None)
        -> (\forsome (g : Lambda), Lambda.Abstraction t = Lambda.Abstraction g)
          \Disjunction (\forsome (v : Lambda), Step (Lambda.Abstraction t) v).
  {
    intros c t' a' b p IHt k.
    ipso ((Exists.introduction &t' (refl (Lambda.Abstraction &t'))) \disj _).
  }
  let proof facto
    := Typing.induction
      (\fun (c : Context) (x : Lambda) (d : Simple) .
        (\forall (m : \Nat0), c m = None)
        -> (\forsome (g : Lambda), x = Lambda.Abstraction g)
          \Disjunction (\forsome (y : Lambda), Step x y))
      &at_index &at_application &at_abstraction
      (\fun (n : \Nat0) . None) &t &a &h (\fun (n : \Nat0) . refl _).
  ipso facto.
Qed.

Module self. (* Lambda.Simple.Law.typing.self *)

Module application. (* Lambda.Simple.Law.typing.self.application *)

(* [fun x . x x] has no type: [x] would need some type [a] and the type
 * [Arrow a b] at once.
 *)
(* Lambda.Simple.Law.typing.self.application.untypability *)
Theorem untypability
  : \forall (c : Context) (a : Simple),
      \neg Typing c
          (Lambda.Abstraction
            (Lambda.Application (Lambda.Index Nat0.Zero) (Lambda.Index Nat0.Zero)))
          a.
Proof.
  intros c a h.
  let proof l
    := typing.abstraction_inversion
      &c (Lambda.Application (Lambda.Index Nat0.Zero) (Lambda.Index Nat0.Zero)) &a &h.
  match &a with | n | a1 a2 end.
  - ex &l quodlibet.
  - let proof i
      := typing.application_inversion _ (Lambda.Index Nat0.Zero) (Lambda.Index Nat0.Zero) &a2 &l.
    match &i with | e j end.
    match &j with | j1 j2 end.
    let proof p := Option.Law.some.injectivity (typing.index_inversion _ _ _ &j1).
    let proof q := Option.Law.some.injectivity (typing.index_inversion _ _ _ &j2).
    leibniz (symm &q) in &p.
    ex (arrow.left.acyclicity &a1 &a2 (symm &p)) quodlibet.
Qed.

End application. (* Lambda.Simple.Law.typing.self.application *)

End self. (* Lambda.Simple.Law.typing.self *)

(* A term of type [a] is reducible at [a] after a substitution that puts a
 * term reducible at [b] for each index of type [b].
 *)
(* Lambda.Simple.Law.typing.reducible_substitution *)
#[local]
Lemma reducible_substitution
  : \forall (c : Context) (t : Lambda) (a : Simple),
      Typing c t a
      -> \forall (s : \Nat0 -> Lambda),
          (\forall (n : \Nat0) (b : Simple), c n = Some b -> Reducible b (s n))
          -> Reducible a (substitute s t).
Proof.
  intros c t a h.
  lemma at_index
    : \forall (c : Context) (n : \Nat0) (a : Simple), c n = Some a
        -> \forall (s : \Nat0 -> Lambda),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> Reducible z (s m))
            -> Reducible a (substitute s (Lambda.Index n)).
  {
    intros c' n a' e s k.
    ipso (&k &n &a' &e).
  }
  lemma at_application
    : \forall (c : Context) (f : Lambda) (u : Lambda) (a : Simple) (b : Simple),
        Typing c f (Lambda.Simple.Arrow a b)
        -> (\forall (s : \Nat0 -> Lambda),
              (\forall (m : \Nat0) (z : Simple), c m = Some z -> Reducible z (s m))
              -> Reducible (Lambda.Simple.Arrow a b) (substitute s f))
        -> Typing c u a
        -> (\forall (s : \Nat0 -> Lambda),
              (\forall (m : \Nat0) (z : Simple), c m = Some z -> Reducible z (s m))
              -> Reducible a (substitute s u))
        -> \forall (s : \Nat0 -> Lambda),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> Reducible z (s m))
            -> Reducible b (substitute s (Lambda.Application f u)).
  {
    intros c' f u a' b p IHf o IHu s k.
    leibniz (Lambda.Law.substitution.case.recurrence.application &s &f &u) in |- *.
    ipso (&IHf &s &k (substitute &s &u) (&IHu &s &k)).
  }
  lemma at_abstraction
    : \forall (c : Context) (t : Lambda) (a : Simple) (b : Simple),
        Typing (Binding.De.Bruijn.extend (Some a) c) t b
        -> (\forall (s : \Nat0 -> Lambda),
              (\forall (m : \Nat0) (z : Simple),
                Binding.De.Bruijn.extend (Some a) c m = Some z -> Reducible z (s m))
              -> Reducible b (substitute s t))
        -> \forall (s : \Nat0 -> Lambda),
            (\forall (m : \Nat0) (z : Simple), c m = Some z -> Reducible z (s m))
            -> Reducible (Lambda.Simple.Arrow a b) (substitute s (Lambda.Abstraction t)).
  {
    intros c' t' a' b p IHt s k.
    lemma instances
      : \forall (u : Lambda), Reducible &a' u
          -> Reducible &b (instantiate u (substitute (lift &s) &t')).
    {
      intros u r.
      lemma zero
        : \forall (z : Simple),
            Binding.De.Bruijn.extend (Some &a') &c' Nat0.Zero = Some z
            -> Reducible z (Binding.De.Bruijn.extend &u &s Nat0.Zero).
      {
        intros z g.
        let proof e := Option.Law.some.injectivity &g.
        leibniz (symm &e) in |- *.
        ipso &r.
      }
      lemma step
        : \forall (m : \Nat0) (z : Simple),
            Binding.De.Bruijn.extend (Some &a') &c' (\increment m) = Some z
            -> Reducible z (Binding.De.Bruijn.extend &u &s (\increment m)).
      {
        intros m z g.
        leibniz (Lambda.Law.extension_increment (Some &a') &c' &m) in &g.
        leibniz (Lambda.Law.extension_increment &u &s &m) in |- *.
        ipso (&k &m &z &g).
      }
      leibniz (Lambda.Law.instantiation.lifted_substitution &s &u &t') in |- *.
      ipso (&IHt (Binding.De.Bruijn.extend &u &s) (Lambda.Law.index_cases _ &zero &step)).
    }
    leibniz (Lambda.Law.substitution.case.recurrence.abstraction &s &t') in |- *.
    ipso (reducibility.abstraction_reducible &a' &b (substitute (lift &s) &t') &instances).
  }
  let proof facto
    := Typing.induction
      (\fun (c' : Context) (x : Lambda) (a' : Simple) .
        \forall (s : \Nat0 -> Lambda),
          (\forall (m : \Nat0) (z : Simple), c' m = Some z -> Reducible z (s m))
          -> Reducible a' (substitute s x))
      &at_index &at_application &at_abstraction &c &t &a &h.
  ipso facto.
Qed.

Module normalization. (* Lambda.Simple.Law.typing.normalization *)

(* Every term with a type is strongly normalizing: no reduction from it goes on
 * for ever.
 *)
(* Lambda.Simple.Law.typing.normalization.strong *)
Theorem strong
  : \forall (c : Context) (t : Lambda) (a : Simple), Typing c t a -> Normalizing.Strong t.
Proof.
  intros c t a h.
  let proof r
    := typing.reducible_substitution &c &t &a &h Lambda.Index
      (\fun (n : \Nat0) (b : Simple) _ . reducibility.index_reducible b n).
  leibniz (Lambda.Law.substitution.identity &t) in &r.
  ipso (reducibility.normalization &a &t &r).
Qed.

End normalization. (* Lambda.Simple.Law.typing.normalization *)

End typing. (* Lambda.Simple.Law.typing *)

End Law. (* Lambda.Simple.Law *)

End Simple. (* Lambda.Simple *)

#[export]
Abbreviation Simple := Simple.T.

End Lambda. (* Lambda *)

Export (notations) Lambda.
Export (notations) Lambda.Simple.

#[export]
Abbreviation Lambda := Lambda.T.
