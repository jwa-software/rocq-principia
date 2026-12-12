(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Deduction.Disjunction.
From Principia Require Import Core.Deduction.Falsum.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.All.

#[local]
Unset Elimination Schemes.

Module Identity. (* Identity *)

(* The identity type, which [=] spells: two terms of one type that are the
 * same term. [x] is a parameter and the second argument an index, so the
 * one ctor can only ever produce [Identity A x x]. A proof that [x] equals
 * something will exist only when that something is [x].
 *)
(* Identity.T *)
Inductive T (A : \Universe) (x : A) : A -> \Prop :=
  | introduction : T A x x.

#[global]
Arguments Identity.T            {A} x _.
#[global]
Arguments Identity.introduction {A} x.

#[export]
Abbreviation Identity := T.

(* [quod idem est] closes an equation of this type and no other goal. Set
 * [ #[global] ], since a plain [Ltac2 Set] inside a module holds only where
 * the module is imported, and the laws below and every file that imports
 * this one need it.
 *)
#[global]
Ltac2 Set Auxiliary.equality := fun () => Some constr:(@Identity.T).

(* The level is reserved in [Core.Notations]; only the meaning belongs here. *)
#[global]
Notation "x = y" := (Identity x y)
  : principia_type_scope.

(* The same with no arguments, for where the relation is passed rather than
 * applied.
 *)
#[global]
Notation "'(=)'" := Identity (only parsing)
  : principia_type_scope.

(* Carries a proof across the equation. The tactics fill the slots of
 * [core.eq.ind] by position, so this order -- [P] before the proof and
 * [y] after it -- is the order the registration needs.
 *)
(* Identity.induction *)
Theorem induction
  : \forall {A : \Universe} (x : A) (P : A -> \Prop), P x ->
    \forall (y : A), x = y -> P y.
Proof.
  (* The context gains [A], [x], [P] and [p]:
   * [|- \forall (y : A), x = y -> P y]
   *)
  intros A x P p.
  (* The context gains [y] and [e]: [|- P y] *)
  intros y e.
  (* [x] is a parameter, so fixed for every ctor; [y] is an index, so each
   * ctor chooses it. [Identity.introduction] is the only ctor and it
   * chooses the parameter, which is why [y] becomes [x] and not the other
   * way: [|- P x]
   *)
  match e with end.
  (* [p] is a proof of the goal as it stands. *)
  ipso p.
Defined.

(* Every term equals itself: the reflexivity law of [=]. *)
(* Identity.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} (x : A), x = x.
Proof.
  intros A x.
  ipso (Identity.introduction x).
Defined.

(* Identity.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {x : A} {y : A}, x = y -> y = x.
Proof.
  intros A x y e.
  match e with end.
  quod idem est.
Defined.

(* Identity.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {x : A} {y : A} {z : A}, x = y -> y = z -> x = z.
Proof.
  intros A x y z e1 e2.
  match e2 with end.
  ipso e1.
Defined.

(* Identity.congruence *)
Theorem congruence
  : \forall {A : \Universe} {B : \Universe} {x : A} {y : A} (f : A -> B), x = y -> f x = f y.
Proof.
  intros A B x y f e.
  match e with end.
  quod idem est.
Defined.

(* Gottfried Leibniz's law: whatever holds of [x] holds of anything equal to
 * [x]. [Defined], so that a term the [leibniz] tactic builds still computes.
 *)
(* Identity.Leibniz *)
Theorem Leibniz
  : \forall {A : \Universe} {x : A} {y : A} (P : A -> \Prop), x = y -> P x -> P y.
Proof.
  intros A x y P e p.
  match e with end.
  ipso p.
Defined.

Module Hedberg. (* Identity.Hedberg *)

(* [\forall {A : \Universe},
 *    (\forall (x : A) (y : A), x = y \Disjunction (\neg (x = y))) ->
 *    \forall (x : A) (y : A), x = y -> x = y]
 *)
(* Identity.Hedberg.decided *)
#[local]
Definition decided
  :=
  \fun {A : \Universe}
    (decide : \forall (x : A) (y : A), x = y \Disjunction (\neg (x = y)))
    (x : A) (y : A) (e : x = y) .
    match decide x y with
    | l \disj _ => l
    | _ \disj r => let falsum: \Falsum := (r e) in Falsum.Law.elimination (x = y) falsum
    end.

End Hedberg. (* Identity.Hedberg *)

Module Law. (* Identity.Law *)

(* Identity.Law.cancellation *)
#[local]
Theorem cancellation
  : \forall {A : \Universe} {x : A} {y : A} (r : x = y),
      transitivity (symmetry r) r = reflexivity y.
Proof.
  intros A x y r.
  (*
   * [|- transitivity
   *       (symmetry (introduction x))
   *       (introduction x)
   *     = reflexivity x]
   *)
  match r with end.
  lemma facto : Identity.introduction &x = Identity.introduction &x.
  {
    quod idem est.
  }

  let proof facto
    : Identity.introduction &x = reflexivity &x
    := facto.

  let proof facto
    : transitivity
        (Identity.introduction &x)
        (Identity.introduction &x)
      = reflexivity &x
    := facto.

  let proof facto
    : transitivity
        (symmetry (Identity.introduction &x))
        (Identity.introduction &x)
      = reflexivity &x
    := facto.

  ipso facto.
Qed.

Module Hedberg. (* Identity.Law.Hedberg *)

(* Identity.Law.Hedberg.constancy *)
#[local]
Theorem constancy
  : \forall {A : \Universe}
      (decide : \forall (x : A) (y : A), x = y \Disjunction (\neg (x = y)))
      (x : A) (y : A) (p : x = y) (q : x = y),
      Hedberg.decided decide x y p = Hedberg.decided decide x y q.
Proof.
  intros A decide x y p q.
  apply \delta-reduction Hedberg.decided to |- *.
  apply \beta-reduction to |- *.
  apply \zeta-reduction to |- *.
  match (decide x y) with | r | n end.
  - quod idem est.
  - apply \delta-reduction (\neg _) to n.
    apply \beta-reduction to n.
    let proof falso := n p.
    ex falso quodlibet.
Qed.

(* Identity.Law.Hedberg.retraction *)
#[local]
Theorem retraction
  : \forall {A : \Universe}
      (decide : \forall (x : A) (y : A), x = y \Disjunction (\neg (x = y)))
      (x : A) (y : A) (e : x = y),
      transitivity
        (symmetry (Hedberg.decided decide x x (reflexivity x)))
        (Hedberg.decided decide x y e)
      = e.
Proof.
  intros A decide x y p.
  match p with end.
  ipso (cancellation (Hedberg.decided decide x x (reflexivity x))).
Qed.

(* Identity.Law.Hedberg.uniqueness *)
Theorem uniqueness
  : \forall {A : \Universe},
      (\forall (x : A) (y : A), x = y \Disjunction (\neg (x = y))) ->
      \forall (x : A) (y : A) (p : x = y) (q : x = y), p = q.
Proof.
  intros A decide x y p q.

  let proof rp := Hedberg.retraction decide x y p.
  let proof rq := Hedberg.retraction decide x y q.
  let proof c  := Hedberg.constancy  decide x y p q.

  let base := Hedberg.decided decide x x (reflexivity x)
  in *.

  let proof step := congruence (\fun (e : x = y) . transitivity (symmetry base) e) c.
  let proof rp' := symmetry rp.
  ipso (transitivity rp' (transitivity step rq)).
Qed.

End Hedberg. (* Identity.Law.Hedberg *)

End Law. (* Identity.Law *)

End Identity. (* Identity *)

#[export]
Abbreviation Identity := Identity.T.

(* Makes [=] and [(=)], declared in [Module Identity], usable in every file
 * that imports this one.
 *)
Export (notations) Identity.

(* The [leibniz] tactic builds its proofs from [Identity.Leibniz]. Set
 * outside [Module Identity], where it would hold only while that module is
 * imported.
 *)
#[export]
Ltac2 Set LEIBNIZ.law := fun () => Some constr:(@Identity.Leibniz).

(* [ipso] and the modi flip an equation, beneath any number of negations, with these two laws. *)
#[export]
Ltac2 Set Auxiliary.symmetry := fun () => Some constr:(@Identity.symmetry).

#[export]
Ltac2 Set Auxiliary.negation :=
  fun () => Some (constr:(Negation), constr:(@Negation.Law.contraposition)).

(* [build_eqdata_gen] in rocqlib.ml demands exactly these six; a single
 * missing one surfaces as [No primitive equality found].
 *)
#[global]
Register Identity            as core.eq.type.
#[global]
Register Identity.introduction as core.eq.refl.
#[global]
Register Identity.induction    as core.eq.ind.
#[global]
Register Identity.symmetry     as core.eq.sym.
#[global]
Register Identity.transitivity as core.eq.trans.
#[global]
Register Identity.congruence   as core.eq.congr.
