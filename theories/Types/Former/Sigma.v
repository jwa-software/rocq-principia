(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

#[local]
Unset Elimination Schemes.

Module Sigma. (* Sigma *)

(* A dependent sum: a [witness] of [A] together with [evidence] of [B] at that
 * witness, so the type of the second component depends on the value of the
 * first. With [B] a predicate it is a value of [A] with a proof about it.
 *)
(* Sigma.T *)
Inductive T (A : \Universe) (B : A -> \Universe) : \Universe :=
  | introduction : \forall (a : A), B a -> T A B.

#[global]
Arguments Sigma.introduction {A} {B} a b.

#[export]
Abbreviation Sigma := T.

(* Sigma.induction *)
(* [\forall (A : \Universe) (B : A -> \Universe) (P : Sigma A B -> \Prop),
 *    (\forall (a : A) (b : B a), P (introduction a b)) -> \forall (s : Sigma A B), P s]
 *)
Definition induction
  : \forall (A : \Universe) (B : A -> \Universe) (P : Sigma A B -> \Prop),
      (\forall (a : A) (b : B a), P (Sigma.introduction a b)) ->
      \forall (s : Sigma A B), P s
  := \fun (A : \Universe) (B : A -> \Universe) (P : Sigma A B -> \Prop)
      (step : \forall (a : A) (b : B a), P (Sigma.introduction a b))
      (s : Sigma A B) .
      match s with
      | Sigma.introduction a b => step a b
      end.

(* Sigma.witness *)
(* [\forall {A : \Universe} {B : A -> \Universe}, Sigma A B -> A] *)
Definition witness := \fun {A : \Universe} {B : A -> \Universe} (s : Sigma A B) .
  match s return A with
  | Sigma.introduction a _ => a
  end.

(* Sigma.evidence *)
(* [\forall {A : \Universe} {B : A -> \Universe} (s : Sigma A B), B (witness s)] *)
Definition evidence := \fun {A : \Universe} {B : A -> \Universe} (s : Sigma A B) .
  match s return B (witness s) with
  | Sigma.introduction _ b => b
  end.

Module Law. (* Sigma.Law *)

(* The constructor is injective in the witness only. The evidence of two
 * equal pairs lies in [B a1] and [B a2], two types, so equal evidence can be
 * stated only along the equation of the witnesses, and even with one witness
 * its proof needs Streicher's axiom K, which this library does not assume.
 *)
Module introduction. (* Sigma.introduction *)

(* Sigma.Law.introduction.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {B : A -> \Universe} {a1 : A} {b1 : B a1} {a2 : A} {b2 : B a2},
      Sigma.introduction a1 b1 = Sigma.introduction a2 b2 -> a1 = a2.
Proof.
  intros A B a1 b1 a2 b2 e.
  congru Sigma.witness, e |- a.
  simpl &a.
  ipso &a.
Qed.

(* Sigma.Law.introduction.surjectivity *)
Theorem surjectivity
  : \forall {A : \Universe} {B : A -> \Universe} (s : Sigma A B),
      s = Sigma.introduction (Sigma.witness s) (Sigma.evidence s).
Proof.
  intros A B s.
  match &s with | a b end.
  quod idem est.
Qed.

End introduction. (* Sigma.introduction *)

End Law. (* Sigma.Law *)

End Sigma. (* Sigma *)

#[export]
Abbreviation Sigma := Sigma.T.

(* [Sigma A B] written as a sum over its witness, [\Sigma (a : A), B a]. *)
#[global]
Notation "\Sigma x .. y , p" := (Sigma _ (fun x . .. (Sigma _ (fun y . p)) ..))
  (at level 10, x binder, y binder, p at level 200)
  : principia_type_scope.
