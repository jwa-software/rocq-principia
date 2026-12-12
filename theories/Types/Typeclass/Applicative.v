(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Types.Typeclass.Functor.
From Principia Require Import Core.All.

Module Applicative. (* Applicative *)

(* A functor that also applies the functions it holds to the values it holds, with [pure]
 * holding one value.
 *)
(* Applicative.T *)
Class T (F : \Universe -> \Universe) : \Universe :=
  { functor
    :: Functor F
  ; pure
    : \forall {A : \Universe},
      A -> F A
  ; ap
    : \forall {A : \Universe} {B : \Universe},
      F (A -> B) -> F A -> F B
  ; identity
    : \forall (A : \Universe) (x : F A),
      ap (pure (\fun (a : A) . a)) x = x
  ; composition
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (u : F (B -> C)) (v : F (A -> B))
        (w : F A),
      ap (ap (ap (pure (\fun (g : B -> C) (f : A -> B) (a : A) . g (f a))) u) v) w = ap u (ap v w)
  ; homomorphism
    : \forall (A : \Universe) (B : \Universe) (f : A -> B) (a : A),
      ap (pure f) (pure a) = pure (f a)
  ; interchange
    : \forall (A : \Universe) (B : \Universe) (u : F (A -> B)) (a : A),
      ap u (pure a) = ap (pure (\fun (f : A -> B) . f a)) u
  ; mapping
    : \forall (A : \Universe) (B : \Universe) (f : A -> B) (x : F A),
      f \map x = ap (pure f) x }.

#[global]
Arguments pure : simpl never.
#[global]
Arguments ap : simpl never.

#[global]
Hint Mode T ! : typeclass_instances.

#[export]
Abbreviation Applicative := T.

Module Law. (* Applicative.Law *)

Module mapping. (* Applicative.Law.mapping *)

(* Mapping over the one value [pure] holds gives [pure] of the function's value. *)
(* Applicative.Law.mapping.homomorphism *)
Theorem homomorphism
  : \forall {F : \Universe -> \Universe} {T : Applicative F} {A : \Universe} {B : \Universe}
      (f : A -> B) (a : A),
      f \map (pure (F := F) a) = pure (f a).
Proof.
  intros F T A B f a.
  leibniz (Applicative.mapping (F := &F) &A &B &f (pure &a)) in |- *.
  ipso (Applicative.homomorphism (F := &F) &A &B &f &a).
Qed.

(* Applying the functions [u] holds to [pure a] maps "apply to [a]" over [u]. *)
(* Applicative.Law.mapping.interchange *)
Theorem interchange
  : \forall {F : \Universe -> \Universe} {T : Applicative F} {A : \Universe} {B : \Universe}
      (u : F (A -> B)) (a : A),
      ap u (pure a) = (\fun (f : A -> B) . f a) \map u.
Proof.
  intros F T A B u a.
  leibniz
    -> (Applicative.interchange &A &B &u &a),
    -> (Applicative.mapping (&A -> &B) &B (\fun (f : &A -> &B) . f &a) &u)
    in |- *.
  quod idem est.
Qed.

End mapping. (* Applicative.Law.mapping *)

Module application. (* Applicative.Law.application *)

(* Mapping [g] over what [ap] gives is applying the functions [u] holds, each followed by
 * [g].
 *)
(* Applicative.Law.application.naturality *)
Theorem naturality
  : \forall {F : \Universe -> \Universe} {T : Applicative F} {A : \Universe} {B : \Universe}
      {C : \Universe} (g : B -> C) (u : F (A -> B)) (v : F A),
      g \map (ap u v) = ap ((\fun (f : A -> B) (a : A) . g (f a)) \map u) v.
Proof.
  intros F T A B C g u v.
  leibniz (Applicative.mapping &B &C &g (ap &u &v)) in |- *.
  leibniz (symm (Applicative.composition &A &B &C (pure (F := &F) &g) &u &v)) in |- *.
  leibniz
    -> (Applicative.homomorphism (F := &F) (&B -> &C) ((&A -> &B) -> &A -> &C)
      (\fun (g' : &B -> &C) (f : &A -> &B) (a : &A) . g' (f a)) &g),
    -> (Applicative.mapping (&A -> &B) (&A -> &C) (\fun (f : &A -> &B) (a : &A) . &g (f a)) &u)
    in |- *.
  quod idem est.
Qed.

End application. (* Applicative.Law.application *)

End Law. (* Applicative.Law *)

End Applicative. (* Applicative *)

#[export]
Abbreviation Applicative := Applicative.T.

#[export]
Existing Instance Applicative.functor.

(* [\pure a] holds the one value [a]; [(\pure)] is the operation by itself. *)
#[global]
Notation "( \pure )" := Applicative.pure
  : principia_type_scope.
#[global]
Notation "\pure a" := (Applicative.pure a)
  (at level 10, a at level 9)
  : principia_type_scope.

(* [fs \ap xs] applies the functions [fs] holds to the values [xs] holds; [(\ap)] is the
 * operation by itself.
 *)
#[global]
Notation "( \ap )" := Applicative.ap
  : principia_type_scope.
#[global]
Notation "fs \ap xs" := (Applicative.ap fs xs)
  (at level 65, left associativity)
  : principia_type_scope.
