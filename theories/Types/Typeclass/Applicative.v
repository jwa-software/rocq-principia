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
      ap (pure (fun (a : A) . a)) x = x
  ; composition
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (u : F (B -> C)) (v : F (A -> B))
        (w : F A),
      ap (ap (ap (pure (fun (g : B -> C) (f : A -> B) (a : A) . g (f a))) u) v) w = ap u (ap v w)
  ; homomorphism
    : \forall (A : \Universe) (B : \Universe) (f : A -> B) (a : A),
      ap (pure f) (pure a) = pure (f a)
  ; interchange
    : \forall (A : \Universe) (B : \Universe) (u : F (A -> B)) (a : A),
      ap u (pure a) = ap (pure (fun (f : A -> B) . f a)) u
  ; mapping
    : \forall (A : \Universe) (B : \Universe) (f : A -> B) (x : F A),
      Functor.map f x = ap (pure f) x }.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Applicative := T.

End Applicative. (* Applicative *)

Abbreviation Applicative := Applicative.T.

#[export] Existing Instance Applicative.functor.

(* [\pure a] holds the one value [a]; [(\pure)] is the operation by itself. *)
Notation "( \pure )" := Applicative.pure
  : principia_type_scope.
Notation "\pure a" := (Applicative.pure a)
  (at level 10, a at level 9)
  : principia_type_scope.

(* [fs \ap xs] applies the functions [fs] holds to the values [xs] holds; [(\ap)] is the
 * operation by itself.
 *)
Notation "( \ap )" := Applicative.ap
  : principia_type_scope.
Notation "fs \ap xs" := (Applicative.ap fs xs)
  (at level 65, left associativity)
  : principia_type_scope.
