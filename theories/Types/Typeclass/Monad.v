(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Types.Typeclass.Applicative.
From Principia Require Import Core.All.

Module Monad. (* Monad *)

(* Monad.T *)
Class T (F : \Universe -> \Universe) : \Universe :=
  { applicative
    :: Applicative F
  ; bind
    : \forall {A : \Universe} {B : \Universe},
      F A -> (A -> F B) -> F B
  ; identity
    : \forall (A : \Universe) (B : \Universe) (a : A) (f : A -> F B) (m : F A),
      bind (\pure a) f = f a \Conjunction bind m (fun (x : A) . \pure x) = m
  ; associativity
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (m : F A) (f : A -> F B) (g : B -> F C),
      bind (bind m f) g = bind m (fun (a : A) . bind (f a) g)
  ; application
    : \forall (A : \Universe) (B : \Universe) (fs : F (A -> B)) (xs : F A),
      fs \ap xs = bind fs (fun (f : A -> B) . bind xs (fun (x : A) . \pure (f x))) }.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Monad := T.

End Monad. (* Monad *)

Abbreviation Monad := Monad.T.

#[export] Existing Instance Monad.applicative.

(* [m \bind f] joins what [f] gives on each value of [m]; [(\bind)] is the operation by itself. *)
Notation "( \bind )" := Monad.bind
  : principia_type_scope.
Notation "m \bind f" := (Monad.bind m f)
  (at level 67, left associativity)
  : principia_type_scope.
