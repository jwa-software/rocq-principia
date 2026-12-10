(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Monad. (* Monad *)

(* Monad.T *)
Class T (F : \Universe -> \Universe) : \Universe :=
  { unit
    : \forall {A : \Universe},
      A -> F A
  ; bind
    : \forall {A : \Universe} {B : \Universe},
      F A -> (A -> F B) -> F B
  ; identity
    : \forall (A : \Universe) (B : \Universe) (a : A) (f : A -> F B) (m : F A),
      bind (unit a) f = f a \Conjunction bind m (fun (x : A) . unit x) = m
  ; associativity
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (m : F A) (f : A -> F B) (g : B -> F C),
      bind (bind m f) g = bind m (fun (a : A) . bind (f a) g) }.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Monad := T.

End Monad. (* Monad *)

Abbreviation Monad := Monad.T.

(* [\bind m f] joins what [f] gives on each value of [m]; [(\bind)] is the operation by itself. *)
Notation "( \bind )" := Monad.bind
  : principia_type_scope.
Notation "\bind m f" := (Monad.bind m f)
  (at level 10, m at level 9, f at level 9)
  : principia_type_scope.
