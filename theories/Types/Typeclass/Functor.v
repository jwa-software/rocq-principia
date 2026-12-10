(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Functor. (* Functor *)

(* Functor.T *)
Class T (F : \Universe -> \Universe) : \Universe :=
  { map
    : \forall {A : \Universe} {B : \Universe},
      (A -> B) -> F A -> F B
  ; identity
    : \forall (A : \Universe) (x : F A),
      map (fun (a : A) . a) x = x
  ; composition
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (f : A -> B) (g : B -> C) (x : F A),
      map g (map f x) = map (fun (a : A) . g (f a)) x }.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Functor := T.

End Functor. (* Functor *)

Abbreviation Functor := Functor.T.

(* [\map f x] applies [f] to every value [x] holds; [(\map)] is the operation by itself. *)
Notation "( \map )" := Functor.map
  : principia_type_scope.
Notation "\map f x" := (Functor.map f x)
  (at level 10, f at level 9, x at level 9)
  : principia_type_scope.
