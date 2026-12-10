(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Bifunctor. (* Bifunctor *)

(* Bifunctor.T *)
Class T (F : \Universe -> \Universe -> \Universe) : \Universe :=
  { map
    : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe},
      (A -> C) -> (B -> D) -> F A B -> F C D
  ; identity
    : \forall (A : \Universe) (B : \Universe) (x : F A B),
      map (fun (a : A) . a) (fun (b : B) . b) x = x
  ; composition
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (D : \Universe) (E : \Universe) (G : \Universe)
      (f1 : A -> C) (f2 : B -> D) (g1 : C -> E) (g2 : D -> G) (x : F A B),
      map g1 g2 (map f1 f2 x) = map (fun (a : A) . g1 (f1 a)) (fun (b : B) . g2 (f2 b)) x }.

#[global] Hint Mode T ! : typeclass_instances.

Abbreviation Bifunctor := T.

End Bifunctor. (* Bifunctor *)

Abbreviation Bifunctor := Bifunctor.T.
