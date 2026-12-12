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
      map (\fun (a : A) . a) (\fun (b : B) . b) x = x
  ; composition
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (D : \Universe) (E : \Universe)
      (G : \Universe)
      (f1 : A -> C) (f2 : B -> D) (g1 : C -> E) (g2 : D -> G) (x : F A B),
      map g1 g2 (map f1 f2 x) = map (\fun (a : A) . g1 (f1 a)) (\fun (b : B) . g2 (f2 b)) x }.

#[global]
Hint Mode T ! : typeclass_instances.

#[export]
Abbreviation Bifunctor := T.

Module Law. (* Bifunctor.Law *)

Module mapping. (* Bifunctor.Law.mapping *)

Module left. (* Bifunctor.Law.mapping.left *)

(* Two changes of the left side in a row are one change by their composite. *)
(* Bifunctor.Law.mapping.left.composition *)
Theorem composition
  : \forall {F : \Universe -> \Universe -> \Universe} {T : Bifunctor F} {A : \Universe}
      {B : \Universe} {C : \Universe} {D : \Universe} (f : A -> B) (g : B -> C) (x : F A D),
      map g (\fun (d : D) . d) (map f (\fun (d : D) . d) x)
      = map (\fun (a : A) . g (f a)) (\fun (d : D) . d) x.
Proof.
  intros F T A B C D f g x.
  ipso (Bifunctor.composition &A &D &B &D &C &D &f (\fun (d : &D) . d) &g (\fun (d : &D) . d) &x).
Qed.

End left. (* Bifunctor.Law.mapping.left *)

Module right. (* Bifunctor.Law.mapping.right *)

(* Two changes of the right side in a row are one change by their composite. *)
(* Bifunctor.Law.mapping.right.composition *)
Theorem composition
  : \forall {F : \Universe -> \Universe -> \Universe} {T : Bifunctor F} {A : \Universe}
      {B : \Universe} {C : \Universe} {D : \Universe} (f : B -> C) (g : C -> D) (x : F A B),
      map (\fun (a : A) . a) g (map (\fun (a : A) . a) f x)
      = map (\fun (a : A) . a) (\fun (b : B) . g (f b)) x.
Proof.
  intros F T A B C D f g x.
  ipso (Bifunctor.composition &A &B &A &C &A &D (\fun (a : &A) . a) &f (\fun (a : &A) . a) &g &x).
Qed.

End right. (* Bifunctor.Law.mapping.right *)

(* Changing the left side and the right side one after the other gives the same in either
 * order.
 *)
(* Bifunctor.Law.mapping.commutation *)
Theorem commutation
  : \forall {F : \Universe -> \Universe -> \Universe} {T : Bifunctor F} {A : \Universe}
      {B : \Universe} {C : \Universe} {D : \Universe} (f : A -> C) (g : B -> D) (x : F A B),
      map f (\fun (d : D) . d) (map (\fun (a : A) . a) g x)
      = map (\fun (c : C) . c) g (map f (\fun (b : B) . b) x).
Proof.
  intros F T A B C D f g x.
  let proof first
    := Bifunctor.composition &A &B &A &D &C &D (\fun (a : &A) . a) &g &f (\fun (d : &D) . d) &x.
  let proof second
    := Bifunctor.composition &A &B &C &B &C &D &f (\fun (b : &B) . b) (\fun (c : &C) . c) &g &x.
  ipso (trans &first, (symm &second)).
Qed.

End mapping. (* Bifunctor.Law.mapping *)

End Law. (* Bifunctor.Law *)

End Bifunctor. (* Bifunctor *)

#[export]
Abbreviation Bifunctor := Bifunctor.T.
