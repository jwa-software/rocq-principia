(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Functor. (* Functor *)

(* Functor.T *)
Class T (F : \Universe -> \Universe) : \Universe :=
  { map
    : \forall {A : \Universe} {B : \Universe}, (A -> B) -> F A -> F B
  ; identity
    : \forall (A : \Universe) (x : F A), map (\fun (a : A) . a) x = x
  ; composition
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (f : A -> B) (g : B -> C) (x : F A),
      map g (map f x) = map (\fun (a : A) . g (f a)) x
  ; extensionality
    : \forall (A : \Universe) (B : \Universe) (f : A -> B) (g : A -> B) (x : F A),
      (\forall (a : A), f a = g a) -> map f x = map g x }.

#[global]
Arguments map : simpl never.

#[global]
Hint Mode T ! : typeclass_instances.

#[export]
Abbreviation Functor := T.

Module Law. (* Functor.Law *)

Module mapping. (* Functor.Law.mapping *)

(* If [f a = a] for every [a : A], then mapping [f] over any [x : F A] leaves [x] unchanged. *)
(* Functor.Law.mapping.identity *)
Theorem identity
  : \forall {F : \Universe -> \Universe} {T : Functor F} {A : \Universe} (f : A -> A) (x : F A),
      (\forall (a : A), f a = a) -> map f x = x.
Proof.
  intros F T A f x h.
  let proof same
    := Functor.extensionality &A &A &f (\fun (a : &A) . a) &x &h.
  leibniz &same in |- *.
  ipso (Functor.identity &A &x).
Qed.

(* If [h a = g (f a)] for every [a : A], then mapping [h] once over [x : F A]
 * gives the same result as mapping [f] first and [g] second.
 *)
(* Functor.Law.mapping.composition *)
Theorem composition
  : \forall {F : \Universe -> \Universe} {T : Functor F} {A : \Universe} {B : \Universe}
      {C : \Universe} (f : A -> B) (g : B -> C) (h : A -> C) (x : F A),
      (\forall (a : A), h a = g (f a)) -> map g (map f x) = map h x.
Proof.
  intros F T A B C f g h x e.
  let proof same
    := Functor.extensionality &A &C &h (\fun (a : &A) . &g (&f a)) &x &e.
  leibniz &same in |- *.
  ipso (Functor.composition &A &B &C &f &g &x).
Qed.

(* If [f (f a) = a] for every [a : A], then mapping [f] twice over any [x : F A] returns [x]. *)
(* Functor.Law.mapping.involution *)
Theorem involution
  : \forall {F : \Universe -> \Universe} {T : Functor F} {A : \Universe} (f : A -> A) (x : F A),
      (\forall (a : A), f (f a) = a) -> map f (map f x) = x.
Proof.
  intros F T A f x h.
  leibniz (Functor.composition &A &A &A &f &f &x) in |- *.
  ipso (mapping.identity (\fun (a : &A) . &f (&f a)) &x &h).
Qed.

End mapping. (* Functor.Law.mapping *)

End Law. (* Functor.Law *)

End Functor. (* Functor *)

#[export]
Abbreviation Functor := Functor.T.

(* [f \map x] applies [f] to every value [x] holds; [(\map)] is the operation by itself. *)
#[global]
Notation "( \map )" := Functor.map
  : principia_type_scope.
#[global]
Notation "f \map x" := (Functor.map f x)
  (at level 65, left associativity)
  : principia_type_scope.
