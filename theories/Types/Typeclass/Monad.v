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
      bind (\pure a) f = f a \Conjunction bind m (\fun (x : A) . \pure x) = m
  ; associativity
    : \forall (A : \Universe) (B : \Universe) (C : \Universe) (m : F A) (f : A -> F B)
      (g : B -> F C),
      bind (bind m f) g = bind m (\fun (a : A) . bind (f a) g)
  ; application
    : \forall (A : \Universe) (B : \Universe) (fs : F (A -> B)) (xs : F A),
      fs \ap xs = bind fs (\fun (f : A -> B) . bind xs (\fun (x : A) . \pure (f x))) }.

#[global]
Arguments bind : simpl never.

#[global]
Hint Mode T ! : typeclass_instances.

#[export]
Abbreviation Monad := T.

Module Law. (* Monad.Law *)

Module binding. (* Monad.Law.binding *)

Module left. (* Monad.Law.binding.left *)

(* Monad.Law.binding.left.identity *)
Theorem identity
  : \forall {F : \Universe -> \Universe} {T : Monad F} {A : \Universe} {B : \Universe} (a : A)
      (f : A -> F B),
      bind (\pure a) f = f a.
Proof.
  intros F T A B a f.
  let proof both
    := Monad.identity &A &B &a &f (\pure &a).
  match &both with | l _ end.
  ipso &l.
Qed.

End left. (* Monad.Law.binding.left *)

(* Mapping [f] is binding each value to [pure] of its image. *)
(* Monad.Law.binding.mapping *)
Theorem mapping
  : \forall {F : \Universe -> \Universe} {T : Monad F} {A : \Universe} {B : \Universe} (f : A -> B)
      (m : F A),
      f \map m = bind m (\fun (a : A) . \pure (f a)).
Proof.
  intros F T A B f m.
  leibniz
    -> (Applicative.mapping &A &B &f &m),
    -> (Monad.application &A &B (\pure &f) &m),
    -> (binding.left.identity &f (\fun (h : &A -> &B) . bind &m (\fun (a : &A) . \pure (h a))))
    in |- *.
  quod idem est.
Qed.

Module right. (* Monad.Law.binding.right *)

(* Monad.Law.binding.right.identity *)
Theorem identity
  : \forall {F : \Universe -> \Universe} {T : Monad F} {A : \Universe} (m : F A),
      bind m (\fun (a : A) . \pure a) = m.
Proof.
  intros F T A m.
  ipso (trans (symm (binding.mapping (\fun (a : &A) . a) &m)), (Functor.identity &A &m)).
Qed.

End right. (* Monad.Law.binding.right *)

End binding. (* Monad.Law.binding *)

End Law. (* Monad.Law *)

End Monad. (* Monad *)

#[export]
Abbreviation Monad := Monad.T.

#[export]
Existing Instance Monad.applicative.

(* [m \bind f] joins what [f] gives on each value of [m]; [(\bind)] is the operation by itself. *)
#[global]
Notation "( \bind )" := Monad.bind
  : principia_type_scope.
#[global]
Notation "m \bind f" := (Monad.bind m f)
  (at level 67, left associativity)
  : principia_type_scope.
