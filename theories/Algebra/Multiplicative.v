(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Multiplicative. (* Multiplicative *)

(* [f] carries products and the one of one side to those of the other. *)
(* Multiplicative.T *)
Class T {A : \Universe} {B : \Universe}
        (mul : A -> A -> A) (one : A) (mul' : B -> B -> B) (one' : B) (f : A -> B)
        : \Prop :=
  { multiplicativity
    : (\forall (x : A) (y : A), f (mul x y) = mul' (f x) (f y)) \Conjunction f one = one' }.

#[global]
Hint Mode T ! - - - - - - : typeclass_instances.

#[export]
Abbreviation Multiplicative := T.

Module Law. (* Multiplicative.Law *)

(* Multiplicative.Law.identity *)
Theorem identity
  : \forall {A : \Universe} {mul : A -> A -> A} {one : A},
      Multiplicative mul one mul one (\fun (x : A) . x).
Proof.
  intros A mul one.
  ipso {| multiplicativity :=
            (\fun (x : A) (y : A) . Identity.reflexivity (mul x y)) \conj
              (Identity.reflexivity one) |}.
Qed.

(* Multiplicative.Law.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe}
      {mul : A -> A -> A} {one : A} {mul' : B -> B -> B} {one' : B}
      {mul'' : C -> C -> C} {one'' : C} {f : A -> B} {g : B -> C},
      Multiplicative mul one mul' one' f
      -> Multiplicative mul' one' mul'' one'' g
      -> Multiplicative mul one mul'' one'' (\fun (x : A) . g (f x)).
Proof.
  intros A B C mul one mul' one' mul'' one'' f g F G.
  match &F with | fm end.
  match &G with | gm end.
  match &fm with | fp fo end.
  match &gm with | gp go end.
  lemma product
    : \forall (x : &A) (y : &A), &g (&f (&mul x y)) = &mul'' (&g (&f x)) (&g (&f y)).
  {
    intros x y.
    leibniz
      -> (&fp &x &y),
      -> (&gp (&f &x) (&f &y))
      in |- *.
    quod idem est.
  }
  lemma unit : &g (&f &one) = &one''.
  {
    leibniz
      -> &fo,
      -> &go
      in |- *.
    quod idem est.
  }
  ipso {| multiplicativity := &product \conj &unit |}.
Qed.

End Law. (* Multiplicative.Law *)

End Multiplicative. (* Multiplicative *)

#[export]
Abbreviation Multiplicative := Multiplicative.T.
