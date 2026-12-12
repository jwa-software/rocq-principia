(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Additive. (* Additive *)

(* [f] carries sums and the zero of one side to those of the other. *)
(* Additive.T *)
Class T {A : \Universe} {B : \Universe}
        (add : A -> A -> A) (zero : A) (add' : B -> B -> B) (zero' : B) (f : A -> B)
        : \Prop :=
  { additivity
    : (\forall (x : A) (y : A), f (add x y) = add' (f x) (f y)) \Conjunction f zero = zero' }.

#[global]
Hint Mode T ! - - - - - - : typeclass_instances.

#[export]
Abbreviation Additive := T.

Module Law. (* Additive.Law *)

(* Additive.Law.identity *)
Theorem identity
  : \forall {A : \Universe} {add : A -> A -> A} {zero : A},
      Additive add zero add zero (\fun (x : A) . x).
Proof.
  intros A add zero.
  ipso {| additivity :=
            (\fun (x : A) (y : A) . Identity.reflexivity (add x y)) \conj
              (Identity.reflexivity zero) |}.
Qed.

(* Additive.Law.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe}
      {add : A -> A -> A} {zero : A} {add' : B -> B -> B} {zero' : B}
      {add'' : C -> C -> C} {zero'' : C} {f : A -> B} {g : B -> C},
      Additive add zero add' zero' f
      -> Additive add' zero' add'' zero'' g
      -> Additive add zero add'' zero'' (\fun (x : A) . g (f x)).
Proof.
  intros A B C add zero add' zero' add'' zero'' f g F G.
  match &F with | fa end.
  match &G with | ga end.
  match &fa with | fs fz end.
  match &ga with | gs gz end.
  lemma sum
    : \forall (x : &A) (y : &A), &g (&f (&add x y)) = &add'' (&g (&f x)) (&g (&f y)).
  {
    intros x y.
    leibniz
      -> (&fs &x &y),
      -> (&gs (&f &x) (&f &y))
      in |- *.
    quod idem est.
  }
  lemma unit : &g (&f &zero) = &zero''.
  {
    leibniz
      -> &fz,
      -> &gz
      in |- *.
    quod idem est.
  }
  ipso {| additivity := &sum \conj &unit |}.
Qed.

End Law. (* Additive.Law *)

End Additive. (* Additive *)

#[export]
Abbreviation Additive := Additive.T.
