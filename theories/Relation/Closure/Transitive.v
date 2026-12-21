(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Relation.Order.

#[local]
Unset Elimination Schemes.

Module Closure. (* Closure *)

(* [y] is reached from [x] in one step of [R] or more. *)
Module Transitive. (* Closure.Transitive *)

(* Closure.Transitive.T *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> A -> A -> \Prop] *)
Inductive T {A : \Universe} (R : A -> A -> \Prop) : A -> A -> \Prop :=
  | Step : \forall (x : A) (y : A), R x y -> T R x y
  | Extension : \forall (x : A) (y : A) (z : A), R x y -> T R y z -> T R x z.

#[export]
Abbreviation Transitive := T.

(* The eliminator of the transitive closure, written out. *)
(* Closure.Transitive.induction *)
Definition induction
  : \forall (A : \Universe) (R : A -> A -> \Prop) (P : A -> A -> \Prop),
      (\forall (x : A) (y : A), R x y -> P x y) ->
      (\forall (x : A) (y : A) (z : A), R x y -> T R y z -> P y z -> P x z) ->
      \forall (x : A) (y : A), T R x y -> P x y
  := \fun (A : \Universe) (R : A -> A -> \Prop) (P : A -> A -> \Prop)
      (base : \forall (x : A) (y : A), R x y -> P x y)
      (more : \forall (x : A) (y : A) (z : A), R x y -> T R y z -> P y z -> P x z) .
      fix go (x : A) (y : A) (t : T R x y) {struct t} : P x y :=
        match t in T _ a b return P a b with
        | Step _ a b r        => base a b r
        | Extension _ a b c r u => more a b c r u (go b c u)
        end.

Module Law. (* Closure.Transitive.Law *)

(* Closure.Transitive.Law.inclusion *)
Theorem inclusion
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A) (y : A),
      R x y -> Transitive R x y.
Proof.
  intros A R x y h.
  ipso (Step R x y h).
Qed.

(* Closure.Transitive.Law.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A) (y : A) (z : A),
      Transitive R x y -> Transitive R y z -> Transitive R x z.
Proof.
  intros A R x y z h1 h2.
  ipso
    (Closure.Transitive.induction A R
      (\fun (a : A) (b : A) . \forall (c : A), Transitive R b c -> Transitive R a c)
      (\fun (a : A) (b : A) (r : R a b) (c : A) (k : Transitive R b c) .
        Extension R a b c r k)
      (\fun (a : A) (b : A) (d : A) (r : R a b) (u : Transitive R b d)
          (IH : \forall (c : A), Transitive R d c -> Transitive R b c) (c : A)
          (k : Transitive R d c) .
        Extension R a b c r (IH c k))
      x y h1 z h2).
Qed.

End Law. (* Closure.Transitive.Law *)

End Transitive. (* Closure.Transitive *)

#[export]
Abbreviation Transitive := Transitive.T.

End Closure. (* Closure *)

(* Outside [Module Closure], [Transitive] is the class again, of which the
 * instance below is one.
 *)

#[export]
Instance Closure_Transitive_transitive
  : \forall {A : \Universe} {R : A -> A -> \Prop}, Transitive (Closure.Transitive R) :=
  \fun {A : \Universe} {R : A -> A -> \Prop} .
    ({| Transitive.transitivity := Closure.Transitive.Law.transitivity |}).
