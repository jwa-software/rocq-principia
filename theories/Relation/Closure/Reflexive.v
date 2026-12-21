(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Relation.Order.

#[local]
Unset Elimination Schemes.

Module Closure. (* Closure *)

Module Reflexive. (* Closure.Reflexive *)

(* [x] is below [y] under the reflexive closure of [R] when it is [y] or below
 * [y] under [R]: the strict order [<] gives [<=].
 *)
(* Closure.Reflexive.T *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> A -> A -> \Prop] *)
Inductive T {A : \Universe} (R : A -> A -> \Prop) (x : A) (y : A) : \Prop :=
  | Same : x = y -> T R x y
  | Step : R x y -> T R x y.

(* The relation and the two values come from the expected type, which is read before
 * the proof given: a relation that computes cannot be read back from that proof.
 *)
#[global]
Arguments Closure.Reflexive.Same {A} {R} {x} {y} & e.
#[global]
Arguments Closure.Reflexive.Step {A} {R} {x} {y} & r.

(* Inside [Module Closure] the name [Reflexive] is the closure; no law here
 * asks for the class of reflexive relations.
 *)
#[export]
Abbreviation Reflexive := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Closure.Reflexive.induction *)
Definition induction
  : \forall (A : \Universe) (R : A -> A -> \Prop) (x : A) (y : A) (P : T R x y -> \Prop),
      (\forall (e : x = y), P (Closure.Reflexive.Same e)) ->
      (\forall (r : R x y), P (Closure.Reflexive.Step r)) ->
      \forall (t : T R x y), P t
  := \fun (A : \Universe) (R : A -> A -> \Prop) (x : A) (y : A) (P : T R x y -> \Prop)
      (same : \forall (e : x = y), P (Closure.Reflexive.Same e))
      (step : \forall (r : R x y), P (Closure.Reflexive.Step r))
      (t : T R x y) .
      match t with
      | Closure.Reflexive.Same e => same e
      | Closure.Reflexive.Step r => step r
      end.

Module Law. (* Closure.Reflexive.Law *)

(* [x] is below [y] under the closure exactly when the two are the same or [R x y] holds. *)
(* Closure.Reflexive.Law.specification *)
Theorem specification
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A) (y : A),
      Reflexive R x y \Biconditional x = y \Disjunction R x y.
Proof.
  intros A R x y.
  divide et impera.
  - intro h.
    match h with | Same e | Step r end.
    + disj e, _.
    + disj _, r.
  - intro h.
    match h with | e | r end.
    + ipso (Closure.Reflexive.Same e).
    + ipso (Closure.Reflexive.Step r).
Qed.

(* Closure.Reflexive.Law.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A),
      Reflexive R x x.
Proof.
  intros A R x.
  ipso (Closure.Reflexive.Same (Identity.reflexivity x)).
Qed.

(* Closure.Reflexive.Law.inclusion *)
Theorem inclusion
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A) (y : A),
      R x y -> Reflexive R x y.
Proof.
  intros A R x y h.
  ipso (Closure.Reflexive.Step h).
Qed.

(* Closure.Reflexive.Law.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {Tr : Transitive R} (l : A) (m : A) (n : A),
      Reflexive R l m -> Reflexive R m n -> Reflexive R l n.
Proof.
  intros A R Tr l m n h1 h2.
  match h1 with | Same e1 | Step below1 end.
  - leibniz e1 in |- *.
    ipso h2.
  - match h2 with | Same e2 | Step below2 end.
    + leibniz e2 in below1.
      ipso (Closure.Reflexive.Step below1).
    + ipso (Closure.Reflexive.Step (Transitive.transitivity l m n below1 below2)).
Qed.

Module left. (* Closure.Reflexive.Law.left *)

(* The closure in the left premise is absorbed: [l <= m] and [m < n] give
 * [l < n].
 *)
(* Closure.Reflexive.Law.left.absorption *)
Theorem absorption
  : \forall {A : \Universe} {R : A -> A -> \Prop} {Tr : Transitive R} {l : A} {m : A} {n : A},
      Reflexive R l m -> R m n -> R l n.
Proof.
  intros A R Tr l m n h k.
  match h with | Same e | Step below end.
  - leibniz e in |- *.
    ipso k.
  - ipso (Transitive.transitivity l m n below k).
Qed.

End left. (* Closure.Reflexive.Law.left *)

Module right. (* Closure.Reflexive.Law.right *)

(* The closure in the right premise is absorbed: [l < m] and [m <= n] give
 * [l < n].
 *)
(* Closure.Reflexive.Law.right.absorption *)
Theorem absorption
  : \forall {A : \Universe} {R : A -> A -> \Prop} {Tr : Transitive R} {l : A} {m : A} {n : A},
      R l m -> Reflexive R m n -> R l n.
Proof.
  intros A R Tr l m n h k.
  match k with | Same e | Step below end.
  - leibniz e in h.
    ipso h.
  - ipso (Transitive.transitivity l m n h below).
Qed.

End right. (* Closure.Reflexive.Law.right *)

(* Of [R x y] and [R y x] asymmetry refuses the pair, so two bounds under the
 * closure leave only [x = y].
 *)
(* Closure.Reflexive.Law.antisymmetry *)
Theorem antisymmetry
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Order.Partial.Strict R} (m : A) (n : A),
      Reflexive R m n -> Reflexive R n m -> m = n.
Proof.
  intros A R S m n h1 h2.
  match h1 with | Same e1 | Step below1 end.
  - ipso e1.
  - match h2 with | Same e2 | Step below2 end.
    + ipso e2.
    + ex (Order.Partial.Strict.Law.asymmetry m n below1 below2) quodlibet.
Qed.

(* Closure.Reflexive.Law.totality *)
Theorem totality
  : \forall {A : \Universe} {R : A -> A -> \Prop} {Tc : Trichotomous R} (m : A) (n : A),
      Reflexive R m n \Disjunction Reflexive R n m.
Proof.
  intros A R Tc m n.
  match (Trichotomous.trichotomy m n) with | below | rest end.
  - ipso ((Closure.Reflexive.Step below) \disj _).
  - match rest with | e | above end.
    + ipso ((Closure.Reflexive.Same e) \disj _).
    + ipso (_ \disj (Closure.Reflexive.Step above)).
Qed.

(* By trichotomy one of [R m n], [m = n] and [R n m] holds, so ruling out the
 * first leaves [n] below [m] under the closure; irreflexivity and asymmetry
 * give the converse.
 *)
(* Closure.Reflexive.Law.negation *)
Theorem negation
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Order.Total.Strict R} (m : A) (n : A),
      \neg R m n \Biconditional Reflexive R n m.
Proof.
  intros A R S m n.
  divide et impera.
  - intro h.
    match (Trichotomous.trichotomy m n) with | below | rest end.
    + ex (h below) quodlibet.
    + match rest with | e | above end.
      * ipso (Closure.Reflexive.Same (Identity.symmetry e)).
      * ipso (Closure.Reflexive.Step above).
  - intro h.
    intro below.
    match h with | Same e | Step above end.
    + leibniz e in below.
      ipso (Irreflexive.irreflexivity m below).
    + ipso (Order.Partial.Strict.Law.asymmetry m n below above).
Qed.

End Law. (* Closure.Reflexive.Law *)

End Reflexive. (* Closure.Reflexive *)

#[export]
Abbreviation Reflexive := Reflexive.T.

End Closure. (* Closure *)

(* Outside [Module Closure], [Reflexive] is the class again, which the
 * instances below are built from.
 *)

#[export]
Instance Closure_Reflexive_partial_order
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Order.Partial.Strict R},
      Order.Partial (Closure.Reflexive R) :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {S : Order.Partial.Strict R} .
    ({| Order.Partial.pre_order :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := Closure.Reflexive.Law.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := Closure.Reflexive.Law.transitivity |} |}
      ; Order.Partial.antisymmetry :=
          {| Antisymmetric.antisymmetry := Closure.Reflexive.Law.antisymmetry |} |}).

#[export]
Instance Closure_Reflexive_total_order
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Order.Total.Strict R},
      Order.Total (Closure.Reflexive R) :=
  \fun {A : \Universe} {R : A -> A -> \Prop} {S : Order.Total.Strict R} .
    ({| Order.Total.partial_order := Closure_Reflexive_partial_order
      ; Order.Total.totality :=
          {| Total.totality := Closure.Reflexive.Law.totality |} |}).

(* What [euclid] reads a step of an order by, and the laws it joins two such
 * steps with.
 *)
#[global]
Ltac2 Set EUCLID.orders := fun () =>
  Some {
    EUCLID.strict_order := constr:(@Order.Partial.Strict);
    EUCLID.closure := constr:(@Closure.Reflexive);
    EUCLID.closed_transitivity := constr:(@Closure.Reflexive.Law.transitivity);
    EUCLID.left_absorption := constr:(@Closure.Reflexive.Law.left.absorption);
    EUCLID.right_absorption := constr:(@Closure.Reflexive.Law.right.absorption);
    EUCLID.inclusion := constr:(@Closure.Reflexive.Law.inclusion) }.
