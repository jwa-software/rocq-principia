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
Definition T :=
  \fun {A : \Universe} (R : A -> A -> \Prop) (x : A) (y : A) .
    (x = y \Disjunction R x y).

(* Inside [Module Closure] the name [Reflexive] is the closure; no law here
 * asks for the class of reflexive relations.
 *)
#[export]
Abbreviation Reflexive := T.

Module Law. (* Closure.Reflexive.Law *)

(* Closure.Reflexive.Law.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A),
      Reflexive R x x.
Proof.
  intros A R x.
  ipso ((Identity.reflexivity &x) \disj _).
Qed.

(* Closure.Reflexive.Law.inclusion *)
Theorem inclusion
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A) (y : A),
      R x y -> Reflexive R x y.
Proof.
  intros A R x y h.
  disj _, &h.
Qed.

(* Closure.Reflexive.Law.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} {Tr : Transitive R} (l : A) (m : A) (n : A),
      Reflexive R l m -> Reflexive R m n -> Reflexive R l n.
Proof.
  intros A R Tr l m n h1 h2.
  unfold T in h1, h2 |- *.
  match &h1 with | e1 | below1 end.
  - leibniz &e1 in |- *.
    ipso &h2.
  - match &h2 with | e2 | below2 end.
    + leibniz &e2 in &below1.
      disj _, &below1.
    + ipso (_ \disj (Transitive.transitivity &l &m &n &below1 &below2)).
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
  unfold T in &h.
  match &h with | e | below end.
  - leibniz &e in |- *.
    ipso &k.
  - ipso (Transitive.transitivity &l &m &n &below &k).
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
  unfold T in &k.
  match &k with | e | below end.
  - leibniz &e in &h.
    ipso &h.
  - ipso (Transitive.transitivity &l &m &n &h &below).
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
  unfold T in h1, h2.
  match &h1 with | e1 | below1 end.
  - ipso &e1.
  - match &h2 with | e2 | below2 end.
    + ipso &e2.
    + ex (Order.Partial.Strict.Law.asymmetry &m &n &below1 &below2) quodlibet.
Qed.

(* Closure.Reflexive.Law.totality *)
Theorem totality
  : \forall {A : \Universe} {R : A -> A -> \Prop} {Tc : Trichotomous R} (m : A) (n : A),
      Reflexive R m n \Disjunction Reflexive R n m.
Proof.
  intros A R Tc m n.
  unfold T in |- *.
  match (Trichotomous.trichotomy &m &n) with | below | rest end.
  - ipso ((_ \disj &below) \disj _).
  - match &rest with | e | above end.
    + ipso ((&e \disj _) \disj _).
    + ipso (_ \disj (_ \disj &above)).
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
  unfold T in |- *.
  divide et impera.
  - intro h.
    match (Trichotomous.trichotomy &m &n) with | below | rest end.
    + ex (&h &below) quodlibet.
    + match &rest with | e | above end.
      * ipso ((Identity.symmetry &e) \disj _).
      * disj _, &above.
  - intro h.
    unfold (\neg _) in |- *.
    intro below.
    match &h with | e | above end.
    + leibniz &e in &below.
      ipso (Irreflexive.irreflexivity &m &below).
    + ipso (Order.Partial.Strict.Law.asymmetry &m &n &below &above).
Qed.

End Law. (* Closure.Reflexive.Law *)

End Reflexive. (* Closure.Reflexive *)

#[export]
Abbreviation Reflexive := Reflexive.T.

(* [y] is reached from [x] in one step of [R] or more. *)
Module Transitive. (* Closure.Transitive *)

(* Closure.Transitive.T *)
(* [\forall {A : \Universe}, (A -> A -> \Prop) -> A -> A -> \Prop] *)
Inductive T {A : \Universe} (R : A -> A -> \Prop) : A -> A -> \Prop :=
  | step : \forall (x : A) (y : A), R x y -> T R x y
  | extension : \forall (x : A) (y : A) (z : A), R x y -> T R y z -> T R x z.

#[export]
Abbreviation Transitive := T.

(* The eliminator that [match ... per] takes, written out. *)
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
        | step _ a b r        => base a b r
        | extension _ a b c r u => more a b c r u (go b c u)
        end.

Module Law. (* Closure.Transitive.Law *)

(* Closure.Transitive.Law.inclusion *)
Theorem inclusion
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A) (y : A),
      R x y -> Transitive R x y.
Proof.
  intros A R x y h.
  ipso (step &R &x &y &h).
Qed.

(* Closure.Transitive.Law.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {R : A -> A -> \Prop} (x : A) (y : A) (z : A),
      Transitive R x y -> Transitive R y z -> Transitive R x z.
Proof.
  intros A R x y z h1 h2.
  ipso
    (Closure.Transitive.induction &A &R
      (\fun (a : &A) (b : &A) . \forall (c : &A), Transitive &R b c -> Transitive &R a c)
      (\fun (a : &A) (b : &A) (r : &R a b) (c : &A) (k : Transitive &R b c) .
        extension &R a b c r k)
      (\fun (a : &A) (b : &A) (d : &A) (r : &R a b) (u : Transitive &R b d)
          (IH : \forall (c : &A), Transitive &R d c -> Transitive &R b c) (c : &A)
          (k : Transitive &R d c) .
        extension &R a b c r (IH c k))
      &x &y &h1 &z &h2).
Qed.

End Law. (* Closure.Transitive.Law *)

End Transitive. (* Closure.Transitive *)

#[export]
Abbreviation Transitive := Transitive.T.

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

#[export]
Instance Closure_Transitive_transitive
  : \forall {A : \Universe} {R : A -> A -> \Prop}, Transitive (Closure.Transitive R) :=
  \fun {A : \Universe} {R : A -> A -> \Prop} .
    ({| Transitive.transitivity := Closure.Transitive.Law.transitivity |}).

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
