(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Export Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Not.

Module Ordered. (* Ordered *)

(* A strict total order [R] on a type whose values [Comparable] tells apart, decided by
 * [precedes].
 *)
(* Ordered.T *)
Class T {A : \Universe} {E : Comparable A} (R : A -> A -> \Prop) : \Universe :=
  { precedes
    : A -> A -> \Bool
  ; reflection
    : \forall (m : A) (n : A),
      precedes m n = true \Biconditional R m n
  ; irreflexivity
    : \forall (n : A),
      \neg (R n n)
  ; transitivity
    : \forall (l : A) (m : A) (n : A),
      R l m -> R m n -> R l n
  ; trichotomy
    : \forall (m : A) (n : A),
      R m n \Disjunction m = n \Disjunction R n m }.

#[global]
Arguments precedes : simpl never.

#[global]
Hint Mode T ! - - : typeclass_instances.

#[export]
Abbreviation Ordered := T.

(* [Comparison.Equal] where [Comparable] finds the values equal; otherwise [precedes]
 * decides between the other two.
 *)
(* Ordered.compare *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> A -> A -> Comparison]
 *)
Definition compare
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (m : A) (n : A) .
  match (m == n) with
  | true  => Comparison.Equal
  | false =>
      match Ordered.precedes m n with
      | true  => Comparison.Less
      | false => Comparison.Greater
      end
  end.

(* Ordered.precedes_or_equal_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}, Ordered R -> A -> A ->
 *   \Bool]
 *)
Definition precedes_or_equal_to
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (m : A) (n : A) .
  \not (Ordered.precedes n m).

(* Ordered.succeeds *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}, Ordered R -> A -> A ->
 *   \Bool]
 *)
Definition succeeds
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} .
  (\swap Ordered.precedes : A -> A -> \Bool).

(* Ordered.succeeds_or_equal_to *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}, Ordered R -> A -> A ->
 *   \Bool]
 *)
Definition succeeds_or_equal_to
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} .
  (\swap precedes_or_equal_to : A -> A -> \Bool).

(* Ordered.min *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}, Ordered R -> A -> A -> A] *)
Definition min
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (m : A) (n : A) .
  match Ordered.precedes n m with
  | true  => n
  | false => m
  end.

(* Ordered.max *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop}, Ordered R -> A -> A -> A] *)
Definition max
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (m : A) (n : A) .
  match Ordered.precedes m n with
  | true  => n
  | false => m
  end.

Module Law1. (* Ordered.Law *)

Module comparison. (* Ordered.Law.comparison *)

(* Ordered.Law.comparison.specification *)
Theorem specification
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    (compare m n = Comparison.Less \Biconditional R m n)
      \Conjunction (compare m n = Comparison.Equal \Biconditional m = n).
Proof.
  intros A E R O m n.
  unfold compare in |- *.
  match (&m == &n) with | | end |- c.
  - let proof same := modus aequans (Setoid.Decidable.reflection &m &n), &c.
    divide et impera; divide et impera.
    + quod est absurdum.
    + intro h.
      leibniz &same in &h.
      ex (Ordered.irreflexivity &n &h) quodlibet.
    + intro e.
      ipso &same.
    + intro e.
      quod idem est.
  - let proof distinct := modus aequans (Setoid.Decidable.Law.equality.refutation &m &n), &c.
    match (Ordered.precedes &m &n) with | | end |- d.
    + divide et impera; divide et impera.
      * intro e.
        ipso (modus aequans (Ordered.reflection &m &n), &d).
      * intro h.
        quod idem est.
      * quod est absurdum.
      * intro e.
        ex (&distinct &e) quodlibet.
    + divide et impera; divide et impera.
      * quod est absurdum.
      * intro h.
        let proof t := modus aequans (Ordered.reflection &m &n), &h.
        leibniz &t in &d.
        ex &d quodlibet.
      * quod est absurdum.
      * intro e.
        ex (&distinct &e) quodlibet.
Qed.

(* Ordered.Law.comparison.reflexivity *)
Theorem reflexivity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (n : A),
    compare n n = Comparison.Equal.
Proof.
  intros A E R O n.
  match (comparison.specification &n &n) with | _ s end.
  ipso (modus aequans &s, (refl &n)).
Qed.

(* [compare n m] is [compare m n] read from the other side. *)
(* Ordered.Law.comparison.antisymmetry *)
Theorem antisymmetry
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    compare m n = Comparison.transpose (compare n m).
Proof.
  intros A E R O m n.
  match (compare &n &m) with | | | end |- c.
  - match (comparison.specification &n &m) with | s _ end.
    let proof h := modus aequans &s, &c.
    match (compare &m &n) with | | | end |- d.
    + match (comparison.specification &m &n) with | s' _ end.
      let proof g := modus aequans &s', &d.
      ex (Ordered.irreflexivity &m (Ordered.transitivity &m &n &m &g &h)) quodlibet.
    + match (comparison.specification &m &n) with | _ e end.
      let proof same := modus aequans &e, &d.
      leibniz &same in &h.
      ex (Ordered.irreflexivity &n &h) quodlibet.
    + quod idem est.
  - match (comparison.specification &n &m) with | _ e end.
    let proof same := modus aequans &e, &c.
    leibniz &same in |- *.
    leibniz (comparison.reflexivity &m) in |- *.
    quod idem est.
  - match (Ordered.trichotomy &m &n) with | less | rest end.
    + match (comparison.specification &m &n) with | s _ end.
      leibniz (modus aequans &s, &less) in |- *.
      quod idem est.
    + match &rest with | same | greater end.
      * leibniz &same in &c.
        leibniz (comparison.reflexivity &n) in &c.
        ex &c quodlibet.
      * match (comparison.specification &n &m) with | s _ end.
        let proof t := modus aequans &s, &greater.
        leibniz &t in &c.
        ex &c quodlibet.
Qed.

Module strict. (* Ordered.Law.comparison.strict *)

(* Ordered.Law.comparison.strict.specification *)
Theorem specification
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    compare m n = Comparison.Less \Biconditional R m n.
Proof.
  intros A E R O m n.
  match (comparison.specification &m &n) with | s _ end.
  ipso &s.
Qed.

(* Ordered.Law.comparison.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (m : A) (n : A),
    compare l m = Comparison.Less -> compare m n = Comparison.Less -> compare l n = Comparison.Less.
Proof.
  intros A E R O l m n lm mn.
  let proof lm' := modus aequans (comparison.strict.specification &l &m), &lm.
  let proof mn' := modus aequans (comparison.strict.specification &m &n), &mn.
  ipso (modus aequans (comparison.strict.specification &l &n),
    (Ordered.transitivity &l &m &n &lm' &mn')).
Qed.

Module transposition. (* Ordered.Law.comparison.strict.transposition *)

(* [Comparison.Greater] is [Comparison.Less] read from the other side. *)
(* Ordered.Law.comparison.strict.transposition.specification *)
Theorem specification
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    compare m n = Comparison.Greater \Biconditional R n m.
Proof.
  intros A E R O m n.
  leibniz (comparison.antisymmetry m n) in |- *.
  divide et impera.
  - intro e.
    match (compare n m) with | | | end |- c.
    + match (comparison.specification n m) with | s _ end.
      ipso (modus aequans s, c).
    + ex e quodlibet.
    + ex e quodlibet.
  - intro h.
    match (comparison.specification n m) with | s _ end.
    modus aequans s, h |- e.
    leibniz e in |- *.
    quod idem est.
Qed.

End transposition. (* Ordered.Law.comparison.strict.transposition *)

End strict. (* Ordered.Law.comparison.strict *)

Module equality. (* Ordered.Law.comparison.equality *)

(* Ordered.Law.comparison.equality.specification *)
Theorem specification
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    compare m n = Comparison.Equal \Biconditional m = n.
Proof.
  intros A E R O m n.
  match (comparison.specification &m &n) with | _ s end.
  ipso &s.
Qed.

End equality. (* Ordered.Law.comparison.equality *)

(* An order embedding [f], [R m n] exactly when [f m] is below [f n], keeps the answer of
 * [compare].
 *)
(* Ordered.Law.comparison.embedding *)
Theorem embedding
  : \forall {A : \Universe}
      {EA : Comparable A}
      {RA : A -> A -> \Prop}
      {OA : Ordered RA}
      {B : \Universe}
      {EB : Comparable B}
      {RB : B -> B -> \Prop}
      {OB : Ordered RB}
      (f : A -> B),
    (\forall (m : A) (n : A), RA m n \Biconditional RB (f m) (f n)) ->
    \forall (m : A) (n : A), compare m n = compare (f m) (f n).
Proof.
  intros A EA RA OA B EB RB OB f h m n.
  match (compare &m &n) with | Less | Equal | Greater end |- c.
  - let proof l := modus aequans (comparison.strict.specification &m &n), &c.
    let proof l' := modus aequans (&h &m &n), &l.
    ipso (modus aequans (comparison.strict.specification (&f &m) (&f &n)), &l').
  - leibniz (modus aequans (comparison.equality.specification &m &n), &c) in |- *.
    ipso (comparison.reflexivity (&f &n)).
  - let proof g := modus aequans (comparison.strict.transposition.specification &m &n), &c.
    let proof g' := modus aequans (&h &n &m), &g.
    ipso (modus aequans (comparison.strict.transposition.specification (&f &m) (&f &n)), &g').
Qed.

End comparison. (* Ordered.Law.comparison *)

Module order. (* Ordered.Law.order *)

Module strict. (* Ordered.Law.order.strict *)

(* Ordered.Law.order.strict.refutation *)
Theorem refutation
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    Ordered.precedes m n = false \Biconditional Closure.Reflexive R n m.
Proof.
  intros A E R O m n.
  unfold Closure.Reflexive in |- *.
  divide et impera.
  - intro f.
    match (Ordered.trichotomy &m &n) with | less | rest end.
    + let proof t := modus aequans (Ordered.reflection &m &n), &less.
      leibniz &t in &f.
      ex &f quodlibet.
    + match &rest with | same | greater end.
      * ipso ((symm &same) \disj _).
      * ipso (_ \disj &greater).
  - intro h.
    match (Ordered.precedes &m &n) with | | end |- t.
    + let proof less := modus aequans (Ordered.reflection &m &n), &t.
      match &h with | same | greater end.
      * leibniz &same in &less.
        ex (Ordered.irreflexivity &m &less) quodlibet.
      * ex (Ordered.irreflexivity &m (Ordered.transitivity &m &n &m &less &greater)) quodlibet.
    + quod idem est.
Qed.

(* [m] precedes [n] exactly when [n] does not precede or equal [m]. *)
(* Ordered.Law.order.strict.complement *)
Theorem complement
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    Ordered.precedes m n = \not (precedes_or_equal_to n m).
Proof.
  intros A E R O m n.
  unfold precedes_or_equal_to in |- *.
  match (Ordered.precedes &m &n) with | | end; quod idem est.
Qed.

(* Ordered.Law.order.strict.transposition *)
Theorem transposition
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    succeeds m n = Ordered.precedes n m.
Proof.
  intros A E R O m n.
  unfold succeeds in |- *.
  quod idem est.
Qed.

(* An order embedding [f], [R m n] exactly when [f m] is below [f n], keeps the answer of
 * [precedes].
 *)
(* Ordered.Law.order.strict.embedding *)
Theorem embedding
  : \forall {A : \Universe}
      {EA : Comparable A}
      {RA : A -> A -> \Prop}
      {OA : Ordered RA}
      {B : \Universe}
      {EB : Comparable B}
      {RB : B -> B -> \Prop}
      {OB : Ordered RB}
      (f : A -> B),
    (\forall (m : A) (n : A), RA m n \Biconditional RB (f m) (f n)) ->
    \forall (m : A) (n : A), Ordered.precedes m n = Ordered.precedes (f m) (f n).
Proof.
  intros A EA RA OA B EB RB OB f h m n.
  match (Ordered.precedes &m &n) with | true | false end |- c.
  - let proof l := modus aequans (&h &m &n), (modus aequans (Ordered.reflection &m &n), &c).
    ipso (modus aequans (Ordered.reflection (&f &m) (&f &n)), &l).
  - match (Ordered.precedes (&f &m) (&f &n)) with | true | false end |- d; try? [quod idem est].
    let proof l
      := modus aequans (&h &m &n), (modus aequans (Ordered.reflection (&f &m) (&f &n)), &d).
    let proof t := modus aequans (Ordered.reflection &m &n), &l.
    leibniz &c in &t.
    ex &t quodlibet.
Qed.

(* Ordered.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (m : A) (n : A),
    Ordered.precedes l m = true -> Ordered.precedes m n = true -> Ordered.precedes l n = true.
Proof.
  intros A E R O l m n lm mn.
  let proof lm' := modus aequans (Ordered.reflection &l &m), &lm.
  let proof mn' := modus aequans (Ordered.reflection &m &n), &mn.
  ipso (modus aequans (Ordered.reflection &l &n), (Ordered.transitivity &l &m &n &lm' &mn')).
Qed.

(* Ordered.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (n : A),
    Ordered.precedes n n = false.
Proof.
  intros A E R O n.
  ipso (modus aequans (order.strict.refutation &n &n), (Closure.Reflexive.Law.reflexivity &n)).
Qed.

End strict. (* Ordered.Law.order.strict *)

(* Ordered.Law.order.reflection *)
Theorem reflection
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    precedes_or_equal_to m n = true \Biconditional Closure.Reflexive R m n.
Proof.
  intros A E R O m n.
  unfold precedes_or_equal_to in |- *.
  let proof r := order.strict.refutation &n &m.
  match (Ordered.precedes &n &m) with | | end.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof f := modus aequans &r, &h.
      ex &f quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans &r, (refl false)).
    + intro h.
      quod idem est.
Qed.

(* Ordered.Law.order.refutation *)
Theorem refutation
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    precedes_or_equal_to m n = false \Biconditional R n m.
Proof.
  intros A E R O m n.
  unfold precedes_or_equal_to in |- *.
  let proof r := Ordered.reflection &n &m.
  match (Ordered.precedes &n &m) with | | end.
  - divide et impera.
    + intro e.
      ipso (modus aequans &r, (refl true)).
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      let proof t := modus aequans &r, &h.
      ex &t quodlibet.
Qed.

(* Ordered.Law.order.transposition *)
Theorem transposition
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    succeeds_or_equal_to m n = precedes_or_equal_to n m.
Proof.
  intros A E R O m n.
  unfold succeeds_or_equal_to in |- *.
  quod idem est.
Qed.

(* Ordered.Law.order.transitivity *)
Theorem transitivity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (m : A) (n : A),
    precedes_or_equal_to l m = true -> precedes_or_equal_to m n = true
    -> precedes_or_equal_to l n = true.
Proof.
  intros A E R O l m n lm mn.
  modus aequans (order.reflection &l &m), &lm |- lm'.
  modus aequans (order.reflection &m &n), &mn |- mn'.
  lemma facto : Closure.Reflexive &R &l &n.
  {
    unfold Closure.Reflexive in &lm', &mn' |- *.
    match &lm' with | e | below end.
    - leibniz &e in |- *.
      ipso &mn'.
    - match &mn' with | e | above end.
      + leibniz (symm &e) in |- *.
        disj _, &below.
      + disj _, (Ordered.transitivity &l &m &n &below &above).
  }
  ipso (modus aequans (order.reflection &l &n), &facto).
Qed.

(* Ordered.Law.order.totality *)
Theorem totality
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    precedes_or_equal_to m n = true \Disjunction precedes_or_equal_to n m = true.
Proof.
  intros A E R O m n.
  match (Ordered.trichotomy &m &n) with | below | rest end.
  - let proof h := Closure.Reflexive.Law.inclusion &m &n &below.
    disj (modus aequans (order.reflection &m &n), &h), _.
  - match &rest with | e | above end.
    + leibniz &e in |- *.
      disj (modus aequans (order.reflection &n &n), (Closure.Reflexive.Law.reflexivity &n)), _.
    + let proof h := Closure.Reflexive.Law.inclusion &n &m &above.
      disj _, (modus aequans (order.reflection &n &m), &h).
Qed.

End order. (* Ordered.Law.order *)

End Law1. (* Ordered.Law *)
Import Law1.

(* [R] is a strict total order. Declared ahead of [minimum] and [maximum],
 * whose proofs need them; the [<=] of [R] is then an [Order.Total] by
 * [Closure_Reflexive_total_order].
 *)

Section Strict.

Context
  {A : \Universe}
  {E : Comparable A}
  {R : A -> A -> \Prop}
  {O : Ordered R}.

#[export]
Instance Ordered_strict_partial_order
  : Order.Partial.Strict R :=
  {| Order.Partial.Strict.irreflexivity :=
      {| Irreflexive.irreflexivity := Ordered.irreflexivity |}
   ; Order.Partial.Strict.transitivity  :=
      {| Transitive.transitivity   := Ordered.transitivity |} |}.

#[export]
Instance Ordered_strict_total_order
  : Order.Total.Strict R :=
  {| Order.Total.Strict.strict_partial_order    := Ordered_strict_partial_order
   ; Order.Total.Strict.trichotomy :=
      {| Trichotomous.trichotomy := Ordered.trichotomy |} |}.

End Strict.

Module Law2. (* Ordered.Law *)

Module minimum. (* Ordered.Law.minimum *)

(* Ordered.Law.minimum.specification *)
Theorem specification
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    min m n = m \Biconditional Closure.Reflexive R m n.
Proof.
  intros A E R O m n.
  unfold min in |- *.
  match (Ordered.precedes &n &m) with | | end |- c.
  - let proof less := modus aequans (Ordered.reflection &n &m), &c.
    divide et impera.
    + intro e.
      unfold Closure.Reflexive in |- *.
      ipso ((symm &e) \disj _).
    + intro h.
      unfold Closure.Reflexive in &h.
      match &h with | same | greater end.
      * ipso (symm &same).
      * ex (Ordered.irreflexivity &n (Ordered.transitivity &n &m &n &less &greater)) quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans (order.strict.refutation &n &m), &c).
    + intro h.
      quod idem est.
Qed.

Module left. (* Ordered.Law.minimum.left *)

(* Ordered.Law.minimum.left.projection *)
Lemma projection
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (r : A),
    Closure.Reflexive R (min l r) l.
Proof.
  intros A E R O l r.
  unfold min in |- *.
  unfold Closure.Reflexive in |- *.
  match (Ordered.precedes &r &l) with | | end |- c.
  - ipso (_ \disj (modus aequans (Ordered.reflection &r &l), &c)).
  - ipso ((refl &l) \disj _).
Qed.

End left. (* Ordered.Law.minimum.left *)

Module right. (* Ordered.Law.minimum.right *)

(* Ordered.Law.minimum.right.projection *)
Lemma projection
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (r : A),
    Closure.Reflexive R (min l r) r.
Proof.
  intros A E R O l r.
  unfold min in |- *.
  match (Ordered.precedes &r &l) with | | end |- c.
  - unfold Closure.Reflexive in |- *.
    ipso ((refl &r) \disj _).
  - ipso (modus aequans (order.strict.refutation &r &l), &c).
Qed.

End right. (* Ordered.Law.minimum.right *)

(* Ordered.Law.minimum.universality *)
Theorem universality
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (k : A) (m : A) (n : A),
    Closure.Reflexive R k m -> Closure.Reflexive R k n -> Closure.Reflexive R k (min m n).
Proof.
  intros A E R O k m n h1 h2.
  unfold min in |- *.
  match (Ordered.precedes &n &m) with | | end; ut supra.
Qed.

(* Ordered.Law.minimum.commutativity *)
Theorem commutativity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    min m n = min n m.
Proof.
  intros A E R O m n.
  let proof facto := Closure.Reflexive.Law.antisymmetry (min m n) (min n m)
    (minimum.universality
      (min m n) n m
      (minimum.right.projection m n) (minimum.left.projection m n))
    (minimum.universality
      (min n m) m n
      (minimum.right.projection n m) (minimum.left.projection n m)).
  ipso facto.
Qed.

(* Ordered.Law.minimum.associativity *)
Theorem associativity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (m : A) (n : A),
    min (min l m) n = min l (min m n).
Proof.
  intros A E R O l m n.
  lemma forth : Closure.Reflexive &R (min (min &l &m) &n) (min &l (min &m &n)).
  {
    let proof below_l := euclid min (min l m) n
      <= min l m   per minimum.left.projection (min l m) n
      <= l         per minimum.left.projection l m.
    let proof below_m := euclid min (min l m) n
      <= min l m   per minimum.left.projection (min l m) n
      <= m         per minimum.right.projection l m.
    let proof facto := minimum.universality
      (min (min l m) n) l (min m n)
      &below_l
      (minimum.universality
        (min (min l m) n) m n
        &below_m
        (minimum.right.projection (min l m) n)).
    ipso facto.
  }
  lemma back : Closure.Reflexive &R (min &l (min &m &n)) (min (min &l &m) &n).
  {
    let proof below_m := euclid min l (min m n)
      <= min m n   per minimum.right.projection l (min m n)
      <= m         per minimum.left.projection m n.
    let proof below_n := euclid min l (min m n)
      <= min m n   per minimum.right.projection l (min m n)
      <= n         per minimum.right.projection m n.
    let proof facto := minimum.universality
      (min l (min m n))
      (min l m)
      n
      (minimum.universality
        (min l (min m n)) l m
        (minimum.left.projection l (min m n))
        &below_m)
      &below_n.
    ipso facto.
  }
  let proof facto := Closure.Reflexive.Law.antisymmetry
    (min (min l m) n)
    (min l (min m n))
    &forth &back.
  ipso facto.
Qed.

(* Ordered.Law.minimum.idempotence *)
Theorem idempotence
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (n : A),
    min n n = n.
Proof.
  intros A E R O n.
  unfold min in |- *.
  match (Ordered.precedes &n &n) with | | end; quod idem est.
Qed.

(* An order embedding [f] carries [min] over. *)
(* Ordered.Law.minimum.embedding *)
Theorem embedding
  : \forall {A : \Universe}
      {EA : Comparable A}
      {RA : A -> A -> \Prop}
      {OA : Ordered RA}
      {B : \Universe}
      {EB : Comparable B}
      {RB : B -> B -> \Prop}
      {OB : Ordered RB}
      (f : A -> B),
    (\forall (m : A) (n : A), RA m n \Biconditional RB (f m) (f n)) ->
    \forall (m : A) (n : A), f (min m n) = min (f m) (f n).
Proof.
  intros A EA RA OA B EB RB OB f h m n.
  unfold min in |- *.
  leibniz (order.strict.embedding &f &h &n &m) in |- *.
  match (Ordered.precedes (&f &n) (&f &m)) with | true | false end; quod idem est.
Qed.

End minimum. (* Ordered.Law.minimum *)

Module maximum. (* Ordered.Law.maximum *)

(* Ordered.Law.maximum.specification *)
Theorem specification
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    max m n = m \Biconditional Closure.Reflexive R n m.
Proof.
  intros A E R O m n.
  unfold max in |- *.
  match (Ordered.precedes &m &n) with | | end |- c.
  - let proof less := modus aequans (Ordered.reflection &m &n), &c.
    divide et impera.
    + intro e.
      unfold Closure.Reflexive in |- *.
      ipso (&e \disj _).
    + intro h.
      unfold Closure.Reflexive in &h.
      match &h with | same | greater end.
      * ipso &same.
      * ex (Ordered.irreflexivity &m (Ordered.transitivity &m &n &m &less &greater)) quodlibet.
  - divide et impera.
    + intro e.
      ipso (modus aequans (order.strict.refutation &m &n), &c).
    + intro h.
      quod idem est.
Qed.

Module right. (* Ordered.Law.maximum.right *)

(* Ordered.Law.maximum.right.injection *)
Lemma injection
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (r : A),
    Closure.Reflexive R r (max l r).
Proof.
  intros A E R O l r.
  unfold max in |- *.
  match (Ordered.precedes &l &r) with | | end |- c.
  - unfold Closure.Reflexive in |- *.
    ipso ((refl &r) \disj _).
  - ipso (modus aequans (order.strict.refutation &l &r), &c).
Qed.

End right. (* Ordered.Law.maximum.right *)

(* Ordered.Law.maximum.universality *)
Theorem universality
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (k : A)
      (m : A) (n : A),
    Closure.Reflexive R m k -> Closure.Reflexive R n k -> Closure.Reflexive R (max m n) k.
Proof.
  intros A E R O k m n h1 h2.
  unfold max in |- *.
  match (Ordered.precedes &m &n) with | | end; ut supra.
Qed.

Module left. (* Ordered.Law.maximum.left *)

(* Ordered.Law.maximum.left.injection *)
Lemma injection
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (r : A),
    Closure.Reflexive R l (max l r).
Proof.
  intros A E R O l r.
  unfold max in |- *.
  unfold Closure.Reflexive in |- *.
  match (Ordered.precedes &l &r) with | | end |- c.
  - ipso (_ \disj (modus aequans (Ordered.reflection &l &r), &c)).
  - ipso ((refl &l) \disj _).
Qed.

Module distributivity. (* Ordered.Law.maximum.left.distributivity *)

(* By the two cases [b <= c] and [c <= b], where [max b c] is below [c] or below [b]. *)
(* Ordered.Law.maximum.left.distributivity.minimum *)
#[local]
Lemma minimum
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (a : A) (b : A) (c : A),
    min a (max b c) = max (min a b) (min a c).
Proof.
  intros A E R O a b c.
  lemma forth
    : Closure.Reflexive &R (min &a (max &b &c)) (max (min &a &b) (min &a &c)).
  {
    match (Closure.Reflexive.Law.totality &b &c) with | bc | cb end.
    - let proof top
        : Closure.Reflexive &R (max &b &c) &c
        := maximum.universality &c &b &c &bc (Closure.Reflexive.Law.reflexivity &c).
      let proof narrowed := euclid min &a (max &b &c)
        <= max &b &c   per minimum.right.projection &a (max &b &c)
        <= &c          per &top.
      let proof below
        : Closure.Reflexive &R (min &a (max &b &c)) (min &a &c)
        := minimum.universality (min &a (max &b &c)) &a &c
          (minimum.left.projection &a (max &b &c)) &narrowed.
      euclid min &a (max &b &c)
        <= min &a &c                       per &below
        <= max (min &a &b) (min &a &c)
            per maximum.right.injection (min &a &b) (min &a &c).
    - let proof top
        : Closure.Reflexive &R (max &b &c) &b
        := maximum.universality &b &b &c (Closure.Reflexive.Law.reflexivity &b) &cb.
      let proof narrowed := euclid min &a (max &b &c)
        <= max &b &c   per minimum.right.projection &a (max &b &c)
        <= &b          per &top.
      let proof below
        : Closure.Reflexive &R (min &a (max &b &c)) (min &a &b)
        := minimum.universality (min &a (max &b &c)) &a &b
          (minimum.left.projection &a (max &b &c)) &narrowed.
      euclid min &a (max &b &c)
        <= min &a &b                       per &below
        <= max (min &a &b) (min &a &c)
            per maximum.left.injection (min &a &b) (min &a &c).
  }
  lemma back
    : Closure.Reflexive &R (max (min &a &b) (min &a &c)) (min &a (max &b &c)).
  {
    let proof within_b := euclid min &a &b
      <= &b          per minimum.right.projection &a &b
      <= max &b &c   per maximum.left.injection &b &c.
    let proof within_c := euclid min &a &c
      <= &c          per minimum.right.projection &a &c
      <= max &b &c   per maximum.right.injection &b &c.
    ipso
      (maximum.universality (min &a (max &b &c)) (min &a &b) (min &a &c)
        (minimum.universality (min &a &b) &a (max &b &c)
          (minimum.left.projection &a &b) &within_b)
        (minimum.universality (min &a &c) &a (max &b &c)
          (minimum.left.projection &a &c) &within_c)).
  }
  ipso (Closure.Reflexive.Law.antisymmetry _ _ &forth &back).
Qed.

End distributivity. (* Ordered.Law.maximum.left.distributivity *)

End left. (* Ordered.Law.maximum.left *)

(* Ordered.Law.maximum.commutativity *)
Theorem commutativity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (m : A) (n : A),
    max m n = max n m.
Proof.
  intros A E R O m n.
  let proof facto := Closure.Reflexive.Law.antisymmetry (max m n) (max n m)
    (maximum.universality
      (max n m) m n
      (maximum.right.injection n m) (maximum.left.injection n m))
    (maximum.universality
      (max m n) n m
      (maximum.right.injection m n) (maximum.left.injection m n)).
  ipso facto.
Qed.

(* Ordered.Law.maximum.associativity *)
Theorem associativity
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (l : A) (m : A) (n : A),
    max (max l m) n = max l (max m n).
Proof.
  intros A E R O l m n.
  lemma forth : Closure.Reflexive &R (max (max &l &m) &n) (max &l (max &m &n)).
  {
    let proof above_m := euclid m
      <= max m n             per maximum.left.injection m n
      <= max l (max m n)     per maximum.right.injection l (max m n).
    let proof above_n := euclid n
      <= max m n             per maximum.right.injection m n
      <= max l (max m n)     per maximum.right.injection l (max m n).
    let proof facto := maximum.universality
      (max l (max m n))
      (max l m)
      n
      (maximum.universality
        (max l (max m n)) l m
        (maximum.left.injection l (max m n))
        &above_m)
      &above_n.
    ipso facto.
  }
  lemma back : Closure.Reflexive &R (max &l (max &m &n)) (max (max &l &m) &n).
  {
    let proof above_l := euclid l
      <= max l m             per maximum.left.injection l m
      <= max (max l m) n     per maximum.left.injection (max l m) n.
    let proof above_m := euclid m
      <= max l m             per maximum.right.injection l m
      <= max (max l m) n     per maximum.left.injection (max l m) n.
    let proof facto := maximum.universality
      (max (max l m) n)
      l (max m n)
      &above_l
      (maximum.universality
        (max (max l m) n) m n
        &above_m
        (maximum.right.injection (max l m) n)).
    ipso facto.
  }
  let proof facto := Closure.Reflexive.Law.antisymmetry
    (max (max l m) n)
    (max l (max m n))
    &forth &back.
  ipso facto.
Qed.

(* Ordered.Law.maximum.idempotence *)
Theorem idempotence
  : \forall {A : \Universe}
      {E : Comparable A}
      {R : A -> A -> \Prop}
      {O : Ordered R}
      (n : A),
    max n n = n.
Proof.
  intros A E R O n.
  unfold max in |- *.
  match (Ordered.precedes &n &n) with | | end; quod idem est.
Qed.

(* An order embedding [f] carries [max] over. *)
(* Ordered.Law.maximum.embedding *)
Theorem embedding
  : \forall {A : \Universe}
      {EA : Comparable A}
      {RA : A -> A -> \Prop}
      {OA : Ordered RA}
      {B : \Universe}
      {EB : Comparable B}
      {RB : B -> B -> \Prop}
      {OB : Ordered RB}
      (f : A -> B),
    (\forall (m : A) (n : A), RA m n \Biconditional RB (f m) (f n)) ->
    \forall (m : A) (n : A), f (max m n) = max (f m) (f n).
Proof.
  intros A EA RA OA B EB RB OB f h m n.
  unfold max in |- *.
  leibniz (order.strict.embedding &f &h &m &n) in |- *.
  match (Ordered.precedes (&f &m) (&f &n)) with | true | false end; quod idem est.
Qed.

End maximum. (* Ordered.Law.maximum *)

(* Under the [<=] of [R], [min] is the greatest lower bound and [max] the least upper bound.
 * It is no instance: a type with another order of its own, as the sets have their inclusion,
 * would have two lattices to be read by [ [= ].
 *)
(* Ordered.Law.lattice *)
Theorem lattice
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice (Closure.Reflexive R) min max.
Proof.
  intros A E R O.
  let proof facto
    := {| Lattice.pre_order := Order.Partial.pre_order
        ; Lattice.infimum :=
            \fun (a : &A) (b : &A) (c : &A) .
              (\fun (h : Closure.Reflexive &R c (min a b)) .
                (Closure.Reflexive.Law.transitivity c (min a b) a h
                    (minimum.left.projection a b)) \conj
                  (Closure.Reflexive.Law.transitivity c (min a b) b h
                    (minimum.right.projection a b))) \iff
              (Biconditional.Law.backward.elimination
                (Conjunction.Law.currying _ _ _) (minimum.universality c a b))
        ; Lattice.supremum :=
            \fun (a : &A) (b : &A) (c : &A) .
              (\fun (h : Closure.Reflexive &R (max a b) c) .
                (Closure.Reflexive.Law.transitivity a (max a b) c
                    (maximum.left.injection a b) h) \conj
                  (Closure.Reflexive.Law.transitivity b (max a b) c
                    (maximum.right.injection a b) h)) \iff
              (Biconditional.Law.backward.elimination
                (Conjunction.Law.currying _ _ _) (maximum.universality c a b)) |}.
  ipso facto.
Qed.

Module lattice. (* Ordered.Law.lattice *)

(* [min] distributes over [max]. *)
(* Ordered.Law.lattice.distributivity *)
Theorem distributivity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R},
      Lattice.Distributive (Closure.Reflexive R) min max.
Proof.
  intros A E R O.
  let proof facto
    := {| Lattice.Distributive.lattice := lattice
        ; Lattice.Distributive.distributivity :=
            \fun (a : &A) (b : &A) (c : &A) .
              Identity.Leibniz
                (\fun (d : &A) . Lattice.EquivalentTo (L := lattice) (min a (max b c)) d)
                (maximum.left.distributivity.minimum a b c)
                (Lattice.Law.equivalence.reflexivity (L := lattice) (min a (max b c))) |}.
  ipso facto.
Qed.

End lattice. (* Ordered.Law.lattice *)

End Law2. (* Ordered.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Ordered.Law *)

End Ordered. (* Ordered *)

#[export]
Abbreviation Ordered := Ordered.T.

(* The operations of [Ordered] for every ordered type: [m <=> n] compares,
 * [m \precedes n] and its three siblings answer a [Bool] where [<] and [<=]
 * are propositions, and [\max l m n] and [\min l m n] take the greatest and
 * the least of two or more values. Each operation by itself is in
 * parentheses, [(<=>)], [(\precedes)], [(\max)], declared before its own form
 * so that both are read and printed.
 *)
#[global]
Notation "( <=> )" := Ordered.compare
  : principia_type_scope.
#[global]
Notation "( \precedes )" := Ordered.precedes
  : principia_type_scope.
#[global]
Notation "( \precedes_or_equal_to )" := Ordered.precedes_or_equal_to
  : principia_type_scope.
#[global]
Notation "( \succeeds )" := Ordered.succeeds
  : principia_type_scope.
#[global]
Notation "( \succeeds_or_equal_to )" := Ordered.succeeds_or_equal_to
  : principia_type_scope.
#[global]
Notation "( \max )" := Ordered.max
  : principia_type_scope.
#[global]
Notation "( \min )" := Ordered.min
  : principia_type_scope.
#[global]
Notation "m <=> n" := (Ordered.compare m n)
  : principia_type_scope.
#[global]
Notation "m \precedes n" := (Ordered.precedes m n)
  : principia_type_scope.
#[global]
Notation "m \precedes_or_equal_to n" := (Ordered.precedes_or_equal_to m n)
  : principia_type_scope.
#[global]
Notation "m \succeeds n" := (Ordered.succeeds m n)
  : principia_type_scope.
#[global]
Notation "m \succeeds_or_equal_to n" := (Ordered.succeeds_or_equal_to m n)
  : principia_type_scope.
#[global]
Notation "\max x .. y z" := (Ordered.max x .. (Ordered.max y z) ..)
  (at level 10, x at level 9, y at level 9, z at level 9)
  : principia_type_scope.
#[global]
Notation "\min x .. y z" := (Ordered.min x .. (Ordered.min y z) ..)
  (at level 10, x at level 9, y at level 9, z at level 9)
  : principia_type_scope.

#[export]
Existing Instance Ordered.Ordered_strict_partial_order.
#[export]
Existing Instance Ordered.Ordered_strict_total_order.

Section Orders.

Context
  {A : \Universe}
  {E : Comparable A}
  {R : A -> A -> \Prop}
  {O : Ordered R}.

(* [min] and [max] of every ordered type. *)
#[export]
Instance Ordered_min_idempotent
  : Idempotent (A := A) Ordered.min :=
  {| Idempotent.idempotence := Ordered.Law.minimum.idempotence |}.

#[export]
Instance Ordered_max_idempotent
  : Idempotent (A := A) Ordered.max :=
  {| Idempotent.idempotence := Ordered.Law.maximum.idempotence |}.

#[export]
Instance Ordered_min_semigroup
  : Semi.Group (A := A) Ordered.min :=
  {| Semi.Group.associativity
    := {| Associative.associativity := Ordered.Law.minimum.associativity |} |}.

#[export]
Instance Ordered_max_semigroup
  : Semi.Group (A := A) Ordered.max :=
  {| Semi.Group.associativity
    := {| Associative.associativity := Ordered.Law.maximum.associativity |} |}.

#[export]
Instance Ordered_min_commutative
  : Commutative (A := A) Ordered.min :=
  {| Commutative.commutativity := Ordered.Law.minimum.commutativity |}.

#[export]
Instance Ordered_max_commutative
  : Commutative (A := A) Ordered.max :=
  {| Commutative.commutativity := Ordered.Law.maximum.commutativity |}.

End Orders.
