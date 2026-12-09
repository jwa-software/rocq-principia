(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Field.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.

Local Unset Elimination Schemes.

Module Bool. (* Bool *)

(* [true] first: [if] takes the first constructor as its [then] branch. *)
(* Bool.T *)
Inductive T : Type :=
  | true  : T
  | false : T.

Abbreviation Bool := T.

(* Bool.negate *)
(* [Bool -> Bool] *)
Definition negate := fun (b : Bool) .
  match b with
  | true  => false
  | false => true
  end.

Notation "! b" := (negate b) (only parsing)
  : principia_bool_scope.

(* Bool.and *)
(* [Bool -> Bool -> Bool] *)
Definition and := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => b2
  | false => false
  end.

Notation "b1 && b2" := (and b1 b2) (only parsing)
  : principia_bool_scope.

(* Bool.or *)
(* [Bool -> Bool -> Bool] *)
Definition or := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => true
  | false => b2
  end.

Notation "b1 || b2" := (or b1 b2) (only parsing)
  : principia_bool_scope.

(* Bool.xor *)
(* [Bool -> Bool -> Bool] *)
Definition xor := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => negate b2
  | false => b2
  end.

Notation "b1 ^^ b2" := (xor b1 b2) (only parsing)
  : principia_bool_scope.

(* [true] unless both are [true]. *)
(* Bool.nand *)
(* [Bool -> Bool -> Bool] *)
Definition nand := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => negate b2
  | false => true
  end.

(* [true] when both are [false]. *)
(* Bool.nor *)
(* [Bool -> Bool -> Bool] *)
Definition nor := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => false
  | false => negate b2
  end.

(* [true] when the two are the same. *)
(* Bool.xnor *)
(* [Bool -> Bool -> Bool] *)
Definition xnor := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => b2
  | false => negate b2
  end.

(* The operations written as words, in the global scope. Each takes only
 * [Bool]s and binds as the symbol of the same operation: [\not] as [!], [\and]
 * and [\nand] as [&&], [\xor] and [\xnor] as [^^], [\or] and [\nor] as [||].
 *)
Notation "\not b" := (negate b) (only parsing)
  : principia_type_scope.
Notation "b1 \and b2" := (and b1 b2) (only parsing)
  : principia_type_scope.
Notation "b1 \or b2" := (or b1 b2) (only parsing)
  : principia_type_scope.
Notation "b1 \xor b2" := (xor b1 b2) (only parsing)
  : principia_type_scope.
Notation "b1 \nand b2" := (nand b1 b2) (only parsing)
  : principia_type_scope.
Notation "b1 \nor b2" := (nor b1 b2) (only parsing)
  : principia_type_scope.
Notation "b1 \xnor b2" := (xnor b1 b2) (only parsing)
  : principia_type_scope.

(* Bool.equal_to *)
(* [Bool -> Bool -> Bool] *)
Definition equal_to := fun (b1 : Bool) (b2 : Bool) .
  match b1, b2 with
  | true,  true  => true
  | false, false => true
  | _,     _     => false
  end.

(* [a] is below [b] when [a] true makes [b] true. *)
(* Bool.LessThanOrEqualTo *)
(* [Bool -> Bool -> Prop] *)
Definition LessThanOrEqualTo := fun (a : Bool) (b : Bool) . a = true -> b = true.

Local Open Scope principia_bool_scope.

Module Law. (* Bool.Law *)

Module distinctness. (* Bool.Law.distinctness *)

(* Bool.Law.distinctness.forward *)
Theorem forward : ~ (true = false).
Proof.
  quod est absurdum.
Qed.

(* Bool.Law.distinctness.backward *)
Theorem backward : ~ (false = true).
Proof.
  quod est absurdum.
Qed.

End distinctness. (* Bool.Law.distinctness *)

(* Bool.Law.distinctness *)
Theorem distinctness : ~ (true = false) /\ ~ (false = true).
Proof.
  divide et impera.
  - ipso distinctness.forward.
  - ipso distinctness.backward.
Qed.

(* Bool.Law.dichotomy *)
Theorem dichotomy : forall (b : Bool), b = true \/ b = false.
Proof.
  intro b.
  match &b with | | end.
  - ipso ((refl true) \disj _).
  - ipso (_ \disj (refl false)).
Qed.

Module negation. (* Bool.Law.negation *)

(* Bool.Law.negation.involution *)
Theorem involution : forall (b : Bool), ! ! b = b.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

Module De. (* Bool.Law.negation.De *)

Module Morgan. (* Bool.Law.negation.De.Morgan *)

(* An equation both ways, where [Negation.Law.De.Morgan.conjunction] holds one
 * way only: a [Bool] is already decided.
 *)
(* Bool.Law.negation.De.Morgan.conjunction *)
Theorem conjunction
  : forall (b1 : Bool) (b2 : Bool), ! (b1 && b2) = ! b1 || ! b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Bool.Law.negation.De.Morgan.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool), ! (b1 || b2) = ! b1 && ! b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End Morgan. (* Bool.Law.negation.De.Morgan *)

End De. (* Bool.Law.negation.De *)

End negation. (* Bool.Law.negation *)

Module conjunction. (* Bool.Law.conjunction *)

(* Bool.Law.conjunction.associativity *)
Theorem associativity
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 && b2) && b3 = b1 && (b2 && b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.conjunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bool) (b2 : Bool), b1 && b2 = b2 && b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Bool.Law.conjunction.identity *)
Theorem identity
  : forall (b : Bool), (true && b = b) /\ (b && true = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (conjunction.commutativity b true) in |- *.
    quod idem est.
Qed.

(* Bool.Law.conjunction.idempotence *)
Theorem idempotence : forall (b : Bool), b && b = b.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

(* Bool.Law.conjunction.annihilativity *)
Theorem annihilativity
  : forall (b : Bool), (false && b = false) /\ (b && false = false).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - match b with | | end; quod idem est.
Qed.

(* The one value that is not [false] is its own inverse under [&&]. *)
(* Bool.Law.conjunction.inversion *)
Theorem inversion
  : forall (b : Bool), ~ (b = false) -> b && b = true.
Proof.
  intros b n.
  match b with | | end.
  - quod idem est.
  - ex (n (Identity.reflexivity false)) quodlibet.
Qed.

(* Bool.Law.conjunction.integrality *)
Theorem integrality
  : forall (b1 : Bool) (b2 : Bool), b1 && b2 = false -> b1 = false \/ b2 = false.
Proof.
  intros b1 b2 e.
  match b1 with | | end.
  - match b2 with | | end.
    + ex e quodlibet.
    + ipso (_ \disj (Identity.reflexivity false)).
  - ipso ((Identity.reflexivity false) \disj _).
Qed.

Module truth. (* Bool.Law.conjunction.truth *)

(* Bool.Law.conjunction.truth.specification *)
Theorem specification
  : forall (b1 : Bool) (b2 : Bool), b1 && b2 = true <-> b1 = true /\ b2 = true.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera.
    + intro e.
      ipso ((Identity.reflexivity true) \conj (Identity.reflexivity true)).
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match &h with | _ e end.
      ex &e quodlibet.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
Qed.

End truth. (* Bool.Law.conjunction.truth *)

(* [c] is below [b1 && b2] exactly when it is below both. *)
(* Bool.Law.conjunction.infimum *)
Local Lemma infimum
  : forall (b1 : Bool) (b2 : Bool) (c : Bool),
      LessThanOrEqualTo c (b1 && b2) <-> (LessThanOrEqualTo c b1 /\ LessThanOrEqualTo c b2).
Proof.
  intros b1 b2 c.
  simpl LessThanOrEqualTo in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro hc.
      let proof both := modus aequans (conjunction.truth.specification &b1 &b2), (&h &hc).
      match &both with | e1 _ end.
      ipso &e1.
    + intro hc.
      let proof both := modus aequans (conjunction.truth.specification &b1 &b2), (&h &hc).
      match &both with | _ e2 end.
      ipso &e2.
  - intro h.
    match &h with | h1 h2 end.
    intro hc.
    ipso (modus aequans (conjunction.truth.specification &b1 &b2), ((&h1 &hc) \conj (&h2 &hc))).
Qed.

Module left. (* Bool.Law.conjunction.left *)

Module distributivity. (* Bool.Law.conjunction.left.distributivity *)

Module over. (* Bool.Law.conjunction.left.distributivity.over *)

(* Bool.Law.conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 && (b2 ^^ b3) = (b1 && b2) ^^ (b1 && b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.conjunction.left.distributivity.over.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 && (b2 || b3) = (b1 && b2) || (b1 && b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

End over. (* Bool.Law.conjunction.left.distributivity.over *)

End distributivity. (* Bool.Law.conjunction.left.distributivity *)

End left. (* Bool.Law.conjunction.left *)

Module right. (* Bool.Law.conjunction.right *)

Module distributivity. (* Bool.Law.conjunction.right.distributivity *)

Module over. (* Bool.Law.conjunction.right.distributivity.over *)

(* Bool.Law.conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b2 ^^ b3) && b1 = (b2 && b1) ^^ (b3 && b1).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.conjunction.right.distributivity.over.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b2 || b3) && b1 = (b2 && b1) || (b3 && b1).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

End over. (* Bool.Law.conjunction.right.distributivity.over *)

End distributivity. (* Bool.Law.conjunction.right.distributivity *)

End right. (* Bool.Law.conjunction.right *)

Module distributivity. (* Bool.Law.conjunction.distributivity *)

Module over. (* Bool.Law.conjunction.distributivity.over *)

(* Bool.Law.conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 && (b2 ^^ b3) = (b1 && b2) ^^ (b1 && b3))
    /\ ((b2 ^^ b3) && b1 = (b2 && b1) ^^ (b3 && b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.sejunction  b1 b2 b3).
  - ipso (conjunction.right.distributivity.over.sejunction b1 b2 b3).
Qed.

(* Bool.Law.conjunction.distributivity.over.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 && (b2 || b3) = (b1 && b2) || (b1 && b3))
    /\ ((b2 || b3) && b1 = (b2 && b1) || (b3 && b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.disjunction  b1 b2 b3).
  - ipso (conjunction.right.distributivity.over.disjunction b1 b2 b3).
Qed.

End over. (* Bool.Law.conjunction.distributivity.over *)

End distributivity. (* Bool.Law.conjunction.distributivity *)

End conjunction. (* Bool.Law.conjunction *)

Module disjunction. (* Bool.Law.disjunction *)

(* Bool.Law.disjunction.associativity *)
Theorem associativity
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 || b2) || b3 = b1 || (b2 || b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.disjunction.commutativity *)
Theorem commutativity : forall (b1 : Bool) (b2 : Bool), b1 || b2 = b2 || b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Bool.Law.disjunction.identity *)
Theorem identity
  : forall (b : Bool), (false || b = b) /\ (b || false = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (disjunction.commutativity b false) in |- *.
    quod idem est.
Qed.

(* Bool.Law.disjunction.idempotence *)
Theorem idempotence : forall (b : Bool), b || b = b.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

(* Bool.Law.disjunction.conicality *)
Theorem conicality
  : forall (b1 : Bool) (b2 : Bool), b1 || b2 = false -> b1 = false /\ b2 = false.
Proof.
  intros b1 b2 e.
  match b1 with | | end; match b2 with | | end; simpl in e.
  - ex e quodlibet.
  - ex e quodlibet.
  - ex e quodlibet.
  - divide et impera.
    + quod idem est.
    + quod idem est.
Qed.

(* [b1 || b2] is below [c] exactly when both are. *)
(* Bool.Law.disjunction.supremum *)
Local Lemma supremum
  : forall (b1 : Bool) (b2 : Bool) (c : Bool),
      LessThanOrEqualTo (b1 || b2) c <-> (LessThanOrEqualTo b1 c /\ LessThanOrEqualTo b2 c).
Proof.
  intros b1 b2 c.
  simpl LessThanOrEqualTo in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro e1.
      lemma t : &b1 || &b2 = true.
      {
        leibniz &e1 in |- *.
        quod idem est.
      }
      ipso (&h &t).
    + intro e2.
      lemma t : &b1 || &b2 = true.
      {
        leibniz &e2 in |- *.
        match &b1 with | | end; quod idem est.
      }
      ipso (&h &t).
  - intro h.
    match &h with | h1 h2 end.
    intro e.
    match &b1 with | | end.
    + ipso (&h1 (Identity.reflexivity true)).
    + simpl in &e.
      ipso (&h2 &e).
Qed.

End disjunction. (* Bool.Law.disjunction *)

Module sejunction. (* Bool.Law.sejunction *)

(* Bool.Law.sejunction.associativity *)
Theorem associativity
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 ^^ b2) ^^ b3 = b1 ^^ (b2 ^^ b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.sejunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bool) (b2 : Bool), b1 ^^ b2 = b2 ^^ b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Bool.Law.sejunction.identity *)
Theorem identity
  : forall (b : Bool), (false ^^ b = b) /\ (b ^^ false = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (sejunction.commutativity b false) in |- *.
    quod idem est.
Qed.

(* Bool.Law.sejunction.irreflexivity *)
Theorem irreflexivity : forall (b : Bool), b ^^ b = false.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

(* Bool.Law.sejunction.inverse *)
Theorem inverse
  : forall (b : Bool), (b ^^ b = false) /\ (b ^^ b = false).
Proof.
  intros b.
  divide et impera; ipso (sejunction.irreflexivity b).
Qed.

End sejunction. (* Bool.Law.sejunction *)

Module denial. (* Bool.Law.denial *)

Module alternative. (* Bool.Law.denial.alternative *)

(* [nand] is the negation of [and]. *)
(* Bool.Law.denial.alternative.specification *)
Theorem specification
  : forall (b1 : Bool) (b2 : Bool), b1 \nand b2 = \not (b1 \and b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End alternative. (* Bool.Law.denial.alternative *)

Module joint. (* Bool.Law.denial.joint *)

(* [nor] is the negation of [or]. *)
(* Bool.Law.denial.joint.specification *)
Theorem specification
  : forall (b1 : Bool) (b2 : Bool), b1 \nor b2 = \not (b1 \or b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End joint. (* Bool.Law.denial.joint *)

End denial. (* Bool.Law.denial *)

Module biconditional. (* Bool.Law.biconditional *)

(* [xnor] is the negation of [xor]. *)
(* Bool.Law.biconditional.specification *)
Theorem specification
  : forall (b1 : Bool) (b2 : Bool), b1 \xnor b2 = \not (b1 \xor b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End biconditional. (* Bool.Law.biconditional *)

Module equality. (* Bool.Law.equality *)

(* Bool.Law.equality.reflection *)
Theorem reflection
  : forall (b1 : Bool) (b2 : Bool), equal_to b1 b2 = true <-> b1 = b2.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

End equality. (* Bool.Law.equality *)

End Law. (* Bool.Law *)

End Bool. (* Bool *)

Abbreviation Bool  := Bool.T.
Abbreviation true  := Bool.true.
Abbreviation false := Bool.false.

Export (notations) Bool.

Instance Bool_and_monoid
  : Monoid Bool.and true :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := {| Associative.associativity := Bool.Law.conjunction.associativity |} |}
   ; Monoid.identity       := Bool.Law.conjunction.identity |}.

Instance Bool_or_monoid
  : Monoid Bool.or false :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := {| Associative.associativity := Bool.Law.disjunction.associativity |} |}
   ; Monoid.identity       := Bool.Law.disjunction.identity |}.

Instance Bool_xor_monoid
  : Monoid Bool.xor false :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := {| Associative.associativity := Bool.Law.sejunction.associativity |} |}
   ; Monoid.identity       := Bool.Law.sejunction.identity |}.

Instance Bool_and_commutative
  : Commutative Bool.and :=
  {| Commutative.commutativity := Bool.Law.conjunction.commutativity |}.

Instance Bool_or_commutative
  : Commutative Bool.or :=
  {| Commutative.commutativity := Bool.Law.disjunction.commutativity |}.

Instance Bool_xor_commutative
  : Commutative Bool.xor :=
  {| Commutative.commutativity := Bool.Law.sejunction.commutativity |}.

Instance Bool_and_idempotent
  : Idempotent Bool.and :=
  {| Idempotent.idempotence := Bool.Law.conjunction.idempotence |}.

Instance Bool_or_idempotent
  : Idempotent Bool.or :=
  {| Idempotent.idempotence := Bool.Law.disjunction.idempotence |}.

Instance Bool_xor_group
  : Group Bool.xor false (fun (b : Bool) . b) :=
  {| Group.monoid  := Bool_xor_monoid
   ; Group.inverse := Bool.Law.sejunction.inverse |}.

Instance Bool_xor_abelian_group
  : Group.Abelian Bool.xor false (fun (b : Bool) . b) :=
  {| Group.Abelian.group       := Bool_xor_group
   ; Group.Abelian.commutativity := Bool_xor_commutative |}.

Instance Bool_ring
  : Ring Bool.xor false (fun (b : Bool) . b) Bool.and true :=
  {| Ring.abelian_group  := Bool_xor_abelian_group
   ; Ring.monoid         := Bool_and_monoid
   ; Ring.distributivity := {| Distributive.distributivity := Bool.Law.conjunction.distributivity.over.sejunction |} |}.

(* The sum is [or] here, where [Bool_ring] takes [xor]: the two share the
 * product [and].
 *)
Instance Bool_or_and_semiring
  : Semi.Ring Bool.or false Bool.and true :=
  {| Semi.Ring.abelian_monoid :=
      {| Monoid.Abelian.monoid      := Bool_or_monoid
       ; Monoid.Abelian.commutativity := Bool_or_commutative |}
   ; Semi.Ring.monoid         := Bool_and_monoid
   ; Semi.Ring.distributivity := {| Distributive.distributivity := Bool.Law.conjunction.distributivity.over.disjunction |}
   ; Semi.Ring.annihilativity := {| Annihilative.annihilativity := Bool.Law.conjunction.annihilativity |} |}.

(* [true] is its own inverse; [false], which has none, is sent to itself. *)
Instance Bool_or_and_semifield
  : Semi.Field Bool.or false Bool.and true (fun (b : Bool) . b) :=
  {| Semi.Field.semiring      := Bool_or_and_semiring
   ; Semi.Field.commutativity := Bool_and_commutative
   ; Semi.Field.inversion     := Bool.Law.conjunction.inversion
   ; Semi.Field.nontriviality := Bool.Law.distinctness.backward |}.

Instance Bool_or_and_conical_semiring
  : Semi.Ring.Conical Bool.or false Bool.and true :=
  {| Semi.Ring.Conical.semiring   := Bool_or_and_semiring
   ; Semi.Ring.Conical.conicality := Bool.Law.disjunction.conicality |}.

Instance Bool_or_and_integral_semiring
  : Semi.Ring.Integral Bool.or false Bool.and true :=
  {| Semi.Ring.Integral.semiring    := Bool_or_and_semiring
   ; Semi.Ring.Integral.integrality := Bool.Law.conjunction.integrality |}.

Instance Bool_or_and_idempotent_semiring
  : Semi.Ring.Idempotent Bool.or false Bool.and true :=
  {| Semi.Ring.Idempotent.semiring   := Bool_or_and_semiring
   ; Semi.Ring.Idempotent.idempotence := Bool_or_idempotent |}.

#[export] Instance Bool_and_or_lattice
  : Lattice Bool.LessThanOrEqualTo Bool.and Bool.or :=
  {| Lattice.pre :=
      {| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := fun (b : Bool) (h : b = true) . h |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity :=
              fun (a : Bool) (b : Bool) (c : Bool)
                (ab : Bool.LessThanOrEqualTo a b) (bc : Bool.LessThanOrEqualTo b c)
                (h : a = true) .
                bc (ab h) |} |}
  ; Lattice.infimum := Bool.Law.conjunction.infimum
  ; Lattice.supremum := Bool.Law.disjunction.supremum |}.

(* [false] is below every value, and every value is below [true]. *)
#[export] Instance Bool_and_or_bounded_lattice
  : Lattice.Bounded Bool.LessThanOrEqualTo Bool.and Bool.or false true :=
  {| Lattice.Bounded.below :=
      {| Lattice.Bounded.Below.lattice := Bool_and_or_lattice
      ; Lattice.Bounded.Below.bottom :=
          fun (b : Bool) (h : false = true) .
            Falsum.Law.elimination (b = true) (Bool.Law.distinctness.backward h) |}
  ; Lattice.Bounded.above :=
      {| Lattice.Bounded.Above.lattice := Bool_and_or_lattice
      ; Lattice.Bounded.Above.top :=
          fun (b : Bool) (_ : b = true) . Identity.reflexivity true |} |}.

#[export] Instance Bool_and_or_distributive_lattice
  : Lattice.Distributive Bool.LessThanOrEqualTo Bool.and Bool.or :=
  {| Lattice.Distributive.lattice := Bool_and_or_lattice
  ; Lattice.Distributive.distributivity :=
      fun (a : Bool) (b : Bool) (c : Bool) .
        Identity.Leibniz (fun (d : Bool) . Lattice.Equivalent (Bool.and a (Bool.or b c)) d)
          (Bool.Law.conjunction.left.distributivity.over.disjunction a b c)
          (Lattice.Law.equivalence.reflexivity (Bool.and a (Bool.or b c))) |}.
