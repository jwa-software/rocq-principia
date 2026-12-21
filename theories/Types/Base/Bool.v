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
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Nand.
From Principia Require Import Types.Typeclass.Nimplies.
From Principia Require Import Types.Typeclass.Nor.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Xnor.
From Principia Require Import Types.Typeclass.Xor.

#[local]
Unset Elimination Schemes.

Module Bool. (* Bool *)

(* [true] first: [if] takes the first constructor as its [then] branch. *)
(* Bool.T *)
Inductive T : \Universe :=
  | true  : T
  | false : T.

#[export]
Abbreviation Bool := T.

(* The type written as a word. *)
#[global]
Notation "\Bool" := T (only parsing)
  : principia_type_scope.

(* Bool.not *)
(* [\Bool -> \Bool] *)
Definition not := \fun (b : \Bool) .
  match b with
  | true  => false
  | false => true
  end.

#[export]
Instance Bool_not
  : Not \Bool \Bool :=
  {| Not.not := not |}.

(* Bool.and *)
(* [\Bool -> \Bool -> \Bool] *)
Definition and := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1 with
  | true  => b2
  | false => false
  end.

#[export]
Instance Bool_and
  : And \Bool \Bool \Bool :=
  {| And.and := and |}.

(* Bool.or *)
(* [\Bool -> \Bool -> \Bool] *)
Definition or := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1 with
  | true  => true
  | false => b2
  end.

#[export]
Instance Bool_or
  : Or \Bool \Bool \Bool :=
  {| Or.or := or |}.

(* Bool.xor *)
(* [\Bool -> \Bool -> \Bool] *)
Definition xor := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1 with
  | true  => \not b2
  | false => b2
  end.

#[export]
Instance Bool_xor
  : Xor \Bool \Bool \Bool :=
  {| Xor.xor := xor |}.

(* [true] unless both are [true]. *)
(* Bool.nand *)
(* [\Bool -> \Bool -> \Bool] *)
Definition nand := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1 with
  | true  => \not b2
  | false => true
  end.

#[export]
Instance Bool_nand
  : Nand \Bool \Bool \Bool :=
  {| Nand.nand := nand |}.

(* [true] when both are [false]. *)
(* Bool.nor *)
(* [\Bool -> \Bool -> \Bool] *)
Definition nor := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1 with
  | true  => false
  | false => \not b2
  end.

#[export]
Instance Bool_nor
  : Nor \Bool \Bool \Bool :=
  {| Nor.nor := nor |}.

(* [true] when the two are the same. *)
(* Bool.xnor *)
(* [\Bool -> \Bool -> \Bool] *)
Definition xnor := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1 with
  | true  => b2
  | false => \not b2
  end.

#[export]
Instance Bool_xnor
  : Xnor \Bool \Bool \Bool :=
  {| Xnor.xnor := xnor |}.

(* [false] only when [b1] is [true] and [b2] is [false]. *)
(* Bool.implies *)
(* [\Bool -> \Bool -> \Bool] *)
Definition implies := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1 with
  | true  => b2
  | false => true
  end.

#[export]
Instance Bool_implies
  : Implies \Bool \Bool \Bool :=
  {| Implies.implies := implies |}.

(* [true] only when [b1] is [true] and [b2] is [false]. *)
(* Bool.nimplies *)
(* [\Bool -> \Bool -> \Bool] *)
Definition nimplies := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1 with
  | true  => \not b2
  | false => false
  end.

#[export]
Instance Bool_nimplies
  : Nimplies \Bool \Bool \Bool :=
  {| Nimplies.nimplies := nimplies |}.

(* Bool.equal_to *)
(* [\Bool -> \Bool -> \Bool] *)
Definition equal_to := \fun (b1 : \Bool) (b2 : \Bool) .
  match b1, b2 with
  | true,  true  => true
  | false, false => true
  | _,     _     => false
  end.

Module Proposition. (* Bool.Proposition *)

(* [a] is below [b] when [a] true makes [b] true. *)
(* Bool.Proposition.PrecedesOrEqualTo *)
(* [\Bool -> \Bool -> \Prop] *)
Definition PrecedesOrEqualTo := \fun (a : \Bool) (b : \Bool) . a = true -> b = true.

End Proposition. (* Bool.Proposition *)

Module Law. (* Bool.Law *)

Module distinctness. (* Bool.Law.distinctness *)

(* Bool.Law.distinctness.forward *)
Theorem forward : \neg (true = false).
Proof.
  quod est absurdum.
Qed.

(* Bool.Law.distinctness.backward *)
Theorem backward : \neg (false = true).
Proof.
  quod est absurdum.
Qed.

End distinctness. (* Bool.Law.distinctness *)

Module truth. (* Bool.Law.truth *)

(* Two values that are [true] together are the same. *)
(* Bool.Law.truth.extensionality *)
Theorem extensionality
  : \forall (b1 : \Bool) (b2 : \Bool), (b1 = true \Biconditional b2 = true) -> b1 = b2.
Proof.
  intros b1 b2 h.
  match b1 with | true | false end; match b2 with | true | false end;
    try [quod idem est | ex (modus aequans h, (refl true)) quodlibet].
Qed.

End truth. (* Bool.Law.truth *)

(* Bool.Law.distinctness *)
Theorem distinctness : (\neg (true = false)) \Conjunction (\neg (false = true)).
Proof.
  divide et impera.
  - ipso distinctness.forward.
  - ipso distinctness.backward.
Qed.

(* Bool.Law.dichotomy *)
Theorem dichotomy : \forall (b : \Bool), b = true \Disjunction b = false.
Proof.
  intro b.
  match b with | | end.
  - ipso ((refl true) \disj _).
  - ipso (_ \disj (refl false)).
Qed.

Module falsity. (* Bool.Law.falsity *)

(* Bool.Law.falsity.specification *)
Theorem specification : \forall (b : \Bool), b = false \Biconditional \neg (b = true).
Proof.
  intro b.
  divide et impera.
  - intros f t.
    leibniz f in t.
    ex t quodlibet.
  - intro n.
    match (dichotomy b) with | t | f end.
    + ex (n t) quodlibet.
    + ipso f.
Qed.

End falsity. (* Bool.Law.falsity *)

Module not. (* Bool.Law.not *)

(* Bool.Law.not.involution *)
Theorem involution : \forall (b : \Bool), \not \not b = b.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

Module De. (* Bool.Law.not.De *)

Module Morgan. (* Bool.Law.not.De.Morgan *)

(* An equation both ways, where [Negation.Law.De.Morgan.conjunction] holds one
 * way only: a [Bool] is already decided.
 *)
(* Bool.Law.not.De.Morgan.and *)
Theorem and
  : \forall (b1 : \Bool) (b2 : \Bool), \not (b1 \and b2) = (\not b1) \or (\not b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Bool.Law.not.De.Morgan.or *)
Theorem or
  : \forall (b1 : \Bool) (b2 : \Bool), \not (b1 \or b2) = (\not b1) \and (\not b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End Morgan. (* Bool.Law.not.De.Morgan *)

End De. (* Bool.Law.not.De *)

Module truth. (* Bool.Law.not.truth *)

(* Bool.Law.not.truth.specification *)
Theorem specification : \forall (b : \Bool), \not b = true \Biconditional b = false.
Proof.
  intro b.
  match b with | true | false end; unfold (\not _) in |- *.
  - divide et impera.
    + quod est absurdum.
    + quod est absurdum.
  - divide et impera.
    + intro e.
      quod idem est.
    + intro e.
      quod idem est.
Qed.

End truth. (* Bool.Law.not.truth *)

End not. (* Bool.Law.not *)

Module and. (* Bool.Law.and *)

(* Bool.Law.and.associativity *)
Theorem associativity
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      (b1 \and b2) \and b3 = b1 \and (b2 \and b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.and.commutativity *)
Theorem commutativity
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \and b2 = b2 \and b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Bool.Law.and.identity *)
Theorem identity
  : \forall (b : \Bool), (true \and b = b) \Conjunction (b \and true = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (and.commutativity b true) in |- *.
    quod idem est.
Qed.

(* Bool.Law.and.idempotence *)
Theorem idempotence : \forall (b : \Bool), b \and b = b.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

(* Bool.Law.and.annihilativity *)
Theorem annihilativity
  : \forall (b : \Bool), (false \and b = false) \Conjunction (b \and false = false).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - match b with | | end; quod idem est.
Qed.

(* The one value that is not [false] is its own inverse under [\and]. *)
(* Bool.Law.and.inversion *)
Theorem inversion
  : \forall (b : \Bool), \neg (b = false) -> b \and b = true.
Proof.
  intros b n.
  match b with | | end.
  - quod idem est.
  - ex (n (Identity.reflexivity false)) quodlibet.
Qed.

(* Bool.Law.and.integrality *)
Theorem integrality
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \and b2 = false -> b1 = false \Disjunction b2 = false.
Proof.
  intros b1 b2 e.
  match b1 with | | end.
  - match b2 with | | end.
    + ex e quodlibet.
    + ipso (_ \disj (Identity.reflexivity false)).
  - ipso ((Identity.reflexivity false) \disj _).
Qed.

Module truth. (* Bool.Law.and.truth *)

(* Bool.Law.and.truth.specification *)
Theorem specification
  : \forall (b1 : \Bool) (b2 : \Bool),
      b1 \and b2 = true
      \Biconditional b1 = true \Conjunction b2 = true.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; unfold (_ \and _) in |- *.
  - divide et impera.
    + intro e.
      ipso ((Identity.reflexivity true) \conj (Identity.reflexivity true)).
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | _ e end.
      ex e quodlibet.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | e _ end.
      ex e quodlibet.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | e _ end.
      ex e quodlibet.
Qed.

End truth. (* Bool.Law.and.truth *)

(* [c] is below [b1 \and b2] exactly when it is below both. *)
(* Bool.Law.and.infimum *)
#[local]
Lemma infimum
  : \forall (b1 : \Bool) (b2 : \Bool) (c : \Bool),
      Proposition.PrecedesOrEqualTo c (b1 \and b2)
      \Biconditional (Proposition.PrecedesOrEqualTo c b1 \Conjunction Proposition.PrecedesOrEqualTo c b2).
Proof.
  intros b1 b2 c.
  unfold Proposition.PrecedesOrEqualTo in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro hc.
      let proof both := modus aequans (and.truth.specification b1 b2), (h hc).
      match both with | e1 _ end.
      ipso e1.
    + intro hc.
      let proof both := modus aequans (and.truth.specification b1 b2), (h hc).
      match both with | _ e2 end.
      ipso e2.
  - intro h.
    match h with | h1 h2 end.
    intro hc.
    ipso (modus aequans (and.truth.specification b1 b2), ((h1 hc) \conj (h2 hc))).
Qed.

Module left. (* Bool.Law.and.left *)

Module distributivity. (* Bool.Law.and.left.distributivity *)

Module over. (* Bool.Law.and.left.distributivity.over *)

(* Bool.Law.and.left.distributivity.over.xor *)
Theorem xor
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      b1 \and (b2 \xor b3) = (b1 \and b2) \xor (b1 \and b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.and.left.distributivity.over.or *)
Theorem or
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      b1 \and (b2 \or b3) = (b1 \and b2) \or (b1 \and b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

End over. (* Bool.Law.and.left.distributivity.over *)

End distributivity. (* Bool.Law.and.left.distributivity *)

End left. (* Bool.Law.and.left *)

Module right. (* Bool.Law.and.right *)

Module distributivity. (* Bool.Law.and.right.distributivity *)

Module over. (* Bool.Law.and.right.distributivity.over *)

(* Bool.Law.and.right.distributivity.over.xor *)
Theorem xor
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      (b2 \xor b3) \and b1 = (b2 \and b1) \xor (b3 \and b1).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.and.right.distributivity.over.or *)
Theorem or
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      (b2 \or b3) \and b1 = (b2 \and b1) \or (b3 \and b1).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

End over. (* Bool.Law.and.right.distributivity.over *)

End distributivity. (* Bool.Law.and.right.distributivity *)

End right. (* Bool.Law.and.right *)

Module distributivity. (* Bool.Law.and.distributivity *)

Module over. (* Bool.Law.and.distributivity.over *)

(* Bool.Law.and.distributivity.over.xor *)
Theorem xor
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      (b1 \and (b2 \xor b3) = (b1 \and b2) \xor (b1 \and b3))
    \Conjunction ((b2 \xor b3) \and b1 = (b2 \and b1) \xor (b3 \and b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (and.left.distributivity.over.xor  b1 b2 b3).
  - ipso (and.right.distributivity.over.xor b1 b2 b3).
Qed.

(* Bool.Law.and.distributivity.over.or *)
Theorem or
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      (b1 \and (b2 \or b3) = (b1 \and b2) \or (b1 \and b3))
    \Conjunction ((b2 \or b3) \and b1 = (b2 \and b1) \or (b3 \and b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (and.left.distributivity.over.or  b1 b2 b3).
  - ipso (and.right.distributivity.over.or b1 b2 b3).
Qed.

End over. (* Bool.Law.and.distributivity.over *)

End distributivity. (* Bool.Law.and.distributivity *)

End and. (* Bool.Law.and *)

Module or. (* Bool.Law.or *)

(* Bool.Law.or.associativity *)
Theorem associativity
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      (b1 \or b2) \or b3 = b1 \or (b2 \or b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.or.commutativity *)
Theorem commutativity : \forall (b1 : \Bool) (b2 : \Bool), b1 \or b2 = b2 \or b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Bool.Law.or.identity *)
Theorem identity
  : \forall (b : \Bool), (false \or b = b) \Conjunction (b \or false = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (or.commutativity b false) in |- *.
    quod idem est.
Qed.

(* Bool.Law.or.idempotence *)
Theorem idempotence : \forall (b : \Bool), b \or b = b.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

(* Bool.Law.or.conicality *)
Theorem conicality
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \or b2 = false -> b1 = false \Conjunction b2 = false.
Proof.
  intros b1 b2 e.
  match b1 with | | end; match b2 with | | end; unfold (_ \or _) in e.
  - ex e quodlibet.
  - ex e quodlibet.
  - ex e quodlibet.
  - divide et impera.
    + quod idem est.
    + quod idem est.
Qed.

(* [b1 \or b2] is below [c] exactly when both are. *)
(* Bool.Law.or.supremum *)
#[local]
Lemma supremum
  : \forall (b1 : \Bool) (b2 : \Bool) (c : \Bool),
      Proposition.PrecedesOrEqualTo (b1 \or b2) c
      \Biconditional (Proposition.PrecedesOrEqualTo b1 c \Conjunction Proposition.PrecedesOrEqualTo b2 c).
Proof.
  intros b1 b2 c.
  unfold Proposition.PrecedesOrEqualTo in |- *.
  divide et impera.
  - intro h.
    divide et impera.
    + intro e1.
      lemma t : b1 \or b2 = true.
      {
        leibniz e1 in |- *.
        quod idem est.
      }
      ipso (h t).
    + intro e2.
      lemma t : b1 \or b2 = true.
      {
        leibniz e2 in |- *.
        match b1 with | | end; quod idem est.
      }
      ipso (h t).
  - intro h.
    match h with | h1 h2 end.
    intro e.
    match b1 with | | end.
    + ipso (h1 (Identity.reflexivity true)).
    + unfold (_ \or _) in e.
      ipso (h2 e).
Qed.

Module truth. (* Bool.Law.or.truth *)

(* Bool.Law.or.truth.specification *)
Theorem specification
  : \forall (b1 : \Bool) (b2 : \Bool),
      b1 \or b2 = true
      \Biconditional b1 = true \Disjunction b2 = true.
Proof.
  intros b1 b2.
  match b1 with | true | false end; match b2 with | true | false end; unfold (_ \or _) in |- *.
  - divide et impera.
    + intro e.
      disj e, _.
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      disj e, _.
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      disj _, e.
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match h with | e | f end; quod est absurdum.
Qed.

End truth. (* Bool.Law.or.truth *)

Module distributivity. (* Bool.Law.or.distributivity *)

Module over. (* Bool.Law.or.distributivity.over *)

(* Bool.Law.or.distributivity.over.and *)
Theorem and
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      (b1 \or (b2 \and b3) = (b1 \or b2) \and (b1 \or b3))
    \Conjunction ((b2 \and b3) \or b1 = (b2 \or b1) \and (b3 \or b1)).
Proof.
  intros b1 b2 b3.
  divide et impera;
    match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

End over. (* Bool.Law.or.distributivity.over *)

End distributivity. (* Bool.Law.or.distributivity *)

End or. (* Bool.Law.or *)

Module xor. (* Bool.Law.xor *)

(* Bool.Law.xor.associativity *)
Theorem associativity
  : \forall (b1 : \Bool) (b2 : \Bool) (b3 : \Bool),
      (b1 \xor b2) \xor b3 = b1 \xor (b2 \xor b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; quod idem est.
Qed.

(* Bool.Law.xor.commutativity *)
Theorem commutativity
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \xor b2 = b2 \xor b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

(* Bool.Law.xor.identity *)
Theorem identity
  : \forall (b : \Bool), (false \xor b = b) \Conjunction (b \xor false = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (xor.commutativity b false) in |- *.
    quod idem est.
Qed.

(* Bool.Law.xor.irreflexivity *)
Theorem irreflexivity : \forall (b : \Bool), b \xor b = false.
Proof.
  intros b.
  match b with | | end; quod idem est.
Qed.

(* Bool.Law.xor.inverse *)
Theorem inverse
  : \forall (b : \Bool), (b \xor b = false) \Conjunction (b \xor b = false).
Proof.
  intros b.
  divide et impera; ipso (xor.irreflexivity b).
Qed.

End xor. (* Bool.Law.xor *)

Module nand. (* Bool.Law.nand *)

(* [nand] is [and] followed by [not]. *)
(* Bool.Law.nand.specification *)
Theorem specification
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \nand b2 = \not (b1 \and b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End nand. (* Bool.Law.nand *)

Module nor. (* Bool.Law.nor *)

(* [nor] is [or] followed by [not]. *)
(* Bool.Law.nor.specification *)
Theorem specification
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \nor b2 = \not (b1 \or b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End nor. (* Bool.Law.nor *)

Module xnor. (* Bool.Law.xnor *)

(* [xnor] is [xor] followed by [not]. *)
(* Bool.Law.xnor.specification *)
Theorem specification
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \xnor b2 = \not (b1 \xor b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End xnor. (* Bool.Law.xnor *)

Module implies. (* Bool.Law.implies *)

(* [implies] is [or] with its left side negated. *)
(* Bool.Law.implies.specification *)
Theorem specification
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \implies b2 = (\not b1) \or b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End implies. (* Bool.Law.implies *)

Module nimplies. (* Bool.Law.nimplies *)

(* [nimplies] is [implies] followed by [not]. *)
(* Bool.Law.nimplies.specification *)
Theorem specification
  : \forall (b1 : \Bool) (b2 : \Bool), b1 \nimplies b2 = \not (b1 \implies b2).
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; quod idem est.
Qed.

End nimplies. (* Bool.Law.nimplies *)

Module equality. (* Bool.Law.equality *)

(* Bool.Law.equality.reflection *)
Theorem reflection
  : \forall (b1 : \Bool) (b2 : \Bool), equal_to b1 b2 = true \Biconditional b1 = b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex e quodlibet.
  - divide et impera; intro e; ex e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

End equality. (* Bool.Law.equality *)

End Law. (* Bool.Law *)

End Bool. (* Bool *)

#[export]
Abbreviation Bool  := Bool.T.
#[export]
Abbreviation true  := Bool.true.
#[export]
Abbreviation false := Bool.false.

#[export]
Existing Instance Bool.Bool_and.
#[export]
Existing Instance Bool.Bool_not.
#[export]
Existing Instance Bool.Bool_or.
#[export]
Existing Instance Bool.Bool_xor.
#[export]
Existing Instance Bool.Bool_implies.
#[export]
Existing Instance Bool.Bool_nand.
#[export]
Existing Instance Bool.Bool_nimplies.
#[export]
Existing Instance Bool.Bool_nor.
#[export]
Existing Instance Bool.Bool_xnor.

Export (notations) Bool.

#[export]
Instance Bool_and_monoid
  : Monoid (\and) true :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Bool.Law.and.associativity |} |}
   ; Monoid.identity       := Bool.Law.and.identity |}.

#[export]
Instance Bool_or_monoid
  : Monoid (\or) false :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity := {| Associative.associativity := Bool.Law.or.associativity |} |}
   ; Monoid.identity       := Bool.Law.or.identity |}.

#[export]
Instance Bool_xor_monoid
  : Monoid (\xor) false :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity :=
          {| Associative.associativity := Bool.Law.xor.associativity |} |}
   ; Monoid.identity       := Bool.Law.xor.identity |}.

#[export]
Instance Bool_and_commutative
  : Commutative (A := \Bool) (\and) :=
  {| Commutative.commutativity := Bool.Law.and.commutativity |}.

#[export]
Instance Bool_or_commutative
  : Commutative (A := \Bool) (\or) :=
  {| Commutative.commutativity := Bool.Law.or.commutativity |}.

#[export]
Instance Bool_xor_commutative
  : Commutative (A := \Bool) (\xor) :=
  {| Commutative.commutativity := Bool.Law.xor.commutativity |}.

#[export]
Instance Bool_and_idempotent
  : Idempotent (A := \Bool) (\and) :=
  {| Idempotent.idempotence := Bool.Law.and.idempotence |}.

#[export]
Instance Bool_or_idempotent
  : Idempotent (A := \Bool) (\or) :=
  {| Idempotent.idempotence := Bool.Law.or.idempotence |}.

#[export]
Instance Bool_xor_group
  : Group (\xor) false (\identity) :=
  {| Group.monoid  := Bool_xor_monoid
   ; Group.inverse := Bool.Law.xor.inverse |}.

#[export]
Instance Bool_xor_abelian_group
  : Group.Abelian (\xor) false (\identity) :=
  {| Group.Abelian.group       := Bool_xor_group
   ; Group.Abelian.commutativity := Bool_xor_commutative |}.

#[export]
Instance Bool_ring
  : Ring (\xor) false (\identity) (\and) true :=
  {| Ring.abelian_group  := Bool_xor_abelian_group
   ; Ring.monoid         := Bool_and_monoid
   ; Ring.distributivity :=
        {| Distributive.distributivity := Bool.Law.and.distributivity.over.xor |} |}.

(* The sum is [or] here, where [Bool_ring] takes [xor]: the two share the
 * product [and].
 *)
#[export]
Instance Bool_or_and_semiring
  : Semi.Ring (\or) false (\and) true :=
  {| Semi.Ring.abelian_monoid :=
      {| Monoid.Abelian.monoid      := Bool_or_monoid
       ; Monoid.Abelian.commutativity := Bool_or_commutative |}
   ; Semi.Ring.monoid         := Bool_and_monoid
   ; Semi.Ring.distributivity :=
        {| Distributive.distributivity := Bool.Law.and.distributivity.over.or |}
   ; Semi.Ring.annihilativity :=
        {| Annihilative.annihilativity := Bool.Law.and.annihilativity |} |}.

(* [true] is its own inverse; [false], which has none, is sent to itself. *)
#[export]
Instance Bool_or_and_semifield
  : Semi.Field (\or) false (\and) true (\identity) :=
  {| Semi.Field.semi_ring      := Bool_or_and_semiring
   ; Semi.Field.commutativity := Bool_and_commutative
   ; Semi.Field.inversion     := Bool.Law.and.inversion
   ; Semi.Field.nontriviality := Bool.Law.distinctness.backward |}.

#[export]
Instance Bool_or_and_conical_semiring
  : Semi.Ring.Conical (\or) false (\and) true :=
  {| Semi.Ring.Conical.semi_ring   := Bool_or_and_semiring
   ; Semi.Ring.Conical.conicality := Bool.Law.or.conicality |}.

#[export]
Instance Bool_or_and_integral_semiring
  : Semi.Ring.Integral (\or) false (\and) true :=
  {| Semi.Ring.Integral.semi_ring    := Bool_or_and_semiring
   ; Semi.Ring.Integral.integrality := Bool.Law.and.integrality |}.

#[export]
Instance Bool_or_and_idempotent_semiring
  : Semi.Ring.Idempotent (\or) false (\and) true :=
  {| Semi.Ring.Idempotent.semi_ring   := Bool_or_and_semiring
   ; Semi.Ring.Idempotent.idempotence := Bool_or_idempotent |}.

#[export]
Instance Bool_and_xor_distributive
  : Distributive (A := \Bool) (\and) (\xor) :=
  {| Distributive.distributivity := Bool.Law.and.distributivity.over.xor |}.

#[export]
Instance Bool_and_or_distributive
  : Distributive (A := \Bool) (\and) (\or) :=
  {| Distributive.distributivity := Bool.Law.and.distributivity.over.or |}.

(* Unlike the sum of a ring, [or] distributes over [and] too. *)
#[export]
Instance Bool_or_and_distributive
  : Distributive (A := \Bool) (\or) (\and) :=
  {| Distributive.distributivity := Bool.Law.or.distributivity.over.and |}.

(* De Morgan: [not] carries [and] and [true] to [or] and [false]. *)
#[export]
Instance Bool_not_and_or_homomorphism
  : Monoid.Homomorphism (\and) true (\or) false (\not) :=
  {| Monoid.Homomorphism.semi_group_homomorphism :=
       {| Semi.Group.Homomorphism.preservation := Bool.Law.not.De.Morgan.and |}
   ; Monoid.Homomorphism.unitality := Identity.reflexivity false : \not true = false |}.

(* De Morgan: [not] carries [or] and [false] to [and] and [true]. *)
#[export]
Instance Bool_not_or_and_homomorphism
  : Monoid.Homomorphism (\or) false (\and) true (\not) :=
  {| Monoid.Homomorphism.semi_group_homomorphism :=
       {| Semi.Group.Homomorphism.preservation := Bool.Law.not.De.Morgan.or |}
   ; Monoid.Homomorphism.unitality := Identity.reflexivity true : \not false = true |}.

#[export]
Instance Bool_and_or_lattice
  : Lattice Bool.Proposition.PrecedesOrEqualTo (\and) (\or) :=
  {| Lattice.pre_order :=
      {| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := \fun (b : \Bool) . (\identity) |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity :=
              \fun (a : \Bool) (b : \Bool) (c : \Bool)
                (ab : Bool.Proposition.PrecedesOrEqualTo a b) (bc : Bool.Proposition.PrecedesOrEqualTo b c)
                (h : a = true) .
                bc (ab h) |} |}
  ; Lattice.infimum := Bool.Law.and.infimum
  ; Lattice.supremum := Bool.Law.or.supremum |}.

(* [false] is below every value, and every value is below [true]. *)
#[export]
Instance Bool_and_or_bounded_lattice
  : Lattice.Bounded Bool.Proposition.PrecedesOrEqualTo (\and) (\or) false true :=
  {| Lattice.Bounded.bounded_below_lattice :=
      {| Lattice.Bounded.Below.lattice := Bool_and_or_lattice
      ; Lattice.Bounded.Below.bottom :=
          \fun (b : \Bool) (h : false = true) .
            Falsum.Law.elimination (b = true) (Bool.Law.distinctness.backward h) |}
  ; Lattice.Bounded.bounded_above_lattice :=
      {| Lattice.Bounded.Above.lattice := Bool_and_or_lattice
      ; Lattice.Bounded.Above.top :=
          \fun (b : \Bool) (_ : b = true) . Identity.reflexivity true |} |}.

#[export]
Instance Bool_and_or_distributive_lattice
  : Lattice.Distributive Bool.Proposition.PrecedesOrEqualTo (\and) (\or) :=
  {| Lattice.Distributive.lattice := Bool_and_or_lattice
  ; Lattice.Distributive.distributivity :=
      \fun (a : \Bool) (b : \Bool) (c : \Bool) .
        Identity.Leibniz (\fun (d : \Bool) . Lattice.Proposition.Equivalent (a \and (b \or c)) d)
          (Bool.Law.and.left.distributivity.over.or a b c)
          (Lattice.Law.equivalence.reflexivity (a \and (b \or c))) |}.
