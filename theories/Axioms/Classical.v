(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Or.

(* Classical logic: one axiom, excluded middle, and what follows from it. *)
Module Classical. (* Classical *)

Module excluded. (* Classical.excluded *)

(* Every proposition holds or fails. *)
(* Classical.excluded.middle *)
Axiom middle : \forall (P : \Prop), P \Disjunction (\neg P).

End excluded. (* Classical.excluded *)

Module Law. (* Classical.Law *)

Module negation. (* Classical.Law.negation *)

Module double. (* Classical.Law.negation.double *)

(* Classical.Law.negation.double.elimination *)
Theorem elimination : \forall {A : \Prop}, \neg \neg A -> A.
Proof.
  intros A h.
  match (excluded.middle A) with | a | n end.
  - ipso a.
  - ex (h n) quodlibet.
Qed.

End double. (* Classical.Law.negation.double *)

End negation. (* Classical.Law.negation *)

(* Classical.Law.Peirce *)
Theorem Peirce : \forall {A : \Prop} {B : \Prop}, ((A -> B) -> A) -> A.
Proof.
  intros A B h.
  match (excluded.middle A) with | a | n end.
  - ipso a.
  - lemma f : A -> B.
    {
      intro a.
      ex (n a) quodlibet.
    }
    ipso (h f).
Qed.

Module De. (* Classical.Law.De *)

Module Morgan. (* Classical.Law.De.Morgan *)

(* The half of De Morgan for a conjunction that needs the axiom. *)
(* Classical.Law.De.Morgan.conjunction *)
Theorem conjunction : \forall {A : \Prop} {B : \Prop},
  \neg (A \Conjunction B) -> (\neg A) \Disjunction (\neg B).
Proof.
  intros A B h.
  match (excluded.middle A) with | a | na end.
  - lemma nb : \neg B.
    {
      intro b.
      ipso (h (a \conj b)).
    }
    disj _, nb.
  - disj na, _.
Qed.

(* De Morgan for [\forall]: if not every [x] satisfies [P], some [x] fails it. *)
(* Classical.Law.De.Morgan.universal *)
Theorem universal
  : \forall (A : \Universe) (P : A -> \Prop),
    \neg (\forall (x : A), P x) -> \forsome (x : A), \neg P x.
Proof.
  intros A P h.
  match (excluded.middle (\forsome (x : A), \neg P x)) with | e | n end.
  - ipso e.
  - lemma all : \forall (x : A), P x.
    {
      intro x.
      ipso (negation.double.elimination (n \compose Exists.introduction x)).
    }
    ex (h all) quodlibet.
Qed.

End Morgan. (* Classical.Law.De.Morgan *)

End De. (* Classical.Law.De *)

Module contraposition. (* Classical.Law.contraposition *)

(* Classical.Law.contraposition.converse *)
Theorem converse : \forall {A : \Prop} {B : \Prop}, (\neg B -> \neg A) -> A -> B.
Proof.
  intros A B h a.
  match (excluded.middle B) with | b | nb end.
  - ipso b.
  - ex (h nb a) quodlibet.
Qed.

End contraposition. (* Classical.Law.contraposition *)

Module conditional. (* Classical.Law.conditional *)

(* Classical.Law.conditional.disjunction *)
Theorem disjunction : \forall {A : \Prop} {B : \Prop},
  (A -> B) \Biconditional (\neg A) \Disjunction B.
Proof.
  intros A B.
  divide et impera.
  - intro h.
    match (excluded.middle A) with | a | na end.
    + ipso (_ \disj (h a)).
    + disj na, _.
  - intro h.
    intro a.
    match h with | na | b end.
    + ex (na a) quodlibet.
    + ipso b.
Qed.

End conditional. (* Classical.Law.conditional *)

Module completeness. (* Classical.Law.completeness *)

(* [Bool] is a complete lattice; this rests on the excluded middle, which says whether
 * [false] and [true] are in a set.
 *)
(* Classical.Law.completeness.bool *)
Theorem bool : Lattice.Complete Bool.Proposition.PrecedesOrEqualTo (\and) (\or).
Proof.
  lemma infimum : \forall (S : \Bool -> \Prop), \forsome (m : \Bool), Lattice.Proposition.Infimum S m.
  {
    intro S.
    unfold Lattice.Proposition.Infimum in |- *.
    unfold Lattice.Proposition.Below in |- *.
    unfold Bool.Proposition.PrecedesOrEqualTo in |- *.
    match (excluded.middle (S false)) with | low | high end.
    - exists false.
      intro c.
      divide et impera.
      + intros below a member ct.
        ex (below ct) quodlibet.
      + intro h.
        ipso (h false low).
    - exists true.
      intro c.
      divide et impera.
      + intros _ a member ct.
        match a with | | end.
        * quod idem est.
        * ex (high member) quodlibet.
      + intros _ ct.
        quod idem est.
  }
  lemma supremum : \forall (S : \Bool -> \Prop), \forsome (m : \Bool), Lattice.Proposition.Supremum S m.
  {
    intro S.
    unfold Lattice.Proposition.Supremum in |- *.
    unfold Lattice.Proposition.Below in |- *.
    unfold Bool.Proposition.PrecedesOrEqualTo in |- *.
    match (excluded.middle (S true)) with | high | low end.
    - exists true.
      intro c.
      divide et impera.
      + intros above a member truth.
        ipso (above (refl true)).
      + intro h.
        ipso (h true high).
    - exists false.
      intro c.
      divide et impera.
      + intros _ a member truth.
        leibniz truth in member.
        ex (low member) quodlibet.
      + quod est absurdum.
  }
  ipso
    ({| Lattice.Complete.lattice := Bool_and_or_lattice
      ; Lattice.Complete.infimum := infimum
      ; Lattice.Complete.supremum := supremum |}).
Qed.

Module nat0. (* Classical.Law.completeness.nat0 *)

(* Divisibility makes [Nat0] a complete lattice; this rests on the excluded middle, which
 * finds a least number with a property that some number has.
 *)
(* Classical.Law.completeness.nat0.divisibility *)
Theorem divisibility : Lattice.Complete Nat0.Proposition.Divides Nat0.gcd Nat0.lcm.
Proof.
  lemma least
    : \forall (P : \Nat0 -> \Prop) (n : \Nat0),
        P n -> \forsome (g : \Nat0),
          P g \Conjunction (\forall (h : \Nat0), P h -> \neg Nat0.Proposition.LessThan h g).
  {
    intros P n pn.
    match
      (excluded.middle
        (\forsome (g : \Nat0), P g
          \Conjunction (\forall (h : \Nat0), P h -> \neg Nat0.Proposition.LessThan h g)))
    with | found | none end.
    - ipso found.
    - lemma descent : Induction.Step Nat0.Proposition.LessThan (\fun (k : \Nat0) . \neg P k).
      {
        intros k below.
        intro pk.
        ipso
          (none
            (Exists.introduction k
              (pk \conj (\fun (h : \Nat0) . \swap (below h))))).
      }
      ex (Accessible.recursion descent n (Nat0.order.strict.wellfoundedness n) pn) quodlibet.
  }
  lemma positivity : \forall (p : \Nat), \neg (Nat0.Positive p = Nat0.Zero).
  {
    quod est absurdum.
  }
  lemma nonzero
    : \forall (d : \Nat0) (p : \Nat), Nat0.Proposition.Divides d (Nat0.Positive p) -> \neg (d = Nat0.Zero).
  {
    intros d p h.
    intro z.
    leibniz z in h.
    unfold Nat0.Proposition.Divides in h.
    match h with | k e end.
    ex e quodlibet.
  }
  lemma infimum
    : \forall (S : \Nat0 -> \Prop),
        \forsome (m : \Nat0), Lattice.Proposition.Infimum (L := Nat0.Law.lattice.divisibility) S m.
  {
    intro S.
    unfold Lattice.Proposition.Infimum in |- *.
    unfold Lattice.Proposition.Below in |- *.
    match (excluded.middle (\forsome (a : \Nat0), S a \Conjunction (\neg (a = Nat0.Zero))))
    with | some | none end.
    - match some with | a0 h0 end.
      match h0 with | member0 positive0 end.
      let proof lower0
        : \forall (c : \Nat0), (\forall (a : \Nat0), S a -> Nat0.Proposition.Divides c a) -> Nat0.Proposition.Divides c a0
        := \fun (c : \Nat0) (common : \forall (a : \Nat0), S a -> Nat0.Proposition.Divides c a) .
          common a0 member0.
      match
        (least
          (\fun (g : \Nat0) .
            \neg (g = Nat0.Zero)
            \Conjunction (\forall (c : \Nat0),
                            (\forall (a : \Nat0), S a -> Nat0.Proposition.Divides c a) -> Nat0.Proposition.Divides c g))
          a0 (positive0 \conj lower0))
      with | g hg end.
      match hg with | pg minimal end.
      match pg with | positive greatest end.
      match g with | | p end.
      + ex (positive (refl Nat0.Zero)) quodlibet.
      + lemma divides : \forall (a : \Nat0), S a -> Nat0.Proposition.Divides (Nat0.Positive p) a.
        {
          intros a member.
          let proof below := Nat0.Law.gcd.left.divisibility (Nat0.Positive p) a.
          match (Nat0.Law.divisibility.bound _ p below) with | e | lt end.
          - let proof r := Nat0.Law.gcd.right.divisibility (Nat0.Positive p) a.
            leibniz e in r.
            ipso r.
          - lemma common
              : \forall (c : \Nat0),
                  (\forall (a : \Nat0), S a -> Nat0.Proposition.Divides c a)
                  -> Nat0.Proposition.Divides c (Nat0.gcd (Nat0.Positive p) a).
            {
              intros c h.
              ipso
                (Nat0.Law.gcd.universality (Nat0.Positive p) a c
                  (greatest c h) (h a member)).
            }
            ex
              (minimal (Nat0.gcd (Nat0.Positive p) a)
                ((nonzero _ p below) \conj common) lt)
              quodlibet.
        }
        exists (Nat0.Positive p).
        intro c.
        divide et impera.
        * intros cg a member.
          ipso (Nat0.Law.divisibility.transitivity cg (divides a member)).
        * intro h.
          ipso (greatest c h).
    - exists Nat0.Zero.
      intro c.
      divide et impera.
      + intros _ a member.
        match a with | | q end.
        * ipso (Nat0.Law.divisibility.top c).
        * ex
            (none (Exists.introduction (Nat0.Positive q) (member \conj (positivity q))))
            quodlibet.
      + intros _.
        ipso (Nat0.Law.divisibility.top c).
  }
  lemma supremum
    : \forall (S : \Nat0 -> \Prop),
        \forsome (m : \Nat0), Lattice.Proposition.Supremum (L := Nat0.Law.lattice.divisibility) S m.
  {
    intro S.
    unfold Lattice.Proposition.Supremum in |- *.
    unfold Lattice.Proposition.Below in |- *.
    match
      (excluded.middle
        (\forsome (u : \Nat0), (\forall (a : \Nat0), S a -> Nat0.Proposition.Divides a u)
          \Conjunction (\neg (u = Nat0.Zero))))
    with | some | none end.
    - match some with | u0 h0 end.
      match h0 with | upper0 positive0 end.
      match
        (least
          (\fun (g : \Nat0) . (\neg (g = Nat0.Zero))
            \Conjunction (\forall (a : \Nat0), S a -> Nat0.Proposition.Divides a g))
          u0 (positive0 \conj upper0))
      with | g hg end.
      match hg with | pg minimal end.
      match pg with | positive upper end.
      match g with | | p end.
      + ex (positive (refl Nat0.Zero)) quodlibet.
      + lemma divides
          : \forall (c : \Nat0),
              (\forall (a : \Nat0), S a -> Nat0.Proposition.Divides a c) -> Nat0.Proposition.Divides (Nat0.Positive p) c.
        {
          intros c h.
          let proof below := Nat0.Law.gcd.left.divisibility (Nat0.Positive p) c.
          match (Nat0.Law.divisibility.bound _ p below) with | e | lt end.
          - let proof r := Nat0.Law.gcd.right.divisibility (Nat0.Positive p) c.
            leibniz e in r.
            ipso r.
          - lemma common
              : \forall (a : \Nat0), S a -> Nat0.Proposition.Divides a (Nat0.gcd (Nat0.Positive p) c).
            {
              intros a member.
              ipso
                (Nat0.Law.gcd.universality (Nat0.Positive p) c a
                  (upper a member) (h a member)).
            }
            ex
              (minimal (Nat0.gcd (Nat0.Positive p) c)
                ((nonzero _ p below) \conj common) lt)
              quodlibet.
        }
        exists (Nat0.Positive p).
        intro c.
        divide et impera.
        * intros gc a member.
          ipso (Nat0.Law.divisibility.transitivity (upper a member) gc).
        * intro h.
          ipso (divides c h).
    - exists Nat0.Zero.
      intro c.
      divide et impera.
      + intros zc a member.
        unfold Nat0.Proposition.Divides in zc.
        match zc with | k e end.
        leibniz (symm e) in |- *.
        ipso (Nat0.Law.divisibility.top a).
      + intro h.
        match c with | | q end.
        * ipso (Nat0.Law.divisibility.reflexivity Nat0.Zero).
        * ex
            (none (Exists.introduction (Nat0.Positive q) (h \conj (positivity q))))
            quodlibet.
  }
  ipso
    ({| Lattice.Complete.lattice := Nat0.Law.lattice.divisibility
      ; Lattice.Complete.infimum := infimum
      ; Lattice.Complete.supremum := supremum |}).
Qed.

End nat0. (* Classical.Law.completeness.nat0 *)

End completeness. (* Classical.Law.completeness *)

End Law. (* Classical.Law *)

End Classical. (* Classical *)
