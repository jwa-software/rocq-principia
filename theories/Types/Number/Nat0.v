(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Algebra.Tropical.
From Principia Require Import Core.All.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Order.
From Principia Require Import Relation.WF.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Decrement.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Xor.

Local Unset Elimination Schemes.

Module Nat0. (* Nat0 *)

(* [Positive] wraps a [Nat], so an operation here reduces to the [Nat] one
 * plus the [Zero] cases.
 *)
(* Nat0.T *)
Inductive T : \Universe :=
  | Zero     : T
  | Positive : Nat -> T.

Abbreviation Nat0 := T.

(* Short spellings for this module only. [+ p] is a prefix, apart from the
 * infix [+].
 *)
Local Notation "0" := Zero (only parsing).
Local Notation "+ p" := (Positive p)
  (at level 35, right associativity, only parsing).

Local Abbreviation two := (Nat.Successor Nat.One) (only parsing).

(* Nat0.add *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition add := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => + (p + q)%n
      end
  end.

(* Nat0.mul *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition mul := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => + (p * q)%n
      end
  end.

Notation "m + n" := (add m n) (only parsing)
  : principia_nat0_scope.
Notation "m * n" := (mul m n) (only parsing)
  : principia_nat0_scope.

Local Open Scope principia_nat0_scope.

(* Nat0.increment *)
(* [Nat0 -> Nat0] *)
Definition increment := fun (n : Nat0) .
  match n with
  | 0   => + Nat.One
  | + p => + (Nat.Successor p)
  end.

Instance Nat0_increment
  : Increment Nat0 :=
  {| Increment.increment := increment |}.

(* [n + 1] as a [Nat], which it always is. *)
(* Nat0.successor *)
(* [Nat0 -> Nat] *)
Definition successor := fun (n : Nat0) .
  match n with
  | 0   => Nat.One
  | + p => Nat.Successor p
  end.

(* Nat0.power *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition power := fun (m : Nat0) (n : Nat0) .
  match n with
  | 0   => + Nat.One
  | + q =>
      match m with
      | 0   => 0
      | + p => + (p ^ q)%n
      end
  end.

Notation "m ^ n" := (power m n) (only parsing)
  : principia_nat0_scope.

(* Nat0.LessThan *)
(* [Nat0 -> Nat0 -> \Prop] *)
Definition LessThan := fun (m : Nat0) (n : Nat0) .
  \forsome (k : Nat), m + (+ k) = n.

Notation "m < n" := (LessThan m n) (only parsing)
  : principia_nat0_scope.

(* Nat0.LessThanOrEqualTo *)
(* [Nat0 -> Nat0 -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "m <= n" := (LessThanOrEqualTo m n) (only parsing)
  : principia_nat0_scope.

(* The reversed spellings name no new relation: [m > n] is [n < m] with the
 * arguments the other way round, so no law is stated for them.
 *)
Notation "m > n" := (LessThan n m) (only parsing)
  : principia_nat0_scope.
Notation "m >= n" := (LessThanOrEqualTo n m) (only parsing)
  : principia_nat0_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_nat0_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_nat0_scope.

(* Nat0.equal_to *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition equal_to := fun (m : Nat0) (n : Nat0) .
  match m, n with
  | 0,   0   => true
  | + p, + q => (p == q)
  | _,   _   => false
  end.

Module hash. (* Nat0.hash *)

(* A bit for the constructor, then the [Nat] by [Nat.hash.absorb]. *)
(* Nat0.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Nat0 -> S -> S] *)
Definition absorb := fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (n : Nat0) (s : S) .
  match n with
  | 0   => Hasher.absorb false s
  | + p => Nat.hash.absorb p (Hasher.absorb true s)
  end.

End hash. (* Nat0.hash *)

(* Nat0.less_than *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition less_than := fun (m : Nat0) (n : Nat0) .
  match m, n with
  | 0,   + _ => true
  | + p, + q => (p \less_than q)
  | _,   _   => false
  end.


Module sub. (* Nat0.sub *)

(* Nat0.sub.saturating *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition saturating := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => + p
      | + q =>
          match Nat.sub p q with
          | None   => 0
          | Some k => + k
          end
      end
  end.

End sub. (* Nat0.sub *)

(* One less than [n], and [0] when [n] is [0]. *)
(* Nat0.decrement *)
(* [Nat0 -> Nat0] *)
Definition decrement := fun (n : Nat0) . sub.saturating n (+ Nat.One).

Instance Nat0_decrement
  : Decrement Nat0 :=
  {| Decrement.decrement := decrement |}.


Module convert. (* Nat0.convert *)

Module into. (* Nat0.convert.into *)

(* The conversion down to [Nat], which has no zero: [None] at [0]. *)
(* Nat0.convert.into.nat *)
(* [Nat0 -> Option Nat] *)
Definition nat := fun (n : Nat0) .
  match n with
  | 0   => None
  | + p => Some p
  end.

(* [n] as a literal, in decimal. *)
(* Nat0.convert.into.numeral *)
(* [Nat0 -> Literal.Unsigned] *)
Definition numeral := fun (n : Nat0) .
  match n with
  | 0   => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | + p => Nat.convert.into.numeral p
  end.

End into. (* Nat0.convert.into *)

Module from. (* Nat0.convert.from *)

(* The number a literal spells, in decimal or hexadecimal: what [Nat] reads,
 * and [0] where it reads none.
 *)
(* Nat0.convert.from.numeral *)
(* [Literal.Unsigned -> Nat0] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match Nat.convert.from.numeral u with
  | Some p => + p
  | None   => 0
  end.

End from. (* Nat0.convert.from *)

End convert. (* Nat0.convert *)


Module Law1. (* Nat0.Law *)

Module positive. (* Nat0.Law.positive *)

(* Nat0.Law.positive.injectivity *)
Theorem injectivity
  : \forall {m : Nat} {n : Nat}, (+ m) = + n -> m = n.
Proof.
  intros m n e.
  congru (fun (x : Nat0) . match x with | 0 => m | + y => y end), e |- e'.
  simpl in e'.
  ipso e'.
Qed.

Module order. (* Nat0.Law.positive.order *)

(* Nat0.Law.positive.order.embedding *)
Lemma embedding
  : \forall (m : Nat) (n : Nat),
      LessThan (+ m) (+ n) \Biconditional Nat.LessThan m n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    simpl ( _ < _ ) in h.
    match h with | k e end.
    simpl in e.
    let proof e' := positive.injectivity e.
    simpl ( _ < _ )%n in |- *.
    exists &k.
    ipso &e'.
  - intro h.
    simpl ( _ < _ )%n in h.
    match h with | k e end.
    simpl ( _ < _ ) in |- *.
    exists k.
    simpl in |- *.
    leibniz e in |- *.
    quod idem est.
Qed.

(* Nat0.Law.positive.order.positivity *)
Theorem positivity : \forall (n : Nat), 0 < (+ n).
Proof.
  intro n.
  simpl LessThan in |- *.
  exists &n.
  quod idem est.
Qed.

End order. (* Nat0.Law.positive.order *)

End positive. (* Nat0.Law.positive *)

Module incrementation. (* Nat0.Law.incrementation *)

(* Nat0.Law.incrementation.specification *)
Lemma specification : \forall (n : Nat0), (\increment n) = (+ Nat.One) + n.
Proof.
  intros n.
  match n with | | p end; simpl in |- *; quod idem est.
Qed.

(* Nat0.Law.incrementation.injectivity *)
Theorem injectivity : \forall {m : Nat0} {n : Nat0}, (\increment m) = (\increment n) -> m = n.
Proof.
  intros m n e.
  match &m with | | p end; match &n with | | q end; simpl (\increment _), Nat0_increment in &e; simpl in &e.
  - quod idem est.
  - let proof e' := positive.injectivity &e.
    ex &e' quodlibet.
  - let proof e' := positive.injectivity &e.
    ex &e' quodlibet.
  - let proof e' := Nat.Law.successor.injectivity (positive.injectivity &e).
    leibniz &e' in |- *.
    quod idem est.
Qed.

Module order. (* Nat0.Law.incrementation.order *)

(* Nat0.Law.incrementation.order.extensivity *)
Theorem extensivity : \forall (n : Nat0), n < (\increment n).
Proof.
  intros n.
  simpl ( _ < _ ) in |- *.
  exists Nat.One.
  match &n with | | p end; simpl in |- *; try? [quod idem est].
  leibniz (Nat.Law.addition.commutativity &p Nat.One) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.incrementation.order.positivity *)
Theorem positivity : \forall (n : Nat0), 0 < (\increment n).
Proof.
  intros n.
  simpl ( _ < _ ) in |- *.
  match &n with | | p end.
  - exists Nat.One.
    quod idem est.
  - exists (\increment &p).
    quod idem est.
Qed.

End order. (* Nat0.Law.incrementation.order *)

End incrementation. (* Nat0.Law.incrementation *)

Module decrementation. (* Nat0.Law.decrementation *)

(* Nat0.Law.decrementation.retraction *)
Theorem retraction : \forall (n : Nat0), (\decrement (\increment n)) = n.
Proof.
  intro n.
  match &n with | | p end; quod idem est.
Qed.

(* Nat0.Law.decrementation.saturation *)
Theorem saturation : \decrement 0 = 0.
Proof.
  quod idem est.
Qed.

End decrementation. (* Nat0.Law.decrementation *)

Module addition. (* Nat0.Law.addition *)

(* Nat0.Law.addition.associativity *)
Theorem associativity
  : \forall (l : Nat0) (m : Nat0) (n : Nat0),
    (l + m) + n = l + (m + n).
Proof.
  intros l m n.
  match &l with | | l' end; try? [quod idem est].
  match &m with | | m' end; try? [quod idem est].
  match &n with | | n' end; try? [quod idem est].
  simpl in |- *.
  leibniz (Nat.Law.addition.associativity l' m' n') in |- *.
  quod idem est.
Qed.

(* Nat0.Law.addition.commutativity *)
Theorem commutativity
  : \forall (m : Nat0) (n : Nat0), m + n = n + m.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end; try? [quod idem est].
  simpl in |- *.
  leibniz (Nat.Law.addition.commutativity m' n') in |- *.
  quod idem est.
Qed.

Module left. (* Nat0.Law.addition.left *)

(* Nat0.Law.addition.left.identity *)
Theorem identity : \forall (n : Nat0), 0 + n = n.
Proof.
  intro n.
  quod idem est.
Qed.

(* Nat0.Law.addition.left.cancellation *)
Theorem cancellation
  : \forall {n : Nat0} {m : Nat0} {k : Nat0},
      n + m = n + k -> m = k.
Proof.
  intros n m k.
  match n with | | n' end.
  - simpl in |- *.
    ut supra.
  - match m with | | m' end; match k with | | k' end.
    + intro e.
      quod idem est.
    + simpl in |- *.
      intro e.
      let proof e
        := symm (positive.injectivity e).
      leibniz
        (Nat.Law.addition.commutativity n' k') in e.
      let proof h
        := Nat.Law.addition.identity.absence k' n'.
      simpl (\neg _) in h.
      modus ponens h, e |- falso.
      ex falso quodlibet.
    + simpl in |- *.
      intro e.
      let proof e
        := positive.injectivity e.
      leibniz
        (Nat.Law.addition.commutativity n' m') in e.
      let proof h
        := Nat.Law.addition.identity.absence m' n'.
      simpl (\neg _) in h.
      modus ponens h, e |- falso.
      ex falso quodlibet.
    + simpl in |- *.
      intro e.
      let proof e
        := positive.injectivity e.
      let proof e
        := Nat.Law.addition.left.cancellation e.
      leibniz e in |- *.
      quod idem est.
Qed.

(* Nat0.Law.addition.left.commutativity *)
Lemma commutativity
  : \forall (l : Nat0) (m : Nat0) (n : Nat0),
      l + (m + n) = m + (l + n).
Proof.
  intros l m n.
  leibniz (addition.commutativity l (m + n)) in |- *.
  leibniz (addition.associativity m n l)     in |- *.
  leibniz (addition.commutativity n l)       in |- *.
  quod idem est.
Qed.

End left. (* Nat0.Law.addition.left *)

Module right. (* Nat0.Law.addition.right *)

(* Nat0.Law.addition.right.identity *)
Theorem identity : \forall (n : Nat0), n + 0 = n.
Proof.
  intro n.
  leibniz (addition.commutativity &n 0) in |- *.
  ipso (addition.left.identity &n).
Qed.

(* Nat0.Law.addition.right.cancellation *)
Theorem cancellation
  : \forall {m : Nat0} {k : Nat0} {n : Nat0},
      m + n = k + n -> m = k.
Proof.
  intros m k n e.
  leibniz (addition.commutativity m n) in e.
  leibniz (addition.commutativity k n) in e.
  ipso (addition.left.cancellation e).
Qed.

Module identity. (* Nat0.Law.addition.right.identity *)

(* Nat0.Law.addition.right.identity.absence *)
Lemma absence
  : \forall (m : Nat0) (n : Nat), \neg (m + (+ n) = 0).
Proof.
  intros m n.
  simpl (\neg _) in |- *.
  match m with | | m' end.
  - simpl in |- *.
    quod est absurdum.
  - simpl in |- *.
    quod est absurdum.
Qed.

End identity. (* Nat0.Law.addition.right.identity *)

Module order. (* Nat0.Law.addition.right.order *)

(* Nat0.Law.addition.right.order.extensivity *)
Theorem extensivity
  : \forall (m : Nat0) (n : Nat0), n <= m + n.
Proof.
  intros m n.
  simpl ( _ <= _ ) in |- *.
  match &m with | | m' end.
  - simpl in |- *.
    ipso ((refl n) \disj _).
  - lemma facto : &n < (+ &m') + &n.
    {
      simpl ( _ < _ ) in |- *.
      exists m'.
      ipso (addition.commutativity n (+ m')).
    }
    disj _, facto.
Qed.

(* Nat0.Law.addition.right.order.positivity *)
Theorem positivity
  : \forall (n : Nat0) (k : Nat), 0 < n + (+ k).
Proof.
  intros n k.
  simpl ( _ < _ ) in |- *.
  match &n with | | n' end.
  - simpl in |- *.
    exists k.
    quod idem est.
  - simpl in |- *.
    exists (n' + k)%n.
    quod idem est.
Qed.

End order. (* Nat0.Law.addition.right.order *)

End right. (* Nat0.Law.addition.right *)

(* Nat0.Law.addition.identity *)
Theorem identity
  : \forall (n : Nat0), (0 + n = n) \Conjunction (n + 0 = n).
Proof.
  intro n.
  divide et impera.
  - ipso (addition.left.identity &n).
  - ipso (addition.right.identity &n).
Qed.

(* Nat0.Law.addition.cancellativity *)
Theorem cancellativity
  : \forall (m : Nat0) (n : Nat0) (k : Nat0),
    (m + n = m + k -> n = k) \Conjunction (m + n = k + n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m k n).
Qed.

(* Nat0.Law.addition.interchange *)
Theorem interchange
  : \forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
      (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  intros a b c d.
  leibniz (addition.associativity a b (c + d)) in |- *.
  leibniz (addition.left.commutativity b c d)  in |- *.
  leibniz (addition.associativity a c (b + d)) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.addition.conicality *)
Theorem conicality
  : \forall (m : Nat0) (n : Nat0), m + n = 0 -> m = 0 \Conjunction n = 0.
Proof.
  intros m n e.
  match m with | | m' end; match n with | | n' end; simpl in e; try? [quod est absurdum].
  divide et impera; quod idem est.
Qed.

Module order. (* Nat0.Law.addition.order *)

Module strict. (* Nat0.Law.addition.order.strict *)

(* "Strict" names the order preserved, not a direction: a strictly monotone
 * function carries [<] to [<] (equality excluded), a monotone one [<=] to
 * [<=].
 *)
(* Nat0.Law.addition.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (k : Nat0) (m : Nat0) (n : Nat0), m < n -> k + m < k + n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  simpl ( _ < _ ) in |- *.
  exists d.
  leibniz (addition.associativity k m (+ d)) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

(* Nat0.Law.addition.order.strict.cancellation *)
Theorem cancellation
  : \forall (k : Nat0) (m : Nat0) (n : Nat0), k + m < k + n -> m < n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  leibniz (addition.associativity k m (+ d)) in e.
  simpl ( _ < _ ) in |- *.
  exists d.
  ipso (addition.left.cancellation e).
Qed.

End strict. (* Nat0.Law.addition.order.strict *)

(* Nat0.Law.addition.order.monotonicity *)
Theorem monotonicity
  : \forall (k : Nat0) (m : Nat0) (n : Nat0), m <= n -> k + m <= k + n.
Proof.
  intros k m n h.
  simpl ( _ <= _ ) in h.
  match h with | e | lt end.
  - leibniz e in |- *.
    simpl ( _ <= _ ) in |- *.
    ipso ((refl (k + n)) \disj _).
  - simpl ( _ <= _ ) in |- *.
    ipso (_ \disj (addition.order.strict.monotonicity k m n &lt)).
Qed.

(* Nat0.Law.addition.order.cancellation *)
Theorem cancellation
  : \forall (k : Nat0) (m : Nat0) (n : Nat0), k + m <= k + n -> m <= n.
Proof.
  intros k m n h.
  simpl ( _ <= _ ) in &h |- *.
  match &h with | same | smaller end.
  - ipso ((addition.left.cancellation &same) \disj _).
  - ipso (_ \disj (addition.order.strict.cancellation &k &m &n &smaller)).
Qed.

(* Both sums move up by the two gaps, the gap of [a + b] below [c + d] being their sum. *)
(* Nat0.Law.addition.order.accumulation *)
Theorem accumulation
  : \forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0), a <= c -> b <= d -> a + b <= c + d.
Proof.
  intros a b c d hac hbd.
  simpl ( _ <= _ ) in &hac, &hbd |- *.
  match &hac with | ac | ac end.
  - match &hbd with | bd | bd end.
    + leibniz &ac, &bd in |- *.
      ipso ((refl (&c + &d)) \disj _).
    + leibniz &ac in |- *.
      ipso (_ \disj (addition.order.strict.monotonicity &c &b &d &bd)).
  - match &hbd with | bd | bd end.
    + leibniz &bd, (addition.commutativity &a &d), (addition.commutativity &c &d) in |- *.
      ipso (_ \disj (addition.order.strict.monotonicity &d &a &c &ac)).
    + lemma strict : &a + &b < &c + &d.
      {
        simpl ( _ < _ ) in &ac, &bd |- *.
        match &ac with | p ep end.
        match &bd with | q eq end.
        exists (Nat.add &q &p).
        lemma sum : Positive (Nat.add &q &p) = Positive &q + Positive &p.
        {
          quod idem est.
        }
        euclid &a + &b + Positive (Nat.add &q &p)
          = &a + &b + (Positive &q + Positive &p)   per &sum
          = &a + &b + Positive &q + Positive &p
              per addition.associativity (&a + &b) (Positive &q) (Positive &p)
          = &a + (&b + Positive &q) + Positive &p   per addition.associativity &a &b (Positive &q)
          = &a + &d + Positive &p                   per &eq
          = &d + &a + Positive &p                   per addition.commutativity &a &d
          = &d + (&a + Positive &p)                 per addition.associativity &d &a (Positive &p)
          = &d + &c                                 per &ep
          = &c + &d                                 per addition.commutativity &d &c.
      }
      disj _, &strict.
Qed.

End order. (* Nat0.Law.addition.order *)

End addition. (* Nat0.Law.addition *)

Module multiplication. (* Nat0.Law.multiplication *)

(* Nat0.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall (m : Nat0) (n : Nat0), m * n = n * m.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end; try? [quod idem est].
  simpl in |- *.
  leibniz (Nat.Law.multiplication.commutativity m' n') in |- *.
  quod idem est.
Qed.

(* Nat0.Law.multiplication.associativity *)
Theorem associativity
  : \forall (l : Nat0) (m : Nat0) (n : Nat0), (l * m) * n = l * (m * n).
Proof.
  intros l m n.
  match l with | | l' end; try? [quod idem est].
  match m with | | m' end; try? [quod idem est].
  match n with | | n' end; try? [quod idem est].
  simpl in |- *.
  leibniz (Nat.Law.multiplication.associativity l' m' n') in |- *.
  quod idem est.
Qed.

(* Nat0.Law.multiplication.annihilativity *)
Theorem annihilativity
  : \forall (n : Nat0), (0 * n = 0) \Conjunction (n * 0 = 0).
Proof.
  intros n.
  divide et impera; try? [quod idem est].
  leibniz (multiplication.commutativity n 0) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.multiplication.integrality *)
Theorem integrality
  : \forall (m : Nat0) (n : Nat0), m * n = 0 -> m = 0 \Disjunction n = 0.
Proof.
  intros m n e.
  match m with | | m' end.
  - ipso ((refl 0) \disj _).
  - match n with | | n' end; try? [quod est absurdum].
    ipso (_ \disj (refl 0)).
Qed.

(* Nat0.Law.multiplication.interchange *)
Theorem interchange
  : \forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0), (a * b) * (c * d) = (a * c) * (b * d).
Proof.
  intros a b c d.
  euclid (&a * &b) * (&c * &d)
    = &a * (&b * (&c * &d))   per multiplication.associativity &a &b (&c * &d)
    = &a * ((&b * &c) * &d)   per multiplication.associativity &b &c &d
    = &a * ((&c * &b) * &d)   per multiplication.commutativity &b &c
    = &a * (&c * (&b * &d))   per multiplication.associativity &c &b &d
    = (&a * &c) * (&b * &d)   per multiplication.associativity &a &c (&b * &d).
Qed.

Module left. (* Nat0.Law.multiplication.left *)

(* Nat0.Law.multiplication.left.identity *)
Lemma identity : \forall (n : Nat0), (+ Nat.One) * n = n.
Proof.
  intros n.
  match n with | | n' end; quod idem est.
Qed.

(* Nat0.Law.multiplication.left.commutativity *)
Theorem commutativity : \forall (a : Nat0) (b : Nat0) (c : Nat0), a * (b * c) = b * (a * c).
Proof.
  intros a b c.
  euclid &a * (&b * &c)
    = (&a * &b) * &c   per multiplication.associativity &a &b &c
    = (&b * &a) * &c   per multiplication.commutativity &a &b
    = &b * (&a * &c)   per multiplication.associativity &b &a &c.
Qed.

(* A positive factor is [+ c], and [c * p = c * q] in [Nat] gives [p = q]. *)
(* Nat0.Law.multiplication.left.cancellation *)
Theorem cancellation
  : \forall (k : Nat0) (m : Nat0) (n : Nat0), 0 < k -> k * m = k * n -> m = n.
Proof.
  intros k m n h e.
  match &k with | | c end.
  - match &h with | d f end.
    ex &f quodlibet.
  - match &m with | | p end; match &n with | | q end; try? [quod idem est | quod est absurdum].
    simpl in &e.
    let proof g := positive.injectivity &e.
    leibniz (Nat.Law.multiplication.left.cancellation &g) in |- *.
    quod idem est.
Qed.

(* Nat0.Law.multiplication.left.doubling *)
Theorem doubling : \forall (n : Nat0), (+ two) * n = n + n.
Proof.
  intro n.
  match &n with | | q end; quod idem est.
Qed.

Module distributivity. (* Nat0.Law.multiplication.left.distributivity *)

Module over. (* Nat0.Law.multiplication.left.distributivity.over *)

(* Nat0.Law.multiplication.left.distributivity.over.addition *)
Theorem addition
  : \forall (l : Nat0) (m : Nat0) (n : Nat0),
      l * (m + n) = (l * m) + (l * n).
Proof.
  intros l m n.
  match &l with | | l' end; try? [quod idem est].
  match &m with | | m' end; try? [quod idem est].
  match &n with | | n' end; try? [quod idem est].
  simpl in |- *.
  leibniz (Nat.Law
    .multiplication
    .left
    .distributivity.over.addition l' m' n') in |- *.
  quod idem est.
Qed.

End over. (* Nat0.Law.multiplication.left.distributivity.over *)

End distributivity. (* Nat0.Law.multiplication.left.distributivity *)

Module order. (* Nat0.Law.multiplication.left.order *)

Module strict. (* Nat0.Law.multiplication.left.order.strict *)

(* Nat0.Law.multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (k : Nat) (m : Nat0) (n : Nat0),
      m < n -> (+ k) * m < (+ k) * n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  symm in e.
  simpl ( _ < _ ) in |- *.
  exists (k * d)%n.
  match &m with | | m' end.
  - simpl in e.
    leibniz e in |- *.
    quod idem est.
  - simpl in e.
    leibniz e in |- *.
    simpl in |- *.
    leibniz (Nat.Law
      .multiplication
      .left
      .distributivity.over.addition k m' d) in |- *.
    quod idem est.
Qed.

(* A zero factor or a zero [n] leaves nothing below [k * n]; for positive
 * [m] and [n] the order of [c * p] and [c * q] in [Nat] is that of [p] and [q].
 *)
(* Nat0.Law.multiplication.left.order.strict.cancellation *)
Theorem cancellation : \forall (k : Nat0) (m : Nat0) (n : Nat0), k * m < k * n -> m < n.
Proof.
  intros k m n l.
  match &k with | | c end.
  - match &l with | d e end.
    ex &e quodlibet.
  - match &m with | | p end; match &n with | | q end.
    + match &l with | d e end.
      ex &e quodlibet.
    + ipso (positive.order.positivity &q).
    + match &l with | d e end.
      ex &e quodlibet.
    + simpl mul in &l.
      let proof u := modus aequans (positive.order.embedding (&c * &p)%n (&c * &q)%n), &l.
      lemma below : (&p < &q)%n.
      {
        match (Nat.Law.order.strict.trichotomy &p &q) with | less | rest end.
        - ipso &less.
        - match &rest with | same | greater end.
          + leibniz &same in &u.
            ex (Nat.Law.order.strict.irreflexivity _ &u) quodlibet.
          + let proof up := Nat.Law.multiplication.left.order.monotonicity &c &q &p &greater.
            ex (Nat.Law.order.strict.irreflexivity _ (Nat.Law.order.strict.transitivity &u &up))
              quodlibet.
      }
      ipso (modus aequans (positive.order.embedding &p &q), &below).
Qed.

End strict. (* Nat0.Law.multiplication.left.order.strict *)

(* Nat0.Law.multiplication.left.order.monotonicity *)
Theorem monotonicity
  : \forall (k : Nat0) (m : Nat0) (n : Nat0), m <= n -> k * m <= k * n.
Proof.
  intros k m n h.
  simpl ( _ <= _ ) in &h |- *.
  match &h with | same | smaller end.
  - leibniz &same in |- *.
    ipso ((refl (&k * &n)) \disj _).
  - match &k with | | c end.
    + match (multiplication.annihilativity &m) with | zm _ end.
      match (multiplication.annihilativity &n) with | zn _ end.
      leibniz &zm, &zn in |- *.
      ipso ((refl 0) \disj _).
    + ipso (_ \disj (multiplication.left.order.strict.monotonicity &c &m &n &smaller)).
Qed.

(* Nat0.Law.multiplication.left.order.cancellation *)
Theorem cancellation
  : \forall (k : Nat0) (m : Nat0) (n : Nat0), 0 < k -> k * m <= k * n -> m <= n.
Proof.
  intros k m n h l.
  simpl ( _ <= _ ) in &l |- *.
  match &l with | same | less end.
  - ipso ((multiplication.left.cancellation &k &m &n &h &same) \disj _).
  - ipso (_ \disj (multiplication.left.order.strict.cancellation &k &m &n &less)).
Qed.

End order. (* Nat0.Law.multiplication.left.order *)

End left. (* Nat0.Law.multiplication.left *)

Module right. (* Nat0.Law.multiplication.right *)

(* Nat0.Law.multiplication.right.identity *)
Lemma identity : \forall (m : Nat0), m * (+ Nat.One) = m.
Proof.
  intros m.
  match m with | | m' end; try? [quod idem est].
  simpl in |- *.
  leibniz (Nat.Law.multiplication.commutativity m' Nat.One) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.multiplication.right.doubling *)
Theorem doubling : \forall (n : Nat0), n * (+ two) = n + n.
Proof.
  intro n.
  leibniz (multiplication.commutativity &n (+ two)) in |- *.
  ipso (multiplication.left.doubling &n).
Qed.

Module distributivity. (* Nat0.Law.multiplication.right.distributivity *)

Module over. (* Nat0.Law.multiplication.right.distributivity.over *)

(* Nat0.Law.multiplication.right.distributivity.over.addition *)
Theorem addition
  : \forall (l : Nat0) (m : Nat0) (n : Nat0),
      (m + n) * l = (m * l) + (n * l).
Proof.
  intros l m n.
  leibniz (multiplication.commutativity (m + n) l) in |- *.
  leibniz (multiplication.left.distributivity.over.addition l m n) in |- *.
  leibniz (multiplication.commutativity l m) in |- *.
  leibniz (multiplication.commutativity l n) in |- *.
  quod idem est.
Qed.

End over. (* Nat0.Law.multiplication.right.distributivity.over *)

End distributivity. (* Nat0.Law.multiplication.right.distributivity *)

Module order. (* Nat0.Law.multiplication.right.order *)

(* Nat0.Law.multiplication.right.order.extensivity *)
Theorem extensivity
  : \forall (k : Nat) (n : Nat0), n <= (+ k) * n.
Proof.
  intros k n.
  simpl ( _ <= _ ) in |- *.
  match &n with | | p end.
  - simpl in |- *.
    ipso ((refl 0) \disj _).
  - match &k with | | k' end.
    + simpl in |- *.
      ipso ((refl (+ p)) \disj _).
    + lemma facto
      : (+ &p) < (+ Nat.Successor &k') * (+ &p).
      {
        simpl ( _ < _ ) in |- *.
        exists (k' * p)%n.
        quod idem est.
      }
      disj _, facto.
Qed.

End order. (* Nat0.Law.multiplication.right.order *)

End right. (* Nat0.Law.multiplication.right *)

(* Nat0.Law.multiplication.identity *)
Theorem identity
  : \forall (n : Nat0), ((+ Nat.One) * n = n) \Conjunction (n * (+ Nat.One) = n).
Proof.
  intros n.
  divide et impera.
  - ipso (multiplication.left.identity  n).
  - ipso (multiplication.right.identity n).
Qed.

Module distributivity. (* Nat0.Law.multiplication.distributivity *)

Module over. (* Nat0.Law.multiplication.distributivity.over *)

(* Nat0.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : Nat0) (y : Nat0) (z : Nat0),
      (x * (y + z) = (x * y) + (x * z)) \Conjunction ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - let proof facto := multiplication
      .left
      .distributivity.over.addition x y z.
    ipso facto.
  - let proof facto := multiplication
      .right
      .distributivity.over.addition x y z.
    ipso facto.
Qed.

End over. (* Nat0.Law.multiplication.distributivity.over *)

End distributivity. (* Nat0.Law.multiplication.distributivity *)

End multiplication. (* Nat0.Law.multiplication *)

Module exponentiation. (* Nat0.Law.exponentiation *)

Module addition. (* Nat0.Law.exponentiation.addition *)

(* Nat0.Law.exponentiation.addition.homomorphism *)
Theorem homomorphism
  : \forall (m : Nat0) (a : Nat0) (b : Nat0), m ^ (a + b) = m ^ a * m ^ b.
Proof.
  lemma split
    : \forall (x : Nat) (i : Nat) (j : Nat), (x ^ (i + j) = x ^ i * x ^ j)%n.
  {
    intros x i j.
    match i with | | i' by IH end per Nat.induction; try? [quod idem est].
    simpl in |- *.
    leibniz &IH, <- (Nat.Law.multiplication.associativity &x (&x ^ &i')%n (&x ^ &j)%n) in |- *.
    quod idem est.
  }
  intros m a b.
  match &m with | | x end; match &a with | | p end; match &b with | | q end.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Law.multiplication.right.identity (&x ^ &p)%n) in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (&split &x &p &q) in |- *.
    quod idem est.
Qed.

End addition. (* Nat0.Law.exponentiation.addition *)

End exponentiation. (* Nat0.Law.exponentiation *)

Module order. (* Nat0.Law.order *)

Module strict. (* Nat0.Law.order.strict *)

(* Nat0.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (n : Nat0), \neg (n < n).
Proof.
  intros n.
  simpl (\neg _) in |- *.
  intro h.
  simpl ( _ < _ ) in h.
  match h with | k e end.
  match n with | | n' end; simpl in e; try? [quod est absurdum].
  let proof e
    := positive.injectivity e.
  leibniz
    (Nat.Law.addition.commutativity n' k) in e.
  let proof i
    := Nat.Law.addition.identity.absence k n'.
  simpl (\neg _) in i.
  modus ponens i, e |- falso.
  ex falso quodlibet.
Qed.

(* Nat0.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {l : Nat0} {m : Nat0} {n : Nat0}, l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  simpl ( _ < _ ) in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl ( _ < _ ) in |- *.
  exists (k1 + k2)%n.
  symm in e1, e2.
  leibniz e2, e1 in |- *.
  leibniz (addition.associativity l (+ k1) (+ k2)) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.order.strict.distinction *)
Theorem distinction : \forall {m : Nat0} {n : Nat0}, m < n -> \neg (m = n).
Proof.
  intros m n s.
  simpl (\neg _) in |- *.
  intro e.
  leibniz &e in &s.
  ex (order.strict.irreflexivity &n &s) quodlibet.
Qed.


(* Nat0.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (m : Nat0) (n : Nat0), (m < n) \Disjunction (m = n) \Disjunction (n < m).
Proof.
  intros m n.
  match &m with | Zero | Positive p end; match &n with | Zero | Positive q end.
  - ipso (_ \disj ((refl 0) \disj _)).
  - lemma facto : 0 < + &q.
    {
      simpl ( _ < _ ) in |- *.
      exists &q.
      quod idem est.
    }
    disj facto, _.
  - lemma facto : 0 < + &p.
    {
      simpl ( _ < _ ) in |- *.
      exists &p.
      quod idem est.
    }
    ipso (_ \disj (_ \disj facto)).
  - match (Nat.Law.order.strict.trichotomy &p &q) : Disjunction with
    | introduction_left less | introduction_right rest
    end.
    + disj (modus aequans (positive.order.embedding &p &q), &less), _.
    + match &rest : Disjunction with | introduction_left same | introduction_right greater end.
      * leibniz &same in |- *.
        ipso (_ \disj ((refl (+ &q)) \disj _)).
      * ipso (_ \disj (_ \disj (modus aequans (positive.order.embedding &q &p), &greater))).
Qed.

(* Nat0.Law.order.strict.reflection *)
Theorem reflection
  : \forall (m : Nat0) (n : Nat0), less_than m n = true \Biconditional m < n.
Proof.
  intros m n.
  match &m with | Zero | Positive p end; match &n with | Zero | Positive q end;
    simpl less_than in |- *.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      ex (order.strict.irreflexivity 0 &h) quodlibet.
  - divide et impera.
    + intro e.
      simpl ( _ < _ ) in |- *.
      exists &q.
      quod idem est.
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      simpl ( _ < _ ) in &h.
      match &h : Exists with | introduction k e end.
      ex &e quodlibet.
  - let proof r := Ordered.reflection &p &q.
    let proof s := positive.order.embedding &p &q.
    divide et impera.
    + intro c.
      ipso (modus aequans &s, (modus aequans &r, &c)).
    + intro h.
      ipso (modus aequans &r, (modus aequans &s, &h)).
Qed.

End strict. (* Nat0.Law.order.strict *)

(* Nat0.Law.order.discreteness *)
Theorem discreteness
  : \forall (m : Nat0) (n : Nat0),
      m < n + (+ Nat.One) \Biconditional m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    simpl ( _ < _ )  in h.
    simpl ( _ <= _ ) in |- *.
    match h with | k e end.
    match k with | | k' end.
    + ipso ((addition.right.cancellation e) \disj _).
    + lemma facto : &m < &n.
      {
        simpl ( _ < _ ) in |- *.
        exists k'.
        let proof e
          : m + ((+ Nat.One) + (+ k')) = n + (+ Nat.One)
          := &e.
        leibniz
          -> (addition.commutativity (+ Nat.One) (+ k'))
          in e.
        leibniz
          <- (addition.associativity m (+ k') (+ Nat.One))
          in e.
        ipso (addition.right.cancellation e).
      }
      disj _, facto.
  - intro h.
    simpl ( _ <= _ ) in h.
    simpl ( _ < _ )  in |- *.
    match h with | e | lt end.
    + exists Nat.One.
      leibniz e in |- *.
      quod idem est.
    + simpl ( _ < _ ) in lt.
      match &lt with | k e end.
      exists (Nat.Successor k).
      lemma facto
      : &m + ((+ Nat.One) + (+ &k)) = &n + (+ Nat.One).
      {
        leibniz
          -> (addition.commutativity (+ Nat.One) (+ k))
          in |- *.
        leibniz
          <- (addition.associativity m (+ k) (+ Nat.One))
          in |- *.
        leibniz
          -> e
          in |- *.
        quod idem est.
      }
      ipso facto.
Qed.

(* Doubling keeps a strict order with one to spare: below [n + n] there is
 * room for the successor of [m + m].
 *)
(* Nat0.Law.order.doubling *)
Theorem doubling : \forall (m : Nat0) (n : Nat0), m < n -> (\increment (m + m)) < n + n.
Proof.
  intros m n h.
  lemma raised : (\increment &m) < &n + (+ Nat.One).
  {
    leibniz (incrementation.specification &m), (addition.commutativity &n (+ Nat.One)) in |- *.
    ipso (addition.order.strict.monotonicity (+ Nat.One) &m &n &h).
  }
  let proof step := modus aequans (order.discreteness (\increment &m) &n), &raised.
  lemma split : \increment (&m + &m) = &m + (\increment &m).
  {
    leibniz
      (incrementation.specification (&m + &m)),
      (incrementation.specification &m),
      <- (addition.associativity (+ Nat.One) &m &m)
      in |- *.
    ipso (addition.commutativity ((+ Nat.One) + &m) &m).
  }
  leibniz &split in |- *.
  let proof upper := addition.order.strict.monotonicity &n &m &n &h.
  leibniz (addition.commutativity &n &m) in &upper.
  simpl ( _ <= _ ) in &step.
  match &step with | same | smaller end.
  - leibniz &same in |- *.
    ipso &upper.
  - let proof facto
      := order.strict.transitivity
          (addition.order.strict.monotonicity &m (\increment &m) &n &smaller)
          &upper.
    ipso facto.
Qed.

(* Nat0.Law.order.bottom *)
Theorem bottom : \forall (n : Nat0), 0 <= n.
Proof.
  intros n.
  match &n with | | p end.
  - ipso ((refl 0) \disj _).
  - lemma facto : 0 < (+ &p).
    {
      simpl LessThan in |- *.
      exists &p.
      quod idem est.
    }
    disj _, &facto.
Qed.

(* A gap of one closes the order, a wider gap leaves [m + 1] below [n]. *)
(* Nat0.Law.order.succession *)
Theorem succession
  : \forall (m : Nat0) (n : Nat0), m < n -> m + (+ Nat.One) <= n.
Proof.
  intros m n h.
  simpl LessThan in &h.
  match &h with | k e end.
  simpl ( _ <= _ ) in |- *.
  match &k with | One | Successor k' end.
  - disj &e, _.
  - lemma facto : &m + (+ Nat.One) < &n.
    {
      simpl LessThan in |- *.
      exists &k'.
      lemma successor : (+ Nat.One) + (+ &k') = + (Nat.Successor &k').
      {
        quod idem est.
      }
      leibniz (addition.associativity &m (+ Nat.One) (+ &k')), &successor in |- *.
      ipso &e.
    }
    disj _, &facto.
Qed.

Module positional. (* Nat0.Law.order.positional *)

(* [k * q + r] stays below [k * (q + 1)], which is at most [k * b]. *)
(* Nat0.Law.order.positional.boundedness *)
Theorem boundedness
  : \forall (k : Nat0) (q : Nat0) (b : Nat0) (r : Nat0), q < b -> r < k -> k * q + r < k * b.
Proof.
  intros k q b r hq hr.
  let proof step := addition.order.strict.monotonicity (&k * &q) &r &k &hr.
  match (multiplication.distributivity.over.addition &k &q (+ Nat.One)) with | spread _ end.
  leibniz (multiplication.right.identity &k) in &spread.
  leibniz <- &spread in &step.
  let proof next
    := multiplication.left.order.monotonicity &k (&q + (+ Nat.One)) &b (order.succession &q &b &hq).
  match &next with | same | smaller end.
  - leibniz &same in &step.
    ipso &step.
  - ipso (order.strict.transitivity &step &smaller).
Qed.

(* Nat0.Law.order.positional.monotonicity *)
Theorem monotonicity
  : \forall (k : Nat0) (q1 : Nat0) (r1 : Nat0) (q2 : Nat0) (r2 : Nat0),
      q1 < q2 -> r1 < k -> k * q1 + r1 < k * q2 + r2.
Proof.
  intros k q1 r1 q2 r2 hq hr.
  let proof below := order.positional.boundedness &k &q1 &q2 &r1 &hq &hr.
  let proof wider := addition.right.order.extensivity &r2 (&k * &q2).
  leibniz (addition.commutativity &r2 (&k * &q2)) in &wider.
  match &wider with | same | larger end.
  - leibniz &same in &below.
    ipso &below.
  - ipso (order.strict.transitivity &below &larger).
Qed.

End positional. (* Nat0.Law.order.positional *)

End order. (* Nat0.Law.order *)

Module equality. (* Nat0.Law.equality *)

(* Nat0.Law.equality.reflection *)
Theorem reflection
  : \forall (m : Nat0) (n : Nat0), equal_to m n = true \Biconditional m = n.
Proof.
  intros m n.
  match &m with | Zero | Positive p end; match &n with | Zero | Positive q end;
    simpl equal_to in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; quod est absurdum.
  - divide et impera; quod est absurdum.
  - let proof r := Setoid.Decidable.reflection &p &q.
    divide et impera.
    + intro c.
      leibniz (modus aequans &r, &c) in |- *.
      quod idem est.
    + intro e.
      ipso (modus aequans &r, (positive.injectivity &e)).
Qed.

End equality. (* Nat0.Law.equality *)

End Law1. (* Nat0.Law *)
Import Law1.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.Law1.order.strict.reflection) :: known ().

Module order. (* Nat0.order *)

Module strict. (* Nat0.order.strict *)

Module zero. (* Nat0.order.strict.zero *)

(* Nat0.order.strict.zero.accessibility *)
Lemma accessibility : Accessible (<) 0.
Proof.
  lemma below
  : \forall (y : Nat0), (y < 0) -> Accessible (<) y.
  {
    intros y h.
    match h with | k e end.
    match y with
    |
    | q
    end; ex e quodlibet.
  }
  ipso (Accessible.introduction &below).
Defined.

End zero. (* Nat0.order.strict.zero *)

(* Every [Accessible.introduction] below is built outright, never carried
 * along an equation that a lemma proves, and the proof ends in [Defined]:
 * a descent on [<] then reduces in Rocq, the facts about [<] it passes on
 * being only ever handed along, never taken apart.
 *)
(* Nat0.order.strict.wellfoundedness *)
Theorem wellfoundedness : \forall (n : Nat0), Accessible (<) n.
Proof.
  lemma empty : \forall (z : Nat0) (y : Nat0), z < y -> y < (+ Nat.One) -> \Falsum.
  {
    intros z y s h.
    simpl ( _ < _ ) in &s, &h.
    match &s with | k1 e1 end.
    match &h with | k2 e2 end.
    match &y with | | q end.
    - match &z with | | z' end; ex &e1 quodlibet.
    - simpl in &e2.
      let proof falso := positive.injectivity &e2.
      match &q with | | q' end; ex &falso quodlibet.
  }
  lemma narrowing
    : \forall (z : Nat0) (y : Nat0) (p : Nat), z < y -> y < (+ Nat.Successor p) -> z < (+ p).
  {
    intros z y p s h.
    simpl ( _ < _ ) in &h.
    match &h with | k e end.
    match &y with | | q end.
    - simpl ( _ < _ ) in &s.
      match &s with | k' e' end.
      match &z with | | z' end; ex &e' quodlibet.
    - simpl in &e.
      let proof e := positive.injectivity &e.
      leibniz (Nat.Law.addition.commutativity &q &k) in &e.
      match &k with | | k' end.
      + simpl in &e.
        let proof e := Nat.Law.successor.injectivity &e.
        leibniz &e in &s.
        ipso &s.
      + simpl in &e.
        let proof e := Nat.Law.successor.injectivity &e.
        lemma smaller : (+ &q) < (+ &p).
        {
          simpl ( _ < _ ) in |- *.
          exists &k'.
          simpl in |- *.
          leibniz (Nat.Law.addition.commutativity &q &k') in |- *.
          leibniz &e in |- *.
          quod idem est.
        }
        ipso (order.strict.transitivity &s &smaller).
  }
  lemma below : \forall (p : Nat) (y : Nat0), y < (+ p) -> Accessible (<) y.
  {
    intro p.
    match &p with | | p' by IH end per Nat.induction.
    - intros y h.
      let proof facto
        := Accessible.introduction
            (fun (z : Nat0) (s : z < &y) .
              match &empty z &y s &h return Accessible (<) z with end).
      ipso facto.
    - intros y h.
      let proof facto
        := Accessible.introduction
            (fun (z : Nat0) (s : z < &y) . &IH z (&narrowing z &y &p' s &h)).
      ipso facto.
  }
  intros n.
  match &n with | | p end.
  - ipso order.strict.zero.accessibility.
  - let proof facto := Accessible.introduction (fun (z : Nat0) (s : z < (+ &p)) . &below &p z s).
    ipso facto.
Defined.

End strict. (* Nat0.order.strict *)

End order. (* Nat0.order *)

Instance Nat0_comparable
  : Comparable Nat0 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := equality.reflection |}.

Instance Nat0_hash
  : Hash Nat0 :=
  {| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

Instance Nat0_ordered
  : Ordered (<) :=
  {| Ordered.less_than     := less_than
   ; Ordered.reflection    := order.strict.reflection
   ; Ordered.irreflexivity := order.strict.irreflexivity
   ; Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.trichotomy    := order.strict.trichotomy |}.

(* Nat0.sub *)
(* [Nat0 -> Nat0 -> Option Nat0] *)
Definition sub := fun (m : Nat0) (n : Nat0) .
  match (n \less_than_or_equal_to m) with
  | true  => Some (sub.saturating m n)
  | false => None
  end.

(* Euclidean division of a positive by a positive, by walking the dividend
 * down: each step adds one to the remainder, and the quotient goes up when
 * the remainder reaches the divisor. The divisor is a [Nat], so it is never
 * zero. The result is the pair of quotient and remainder.
 *)

Module div. (* Nat0.div *)

(* [Nat -> Nat -> Product Nat0 Nat0] *)
(* Nat0.div.nat *)
Fixpoint nat (dividend : Nat) (divisor : Nat) : Product Nat0 Nat0 :=
  match dividend with
  | Nat.One =>
      match divisor with
      | Nat.One         => ((+ Nat.One) \product 0)
      | Nat.Successor _ => (0 \product (+ Nat.One))
      end
  | Nat.Successor dividend' =>
      match nat dividend' divisor with
      | (quotient \product remainder) =>
          match ((\increment remainder) == (+ divisor)) with
          | true  => ((\increment quotient) \product 0)
          | false => (quotient \product (\increment remainder))
          end
      end
  end.

End div. (* Nat0.div *)

(* Zero is the one dividend [div.nat] cannot take, and it is handled here so
 * that [divide] and [modulo] are projections and nothing else.
 *)
(* Nat0.div *)
(* [Nat0 -> Nat -> Product Nat0 Nat0] *)
Definition div := fun (n : Nat0) (divisor : Nat) .
  match n with
  | 0          => (0 \product 0)
  | + dividend => div.nat dividend divisor
  end.

(* Nat0.divide *)
(* [Nat0 -> Nat -> Nat0] *)
Definition divide := fun (n : Nat0) (divisor : Nat) . \pi_1 (div n divisor).

(* Nat0.modulo *)
(* [Nat0 -> Nat -> Nat0] *)
Definition modulo := fun (n : Nat0) (divisor : Nat) . \pi_2 (div n divisor).

(* Both are always written in parentheses, so the dot that ends the token is
 * never next to the one that ends a command or separates a binder.
 *)
Notation "m /. n" := (divide m n) (only parsing)
  : principia_nat0_scope.
Notation "m %. n" := (modulo m n) (only parsing)
  : principia_nat0_scope.

Module append. (* Nat0.append *)

(* [n] with [bit] written after its lowest bit: [2n], or [2n + 1] when [bit]
 * is [true].
 *)
(* Nat0.append.bit *)
(* [Bool -> Nat0 -> Nat0] *)
Definition bit := fun (bit : Bool) (n : Nat0) .
  match bit with
  | true  => \increment (n + n)
  | false => n + n
  end.

End append. (* Nat0.append *)

(* [n] with its lowest bit dropped. *)
(* Nat0.halve *)
(* [Nat0 -> Nat0] *)
Definition halve := fun (n : Nat0) . n /. two.

Module shift. (* Nat0.shift *)

(* [n] with [k] 0s appended, [n * 2 ^ k]. *)
(* Nat0.shift.left *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition left := fun (n : Nat0) (k : Nat0) . n * (+ two) ^ k.

(* [n] with its [k] lowest bits dropped. *)
(* Nat0.shift.right *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition right := fun (n : Nat0) (k : Nat0) .
  match k with
  | 0    => n
  | + k' => n /. (two ^ k')%n
  end.

End shift. (* Nat0.shift *)

(* [d] divides [n] when some multiple of [d] is [n]. It is a partial order:
 * reflexive with [Positive Nat.One], transitive by multiplying the witnesses,
 * antisymmetric since [Nat.One] is the only unit.
 *)
(* Nat0.Divides *)
(* [Nat0 -> Nat0 -> \Prop] *)
Definition Divides := fun (d : Nat0) (n : Nat0) .
  \forsome (k : Nat0), d * k = n.

(* Nat0.Even *)
(* [Nat0 -> \Prop] *)
Definition Even := fun (n : Nat0) . Divides (+ two) n.

(* Nat0.Odd *)
(* [Nat0 -> \Prop] *)
Definition Odd := fun (n : Nat0) .
  \forsome (k : Nat0), ((+ two) * k) + (+ Nat.One) = n.

(* [divides d n] decides [Divides d n]: zero divides zero alone, and a
 * positive [d] divides [n] when it leaves no remainder.
 *)
(* Nat0.divides *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition divides := fun (d : Nat0) (n : Nat0) .
  match d with
  | 0   => (n == 0)
  | + p => ((n %. p) == 0)
  end.

Module Euclid. (* Nat0.Euclid *)

Module with'. (* Nat0.Euclid.with' *)

(* Euclid's algorithm with fuel, so that it is structural and evaluates: each
 * call strips a [Successor]. From [gcd] the second argument never exceeds the
 * fuel, so at fuel [One] it is [+ One], and [+ q] is the right answer there.
 *)
(* Nat0.Euclid.with'.fuel *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Fixpoint fuel (bound : Nat) (a : Nat0) (b : Nat0) : Nat0 :=
  match b with
  | 0   => a
  | + q =>
      match bound with
      | Nat.One          => + q
      | Nat.Successor f' => fuel f' (+ q) (a %. q)
      end
  end.

End with'. (* Nat0.Euclid.with' *)

End Euclid. (* Nat0.Euclid *)

(* Greatest Common Divisor, [b]'s own magnitude serving as the fuel. *)
(* Nat0.gcd *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition gcd := fun (a : Nat0) (b : Nat0) .
  match b with
  | 0   => a
  | + q => Euclid.with'.fuel q a (+ q)
  end.

(* Least Common Multiple, [a] times [b] divided by their [gcd], and [0] when both are [0]. *)
(* Nat0.lcm *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition lcm := fun (a : Nat0) (b : Nat0) .
  match gcd a b with
  | 0   => 0
  | + g => a * (b /. g)
  end.

(* [a] and [b] share no divisor but one. *)
(* Nat0.Coprime *)
(* [Nat0 -> Nat0 -> \Prop] *)
Definition Coprime := fun (a : Nat0) (b : Nat0) . gcd a b = + Nat.One.

(* Nat0.coprime *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition coprime := fun (a : Nat0) (b : Nat0) . ((gcd a b) == (+ Nat.One)).

(* [p] is above one and divisible by one and itself alone. *)
(* Nat0.Prime *)
(* [Nat0 -> \Prop] *)
Definition Prime := fun (p : Nat0) .
  (+ Nat.One) < p \Conjunction \forall (d : Nat0), Divides d p -> d = + Nat.One \Disjunction d = p.

(* Trial division: whether one of the divisors [2] to [d + 1] divides [n]. *)
(* Nat0.trial *)
(* [Nat0 -> Nat -> Bool] *)
Fixpoint trial (n : Nat0) (d : Nat) : Bool :=
  match d with
  | Nat.One          => divides (+ two) n
  | Nat.Successor d' => (divides (+ (Nat.Successor d)) n) \or (trial n d')
  end.

(* [n] has a divisor strictly between one and itself, which it names. *)
(* Nat0.Composite *)
(* [Nat0 -> \Prop] *)
Definition Composite := fun (n : Nat0) .
  \forsome (d : Nat0), (+ Nat.One) < d \Conjunction d < n \Conjunction Divides d n.

Module test. (* Nat0.test *)

(* Nat0.test.even *)
(* [Nat0 -> Bool] *)
Definition even := fun (n : Nat0) . divides (+ two) n.

(* Nat0.test.odd *)
(* [Nat0 -> Bool] *)
Definition odd := fun (n : Nat0) . ((n %. two) == (+ Nat.One)).

(* Bit [i] of [n], [true] for 1, counted from 0 at the lowest bit. *)
(* Nat0.test.bit *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition bit := fun (n : Nat0) (i : Nat0) . test.odd (shift.right n i).

(* [d + 2] is prime when none of [2] to [d + 1] divides it. *)
(* Nat0.test.prime *)
(* [Nat0 -> Bool] *)
Definition prime := fun (n : Nat0) .
  match n with
  | 0                                   => false
  | + Nat.One                           => false
  | + (Nat.Successor Nat.One)           => true
  | + (Nat.Successor (Nat.Successor d)) => \not (trial n d)
  end.

(* Nat0.test.composite *)
(* [Nat0 -> Bool] *)
Definition composite := fun (n : Nat0) .
  match n with
  | 0                                   => false
  | + Nat.One                           => false
  | + (Nat.Successor Nat.One)           => false
  | + (Nat.Successor (Nat.Successor d)) => trial n d
  end.

End test. (* Nat0.test *)

(* The operations that make one number out of two. *)
Module combine. (* Nat0.combine *)

Module bitwise. (* Nat0.combine.bitwise *)

(* What stands for the bits of [n] above the highest bit of [m]: [n] itself
 * where [keep] holds, and [0] where it does not.
 *)
(* Nat0.combine.bitwise.rest *)
(* [Bool -> Nat0 -> Nat0] *)
Definition rest := fun (keep : Bool) (n : Nat0) .
  match keep with
  | true  => n
  | false => 0
  end.

(* [op] on the bits of [m] and [n], from the lowest, one step for each unit
 * of [bound]; the last step takes [m] to have no bit above its lowest, so
 * the answer is right once [m] is at most [bound]. [and], [or] and [xor] are
 * this one function at three operations of [Bool].
 *)
(* Nat0.combine.bitwise.with_fuel *)
(* [(Bool -> Bool -> Bool) -> Bool -> Nat -> Nat0 -> Nat0 -> Nat0] *)
Local Fixpoint with_fuel (op : Bool -> Bool -> Bool) (keep : Bool) (bound : Nat)
  (m : Nat0) (n : Nat0) : Nat0 :=
  match m with
  | 0   => combine.bitwise.rest keep n
  | + _ =>
      match bound with
      | Nat.One =>
          append.bit (op (test.bit m 0) (test.bit n 0)) (combine.bitwise.rest keep (halve n))
      | Nat.Successor bound' =>
          append.bit (op (test.bit m 0) (test.bit n 0))
            (with_fuel op keep bound' (halve m) (halve n))
      end
  end.

End bitwise. (* Nat0.combine.bitwise *)

(* [m] and [n] read as binary numbers: bit [i] of the answer is [op] on bit
 * [i] of [m] and bit [i] of [n] up to the highest bit of [m], and bit [i] of
 * [combine.bitwise.rest keep n] above it.
 *)
(* Nat0.combine.bitwise *)
(* [(Bool -> Bool -> Bool) -> Bool -> Nat0 -> Nat0 -> Nat0] *)
Definition bitwise
  := fun (op : Bool -> Bool -> Bool) (keep : Bool) (m : Nat0) (n : Nat0) .
  combine.bitwise.with_fuel op keep (successor m) m n.

End combine. (* Nat0.combine *)

Module and. (* Nat0.and *)

Module with'. (* Nat0.and.with' *)

(* Each bit the [and] of the two; no bit of [n] stays above the highest
 * bit of [m].
 *)
(* Nat0.and.with'.fuel *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Definition fuel := combine.bitwise.with_fuel (\and) false.

End with'. (* Nat0.and.with' *)

End and. (* Nat0.and *)

(* [m] and [n] bit by bit, [m + 1] serving as the fuel. *)
(* Nat0.and *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition and := fun (m : Nat0) (n : Nat0) . and.with'.fuel (successor m) m n.

Instance Nat0_and
  : And Nat0 :=
  {| And.and := and |}.

Module or. (* Nat0.or *)

Module with'. (* Nat0.or.with' *)

(* As [and.with'.fuel], each bit the [or] of the two. *)
(* Nat0.or.with'.fuel *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Definition fuel := combine.bitwise.with_fuel (\or) true.

End with'. (* Nat0.or.with' *)

End or. (* Nat0.or *)

(* Nat0.or *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition or := fun (m : Nat0) (n : Nat0) . or.with'.fuel (successor m) m n.

Instance Nat0_or
  : Or Nat0 :=
  {| Or.or := or |}.

Module xor. (* Nat0.xor *)

Module with'. (* Nat0.xor.with' *)

(* As [and.with'.fuel], each bit the [xor] of the two. *)
(* Nat0.xor.with'.fuel *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Definition fuel := combine.bitwise.with_fuel (\xor) true.

End with'. (* Nat0.xor.with' *)

End xor. (* Nat0.xor *)

(* Nat0.xor *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition xor := fun (m : Nat0) (n : Nat0) . xor.with'.fuel (successor m) m n.

Instance Nat0_xor
  : Xor Nat0 :=
  {| Xor.xor := xor |}.

(* The pair of Fibonacci numbers [p] and [p + 1], each step from the one
 * before, so that [p] steps compute both where the recurrence written out
 * would branch twice at every step.
 *)
(* Nat0.fibonacci_pair *)
(* [Nat -> Product Nat0 Nat0] *)
Fixpoint fibonacci_pair (p : Nat) : Product Nat0 Nat0 :=
  match p with
  | Nat.One          => ((+ Nat.One) \product (+ Nat.One))
  | Nat.Successor p' =>
      let r := fibonacci_pair p' in
      ((\pi_2 r) \product (\pi_1 r + \pi_2 r))
  end.

(* The Fibonacci numbers, from [fibonacci 0 = 0] and [fibonacci 1 = 1]. *)
(* Nat0.fibonacci *)
(* [Nat0 -> Nat0] *)
Definition fibonacci := fun (n : Nat0) .
  match n with
  | 0   => 0
  | + p => \pi_1 (fibonacci_pair p)
  end.

Module gcd. (* Nat0.gcd *)

(* [gcd] with its [+] taken off. [gcd a (+ q)] is never [0], so the [0] arm
 * is never taken; it answers [Nat.One], not [q], so that the arm reads the
 * same whatever the arguments, which [recurrence] needs.
 *)
(* [Nat0 -> Nat -> Nat] *)
(* Nat0.gcd.nat *)
Definition nat := fun (a : Nat0) (q : Nat) .
  match gcd a (+ q) with
  | 0   => Nat.One
  | + g => g
  end.

End gcd. (* Nat0.gcd *)

Module Law2. (* Nat0.Law *)

Module comparison. (* Nat0.Law.comparison *)

Module right. (* Nat0.Law.comparison.right *)

(* A positive factor on the right of both sides leaves a comparison as it is. *)
(* Nat0.Law.comparison.right.scaling *)
Theorem scaling
  : \forall (a : Nat0) (b : Nat0) (c : Nat),
      ((a * (+ c)) <=> (b * (+ c))) = (a <=> b).
Proof.
  intros a b c.
  lemma scaled : \forall (x : Nat0) (y : Nat0), x < y -> x * (+ &c) < y * (+ &c).
  {
    intros x y h.
    let proof g := multiplication.left.order.strict.monotonicity &c &x &y &h.
    leibniz
      (multiplication.commutativity (+ &c) &x), (multiplication.commutativity (+ &c) &y)
      in &g.
    ipso &g.
  }
  let proof strict := Ordered.Law.comparison.strict.specification (A := Nat0).
  let proof greater := Ordered.Law.comparison.strict.transposition.specification (A := Nat0).
  match (&a <=> &b) with | Less | Equal | Greater end |- k.
  - let proof l := modus aequans (&strict &a &b), &k.
    ipso (modus aequans (&strict (&a * (+ &c)) (&b * (+ &c))), (&scaled &a &b &l)).
  - leibniz (modus aequans (Ordered.Law.comparison.equality.specification &a &b), &k) in |- *.
    ipso (Ordered.Law.comparison.reflexivity (&b * (+ &c))).
  - let proof g := modus aequans (&greater &a &b), &k.
    ipso (modus aequans (&greater (&a * (+ &c)) (&b * (+ &c))), (&scaled &b &a &g)).
Qed.

End right. (* Nat0.Law.comparison.right *)

End comparison. (* Nat0.Law.comparison *)

Module maximum. (* Nat0.Law.maximum *)

Module left. (* Nat0.Law.maximum.left *)

(* Nat0.Law.maximum.left.identity *)
Lemma identity : \forall (n : Nat0), \max 0 n = n.
Proof.
  intros n.
  simpl (\max) in |- *.
  match n with | | n' end; quod idem est.
Qed.

End left. (* Nat0.Law.maximum.left *)

Module right. (* Nat0.Law.maximum.right *)

(* Nat0.Law.maximum.right.identity *)
Lemma identity : \forall (n : Nat0), \max n 0 = n.
Proof.
  intros n.
  let proof swap
    : \max n 0 = \max 0 n
    := Ordered.Law.maximum.commutativity n 0.
  leibniz -> &swap in |- *.
  ipso (maximum.left.identity n).
Qed.

End right. (* Nat0.Law.maximum.right *)

(* Nat0.Law.maximum.identity *)
Theorem identity
  : \forall (n : Nat0), (\max 0 n = n) \Conjunction (\max n 0 = n).
Proof.
  intros n.
  divide et impera.
  - ipso (maximum.left.identity  n).
  - ipso (maximum.right.identity n).
Qed.

End maximum. (* Nat0.Law.maximum *)

Module minimum. (* Nat0.Law.minimum *)

Module left. (* Nat0.Law.minimum.left *)

(* Nat0.Law.minimum.left.annihilation *)
Lemma annihilation : \forall (n : Nat0), \min 0 n = 0.
Proof.
  intros n.
  simpl (\min) in |- *.
  match n with | | n' end; quod idem est.
Qed.

Module distributivity. (* Nat0.Law.minimum.left.distributivity *)

(* Nat0.Law.minimum.left.distributivity.addition *)
Theorem addition
  : \forall (k : Nat0) (m : Nat0) (n : Nat0),
      k + (\min) m n = \min (k + m) (k + n).
Proof.
  intros k m n.
  let proof spec
    := Ordered.Law.minimum.specification (A := Nat0).
  let proof totality
    := Closure.Reflexive.Law.totality m n.
  match &totality with | h | h end.
  -
    let proof e1
      : \min m n = m
      := modus aequans (spec m n), h.
    leibniz e1 in |- *.
    let proof law1 := Ordered.Law.minimum.specification (k + m) (k + n).
    let proof e2
      : \min (k + m) (k + n) = k + m
      := modus aequans &law1, (addition.order.monotonicity k m n h).
    leibniz e2 in |- *.

    quod idem est.
  -
    let proof c1
      : \min m n = \min n m
      := Ordered.Law.minimum.commutativity m n.
    let proof c2
      : \min (k + m) (k + n) = \min (k + n) (k + m)
      := Ordered.Law.minimum.commutativity (k + m) (k + n).
    leibniz c1 in |- *.
    leibniz c2 in |- *.

    let proof e1
      : \min n m = n
      := modus aequans (spec n m), h.
    leibniz e1 in |- *.
    let proof law2 := Ordered.Law.minimum.specification (k + n) (k + m).
    let proof e2
      : \min (k + n) (k + m) = k + n
      := modus aequans &law2, (addition.order.monotonicity k n m h).
    leibniz e2 in |- *.

    quod idem est.
Qed.

End distributivity. (* Nat0.Law.minimum.left.distributivity *)

End left. (* Nat0.Law.minimum.left *)

Module right. (* Nat0.Law.minimum.right *)

(* Nat0.Law.minimum.right.annihilation *)
Lemma annihilation : \forall (n : Nat0), \min n 0 = 0.
Proof.
  intros n.
  let proof swap
    : \min n 0 = \min 0 n
    := Ordered.Law.minimum.commutativity n 0.
  leibniz &swap in |- *.
  ipso (minimum.left.annihilation n).
Qed.

Module distributivity. (* Nat0.Law.minimum.right.distributivity *)

(* Nat0.Law.minimum.right.distributivity.addition *)
Theorem addition
  : \forall (k : Nat0) (m : Nat0) (n : Nat0),
      \min m n + k = \min (m + k) (n + k).
Proof.
  intros k m n.
  euclid (\min) &m &n + &k
    = &k + (\min) &m &n            per addition.commutativity (\min &m &n) &k
    = \min (&k + &m) (&k + &n)   per minimum.left.distributivity.addition &k &m &n
    = \min (&m + &k) (&k + &n)   per addition.commutativity &k &m
    = \min (&m + &k) (&n + &k)   per addition.commutativity &k &n.
Qed.

End distributivity. (* Nat0.Law.minimum.right.distributivity *)

End right. (* Nat0.Law.minimum.right *)

Module distributivity. (* Nat0.Law.minimum.distributivity *)

(* Addition distributes over [min] from both sides, so that [Nat0] with [min]
 * as its sum and [+] as its product is a tropical semiring.
 *)
(* Nat0.Law.minimum.distributivity.addition *)
Theorem addition
  : \forall (k : Nat0) (m : Nat0) (n : Nat0),
      k + (\min) m n = \min (k + m) (k + n)
      \Conjunction \min m n + k = \min (m + k) (n + k).
Proof.
  intros k m n.
  divide et impera.
  - ipso (minimum.left.distributivity.addition k m n).
  - ipso (minimum.right.distributivity.addition k m n).
Qed.

End distributivity. (* Nat0.Law.minimum.distributivity *)

(* Nat0.Law.minimum.annihilativity *)
Theorem annihilativity
  : \forall (n : Nat0), (\min 0 n = 0) \Conjunction (\min n 0 = 0).
Proof.
  intros n.
  divide et impera.
  - ipso (minimum.left.annihilation  n).
  - ipso (minimum.right.annihilation n).
Qed.

End minimum. (* Nat0.Law.minimum *)

Module subtraction. (* Nat0.Law.subtraction *)

Module saturating. (* Nat0.Law.subtraction.saturating *)

Module inversion. (* Nat0.Law.subtraction.saturating.inversion *)

(* Nat0.Law.subtraction.saturating.inversion.addition *)
Theorem addition
  : \forall (m : Nat0) (n : Nat0), sub.saturating (m + n) n = m.
Proof.
  intros m n.
  match n with
  |
  | n'
  end
  ; match m with
    |
    | m'
    end.

  - quod idem est.

  - quod idem est.

  - simpl in |- *.
    leibniz (Nat.Law
              .subtraction
              .truncation (Closure.Reflexive.Law.reflexivity n')) in |- *.
    quod idem est.

  - simpl in |- *.
    leibniz (Nat.Law
              .subtraction
              .inversion.addition m' n') in |- *.
    quod idem est.
Qed.

End inversion. (* Nat0.Law.subtraction.saturating.inversion *)

(* Nat0.Law.subtraction.saturating.truncation *)
Theorem truncation
  : \forall {m : Nat0} {n : Nat0}, m <= n -> sub.saturating m n = 0.
Proof.
  intros m n h.
  simpl ( _ <= _ ) in h.
  match &h with | e | lt end.

  -
    leibniz e in |- *.
    match &n with | | n' end; try? [quod idem est].
    simpl in |- *.
    leibniz (Nat.Law.subtraction.truncation (Closure.Reflexive.Law.reflexivity n')) in |- *.
    quod idem est.

  -
    simpl ( _ < _ ) in lt.
    match &lt with | k e end.
    leibniz (symm e) in |- *.
    match &m with | | m' end; try? [quod idem est].
    simpl in |- *.
    leibniz (Nat.Law
              .subtraction
              .truncation (_ \disj
                            (Nat.Law.addition.order.extensivity m' k))) in |- *.
    quod idem est.
Qed.

(* Nat0.Law.subtraction.saturating.specification *)
Theorem specification
  : \forall {m : Nat0} {n : Nat0},
      n <= m -> n + sub.saturating m n = m.
Proof.
  intros m n h.
  simpl ( _ <= _ ) in h.
  match &h with | e | lt end.
  -
    leibniz e in |- *.
    leibniz (subtraction
              .saturating
              .truncation (Closure.Reflexive.Law.reflexivity m)) in |- *.
    match m with | | m' end; quod idem est.
  -
    simpl ( _ < _ ) in lt.
    match &lt with | k e end.
    leibniz (symm e) in |- *.
    leibniz (addition.commutativity n (+ k)) in |- *.
    leibniz (subtraction.saturating.inversion.addition (+ k) n) in |- *.
    leibniz (addition.commutativity n (+ k)) in |- *.
    quod idem est.
Qed.

Module right. (* Nat0.Law.subtraction.saturating.right *)

(* Nat0.Law.subtraction.saturating.right.identity *)
Theorem identity : \forall (n : Nat0), sub.saturating n 0 = n.
Proof.
  intros n.
  match n with | | n' end; quod idem est.
Qed.

End right. (* Nat0.Law.subtraction.saturating.right *)

(* Nat0.Law.subtraction.saturating.cancellation *)
Theorem cancellation
  : \forall (k : Nat0) (m : Nat0) (n : Nat0),
      sub.saturating (k + m) (k + n) = sub.saturating m n.
Proof.
  intros k m n.
  match k with | | k' end; try? [quod idem est].
  match m with | | m' end; match n with | | n' end.
  - simpl in |- *.
    leibniz (Nat.Law
              .subtraction
              .truncation
                (Closure.Reflexive.Law.reflexivity k')) in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.Law
              .subtraction
              .truncation
                (_ \disj (Nat.Law.addition.order.extensivity k' n'))) in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.Law
              .addition.commutativity k' m') in |- *.
    leibniz (Nat.Law
              .subtraction
              .inversion.addition m' k') in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.Law
              .subtraction
              .cancellation k' m' n') in |- *.
    quod idem est.
Qed.

Module zero. (* Nat0.Law.subtraction.saturating.zero *)

(* Nat0.Law.subtraction.saturating.zero.specification *)
Theorem specification
  : \forall (m : Nat0) (n : Nat0), sub.saturating m n = 0 \Biconditional m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro z.
    match (order.strict.trichotomy &m &n) : Disjunction with
    | introduction_left l | introduction_right rest
    end.
    + disj _, &l.
    + match &rest : Disjunction with | introduction_left e | introduction_right l end.
      * disj &e, _.
      * let proof s := @subtraction.saturating.specification &m &n (_ \disj &l).
        leibniz &z in &s.
        leibniz (addition.right.identity &n) in &s.
        ex (order.strict.distinction &l &s) quodlibet.
  - intro h.
    ipso (subtraction.saturating.truncation &h).
Qed.

End zero. (* Nat0.Law.subtraction.saturating.zero *)

End saturating. (* Nat0.Law.subtraction.saturating *)

(* Nat0.Law.subtraction.truncation *)
Theorem truncation
  : \forall {m : Nat0} {n : Nat0}, m < n -> sub m n = None.
Proof.
  intros m n h.
  simpl sub in |- *.
  match (n \less_than_or_equal_to m) with | | end |- c; try? [quod idem est].
  let proof r := Ordered.Law.order.reflection n m.
  modus aequans r, c |- order.
  simpl Closure.Reflexive in order.
  match &order with | e | lt end.
  - leibniz e in h.
    let proof i := order.strict.irreflexivity m.
    simpl (\neg _) in i.
    modus ponens i, h |- falso.
    ex falso quodlibet.
  - let proof a := Order.Partial.Strict.Law.asymmetry m n h.
    simpl (\neg _) in a.
    modus ponens a, &lt |- falso.
    ex falso quodlibet.
Qed.

Module inversion. (* Nat0.Law.subtraction.inversion *)

(* Nat0.Law.subtraction.inversion.addition *)
Theorem addition
  : \forall (m : Nat0) (n : Nat0), sub (m + n) n = Some m.
Proof.
  intros m n.
  simpl sub in |- *.
  leibniz (subtraction.saturating
            .inversion.addition m n) in |- *.
  let proof law3 := Ordered.Law.order.reflection n (m + n).
  let proof e
    : (n \less_than_or_equal_to (m + n)) = true
    := modus aequans &law3, (addition.right.order.extensivity m n).
  leibniz e in |- *.
  quod idem est.
Qed.

End inversion. (* Nat0.Law.subtraction.inversion *)

(* Nat0.Law.subtraction.specification *)
Theorem specification
  : \forall (m : Nat0) (n : Nat0) (k : Nat0),
      sub m n = Some k \Biconditional n + k = m.
Proof.
  intros m n k.
  divide et impera.

  - intro e.
    symm in e.
    simpl sub in e.
    match (n \less_than_or_equal_to m) with | | end |- c; try? [quod est absurdum].
    let proof e' := Option.Law.some.injectivity e.
    let proof r := Ordered.Law.order.reflection n m.
    modus aequans r, c |- order.
    leibniz e' in |- *.
    ipso (subtraction.saturating.specification order).

  - intro e.
    symm in e.
    leibniz e in |- *.
    leibniz (addition.commutativity n k) in |- *.
    ipso (subtraction.inversion.addition k n).
Qed.

End subtraction. (* Nat0.Law.subtraction *)

Module division. (* Nat0.Law.division *)

Module nat. (* Nat0.Law.division.nat *)

(* Nat0.Law.division.nat.specification *)
Lemma specification
  : \forall (p : Nat) (d : Nat),
      ((((+ p) /. d) * (+ d)) + ((+ p) %. d) = + p)
      \Conjunction ((+ p) %. d) < + d.
Proof.
  intros p d.
  simpl divide, modulo, div in |- *.
  match p with | | p' by IH end per Nat.induction.
  - match d with | | d' end; divide et impera; simpl in |- *.
    * quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists Nat.One.
      quod idem est.
    * quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists d'.
      quod idem est.
  - match IH with | e lt end.
    simpl in |- *.
    match (div.nat p' d) with | q r end |- D.
    simpl in e.
    simpl in lt.
    match ((\increment r) == (+ d)) with | | end |- E; divide et impera; simpl in |- *.
    * let proof law4 := Setoid.Decidable.reflection (\increment r) (+ d).
      modus aequans
        &law4,
        E
      |- full.
      leibniz (incrementation.specification r) in full.
      leibniz (incrementation.specification q) in |- *.
      leibniz (multiplication
                  .right
                  .distributivity.over.addition (+ d) (+ Nat.One) q) in |- *.
      leibniz (multiplication
                  .left
                  .identity (+ d)) in |- *.
      leibniz (addition.commutativity
                (+ d)
                (q * (+ d)))
      in |- *.
      leibniz (addition.commutativity
                ((q * (+ d)) + (+ d))
                0)
      in |- *.
      simpl in |- *.
      leibniz (symm full) in e |- *.
      leibniz (addition.left.commutativity
                (q * ((+ Nat.One) + r))
                (+ Nat.One)
                r)
      in |- *.
      leibniz e in |- *.
      quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists d.
      quod idem est.
    * leibniz (incrementation.specification r) in |- *.
      leibniz (addition.left.commutativity (q * (+ d)) (+ Nat.One) r) in |- *.
      leibniz e in |- *.
      quod idem est.
    * simpl ( _ < _ ) in lt.
      match &lt with | k ek end.
      leibniz (incrementation.specification r) in E.
      leibniz (addition.commutativity (+ Nat.One) r) in E.
      leibniz (incrementation.specification r) in |- *.
      leibniz (addition.commutativity (+ Nat.One) r) in |- *.
      match k with | | k' end.
      let proof law5 := Setoid.Decidable.reflection (r + (+ Nat.One)) (+ d).
      {
        let proof full
          : ((r + (+ Nat.One)) == (+ d)) = true
          := modus aequans &law5, ek.
        leibniz full in E.
        ex E quodlibet.
      }
      {
        simpl ( _ < _ ) in |- *.
        exists k'.
        leibniz (addition.associativity r (+ Nat.One) (+ k')) in |- *.
        simpl in |- *.
        ipso ek.
      }
Qed.

Module dividend. (* Nat0.Law.division.nat.dividend *)

(* Nat0.Law.division.nat.dividend.reconstruction *)
Theorem reconstruction
  : \forall (p : Nat) (d : Nat), (((+ p) /. d) * (+ d)) + ((+ p) %. d) = + p.
Proof.
  intros p d.
  match (division.nat.specification p d) with | h1 h2 end.
  ipso h1.
Qed.

End dividend. (* Nat0.Law.division.nat.dividend *)

Module remainder. (* Nat0.Law.division.nat.remainder *)

(* Nat0.Law.division.nat.remainder.boundedness *)
Theorem boundedness
  : \forall (p : Nat) (d : Nat), ((+ p) %. d) < + d.
Proof.
  intros p d.
  match (division.nat.specification p d) with | h1 h2 end.
  ipso h2.
Qed.

End remainder. (* Nat0.Law.division.nat.remainder *)

Module quotient. (* Nat0.Law.division.nat.quotient *)

(* Nat0.Law.division.nat.quotient.positivity *)
Theorem positivity
  : \forall (d : Nat) (g : Nat), Divides (+ g) (+ d) -> \neg ((+ d) /. g = 0).
Proof.
  intros d g h.
  simpl (\neg _) in |- *.
  intro e.
  let proof reconstruction := division.nat.dividend.reconstruction d g.
  leibniz e in reconstruction.
  match (multiplication.annihilativity (+ g)) with | annihilation _ end.
  leibniz &annihilation in reconstruction.
  leibniz (addition.left.identity ((+ d) %. g)) in reconstruction.
  let proof bound := division.nat.remainder.boundedness d g.
  leibniz reconstruction in bound.
  match h with | k hk end.
  match &k with | | k' end.
  - match (multiplication.annihilativity (+ g)) with | _ annihilation' end.
    leibniz annihilation' in hk.
    ex hk quodlibet.
  - match &k' with | | k'' end.
    +
      leibniz (multiplication.right.identity (+ g)) in hk.
      leibniz hk in bound.
      let proof irreflexivity
        := order.strict.irreflexivity (+ d).
      simpl (\neg _) in irreflexivity.
      modus ponens irreflexivity, bound |- falso.
      ex falso quodlibet.
    +
      let proof hk
        : (+ &g) * ((+ Nat.One) + (+ &k'')) = (+ &d)
        := &hk.
      leibniz (multiplication
                  .left
                  .distributivity.over.addition (+ g) (+ Nat.One) (+ k'')) in hk.
      leibniz (multiplication
                  .right
                  .identity (+ g)) in hk.
      leibniz (addition
                  .commutativity
                  (+ g)
                  ((+ g) * (+ k''))) in hk.
      let proof extensivity
        := addition.right.order.extensivity ((+ g) * (+ k'')) (+ g).
      leibniz hk in extensivity.
      simpl ( _ <= _ ) in extensivity.
      match &extensivity with | equal | less end.
      *
        leibniz &equal in bound.
        let proof irreflexivity
          := order.strict.irreflexivity (+ d).
        simpl (\neg _) in irreflexivity.
        modus ponens irreflexivity, bound |- falso.
        ex falso quodlibet.
      *
        let proof circular
          := order.strict.transitivity bound less.
        let proof irreflexivity
          := order.strict.irreflexivity (+ d).
        simpl (\neg _) in irreflexivity.
        modus ponens irreflexivity, circular |- falso.
        ex falso quodlibet.
Qed.

End quotient. (* Nat0.Law.division.nat.quotient *)

End nat. (* Nat0.Law.division.nat *)

Module dividend. (* Nat0.Law.division.dividend *)

(* Nat0.Law.division.dividend.reconstruction *)
Theorem reconstruction
  : \forall (n : Nat0) (d : Nat), ((n /. d) * (+ d)) + (n %. d) = n.
Proof.
  intros n d.
  match n with | | p end; try? [quod idem est].
  ipso (division.nat.dividend.reconstruction p d).
Qed.

End dividend. (* Nat0.Law.division.dividend *)

Module quotient. (* Nat0.Law.division.quotient *)

(* Nat0.Law.division.quotient.boundedness *)
Theorem boundedness : \forall (n : Nat0) (d : Nat), (n /. d) <= n.
Proof.
  intros n d.
  lemma scaled : (&n /. &d) <= (&n /. &d) * (+ &d).
  {
    leibniz (multiplication.commutativity (&n /. &d) (+ &d)) in |- *.
    ipso (multiplication.right.order.extensivity &d (&n /. &d)).
  }
  lemma padded : (&n /. &d) * (+ &d) <= ((&n /. &d) * (+ &d)) + (&n %. &d).
  {
    leibniz (addition.commutativity ((&n /. &d) * (+ &d)) (&n %. &d)) in |- *.
    ipso (addition.right.order.extensivity (&n %. &d) ((&n /. &d) * (+ &d))).
  }
  leibniz (division.dividend.reconstruction &n &d) in &padded.
  simpl ( _ <= _ ) in |- *.
  match &scaled with | same | below end.
  - leibniz &same in |- *.
    simpl ( _ <= _ ) in &padded.
    ipso &padded.
  - match &padded with | same | below' end.
    + leibniz &same in &below.
      disj _, &below.
    + ipso (_ \disj (order.strict.transitivity &below &below')).
Qed.

Module strict. (* Nat0.Law.division.quotient.strict *)

(* A divisor above one takes the quotient strictly below a positive dividend. *)
(* Nat0.Law.division.quotient.strict.boundedness *)
Theorem boundedness
  : \forall (p : Nat) (d : Nat), \neg (d = Nat.One) -> ((+ p) /. d) < + p.
Proof.
  intros p d h.
  lemma beyond : (1 < &d)%n.
  {
    match &d with | One | Successor m end.
    - ex (&h (refl Nat.One)) quodlibet.
    - simpl Nat.LessThan in |- *.
      exists &m.
      quod idem est.
  }
  let proof one := modus aequans (positive.order.embedding Nat.One &d), &beyond.
  lemma shrinks : \forall (n : Nat0), 0 < n -> (n /. &d) < n.
  {
    intros n hn.
    let proof r := division.dividend.reconstruction &n &d.
    match (&n /. &d) with | Zero | Positive q end |- f.
    - ipso &hn.
    - lemma grows : Positive &q < Positive &q * Positive &d.
      {
        let proof m
          := multiplication.left.order.strict.monotonicity &q (Positive Nat.One) (Positive &d) &one.
        leibniz (multiplication.right.identity (Positive &q)) in &m.
        ipso &m.
      }
      lemma padded : Positive &q * Positive &d <= &n.
      {
        leibniz <- &r in |- *.
        leibniz (addition.commutativity (Positive &q * Positive &d) (&n %. &d)) in |- *.
        let proof facto := addition.right.order.extensivity (&n %. &d) (Positive &q * Positive &d).
        ipso facto.
      }
      match &padded with | same | smaller end.
      + leibniz <- &same in |- *.
        ipso &grows.
      + ipso (order.strict.transitivity &grows &smaller).
  }
  lemma positive : 0 < + p.
  {
    simpl LessThan in |- *.
    exists &p.
    quod idem est.
  }
  ipso (&shrinks (+ &p) &positive).
Qed.

End strict. (* Nat0.Law.division.quotient.strict *)

End quotient. (* Nat0.Law.division.quotient *)

Module remainder. (* Nat0.Law.division.remainder *)

(* Nat0.Law.division.remainder.boundedness *)
Theorem boundedness : \forall (n : Nat0) (d : Nat), (n %. d) < + d.
Proof.
  intros n d.
  match n with | | p end.
  - simpl ( _ < _ ) in |- *.
    exists d.
    quod idem est.
  - ipso (division.nat.remainder.boundedness p d).
Qed.

End remainder. (* Nat0.Law.division.remainder *)

(* Nat0.Law.division.specification *)
Theorem specification
  : \forall (n : Nat0) (d : Nat),
      (((n /. d) * (+ d)) + (n %. d) = n)
      \Conjunction (n %. d) < + d.
Proof.
  intros n d.
  divide et impera.
  - ipso (division.dividend.reconstruction n d).
  - ipso (division.remainder.boundedness n d).
Qed.

(* Nat0.Law.division.uniqueness *)
Theorem uniqueness
  : \forall (n : Nat0) (d : Nat) (m : Nat0) (r : Nat0),
      ((m * (+ d)) + r = n \Conjunction r < (+ d)) -> ((n /. d) = m) \Conjunction ((n %. d) = r).
Proof.
  intros n d m r h.
  match h with | e b end.
  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.
  lemma quotient : (n /. d) = m.
  {
    let proof t
      := Ordered.trichotomy (n /. d) m.
    match &t with | below | rest end.
    - simpl ( _ < _ ) in below.
      match below with | k hk end.
      symm in hk.
      leibniz hk in e.
      leibniz (multiplication.right.distributivity.over.addition
                  (+ d) (n /. d) (+ k)) in e.
      leibniz (addition.associativity
                  ((n /. d) * (+ d)) ((+ k) * (+ d)) r) in e.
      symm in recon.
      let proof chain
        := trans e, recon.
      let proof excess
        := addition.left.cancellation chain.
      symm in excess.
      leibniz excess in bound.
      leibniz (addition.commutativity ((+ k) * (+ d)) r) in bound.
      let proof reach
        := multiplication.right.order.extensivity k (+ d).
      let proof grow
        := addition.right.order.extensivity r ((+ k) * (+ d)).
      euclid + d
        <= (+ k) * (+ d)         per reach
        <= r + ((+ k) * (+ d))   per grow
        <  + d                   per bound
        |- loop.
      ex (order.strict.irreflexivity (+ d) loop) quodlibet.
    - match &rest with | equal | above end.
      + ipso &equal.
      + simpl ( _ < _ ) in above.
        match above with | k hk end.
        leibniz (symm hk) in recon.
        leibniz (multiplication.right.distributivity.over.addition
                    (+ d)
                    m
                    (+ k)) in recon.
        leibniz (addition.associativity
                    (m * (+ d))
                    ((+ k) * (+ d))
                    (n %. d)) in recon.
        let proof chain
          := trans recon, (symm e).
        let proof excess
          := addition.left.cancellation chain.
        leibniz (symm excess) in b.
        leibniz (addition.commutativity
                    ((+ k) * (+ d))
                    (n %. d)) in b.
        let proof reach
          := multiplication.right.order.extensivity k (+ d).
        let proof grow
          := addition.right.order.extensivity
                (n %. d)
                ((+ k) * (+ d)).
        euclid + d
          <= (+ k) * (+ d)                per reach
          <= (n %. d) + ((+ k) * (+ d))   per grow
          <  + d                          per b
          |- loop.
        ex (order.strict.irreflexivity (+ d) loop) quodlibet.
  }
  divide et impera.
  -
    ipso quotient.
  -
    leibniz quotient in recon.
    let proof chain := trans recon, (symm e).
    ipso (addition.left.cancellation chain).
Qed.

(* Nat0.Law.division.invariance *)
Theorem invariance
  : \forall (n : Nat0) (d : Nat) (k : Nat),
      (((+ k) * n) /. (k * d)%n) = n /. d.
Proof.
  intros n d k.

  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.

  lemma witness
  : (((n /. d) * (+ (k * d)%n)) + ((+ k) * (n %. d)) = (+ k) * n)
  \Conjunction ((+ k) * (n %. d)) < (+ (k * d)%n).
  {
    divide et impera.
    -
      lemma facto
      : ((n /. d) * ((+ k) * (+ d))) + ((+ k) * (n %. d)) = (+ k) * n.
      {
        leibniz (multiplication.commutativity (n /. d) ((+ k) * (+ d))) in |- *.
        leibniz (multiplication.associativity (+ k) (+ d) (n /. d))     in |- *.
        leibniz (multiplication.commutativity (+ d) (n /. d))           in |- *.
        let proof dist
          := symm
                (multiplication.left.distributivity.over.addition
                    (+ k)
                    ((n /. d) * (+ d))
                    (n %. d)).
        leibniz dist, recon  in |- *.
        quod idem est.
      }
      ipso facto.
    -
      lemma facto
      : ((+ &k) * (&n %. &d)) < (+ &k) * (+ &d).
      {
        let proof facto := multiplication.left.order.strict.monotonicity
          k
          (n %. d)
          (+ d)
          bound.
        ipso facto.
      }
      ipso facto.
  }

  match (division.uniqueness
          ((+ k) * n)
          (k * d)%n
          (n /. d)
          ((+ k) * (n %. d))
          witness)
  with | facto _ end.
  ipso facto.
Qed.

(* Nat0.Law.division.exactness *)
Theorem exactness
  : \forall (n : Nat0) (d : Nat), Divides (+ d) n -> (n /. d) * (+ d) = n.
Proof.
  intros n d h.
  simpl Divides in h.
  match h with | k hk end.

  lemma witness
  : ((k * (+ d)) + 0 = n) \Conjunction 0 < (+ d).
  {
    divide et impera.
    - leibniz (addition.right.identity (k * (+ d))) in |- *.
      leibniz (multiplication.commutativity k (+ d)) in |- *.
      ipso hk.
    - simpl ( _ < _ ) in |- *.
      exists d.
      quod idem est.
  }

  match (division.uniqueness n d k 0 witness) with | quotient _ end.
  leibniz quotient in |- *.
  leibniz (multiplication.commutativity k (+ d)) in |- *.
  ipso hk.
Qed.

(* Nat0.Law.division.iteration *)
Theorem iteration
  : \forall (n : Nat0) (a : Nat) (b : Nat),
      ((n /. a) /. b) = (n /. (a * b)%n).
Proof.
  intros n a b.
  match (division.specification &n &a) with | e1 bound1 end.
  match (division.specification (&n /. &a) &b) with | e2 bound2 end.
  lemma product : (+ (&b * &a)%n) = (+ &b) * (+ &a).
  {
    quod idem est.
  }
  lemma reconstruction
    : (((&n /. &a) /. &b) * (+ (&a * &b)%n))
      + ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a))
      = &n.
  {
    leibniz (Nat.Law.multiplication.commutativity &a &b), &product in |- *.
    leibniz <- (multiplication.associativity ((&n /. &a) /. &b) (+ &b) (+ &a)) in |- *.
    leibniz <- (addition.associativity
      ((((&n /. &a) /. &b) * (+ &b)) * (+ &a))
      (((&n /. &a) %. &b) * (+ &a))
      (&n %. &a)) in |- *.
    leibniz <- (multiplication.right.distributivity.over.addition
      (+ &a) (((&n /. &a) /. &b) * (+ &b)) ((&n /. &a) %. &b)) in |- *.
    leibniz &e2 in |- *.
    ipso &e1.
  }
  lemma bound
    : ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a)) < (+ (&a * &b)%n).
  {
    simpl ( _ < _ ) in &bound2.
    match &bound2 with | k ek end.
    lemma small : (&n %. &a) < (+ &k) * (+ &a).
    {
      let proof extension := multiplication.right.order.extensivity &k (+ &a).
      simpl ( _ <= _ ) in &extension.
      match &extension with | same | larger end.
      -
        leibniz <- &same in |- *.
        ipso &bound1.
      -
        ipso (order.strict.transitivity &bound1 &larger).
    }
    leibniz (Nat.Law.multiplication.commutativity &a &b), &product in |- *.
    leibniz <- &ek in |- *.
    leibniz (multiplication.right.distributivity.over.addition
      (+ &a) ((&n /. &a) %. &b) (+ &k)) in |- *.
    let proof facto := addition.order.strict.monotonicity
      (((&n /. &a) %. &b) * (+ &a)) (&n %. &a) ((+ &k) * (+ &a)) &small.
    ipso facto.
  }
  match (division.uniqueness &n (&a * &b)%n ((&n /. &a) /. &b)
      ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a))
      (&reconstruction \conj &bound))
    with | quotient _ end.
  ipso &quotient.
Qed.

(* [m * d] fits in [n] exactly when [m] is at most the quotient [n /. d]. *)
(* Nat0.Law.division.characterization *)
Theorem characterization
  : \forall (m : Nat0) (n : Nat0) (d : Nat), m * (+ d) <= n \Biconditional m <= n /. d.
Proof.
  intros m n d.
  match (division.specification &n &d) with | e below end.
  let q := n /. d in &e |- *.
  let r := n %. d in &e, &below.
  lemma raised : \forall (a : Nat0) (b : Nat0), a <= b -> a * (+ d) <= b * (+ d).
  {
    intros a b h.
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso ((Identity.reflexivity (&b * (+ &d))) \disj _).
    - leibniz (multiplication.commutativity &a (+ &d)), (multiplication.commutativity &b (+ &d))
        in |- *.
      ipso (_ \disj (multiplication.left.order.strict.monotonicity &d &a &b &smaller)).
  }
  lemma lowered : \forall (a : Nat0) (b : Nat0), a * (+ d) < b * (+ d) -> a < b.
  {
    intros a b h.
    match (Ordered.trichotomy &a &b) with | smaller | rest end.
    - ipso &smaller.
    - lemma reversed : b * (+ d) <= a * (+ d).
      {
        match &rest with | same | greater end.
        - ipso (&raised &b &a ((symm &same) \disj _)).
        - ipso (&raised &b &a (_ \disj &greater)).
      }
      ex (order.strict.irreflexivity (&a * (+ &d))
            (Closure.Reflexive.Law.right.absorption &h &reversed)) quodlibet.
  }
  divide et impera.
  - intro h.
    leibniz <- &e in &h.
    lemma next : &q * (+ d) + &r < (&q + (+ Nat.One)) * (+ d).
    {
      match (multiplication.distributivity.over.addition (+ &d) &q (+ Nat.One))
        with | _ distributed end.
      leibniz &distributed, (multiplication.left.identity (+ &d)) in |- *.
      ipso (addition.order.strict.monotonicity (&q * (+ &d)) &r (+ &d) &below).
    }
    let proof f := Closure.Reflexive.Law.left.absorption &h &next.
    let proof g := &lowered &m (&q + (+ Nat.One)) &f.
    match (Ordered.trichotomy &m &q) with | smaller | rest end.
    + disj _, &smaller.
    + match &rest with | same | greater end.
      * disj &same, _.
      * let proof s := order.succession &q &m &greater.
        ex (order.strict.irreflexivity &m (Closure.Reflexive.Law.right.absorption &g &s))
          quodlibet.
  - intro h.
    leibniz <- &e in |- *.
    lemma whole : &q * (+ d) <= &q * (+ d) + &r.
    {
      leibniz (addition.commutativity (&q * (+ &d)) &r) in |- *.
      ipso (addition.right.order.extensivity &r (&q * (+ &d))).
    }
    euclid &m * (+ &d)
      <= &q * (+ &d)        per &raised &m &q &h
      <= &q * (+ &d) + &r   per &whole.
Qed.

(* Adding the divisor adds one to the quotient: [((n /. d) + 1) * d] plus
 * the old remainder is [n + d], and [division.uniqueness] takes it from there.
 *)
(* Nat0.Law.division.translation *)
Theorem translation
  : \forall (n : Nat0) (d : Nat), (n + (+ d)) /. d = (n /. d) + (+ Nat.One).
Proof.
  intros n d.
  match (division.specification &n &d) with | e lt end.
  lemma sum : (((n /. d) + (+ Nat.One)) * (+ d)) + (n %. d) = n + (+ d).
  {
    match (multiplication.distributivity.over.addition (+ &d) (&n /. &d) (+ Nat.One))
      with | _ right end.
    leibniz &right in |- *.
    leibniz (multiplication.left.identity (+ &d)) in |- *.
    euclid ((&n /. &d) * (+ &d) + (+ &d)) + (&n %. &d)
      = (&n /. &d) * (+ &d) + ((+ &d) + (&n %. &d))
          per addition.associativity ((&n /. &d) * (+ &d)) (+ &d) (&n %. &d)
      = (&n /. &d) * (+ &d) + ((&n %. &d) + (+ &d))
          per addition.commutativity (+ &d) (&n %. &d)
      = ((&n /. &d) * (+ &d) + (&n %. &d)) + (+ &d)
          per addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ &d)
      = &n + (+ &d)   per &e.
  }
  match (division.uniqueness (&n + (+ &d)) &d ((&n /. &d) + (+ Nat.One)) (&n %. &d)
          (&sum \conj &lt))
    with | quotient _ end.
  ipso &quotient.
Qed.

Module succession. (* Nat0.Law.division.succession *)

(* Below the divisor, one more is one more remainder. *)
(* Nat0.Law.division.succession.interior *)
Theorem interior
  : \forall (n : Nat0) (d : Nat),
      (n %. d) + (+ Nat.One) < + d
      -> ((n + (+ Nat.One)) /. d = n /. d) \Conjunction ((n + (+ Nat.One)) %. d = (n %. d) + (+ Nat.One)).
Proof.
  intros n d h.
  match (division.specification &n &d) with | e _ end.
  lemma sum : ((n /. d) * (+ d)) + ((n %. d) + (+ Nat.One)) = n + (+ Nat.One).
  {
    leibniz <- (addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ Nat.One)), &e in |- *.
    quod idem est.
  }
  let proof facto := division.uniqueness (&n + (+ Nat.One)) &d (&n /. &d) ((&n %. &d) + (+ Nat.One))
    (&sum \conj &h).
  ipso facto.
Qed.

(* Reaching the divisor carries one into the quotient and leaves no
 * remainder.
 *)
(* Nat0.Law.division.succession.carry *)
Theorem carry
  : \forall (n : Nat0) (d : Nat),
      (n %. d) + (+ Nat.One) = + d
      -> ((n + (+ Nat.One)) /. d = (n /. d) + (+ Nat.One)) \Conjunction ((n + (+ Nat.One)) %. d = 0).
Proof.
  intros n d h.
  match (division.specification &n &d) with | e _ end.
  lemma sum : (((n /. d) + (+ Nat.One)) * (+ d)) + 0 = n + (+ Nat.One).
  {
    leibniz (addition.right.identity (((&n /. &d) + (+ Nat.One)) * (+ &d))) in |- *.
    match (multiplication.distributivity.over.addition (+ &d) (&n /. &d) (+ Nat.One))
      with | _ distributed end.
    leibniz &distributed in |- *.
    leibniz (multiplication.left.identity (+ &d)) in |- *.
    lemma stepped : ((n /. d) * (+ d)) + ((n %. d) + (+ Nat.One)) = n + (+ Nat.One).
    {
      leibniz <- (addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ Nat.One)), &e in |- *.
      quod idem est.
    }
    leibniz &h in &stepped.
    ipso &stepped.
  }
  lemma positive : 0 < + d.
  {
    simpl LessThan in |- *.
    exists &d.
    quod idem est.
  }
  let proof facto := division.uniqueness (&n + (+ Nat.One)) &d ((&n /. &d) + (+ Nat.One)) 0
    (&sum \conj &positive).
  ipso facto.
Qed.

End succession. (* Nat0.Law.division.succession *)

End division. (* Nat0.Law.division *)

End Law2. (* Nat0.Law *)
Import Law2.

Module divide. (* Nat0.divide *)

Module nat. (* Nat0.divide.nat *)

(* [\forall (d : Nat) (g : Nat), Divides (+ g) (+ d) -> Nat] *)
(* Nat0.divide.nat.exact *)
Definition exact :=
  fun (d : Nat) (g : Nat) (h : Divides (+ g) (+ d)) .
    match (+ d) /. g as q
    with (* the Zero branch is never reachable *)
    | 0    => fun (n : \neg (0 = 0)) . match n (refl 0) return Nat with end
    | + q' => fun (_ : \neg ((+ q') = 0)) . q'
    end (division.nat.quotient.positivity d g h).

End nat. (* Nat0.divide.nat *)

End divide. (* Nat0.divide *)

Module Law3. (* Nat0.Law *)

Module divide. (* Nat0.Law.divide *)

Module nat. (* Nat0.Law.divide.nat *)


Module exact. (* Nat0.Law.divide.nat.exact *)

(* Nat0.Law.divide.nat.exact.specification *)
Theorem specification
  : \forall (d : Nat) (g : Nat) (h : Divides (+ g) (+ d)),
      (+ (divide.nat.exact d g h)) = (+ d) /. g.
Proof.
  intros d g h.
  simpl divide.nat.exact in |- *.
  let n
    := division.nat.quotient.positivity d g h in |- *.
  let proof n
    := &n.
  extro &n.
  match ((+ d) /. g) with | | q' end.
  - intro n.
    modus ponens n, (refl 0) |- f.
    ex f quodlibet.
  - intro n.
    quod idem est.
Qed.

(* Nat0.Law.divide.nat.exact.congruence *)
Theorem congruence
  : \forall (d1 : Nat) (g1 : Nat) (h1 : Divides (+ g1) (+ d1))
      (d2 : Nat) (g2 : Nat) (h2 : Divides (+ g2) (+ d2)),
      (+ d1) /. g1 = (+ d2) /. g2
      -> divide.nat.exact d1 g1 h1 = divide.nat.exact d2 g2 h2.
Proof.
  intros d1 g1 h1 d2 g2 h2 e.
  let proof s1 := divide.nat.exact.specification d1 g1 h1.
  let proof s2 := divide.nat.exact.specification d2 g2 h2.
  leibniz e in s1.
  symm in s2.
  let proof full := trans s1, s2.
  ipso (positive.injectivity full).
Qed.

End exact. (* Nat0.Law.divide.nat.exact *)

End nat. (* Nat0.Law.divide.nat *)

End divide. (* Nat0.Law.divide *)

Module modulo. (* Nat0.Law.modulo *)

(* Nat0.Law.modulo.homogeneity *)
Theorem homogeneity
  : \forall (n : Nat0) (d : Nat) (k : Nat),
      (((+ k) * n) %. (k * d)%n) = (+ k) * (n %. d).
Proof.
  intros n d k.

  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.

  lemma witness
  : (((n /. d) * (+ (k * d)%n)) + ((+ k) * (n %. d)) = (+ k) * n)
  \Conjunction ((+ k) * (n %. d)) < (+ (k * d)%n).
  {
    divide et impera.
    - lemma facto
      : ((&n /. &d) * ((+ &k) * (+ &d))) + ((+ &k) * (&n %. &d)) = (+ &k) * &n.
      {
        leibniz (multiplication.commutativity (n /. d) ((+ k) * (+ d))) in |- *.
        leibniz (multiplication.associativity (+ k) (+ d) (n /. d))     in |- *.
        leibniz (multiplication.commutativity (+ d) (n /. d))           in |- *.
        let proof dist := symm (multiplication
                                  .left
                                  .distributivity.over.addition
                                    (+ k)
                                    ((n /. d) * (+ d))
                                    (n %. d)).
        leibniz dist  in |- *.
        leibniz recon in |- *.
        quod idem est.
      }
      ipso facto.
    - lemma facto
      : ((+ &k) * (&n %. &d)) < (+ &k) * (+ &d).
      {
        let proof facto := multiplication.left.order.strict.monotonicity k (n %. d) (+ d) bound.
        ipso facto.
      }
      ipso facto.
  }

  match (division.uniqueness
          ((+ k) * n)
          (k * d)%n
          (n /. d)
          ((+ k) * (n %. d))
          witness)
  with | _ facto end.
  ipso facto.
Qed.

(* Nat0.Law.modulo.identity *)
Theorem identity : \forall (n : Nat0) (d : Nat), n < + d -> n %. d = n.
Proof.
  intros n d h.
  lemma witness : (0 * (+ &d)) + &n = &n \Conjunction &n < + &d.
  {
    divide et impera; try? [quod idem est].
    ipso &h.
  }
  match (division.uniqueness &n &d 0 &n &witness) with | _ facto end.
  ipso facto.
Qed.

Module sum. (* Nat0.Law.modulo.sum *)

Module left. (* Nat0.Law.modulo.sum.left *)

(* Nat0.Law.modulo.sum.left.absorption *)
Theorem absorption
  : \forall (a : Nat0) (b : Nat0) (d : Nat), ((a %. d) + b) %. d = (a + b) %. d.
Proof.
  intros a b d.
  lemma witness
    : ((&a /. &d + (&a %. &d + &b) /. &d) * (+ &d)) + (&a %. &d + &b) %. &d = &a + &b
      \Conjunction (&a %. &d + &b) %. &d < + &d.
  {
    divide et impera.
    - euclid ((&a /. &d + (&a %. &d + &b) /. &d) * (+ &d)) + (&a %. &d + &b) %. &d
        = (&a /. &d) * (+ &d) + ((&a %. &d + &b) /. &d) * (+ &d) + (&a %. &d + &b) %. &d
            per multiplication.right.distributivity.over.addition
                  (+ &d) (&a /. &d) ((&a %. &d + &b) /. &d)
        = (&a /. &d) * (+ &d) + (((&a %. &d + &b) /. &d) * (+ &d) + (&a %. &d + &b) %. &d)
            per addition.associativity
                  ((&a /. &d) * (+ &d)) (((&a %. &d + &b) /. &d) * (+ &d)) ((&a %. &d + &b) %. &d)
        = (&a /. &d) * (+ &d) + (&a %. &d + &b)
            per division.dividend.reconstruction (&a %. &d + &b) &d
        = ((&a /. &d) * (+ &d) + &a %. &d) + &b
            per addition.associativity ((&a /. &d) * (+ &d)) (&a %. &d) &b
        = &a + &b   per division.dividend.reconstruction &a &d.
    - ipso (division.remainder.boundedness (&a %. &d + &b) &d).
  }
  match (division.uniqueness
          (&a + &b) &d (&a /. &d + (&a %. &d + &b) /. &d) ((&a %. &d + &b) %. &d)
          &witness)
  with | _ facto end.
  ipso &facto.
Qed.

End left. (* Nat0.Law.modulo.sum.left *)

Module right. (* Nat0.Law.modulo.sum.right *)

(* Nat0.Law.modulo.sum.right.absorption *)
Theorem absorption
  : \forall (a : Nat0) (b : Nat0) (d : Nat), (a + (b %. d)) %. d = (a + b) %. d.
Proof.
  intros a b d.
  euclid (&a + (&b %. &d)) %. &d
    = ((&b %. &d) + &a) %. &d   per addition.commutativity &a (&b %. &d)
    = (&b + &a) %. &d           per modulo.sum.left.absorption &b &a &d
    = (&a + &b) %. &d           per addition.commutativity &b &a.
Qed.

(* Nat0.Law.modulo.sum.right.invariance *)
Theorem invariance
  : \forall (a : Nat0) (b : Nat0) (d : Nat), b %. d = 0 -> (a + b) %. d = a %. d.
Proof.
  intros a b d h.
  leibniz <- (modulo.sum.right.absorption &a &b &d), &h in |- *.
  leibniz (addition.right.identity &a) in |- *.
  quod idem est.
Qed.

End right. (* Nat0.Law.modulo.sum.right *)

End sum. (* Nat0.Law.modulo.sum *)

Module product. (* Nat0.Law.modulo.product *)

Module left. (* Nat0.Law.modulo.product.left *)

(* Nat0.Law.modulo.product.left.absorption *)
Theorem absorption
  : \forall (a : Nat0) (b : Nat0) (d : Nat), ((a %. d) * b) %. d = (a * b) %. d.
Proof.
  intros a b d.
  lemma witness
    : ((&a /. &d * &b + (&a %. &d * &b) /. &d) * (+ &d)) + (&a %. &d * &b) %. &d = &a * &b
      \Conjunction (&a %. &d * &b) %. &d < + &d.
  {
    divide et impera.
    - euclid ((&a /. &d * &b + (&a %. &d * &b) /. &d) * (+ &d)) + (&a %. &d * &b) %. &d
        = (&a /. &d * &b) * (+ &d) + ((&a %. &d * &b) /. &d) * (+ &d) + (&a %. &d * &b) %. &d
            per multiplication.right.distributivity.over.addition
                  (+ &d) (&a /. &d * &b) ((&a %. &d * &b) /. &d)
        = (&a /. &d * &b) * (+ &d) + (((&a %. &d * &b) /. &d) * (+ &d) + (&a %. &d * &b) %. &d)
            per addition.associativity
                  ((&a /. &d * &b) * (+ &d)) (((&a %. &d * &b) /. &d) * (+ &d))
                  ((&a %. &d * &b) %. &d)
        = (&a /. &d * &b) * (+ &d) + (&a %. &d) * &b
            per division.dividend.reconstruction (&a %. &d * &b) &d
        = (&a /. &d) * (&b * (+ &d)) + (&a %. &d) * &b
            per multiplication.associativity (&a /. &d) &b (+ &d)
        = (&a /. &d) * ((+ &d) * &b) + (&a %. &d) * &b   per multiplication.commutativity &b (+ &d)
        = ((&a /. &d) * (+ &d)) * &b + (&a %. &d) * &b
            per multiplication.associativity (&a /. &d) (+ &d) &b
        = ((&a /. &d) * (+ &d) + (&a %. &d)) * &b
            per multiplication.right.distributivity.over.addition
                  &b ((&a /. &d) * (+ &d)) (&a %. &d)
        = &a * &b                                        per division.dividend.reconstruction &a &d.
    - ipso (division.remainder.boundedness (&a %. &d * &b) &d).
  }
  match (division.uniqueness
          (&a * &b) &d (&a /. &d * &b + (&a %. &d * &b) /. &d) ((&a %. &d * &b) %. &d)
          &witness)
  with | _ facto end.
  ipso &facto.
Qed.

End left. (* Nat0.Law.modulo.product.left *)

Module right. (* Nat0.Law.modulo.product.right *)

(* Nat0.Law.modulo.product.right.absorption *)
Theorem absorption
  : \forall (a : Nat0) (b : Nat0) (d : Nat), (a * (b %. d)) %. d = (a * b) %. d.
Proof.
  intros a b d.
  euclid (&a * (&b %. &d)) %. &d
    = ((&b %. &d) * &a) %. &d   per multiplication.commutativity &a (&b %. &d)
    = (&b * &a) %. &d           per modulo.product.left.absorption &b &a &d
    = (&a * &b) %. &d           per multiplication.commutativity &b &a.
Qed.

End right. (* Nat0.Law.modulo.product.right *)

End product. (* Nat0.Law.modulo.product *)

(* [n] is a multiple of [d * k] plus [n %. (d * k)], and the multiple is
 * also one of [d], so it leaves the remainder by [d] as it was.
 *)
(* Nat0.Law.modulo.nesting *)
Theorem nesting
  : \forall (n : Nat0) (d : Nat) (k : Nat), (n %. (d * k)%n) %. d = n %. d.
Proof.
  intros n d k.
  match (division.specification &n (&d * &k)%n) with | e _ end.
  lemma self : (+ d) %. d = 0.
  {
    lemma positive : 0 < + d.
    {
      simpl LessThan in |- *.
      exists &d.
      quod idem est.
    }
    lemma sum : ((+ Nat.One) * (+ d)) + 0 = + d.
    {
      leibniz
        (addition.right.identity ((+ Nat.One) * (+ &d))), (multiplication.left.identity (+ &d))
        in |- *.
      quod idem est.
    }
    match (division.uniqueness (+ &d) &d (+ Nat.One) 0 (&sum \conj &positive))
      with | _ remainder end.
    ipso &remainder.
  }
  lemma multiple : ((n /. (d * k)%n) * (+ (d * k)%n)) %. d = 0.
  {
    lemma reordered
      : (n /. (d * k)%n) * ((+ d) * (+ k)) = (+ d) * ((n /. (d * k)%n) * (+ k)).
    {
      euclid (&n /. (&d * &k)%n) * ((+ &d) * (+ &k))
        = ((&n /. (&d * &k)%n) * (+ &d)) * (+ &k)
            per multiplication.associativity (&n /. (&d * &k)%n) (+ &d) (+ &k)
        = ((+ &d) * (&n /. (&d * &k)%n)) * (+ &k)
            per multiplication.commutativity (&n /. (&d * &k)%n) (+ &d)
        = (+ &d) * ((&n /. (&d * &k)%n) * (+ &k))
            per multiplication.associativity (+ &d) (&n /. (&d * &k)%n) (+ &k).
    }
    lemma facto : ((n /. (d * k)%n) * ((+ d) * (+ k))) %. d = 0.
    {
      leibniz &reordered in |- *.
      leibniz <- (modulo.product.left.absorption (+ &d) ((&n /. (&d * &k)%n) * (+ &k)) &d) in |- *.
      leibniz &self in |- *.
      match (multiplication.annihilativity ((&n /. (&d * &k)%n) * (+ &k))) with | left _ end.
      leibniz &left in |- *.
      quod idem est.
    }
    ipso &facto.
  }
  lemma facto
    : (((n /. (d * k)%n) * (+ (d * k)%n)) + (n %. (d * k)%n)) %. d = (n %. (d * k)%n) %. d.
  {
    leibniz
      (addition.commutativity ((&n /. (&d * &k)%n) * (+ (&d * &k)%n)) (&n %. (&d * &k)%n))
      in |- *.
    let proof facto := modulo.sum.right.invariance (&n %. (&d * &k)%n)
      ((&n /. (&d * &k)%n) * (+ (&d * &k)%n)) &d &multiple.
    ipso facto.
  }
  leibniz &e in &facto.
  ipso &facto.
Qed.

End modulo. (* Nat0.Law.modulo *)

Module divisibility. (* Nat0.Law.divisibility *)

(* Nat0.Law.divisibility.reflexivity *)
Theorem reflexivity : \forall (n : Nat0), Divides n n.
Proof.
  intros n.
  simpl Divides in |- *.
  exists (+ Nat.One).
  ipso (multiplication.right.identity n).
Qed.

(* Nat0.Law.divisibility.transitivity *)
Theorem transitivity
  : \forall {l : Nat0} {m : Nat0} {n : Nat0},
      Divides l m -> Divides m n -> Divides l n.
Proof.
  intros l m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Divides in |- *.
  exists (k1 * k2).
  leibniz <- (multiplication.associativity l k1 k2) in |- *.
  leibniz -> e1 in |- *.
  ipso e2.
Qed.

(* Nat0.Law.divisibility.antisymmetry *)
Theorem antisymmetry
  : \forall {m : Nat0} {n : Nat0}, Divides m n -> Divides n m -> m = n.
Proof.
  intros m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k e1 end.
  match h2 with | j e2 end.
  match m with | | p end.
  - simpl in e1.
    ipso e1.
  - let proof e1' := symm e1.
    leibniz e1' in e2.
    match &k with | | k' end; try? [quod est absurdum].
    match &j with | | j' end; try? [quod est absurdum].
    simpl in e2.

    let proof e3
      := positive.injectivity e2.
    leibniz (Nat.Law.multiplication.associativity p k' j') in e3.

    let proof c
      := Nat.Law.multiplication.commutativity Nat.One p.
    simpl in c.

    let proof e4
      := trans e3, c.

    let proof e5
      := Nat.Law.multiplication.left.cancellation e4.

    let proof f
      := Nat.Law.multiplication.identity.factorization e5.
    match &f with | ek ej end.

    leibniz ek in e1.
    leibniz (multiplication.right.identity (+ p)) in e1.

    ipso e1.
Qed.

(* Nat0.Law.divisibility.bottom *)
Theorem bottom : \forall (n : Nat0), Divides (+ Nat.One) n.
Proof.
  intros n.
  simpl Divides in |- *.
  exists n.
  ipso (multiplication.left.identity n).
Qed.

(* Nat0.Law.divisibility.top *)
Theorem top : \forall (n : Nat0), Divides n 0.
Proof.
  intros n.
  simpl Divides in |- *.
  exists 0.
  leibniz (multiplication.commutativity n 0) in |- *.
  quod idem est.
Qed.

Module addition. (* Nat0.Law.divisibility.addition *)

(* Nat0.Law.divisibility.addition.closure *)
Theorem closure
  : \forall {d : Nat0} {m : Nat0} {n : Nat0},
      Divides d m -> Divides d n -> Divides d (m + n).
Proof.
  intros d m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Divides in |- *.
  exists (k1 + k2).
  leibniz (multiplication.left.distributivity.over.addition d k1 k2) in |- *.
  leibniz e1 in |- *.
  leibniz e2 in |- *.
  quod idem est.
Qed.

(* The quotients are what the subtraction happens on, so the witness is
 * [k2 - k1] and the work is showing that [k1] is not the larger.
 *)
(* Nat0.Law.divisibility.addition.cancellation *)
Theorem cancellation
  : \forall {d : Nat0} {m : Nat0} {n : Nat0},
      Divides d m -> Divides d (m + n) -> Divides d n.
Proof.
  intros d m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  match &d with | | c end.
  - match (multiplication.annihilativity k1) with | z1 z2 end.
    leibniz z1 in e1.
    match (multiplication.annihilativity k2) with | w1 w2 end.
    leibniz w1 in e2.
    leibniz <- e1 in e2.
    leibniz (addition.left.identity n) in e2.
    leibniz <- e2 in |- *.
    ipso (divisibility.top 0).
  - match (Closure.Reflexive.Law.totality k1 k2) with | le | ge end.
    + simpl Divides in |- *.
      exists (sub.saturating k2 k1).
      let proof s
        := subtraction.saturating.specification &le.
      let proof dist
        := multiplication
            .left
            .distributivity.over.addition
                (+ c) k1 (sub.saturating k2 k1).
      leibniz s, e1, e2 in dist.
      symm in dist.
      ipso (addition.left.cancellation dist).
    + simpl Closure.Reflexive in ge.
      match &ge with | eq | lt end.
      * leibniz &eq in e2.
        leibniz &e1 in e2.
        let proof e3
          := trans (addition.right.identity m), e2.
        let proof e4
          := addition.left.cancellation e3.
        leibniz <- e4 in |- *.
        ipso (divisibility.top (+ c)).
      * let proof mono
          := multiplication
              .left
              .order.strict.monotonicity c k2 k1 &lt.
        leibniz e1, e2 in mono.
        simpl ( _ < _ ) in mono.
        match mono with | j ej end.
        leibniz (addition.associativity m n (+ j)) in ej.
        let proof e3
          := trans ej, (symm (addition.right.identity m)).
        let proof e4
          := addition.left.cancellation e3.
        let proof pos
          := addition.right.order.positivity n j.
        leibniz e4 in pos.
        let proof facto := Falsum.Law.elimination
          (Divides (+ c) n)
          (order.strict.irreflexivity 0 pos).
        ipso facto.
Qed.

End addition. (* Nat0.Law.divisibility.addition *)

Module multiplication. (* Nat0.Law.divisibility.multiplication *)

(* Nat0.Law.divisibility.multiplication.closure *)
Theorem closure
  : \forall (d : Nat0) (m : Nat0) (n : Nat0),
      Divides d m -> Divides d (m * n).
Proof.
  intros d m n h.
  simpl Divides in h.
  match h with | k e end.
  simpl Divides in |- *.
  exists (k * n).
  leibniz <- (multiplication.associativity d k n) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

(* The witness of the product is the product of the two witnesses. *)
(* Nat0.Law.divisibility.multiplication.monotonicity *)
Local Lemma monotonicity
  : \forall {x : Nat0} {y : Nat0} {u : Nat0} {v : Nat0},
      Divides x y -> Divides u v -> Divides (x * u) (y * v).
Proof.
  intros x y u v h1 h2.
  simpl Divides in &h1, &h2 |- *.
  match &h1 with | k e1 end.
  match &h2 with | j e2 end.
  exists (&k * &j).
  leibniz <- &e1, <- &e2 in |- *.
  euclid (&x * &u) * (&k * &j)
    = &x * (&u * (&k * &j))   per multiplication.associativity &x &u (&k * &j)
    = &x * ((&u * &k) * &j)   per multiplication.associativity &u &k &j
    = &x * ((&k * &u) * &j)   per multiplication.commutativity &u &k
    = &x * (&k * (&u * &j))   per multiplication.associativity &k &u &j
    = (&x * &k) * (&u * &j)   per multiplication.associativity &x &k (&u * &j).
Qed.

(* A positive factor shared by both sides cancels, as it does from an equation. *)
(* Nat0.Law.divisibility.multiplication.cancellation *)
Local Lemma cancellation
  : \forall (k : Nat) {x : Nat0} {y : Nat0}, Divides ((+ k) * x) ((+ k) * y) -> Divides x y.
Proof.
  intros k x y h.
  simpl Divides in &h |- *.
  match &h with | w e end.
  exists &w.
  leibniz (multiplication.associativity (+ &k) &x &w) in &e.
  match (&x * &w) with | | q end; match &y with | | r end; simpl in &e;
    try? [quod idem est | quod est absurdum].
  let proof qr := Nat.Law.multiplication.left.cancellation (positive.injectivity &e).
  leibniz &qr in |- *.
  quod idem est.
Qed.

End multiplication. (* Nat0.Law.divisibility.multiplication *)

(* Nat0.Law.divisibility.remainder *)
Theorem remainder
  : \forall (n : Nat0) (d : Nat), Divides (+ d) n \Biconditional n %. d = 0.
Proof.
  intros n d.
  divide et impera.
  - intro h.
    lemma sum : &n + (&n %. &d) = &n + 0.
    {
      leibniz (addition.right.identity &n) in |- *.
      let proof r := division.dividend.reconstruction &n &d.
      leibniz (division.exactness &n &d &h) in &r.
      ipso &r.
    }
    ipso (addition.left.cancellation &sum).
  - intro e.
    simpl Divides in |- *.
    exists (n /. d).
    let proof r := division.dividend.reconstruction n d.
    leibniz e in r.
    leibniz (addition.right.identity ((n /. d) * (+ d))) in r.
    leibniz (multiplication.commutativity (+ d) (n /. d)) in |- *.
    ipso r.
Qed.

(* Nat0.Law.divisibility.reflection *)
Theorem reflection
  : \forall (d : Nat0) (n : Nat0), divides d n = true \Biconditional Divides d n.
Proof.
  intros d n.
  match d with | | p end; simpl divides in |- *.
  - divide et impera.
    + intro e.
      let proof law6 := Setoid.Decidable.reflection n 0.
      modus aequans &law6, e |- z.
      simpl Divides in |- *.
      exists 0.
      leibniz z in |- *.
      quod idem est.
    + intro h.
      simpl Divides in h.
      match h with | k hk end.
      simpl in hk.
      match (Setoid.Decidable.reflection n 0) with | _ back end.
      ipso (back (Identity.symmetry hk)).
  - let proof facto := Biconditional.Law.transitivity
      (Setoid.Decidable.reflection (n %. p) 0)
      (Biconditional.Law.symmetry (divisibility.remainder n p)).
    ipso facto.
Qed.


(* Nat0.Law.divisibility.bound *)
Theorem bound
  : \forall (d : Nat0) (n : Nat), Divides d (+ n) -> d <= + n.
Proof.
  intros d n h.
  simpl Divides in h.
  match h with | k e end.
  match k with | | k' end.
  - match d with | | p end; ex e quodlibet.
  - leibniz <- e in |- *.
    leibniz (multiplication.commutativity d (+ k')) in |- *.
    ipso (multiplication.right.order.extensivity k' d).
Qed.

End divisibility. (* Nat0.Law.divisibility *)


Module gcd. (* Nat0.Law.gcd *)

(* Nat0.Law.gcd.zero *)
Theorem zero : \forall (a : Nat0), gcd a 0 = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* The two sides of [recurrence] run on different fuels, so it rests on
 * [sufficiency]: any fuel at least [b] gives the same answer.
 *)
Module fuel. (* Nat0.Law.gcd.fuel *)

(* Nat0.Law.gcd.fuel.zero *)
Lemma zero : \forall (f : Nat) (a : Nat0), Euclid.with'.fuel f a 0 = a.
Proof.
  intros f a.
  match f with | | f' end; quod idem est.
Qed.

(* Fuel [One] is only ever reached with nothing left to divide. *)
(* Nat0.Law.gcd.fuel.exhaustion *)
Lemma exhaustion
  : \forall (x : Nat0) (q : Nat), x < + q -> + q <= + Nat.One -> x = 0.
Proof.
  intros x q hx hq.
  lemma below : x < + Nat.One.
  {
    simpl LessThanOrEqualTo in &hq.
    match &hq with | e | l end.
    - leibniz <- &e in |- *.
      ipso &hx.
    - ipso (order.strict.transitivity &hx &l).
  }
  let proof d := modus aequans (order.discreteness &x 0), &below.
  simpl LessThanOrEqualTo in &d.
  match &d with | e | l end.
  - ipso &e.
  - simpl LessThan in &l.
    match &l with | k e end.
    match &x with | | x' end; try [quod idem est | quod est absurdum].
Qed.

(* One step of Euclid keeps the second argument within the remaining fuel. *)
(* Nat0.Law.gcd.fuel.bound *)
Lemma bound
  : \forall (x : Nat0) (q : Nat) (f : Nat),
      x < + q -> + q <= + (Nat.Successor f) -> x <= + f.
Proof.
  intros x q f hx hq.
  lemma below : x < + (Nat.Successor f).
  {
    simpl LessThanOrEqualTo in &hq.
    match &hq with | e | l end.
    - leibniz <- &e in |- *.
      ipso &hx.
    - ipso (order.strict.transitivity &hx &l).
  }
  lemma sum : (+ f) + (+ Nat.One) = + (Nat.Successor f).
  {
    leibniz (addition.commutativity (+ &f) (+ Nat.One)) in |- *.
    quod idem est.
  }
  leibniz <- &sum in &below.
  ipso (modus aequans (order.discreteness &x (+ &f)), &below).
Qed.

(* Nat0.Law.gcd.fuel.sufficiency *)
Lemma sufficiency
  : \forall (f : Nat) (g : Nat) (a : Nat0) (b : Nat0),
      b <= + f -> b <= + g -> Euclid.with'.fuel f a b = Euclid.with'.fuel g a b.
Proof.
  intros f.
  match f with | | f' by IH end per Nat.induction.
  -
    intros g a b hf hg.
    match b with | | q end.
    +
      leibniz (fuel.zero Nat.One &a), (fuel.zero &g &a) in |- *.
      quod idem est.
    +
      lemma r : (&a %. &q) = 0.
      {
        let proof facto := fuel.exhaustion (&a %. &q) &q (division.remainder.boundedness &a &q) &hf.
        ipso facto.
      }
      match g with | | g' end; try? [quod idem est].
      simpl in |- *.
      leibniz &r, (fuel.zero &g' (+ &q)) in |- *.
      quod idem est.
  -
    intros g a b hf hg.
    match b with | | q end.
    +
      leibniz (fuel.zero (Nat.Successor &f') &a), (fuel.zero &g &a) in |- *.
      quod idem est.
    +
      match g with | | g' end.
      *
        lemma r : (&a %. &q) = 0.
        {
          let proof facto
            := fuel.exhaustion (&a %. &q) &q (division.remainder.boundedness &a &q) &hg.
          ipso facto.
        }
        simpl in |- *.
        leibniz &r, (fuel.zero &f' (+ &q)) in |- *.
        quod idem est.
      *
        simpl in |- *.
        let proof facto := &IH &g' (+ &q) (&a %. &q)
          (fuel.bound (&a %. &q) &q &f' (division.remainder.boundedness &a &q) &hf)
          (fuel.bound (&a %. &q) &q &g' (division.remainder.boundedness &a &q) &hg).
        ipso facto.
Qed.

End fuel. (* Nat0.Law.gcd.fuel *)

(* Nat0.Law.gcd.recurrence *)
Theorem recurrence
  : \forall (a : Nat0) (q : Nat), gcd a (+ q) = gcd (+ q) ((a %. q)).
Proof.
  intros a q.
  match q with | | q' end.
  -
    lemma r : (&a %. Nat.One) = 0.
    {
      let proof facto := fuel.exhaustion (&a %. Nat.One) Nat.One
        (division.remainder.boundedness &a Nat.One)
        ((refl _) \disj _).
      ipso facto.
    }
    leibniz &r in |- *.
    quod idem est.
  -
    simpl in |- *.
    match (&a %. Nat.Successor &q') with | | r end |- E.
    +
      leibniz (fuel.zero &q' (+ Nat.Successor &q')), (zero (+ Nat.Successor &q')) in |- *.
      quod idem est.
    +
      simpl in |- *.
      let proof B := division.remainder.boundedness &a (Nat.Successor &q').
      leibniz &E in &B.
      let proof facto := fuel.sufficiency &q' &r (+ Nat.Successor &q') (+ &r)
        (fuel.bound (+ &r) (Nat.Successor &q') &q' &B
          ((refl _) \disj _))
        ((refl _) \disj _).
      ipso facto.
Qed.

(* Nat0.Law.gcd.divisibility *)
Theorem divisibility
  : \forall (b : Nat0) (a : Nat0),
      Divides (gcd a b) a \Conjunction Divides (gcd a b) b.
Proof.
  intros b.
  lemma descent
  : Induction.Step
      (<)
      (fun (c : Nat0) . \forall (a : Nat0), Divides (gcd a c) a \Conjunction Divides (gcd a c) c).
  {
    intros c recurse a.
    match &c with | | q end.
    + leibniz (gcd.zero a) in |- *.
      divide et impera.
      * ipso (divisibility.reflexivity a).
      * ipso (divisibility.top a).
    + leibniz (gcd.recurrence a q) in |- *.
      match (recurse
              ((a %. q))
              (division.remainder.boundedness a q) (+ q))
      with
      | d1 d2
      end.
      divide et impera.
      * match (division.specification a q)
        with
        | s1 s2
        end.
        let proof hm
          := divisibility.multiplication.closure
                (gcd (+ q) ((a %. q)))
                (+ q)
                ((a /. q))
                d1.
        leibniz (multiplication.commutativity (+ q) ((a /. q))) in hm.
        let proof ha
          := divisibility.addition.closure hm d2.
        leibniz s1 in ha.
        ipso ha.
      * ipso d1.
  }
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b)).
Qed.

Module left. (* Nat0.Law.gcd.left *)

(* Nat0.Law.gcd.left.divisibility *)
Theorem divisibility
  : \forall (a : Nat0) (b : Nat0), Divides (gcd a b) a.
Proof.
  intros a b.
  match (gcd.divisibility b a) with | h1 h2 end.
  ipso h1.
Qed.

Module distributivity. (* Nat0.Law.gcd.left.distributivity *)

(* Nat0.Law.gcd.left.distributivity.multiplication *)
Theorem multiplication
  : \forall (k : Nat) (b : Nat0) (a : Nat0),
      (+ k) * gcd a b = gcd ((+ k) * a) ((+ k) * b).
Proof.
  intros k b.
  lemma descent
    : Induction.Step
        (<)
        (fun (c : Nat0) . \forall (a : Nat0), (+ &k) * gcd a c = gcd ((+ &k) * a) ((+ &k) * c)).
  {
    intros c recurse a.
    match &c with | | q end.
    + leibniz (gcd.zero a) in |- *.
      lemma facto
      : (+ &k) * &a = gcd ((+ &k) * &a) 0.
      {
        leibniz (gcd.zero ((+ k) * a)) in |- *.
        quod idem est.
      }
      ipso facto.
    + leibniz (gcd.recurrence a q) in |- *.
      lemma facto
      : (+ &k) * gcd (+ &q) (&a %. &q) = gcd ((+ &k) * &a) (+ (&k * &q)%n).
      {
        leibniz (gcd.recurrence ((+ k) * a) (k * q)%n) in |- *.
        leibniz (modulo.homogeneity a q k) in |- *.
        lemma facto
        : (+ &k) * gcd (+ &q) (&a %. &q)
        = gcd ((+ &k) * (+ &q)) ((+ &k) * (&a %. &q)).
        {
          ipso (recurse ((a %. q)) (division.remainder.boundedness a q) (+ q)).
        }
        ipso facto.
      }
      ipso facto.
  }
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b)).
Qed.

End distributivity. (* Nat0.Law.gcd.left.distributivity *)

End left. (* Nat0.Law.gcd.left *)

Module right. (* Nat0.Law.gcd.right *)

(* Nat0.Law.gcd.right.divisibility *)
Theorem divisibility
  : \forall (a : Nat0) (b : Nat0), Divides (gcd a b) b.
Proof.
  intros a b.
  match (gcd.divisibility b a) with | h1 h2 end.
  ipso h2.
Qed.

End right. (* Nat0.Law.gcd.right *)

(* Nat0.Law.gcd.universality *)
Theorem universality
  : \forall (a : Nat0) (b : Nat0) (d : Nat0),
      Divides d a -> Divides d b -> Divides d (gcd a b).
Proof.
  lemma descent
    : Induction.Step
        (<)
        (fun (c : Nat0) . \forall (a : Nat0) (d : Nat0), Divides d a -> Divides d c -> Divides d (gcd a c)).
  {
    intros c recurse a d h1 h2.
    match &c with | | q end.
    + leibniz (gcd.zero a) in |- *.
      ipso h1.
    + leibniz (gcd.recurrence a q) in |- *.
      lemma remainder : Divides d (a %. q).
      {
        match (division.specification a q) with | s1 s2 end.
        leibniz (symm s1) in h1.
        let proof hm
          := divisibility.multiplication.closure
                d
                (+ q)
                ((a /. q))
                h2.
        leibniz (multiplication.commutativity (+ q) ((a /. q))) in hm.
        ipso (divisibility.addition.cancellation hm h1).
      }
      let proof below
        := recurse
            ((a %. q))
            (division.remainder.boundedness a q)
            (+ q)
            d
            h2.
      ipso (modus ponens below, remainder).
  }
  intros a b.
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b) &a).
Qed.

(* Nat0.Law.gcd.commutativity *)
Theorem commutativity
  : \forall (a : Nat0) (b : Nat0), gcd a b = gcd b a.
Proof.
  intros a b.
  let proof facto := divisibility.antisymmetry
    (gcd.universality
      b a
      (gcd a b)
      (gcd
        .right.divisibility a b)
      (gcd
        .left.divisibility  a b))
    (gcd.universality
      a b
      (gcd b a)
      (gcd
        .right.divisibility b a)
      (gcd
        .left.divisibility  b a)).
  ipso facto.
Qed.

(* [c] divides [gcd a b] exactly when it divides both. *)
(* Nat0.Law.gcd.infimum *)
Local Lemma infimum
  : \forall (a : Nat0) (b : Nat0) (c : Nat0),
      Divides c (gcd a b) \Biconditional (Divides c a \Conjunction Divides c b).
Proof.
  intros a b c.
  divide et impera.
  - intro h.
    let proof facto
      := (divisibility.transitivity &h (gcd.left.divisibility &a &b)) \conj
          (divisibility.transitivity &h (gcd.right.divisibility &a &b)).
    ipso facto.
  - intro h.
    match &h with | ca cb end.
    ipso (gcd.universality &a &b &c &ca &cb).
Qed.

Module multiplication. (* Nat0.Law.gcd.multiplication *)

(* Nat0.Law.gcd.multiplication.cancellation *)
Theorem cancellation
  : \forall (p : Nat0) (q : Nat0) (r : Nat0),
      Divides p (q * r) -> gcd p q = (+ Nat.One) -> Divides p r.
Proof.
  intros p q r h unity.
  match &r with | | s end.
  - ipso (divisibility.top p).
  - lemma scaled
    : gcd ((+ s) * p) ((+ s) * q) = (+ s).
    {
      let proof dist
        := gcd.left.distributivity.multiplication s q p.
      leibniz unity in dist.
      leibniz (multiplication.right.identity (+ s)) in dist.
      symm in dist.
      ipso dist.
    }
    let proof hp
      := divisibility.multiplication.closure
            p p (+ s)
            (divisibility.reflexivity p).
    leibniz (multiplication.commutativity p (+ s)) in hp.
    leibniz (multiplication.commutativity q (+ s)) in h.
    let proof u
      := gcd.universality
            ((+ s) * p)
            ((+ s) * q)
            p hp h.
    leibniz scaled in u.
    ipso u.
Qed.

End multiplication. (* Nat0.Law.gcd.multiplication *)


Module nat. (* Nat0.Law.gcd.nat *)

(* Nat0.Law.gcd.nat.zero *)
Theorem zero
  : \forall (a : Nat0) (q : Nat), (a %. q) = 0 -> gcd.nat a q = q.
Proof.
  intros a q e.
  simpl gcd.nat in |- *.
  leibniz (gcd.recurrence a q), e, (gcd.zero (+ q)) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.gcd.nat.recurrence *)
Theorem recurrence
  : \forall (a : Nat0) (q : Nat) (r : Nat),
      (a %. q) = + r -> gcd.nat a q = gcd.nat (+ q) r.
Proof.
  intros a q r e.
  simpl gcd.nat in |- *.
  leibniz (gcd.recurrence a q), e in |- *.
  quod idem est.
Qed.

(* Nat0.Law.gcd.nat.specification *)
Theorem specification
  : \forall (q : Nat) (a : Nat0), gcd a (+ q) = + (gcd.nat a q).
Proof.
  intros q.
  lemma descent
  : Induction.Step
    (<)%n
    (fun (c : Nat) . \forall (a : Nat0), gcd a (+ c) = + (gcd.nat a c)).
  {
    intros c recurse a.
    leibniz (gcd.recurrence a c) in |- *.
    match (a %. c) with
    |
    | r
    end |- e.
    + leibniz (gcd.zero (+ c)) in |- *.
      leibniz (gcd.nat.zero a c e) in |- *.
      quod idem est.
    + leibniz (gcd.nat.recurrence a c r e) in |- *.
      let proof b
        := division.remainder.boundedness a c.
      leibniz e in b.
      modus aequans
        (positive.order.embedding r c),
        b
      |- lt.
      ipso (recurse r &lt (+ c)).
  }
  ipso (Accessible.recursion &descent &q (WF.accessibility &q)).
Qed.

Module left. (* Nat0.Law.gcd.nat.left *)

(* Nat0.Law.gcd.nat.left.divisibility *)
Theorem divisibility
  : \forall (a : Nat0) (q : Nat), Divides (+ (gcd.nat a q)) a.
Proof.
  intros a q.
  let proof h := gcd.left.divisibility a (+ q).
  leibniz (gcd.nat.specification q a) in h.
  ipso h.
Qed.

Module distributivity. (* Nat0.Law.gcd.nat.left.distributivity *)

(* Nat0.Law.gcd.nat.left.distributivity.multiplication *)
Theorem multiplication
  : \forall (k : Nat) (q : Nat) (a : Nat0),
      (k * gcd.nat a q)%n = gcd.nat ((+ k) * a) (k * q)%n.
Proof.
  intros k q a.
  let proof h
    := gcd.left.distributivity.multiplication k (+ q) a.
  leibniz (gcd.nat.specification q a) in h.
  let proof h
    : (+ k) * (+ (gcd.nat a q)) = gcd ((+ k) * a) (+ (k * q)%n)
    := &h.
  leibniz (gcd.nat.specification (k * q)%n ((+ k) * a)) in h.
  let proof h
    : (+ (k * gcd.nat a q)%n) = (+ (gcd.nat ((+ k) * a) (k * q)%n))
    := &h.
  ipso (positive.injectivity h).
Qed.

End distributivity. (* Nat0.Law.gcd.nat.left.distributivity *)

End left. (* Nat0.Law.gcd.nat.left *)

Module right. (* Nat0.Law.gcd.nat.right *)

(* Nat0.Law.gcd.nat.right.divisibility *)
Theorem divisibility
  : \forall (a : Nat0) (q : Nat), Divides (+ (gcd.nat a q)) (+ q).
Proof.
  intros a q.
  let proof h := gcd.right.divisibility a (+ q).
  leibniz (gcd.nat.specification q a) in h.
  ipso h.
Qed.

(* Nat0.Law.gcd.nat.right.annihilation *)
Theorem annihilation
  : \forall (a : Nat0), gcd.nat a Nat.One = Nat.One.
Proof.
  intro a.
  let proof down := gcd.nat.right.divisibility a Nat.One.
  let proof up := divisibility.bottom (+ (gcd.nat a Nat.One)).
  let proof e := divisibility.antisymmetry down up.
  ipso (positive.injectivity e).
Qed.

End right. (* Nat0.Law.gcd.nat.right *)

(* Nat0.Law.gcd.nat.divisibility *)
Theorem divisibility
  : \forall (a : Nat0) (q : Nat),
      Divides (+ (gcd.nat a q)) a \Conjunction Divides (+ (gcd.nat a q)) (+ q).
Proof.
  intros a q.
  divide et impera.
  - ipso (gcd.nat.left.divisibility  a q).
  - ipso (gcd.nat.right.divisibility a q).
Qed.

(* Nat0.Law.gcd.nat.exhaustiveness *)
Theorem exhaustiveness
  : \forall (a : Nat0) (q : Nat),
      gcd.nat
        (a /. (gcd.nat a q))
        (divide.nat.exact
          q (gcd.nat a q)
          (gcd.nat.right.divisibility a q))
      = Nat.One.
Proof.
  intros a q.
  lemma top
  : (+ (gcd.nat a q)) * (a /. (gcd.nat a q)) = a.
  {
    let proof e
      := division.exactness
            a (gcd.nat a q)
            (gcd.nat.left.divisibility a q).
    leibniz (multiplication.commutativity
                (+ (gcd.nat a q))
                (a /. (gcd.nat a q))) in |- *.
    ipso e.
  }
  lemma bottom
  : (gcd.nat a q * divide.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))%n
  = q.
  {
    let proof s
      := divide.nat.exact.specification
            q (gcd.nat a q)
            (gcd.nat.right.divisibility a q).
    let proof e
      := division.exactness
            (+ q) (gcd.nat a q)
            (gcd.nat.right.divisibility a q).
    leibniz (symm s) in e.
    let proof e
      := positive.injectivity e.
    leibniz
      (Nat.Law.multiplication.commutativity
          (gcd.nat a q)
          (divide.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))) in |- *.
    ipso e.
  }
  let proof dist
    := gcd.nat.left.distributivity.multiplication
          (gcd.nat a q)
          (divide.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))
          (a /. (gcd.nat a q)).
  leibniz top, bottom    in dist.
  match (Nat.Law
    .multiplication
    .identity (gcd.nat a q))
  with
  | _ unit
  end.
  let proof chain := trans dist, (symm unit).
  match (Nat.Law
    .multiplication.cancellativity
        (gcd.nat a q)
        (gcd.nat
            (a /. (gcd.nat a q))
            (divide.nat.exact
                q (gcd.nat a q)
                (gcd.nat.right.divisibility a q)))
        Nat.One)
  with
  | cancel _
  end.
  ipso (cancel chain).
Qed.

End nat. (* Nat0.Law.gcd.nat *)

End gcd. (* Nat0.Law.gcd *)

Module lcm. (* Nat0.Law.lcm *)

Module right. (* Nat0.Law.lcm.right *)

(* Nat0.Law.lcm.right.annihilation *)
Theorem annihilation : \forall (a : Nat0), lcm a 0 = 0.
Proof.
  intros a.
  simpl lcm in |- *.
  match &a with | | p end; quod idem est.
Qed.

(* Nat0.Law.lcm.right.divisibility *)
Theorem divisibility
  : \forall (a : Nat0) (b : Nat0), Divides b (lcm a b).
Proof.
  intros a b.
  simpl lcm in |- *.
  match (gcd &a &b) with | | g end |- e.
  - ipso (divisibility.top &b).
  - let proof ga := gcd.left.divisibility &a &b.
    let proof gb := gcd.right.divisibility &a &b.
    leibniz &e in &ga, &gb.
    let proof ea := division.exactness &a &g &ga.
    let proof eb := division.exactness &b &g &gb.
    lemma facto : Divides &b (&a * (&b /. &g)).
    {
      simpl Divides in |- *.
      exists (&a /. &g).
      lemma shuffle
        : ((&b /. &g) * (+ &g)) * (&a /. &g) = ((&a /. &g) * (+ &g)) * (&b /. &g).
      {
        leibniz (multiplication.associativity (&b /. &g) (+ &g) (&a /. &g)) in |- *.
        leibniz (multiplication.associativity (&a /. &g) (+ &g) (&b /. &g)) in |- *.
        leibniz (multiplication.commutativity (+ &g) (&a /. &g)) in |- *.
        leibniz (multiplication.commutativity (+ &g) (&b /. &g)) in |- *.
        leibniz <- (multiplication.associativity (&b /. &g) (&a /. &g) (+ &g)) in |- *.
        leibniz <- (multiplication.associativity (&a /. &g) (&b /. &g) (+ &g)) in |- *.
        leibniz (multiplication.commutativity (&b /. &g) (&a /. &g)) in |- *.
        quod idem est.
      }
      leibniz &eb, &ea in &shuffle.
      ipso &shuffle.
    }
    ipso facto.
Qed.

End right. (* Nat0.Law.lcm.right *)

(* Nat0.Law.lcm.product *)
Theorem product : \forall (a : Nat0) (b : Nat0), gcd a b * lcm a b = a * b.
Proof.
  intros a b.
  simpl lcm in |- *.
  match (gcd &a &b) with | | g end |- e.
  - let proof ga := gcd.left.divisibility &a &b.
    leibniz &e in &ga.
    simpl Divides in &ga.
    match &ga with | w ew end.
    simpl in &ew.
    leibniz <- &ew in |- *.
    quod idem est.
  - let proof gb := gcd.right.divisibility &a &b.
    leibniz &e in &gb.
    let proof eb := division.exactness &b &g &gb.
    lemma facto : (+ &g) * (&a * (&b /. &g)) = &a * &b.
    {
      leibniz <- (multiplication.associativity (+ &g) &a (&b /. &g)) in |- *.
      leibniz (multiplication.commutativity (+ &g) &a) in |- *.
      leibniz (multiplication.associativity &a (+ &g) (&b /. &g)) in |- *.
      leibniz (multiplication.commutativity (+ &g) (&b /. &g)) in |- *.
      leibniz &eb in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

(* [a * b] divides [c * a] and [c * b], so it divides their [gcd], [c * gcd a b];
 * cancelling [gcd a b] leaves [lcm a b] dividing [c].
 *)
(* Nat0.Law.lcm.universality *)
Theorem universality
  : \forall (a : Nat0) (b : Nat0) (c : Nat0),
      Divides a c -> Divides b c -> Divides (lcm a b) c.
Proof.
  intros a b c ha hb.
  match &c with | | k end.
  - ipso (divisibility.top (lcm &a &b)).
  - simpl lcm in |- *.
    match (gcd &a &b) with | | g end |- e.
    + let proof ga := gcd.left.divisibility &a &b.
      leibniz &e in &ga.
      simpl Divides in &ga.
      match &ga with | w ew end.
      simpl in &ew.
      leibniz <- &ew in &ha.
      ipso &ha.
    + let proof p := lcm.product &a &b.
      simpl lcm in &p.
      leibniz &e in &p.
      let proof p
        : (+ &g) * (&a * (&b /. &g)) = &a * &b
        := &p.
      simpl Divides in &ha, &hb.
      match &ha with | s es end.
      match &hb with | t et end.
      lemma ka : Divides (&a * &b) ((+ &k) * &a).
      {
        simpl Divides in |- *.
        exists &t.
        leibniz <- &et in |- *.
        leibniz (multiplication.associativity &a &b &t) in |- *.
        leibniz (multiplication.commutativity (&b * &t) &a) in |- *.
        quod idem est.
      }
      lemma kb : Divides (&a * &b) ((+ &k) * &b).
      {
        simpl Divides in |- *.
        exists &s.
        leibniz <- &es in |- *.
        leibniz (multiplication.associativity &a &b &s) in |- *.
        leibniz (multiplication.associativity &a &s &b) in |- *.
        leibniz (multiplication.commutativity &s &b) in |- *.
        quod idem est.
      }
      let proof u := gcd.universality ((+ &k) * &a) ((+ &k) * &b) (&a * &b) &ka &kb.
      leibniz <- (gcd.left.distributivity.multiplication &k &b &a) in &u.
      leibniz &e, <- &p in &u.
      leibniz (multiplication.commutativity (+ &k) (+ &g)) in &u.
      simpl Divides in &u.
      match &u with | w ew end.
      leibniz (multiplication.associativity (+ &g) (&a * (&b /. &g)) &w) in &ew.
      lemma facto : Divides (&a * (&b /. &g)) (+ &k).
      {
        simpl Divides in |- *.
        exists &w.
        match (&a * (&b /. &g) * &w) with | | q end; try? [quod est absurdum].
        simpl in &ew.
        let proof qk := Nat.Law.multiplication.left.cancellation (positive.injectivity &ew).
        leibniz &qk in |- *.
        quod idem est.
      }
      ipso facto.
Qed.

Module left. (* Nat0.Law.lcm.left *)

(* Nat0.Law.lcm.left.annihilation *)
Theorem annihilation : \forall (a : Nat0), lcm 0 a = 0.
Proof.
  intros a.
  simpl lcm in |- *.
  match (gcd 0 &a) with | | g end; quod idem est.
Qed.

(* Nat0.Law.lcm.left.divisibility *)
Theorem divisibility
  : \forall (a : Nat0) (b : Nat0), Divides a (lcm a b).
Proof.
  intros a b.
  simpl lcm in |- *.
  match (gcd &a &b) with | | g end.
  - ipso (divisibility.top &a).
  - let proof facto
      := divisibility.multiplication.closure &a &a (&b /. &g) (divisibility.reflexivity &a).
    ipso facto.
Qed.

Module distributivity. (* Nat0.Law.lcm.left.distributivity *)

(* The right side divides the left, as [gcd a b] and [gcd a c] both do. Back: with
 * [e] the [gcd] of those two, the left side times [e] divides [gcd a b * gcd a c],
 * which is [e] times the right side, and [e] cancels.
 *)
(* Nat0.Law.lcm.left.distributivity.gcd *)
Theorem gcd
  : \forall (a : Nat0) (b : Nat0) (c : Nat0), gcd a (lcm b c) = lcm (gcd a b) (gcd a c).
Proof.
  intros a b c.
  lemma scale : \forall (k : Nat0) (u : Nat0) (v : Nat0), k * gcd u v = gcd (k * u) (k * v).
  {
    intros k u v.
    match &k with | | p end; try? [quod idem est].
    ipso (gcd.left.distributivity.multiplication &p &v &u).
  }
  lemma below : Divides (lcm (gcd &a &b) (gcd &a &c)) (gcd &a (lcm &b &c)).
  {
    let proof facto
      := lcm.universality (gcd &a &b) (gcd &a &c) (gcd &a (lcm &b &c))
          (gcd.universality &a (lcm &b &c) (gcd &a &b)
            (gcd.left.divisibility &a &b)
            (divisibility.transitivity
              (gcd.right.divisibility &a &b) (lcm.left.divisibility &b &c)))
          (gcd.universality &a (lcm &b &c) (gcd &a &c)
            (gcd.left.divisibility &a &c)
            (divisibility.transitivity
              (gcd.right.divisibility &a &c) (lcm.right.divisibility &b &c))).
    ipso facto.
  }
  lemma above : Divides (gcd &a (lcm &b &c)) (lcm (gcd &a &b) (gcd &a &c)).
  {
    let proof ed1 := gcd.left.divisibility (gcd &a &b) (gcd &a &c).
    let proof ed2 := gcd.right.divisibility (gcd &a &b) (gcd &a &c).
    let proof product := lcm.product (gcd &a &b) (gcd &a &c).
    match (gcd (gcd &a &b) (gcd &a &c)) with | | k end.
    - simpl Divides in &ed1.
      match &ed1 with | w ew end.
      simpl in &ew.
      leibniz <- &ew in |- *.
      leibniz (lcm.left.annihilation (gcd &a &c)) in |- *.
      ipso (divisibility.top (gcd &a (lcm &b &c))).
    - let proof ea
        : Divides (+ &k) &a
        := divisibility.transitivity &ed1 (gcd.left.divisibility &a &b).
      let proof eb
        : Divides (+ &k) &b
        := divisibility.transitivity &ed1 (gcd.right.divisibility &a &b).
      let proof ec
        : Divides (+ &k) &c
        := divisibility.transitivity &ed2 (gcd.right.divisibility &a &c).
      let proof ebc
        : Divides (+ &k) (gcd &b &c)
        := gcd.universality &b &c (+ &k) &eb &ec.
      let proof ga := gcd.left.divisibility &a (lcm &b &c).
      let proof gl := gcd.right.divisibility &a (lcm &b &c).
      let proof aa := divisibility.multiplication.monotonicity &ga &ea.
      let proof ac := divisibility.multiplication.monotonicity &ga &ec.
      let proof ba := divisibility.multiplication.monotonicity &ga &eb.
      leibniz (multiplication.commutativity &a &b) in &ba.
      let proof bc := divisibility.multiplication.monotonicity &gl &ebc.
      leibniz (multiplication.commutativity (lcm &b &c) (gcd &b &c)), (lcm.product &b &c) in &bc.
      let proof q1 := gcd.universality (&a * &a) (&a * &c) _ &aa &ac.
      leibniz <- (&scale &a &a &c), (multiplication.commutativity &a (gcd &a &c)) in &q1.
      let proof q2 := gcd.universality (&b * &a) (&b * &c) _ &ba &bc.
      leibniz <- (&scale &b &a &c), (multiplication.commutativity &b (gcd &a &c)) in &q2.
      let proof q3 := gcd.universality (gcd &a &c * &a) (gcd &a &c * &b) _ &q1 &q2.
      leibniz
        <- (&scale (gcd &a &c) &a &b),
        (multiplication.commutativity (gcd &a &c) (gcd &a &b)),
        <- &product,
        (multiplication.commutativity (gcd &a (lcm &b &c)) (+ &k))
        in &q3.
      ipso (divisibility.multiplication.cancellation &k &q3).
  }
  ipso (divisibility.antisymmetry &above &below).
Qed.

End distributivity. (* Nat0.Law.lcm.left.distributivity *)

End left. (* Nat0.Law.lcm.left *)

(* Nat0.Law.lcm.commutativity *)
Theorem commutativity : \forall (a : Nat0) (b : Nat0), lcm a b = lcm b a.
Proof.
  intros a b.
  let proof facto := divisibility.antisymmetry
    (lcm.universality &a &b (lcm &b &a)
      (lcm.right.divisibility &b &a) (lcm.left.divisibility &b &a))
    (lcm.universality &b &a (lcm &a &b)
      (lcm.right.divisibility &a &b) (lcm.left.divisibility &a &b)).
  ipso facto.
Qed.

(* [lcm a b] divides [c] exactly when both do. *)
(* Nat0.Law.lcm.supremum *)
Local Lemma supremum
  : \forall (a : Nat0) (b : Nat0) (c : Nat0),
      Divides (lcm a b) c \Biconditional (Divides a c \Conjunction Divides b c).
Proof.
  intros a b c.
  divide et impera.
  - intro h.
    let proof facto
      := (divisibility.transitivity (lcm.left.divisibility &a &b) &h) \conj
          (divisibility.transitivity (lcm.right.divisibility &a &b) &h).
    ipso facto.
  - intro h.
    match &h with | ac bc end.
    ipso (lcm.universality &a &b &c &ac &bc).
Qed.

End lcm. (* Nat0.Law.lcm *)

Module lattice. (* Nat0.Law.lattice *)

(* Divisibility is a lattice on [Nat0], with [gcd] as meet and [lcm] as join. It is
 * not an instance, so the lattice found for [Nat0] stays the one of [<=].
 *)
(* Nat0.Law.lattice.divisibility *)
Theorem divisibility : Lattice Divides gcd lcm.
Proof.
  let proof facto
    := {| Lattice.pre_order :=
            {| Order.Pre.reflexivity :=
                {| Reflexive.reflexivity := divisibility.reflexivity |}
            ; Order.Pre.transitivity :=
                {| Transitive.transitivity := @divisibility.transitivity |} |}
        ; Lattice.infimum := gcd.infimum
        ; Lattice.supremum := lcm.supremum |}.
  ipso facto.
Qed.

(* The bounds and the distributivity of the divisibility lattice, not instances either. *)
Module divisibility. (* Nat0.Law.lattice.divisibility *)

(* [1] divides every number, and every number divides [0]. *)
(* Nat0.Law.lattice.divisibility.bounded *)
Theorem bounded : Lattice.Bounded Divides gcd lcm (+ Nat.One) 0.
Proof.
  let proof facto
    := {| Lattice.Bounded.bounded_below_lattice :=
            {| Lattice.Bounded.Below.lattice := lattice.divisibility
            ; Lattice.Bounded.Below.bottom := divisibility.bottom |}
        ; Lattice.Bounded.bounded_above_lattice :=
            {| Lattice.Bounded.Above.lattice := lattice.divisibility
            ; Lattice.Bounded.Above.top := divisibility.top |} |}.
  ipso facto.
Qed.

(* [gcd] distributes over [lcm]. *)
(* Nat0.Law.lattice.divisibility.distributive *)
Theorem distributive : Lattice.Distributive Divides gcd lcm.
Proof.
  lemma distributivity
    : \forall (a : Nat0) (b : Nat0) (c : Nat0),
        Lattice.Equivalent (L := lattice.divisibility)
          (gcd a (lcm b c)) (lcm (gcd a b) (gcd a c)).
  {
    intros a b c.
    leibniz (lcm.left.distributivity.gcd &a &b &c) in |- *.
    let proof facto
      := Lattice.Law.equivalence.reflexivity (L := lattice.divisibility)
          (lcm (gcd &a &b) (gcd &a &c)).
    ipso facto.
  }
  let proof facto
    := {| Lattice.Distributive.lattice := lattice.divisibility
        ; Lattice.Distributive.distributivity := &distributivity |}.
  ipso facto.
Qed.

End divisibility. (* Nat0.Law.lattice.divisibility *)

End lattice. (* Nat0.Law.lattice *)

Module coprimality. (* Nat0.Law.coprimality *)

(* Nat0.Law.coprimality.reflection *)
Theorem reflection
  : \forall (a : Nat0) (b : Nat0), coprime a b = true \Biconditional Coprime a b.
Proof.
  intros a b.
  simpl coprime, Coprime in |- *.
  ipso (Setoid.Decidable.reflection (gcd a b) (+ Nat.One)).
Qed.


End coprimality. (* Nat0.Law.coprimality *)

Module trial. (* Nat0.Law.trial *)

(* Nat0.Law.trial.specification *)
Theorem specification
  : \forall (n : Nat0) (d : Nat),
      trial n d = true
      \Biconditional \forsome (e : Nat), (e <= d)%n \Conjunction Divides (+ (Nat.Successor e)) n.
Proof.
  intros n d.
  match d with | | d' by IH end per Nat.induction.
  - simpl trial in |- *.
    divide et impera.
    + intro h.
      modus aequans (divisibility.reflection (+ two) n), h |- dv.
      exists Nat.One.
      divide et impera.
      * ipso ((refl Nat.One) \disj _).
      * ipso dv.
    + intro h.
      match h with | e he end.
      match he with | bounded dv end.
      simpl ( _ <= _ )%n in bounded.
      match bounded with | same | below end.
      * leibniz same in dv.
        match (divisibility.reflection (+ two) n) with | _ back end.
        ipso (back dv).
      * simpl ( _ < _ )%n in below.
        match below with | k ek end.
        match e with | | e' end; ex ek quodlibet.
  - simpl trial in |- *.
    divide et impera.
    + intro h.
      match (divides (+ (Nat.Successor (Nat.Successor d'))) n) with | | end |- D.
      * modus aequans
          (divisibility.reflection (+ (Nat.Successor (Nat.Successor d'))) n), D
        |- dv.
        exists (Nat.Successor d').
        divide et impera.
        -- ipso ((refl (Nat.Successor d')) \disj _).
        -- ipso dv.
      * simpl in h.
        modus aequans IH, h |- w.
        match w with | e he end.
        match he with | bounded dv end.
        match (Nat.Law.order.discreteness e d') with | _ back end.
        exists e.
        divide et impera.
        -- ipso (_ \disj (back bounded)).
        -- ipso dv.
    + intro h.
      match h with | e he end.
      match he with | bounded dv end.
      simpl ( _ <= _ )%n in bounded.
      match bounded with | same | below end.
      * leibniz same in dv.
        match (divisibility.reflection (+ (Nat.Successor (Nat.Successor d'))) n) with | _ back end.
        leibniz (back dv) in |- *.
        quod idem est.
      * match (Nat.Law.order.discreteness e d') with | forth _ end.
        match IH with | _ back end.
        lemma rest : trial n d' = true.
        {
          ipso (back (Exists.introduction e ((forth below) \conj dv))).
        }
        match (divides (+ (Nat.Successor (Nat.Successor d'))) n) with | | end;
          simpl in |- *.
        -- quod idem est.
        -- ipso &rest.
Qed.

End trial. (* Nat0.Law.trial *)

Module compositeness. (* Nat0.Law.compositeness *)

(* Nat0.Law.compositeness.reflection *)
Theorem reflection : \forall (n : Nat0), test.composite n = true \Biconditional Composite n.
Proof.
  intros n.
  match n with | | p end.
  - simpl test.composite in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      simpl Composite in h.
      match h with | k hk end.
      match hk with | _ rest end.
      match rest with | below _ end.
      simpl ( _ < _ ) in below.
      match below with | j ej end.
      match k with | | q end; ex ej quodlibet.
  - match p with | | p' end.
    + simpl test.composite in |- *.
      divide et impera.
      * quod est absurdum.
      * intro h.
        simpl Composite in h.
        match h with | k hk end.
        match hk with | above rest end.
        match rest with | below _ end.
        ex (order.strict.irreflexivity (+ Nat.One) (order.strict.transitivity above below))
          quodlibet.
    + match p' with | | d end.
      * simpl test.composite in |- *.
        divide et impera.
        --
          quod est absurdum.
        --
          intro h.
          simpl Composite in h.
          match h with | k hk end.
          match hk with | above rest end.
          match rest with | below _ end.
          match k with | | q end.
          ++
            simpl ( _ < _ ) in above.
            match above with | j ej end.
            ex ej quodlibet.
          ++
            match q with | | e end.
            ** ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
            **
              match (positive.order.embedding (Nat.Successor e) two) with | forth _ end.
              let proof small := Nat.Law.successor.order.monotonicity.inversion (forth below).
              simpl ( _ < _ )%n in small.
              match small with | j ej end.
              match e with | | e' end; ex ej quodlibet.
      * simpl test.composite in |- *.
        divide et impera.
        --
          intro h.
          match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with | forth _ end.
          match (forth h) with | e he end.
          match he with | bounded dv end.
          simpl Composite in |- *.
          exists (+ (Nat.Successor e)).
          match (positive.order.embedding Nat.One (Nat.Successor e)) with | _ up end.
          match (positive.order.embedding
                  (Nat.Successor e)
                  (Nat.Successor (Nat.Successor d))) with
          | _ up'
          end.
          match (Nat.Law.order.discreteness e d) with | _ back end.
          lemma above : (Nat.One < Nat.Successor e)%n.
          {
            simpl ( _ < _ )%n in |- *.
            exists e.
            quod idem est.
          }
          divide et impera.
          ++ ipso (up &above).
          ++
            divide et impera.
            ** ipso (up' (Nat.Law.successor.order.monotonicity (back bounded))).
            ** ipso dv.
        --
          intro h.
          simpl Composite in h.
          match h with | k hk end.
          match hk with | above rest end.
          match rest with | below dv end.
          match k with | | q end.
          ++
            simpl ( _ < _ ) in above.
            match above with | j ej end.
            ex ej quodlibet.
          ++
            match q with | | e end.
            ** ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
            **
              match (positive.order.embedding
                      (Nat.Successor e)
                      (Nat.Successor (Nat.Successor d))) with
              | forth _
              end.
              let proof small := Nat.Law.successor.order.monotonicity.inversion (forth below).
              match (Nat.Law.order.discreteness e d) with | down _ end.
              match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
              | _ back
              end.
              ipso (back (Exists.introduction e ((down small) \conj dv))).
Qed.


Module divisor. (* Nat0.Law.compositeness.divisor *)

(* A composite [n] is [d * k]: when [d * d] passes [n], the cofactor [k] lies
 * below [d], so [k * k] does not pass [n].
 *)
(* Nat0.Law.compositeness.divisor.boundedness *)
Theorem boundedness
  : \forall (n : Nat0),
      Composite n -> \forsome (d : Nat0), (+ Nat.One) < d \Conjunction d * d <= n \Conjunction Divides d n.
Proof.
  intros n h.
  match &h with | d rest end.
  match &rest with | above rest' end.
  match &rest' with | below dv end.
  match &dv with | k e end.
  match (Ordered.trichotomy (&d * &d) &n) with | small | rest'' end.
  - exists &d.
    ipso (&above \conj ((_ \disj &small) \conj (Exists.introduction &k &e))).
  - match &rest'' with | same | big end.
    + exists &d.
      ipso (&above \conj ((&same \disj _) \conj (Exists.introduction &k &e))).
    + lemma smaller : k < d.
      {
        match (Ordered.trichotomy &k &d) with | less | rest3 end.
        - ipso &less.
        - lemma lower : d <= k.
          {
            match &rest3 with | same' | greater end.
            - ipso ((symm &same') \disj _).
            - disj _, &greater.
          }
          lemma reached : d * d <= n.
          {
            leibniz <- &e in |- *.
            ipso (multiplication.left.order.monotonicity &d &d &k &lower).
          }
          ex (order.strict.irreflexivity &n (Closure.Reflexive.Law.right.absorption &big &reached))
            quodlibet.
      }
      exists &k.
      divide et impera.
      * match &k with | | p end.
        { match (multiplication.annihilativity &d) with | _ zero end.
          leibniz &zero in &e.
          leibniz <- &e in &below.
          ex (order.strict.irreflexivity 0
                (Closure.Reflexive.Law.left.absorption (order.bottom &d) &below))
            quodlibet.
        }
        match &p with | One | Successor p' end.
        { leibniz (multiplication.right.identity &d) in &e.
          leibniz &e in &below.
          ex (order.strict.irreflexivity &n &below) quodlibet.
        }
        simpl LessThan in |- *.
        exists &p'.
        quod idem est.
      * divide et impera.
        { leibniz <- &e, (multiplication.commutativity &d &k) in |- *.
          let proof facto := multiplication.left.order.monotonicity &k &k &d (_ \disj &smaller).
          ipso facto.
        }
        ipso (Exists.introduction &d (trans (multiplication.commutativity &k &d), &e)).
Qed.

End divisor. (* Nat0.Law.compositeness.divisor *)

End compositeness. (* Nat0.Law.compositeness *)

Module primality. (* Nat0.Law.primality *)

(* Nat0.Law.primality.reflection *)
Theorem reflection : \forall (n : Nat0), test.prime n = true \Biconditional Prime n.
Proof.
  intros n.
  match n with | | p end.
  - simpl test.prime in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      simpl Prime in h.
      match h with | above _ end.
      simpl ( _ < _ ) in above.
      match above with | k e end.
      ex e quodlibet.
  - match p with | | p' end.
    + simpl test.prime in |- *.
      divide et impera.
      * quod est absurdum.
      * intro h.
        simpl Prime in h.
        match h with | above _ end.
        ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
    + match p' with | | d end.
      * simpl test.prime in |- *.
        divide et impera.
        --
          intro h.
          simpl Prime in |- *.
          divide et impera.
          ++
            simpl ( _ < _ ) in |- *.
            exists Nat.One.
            quod idem est.
          ++
            intros k hk.
            match (divisibility.bound k two hk) with | same | below end.
            ** ipso (_ \disj same).
            **
              match k with | | q end.
              --- simpl Divides in hk.
                  match hk with | j ej end.
                  ex ej quodlibet.
              --- match q with | | e end.
                  +++ ipso ((refl (+ Nat.One)) \disj _).
                  +++ match (positive.order.embedding
                              (Nat.Successor e)
                              two) with
                      | forth _
                      end.
                      let proof small := Nat.Law.successor.order.monotonicity.inversion (forth below).
                      simpl ( _ < _ )%n in small.
                      match small with | j ej end.
                      match e with | | e' end; ex ej quodlibet.
        --
          intro h.
          quod idem est.
      * simpl test.prime in |- *.
        divide et impera.
        --
          intro h.
          match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried;
            try? [quod est absurdum].
          simpl Prime in |- *.
          divide et impera.
          ++
            simpl ( _ < _ ) in |- *.
            exists (Nat.Successor d).
            quod idem est.
          ++
            intros k hk.
            match (divisibility.bound k (Nat.Successor (Nat.Successor d)) hk) with
            | same | below
            end.
            **  ipso (_ \disj same).
            **  match k with | | q end.
                --- simpl Divides in hk.
                    match hk with | j ej end.
                    ex ej quodlibet.
                --- match q with | | e end.
                    +++ ipso ((refl (+ Nat.One)) \disj _).
                    +++ match (positive.order.embedding
                                (Nat.Successor e)
                                (Nat.Successor (Nat.Successor d))) with
                        | forth _
                        end.
                        let proof small
                          := Nat.Law.successor.order.monotonicity.inversion (forth below).
                        match (Nat.Law.order.discreteness e d) with | down _ end.
                        match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d)
                        with
                        | _ back
                        end.
                        let proof hit := back (Exists.introduction e ((down small) \conj hk)).
                        leibniz tried in hit.
                        ex hit quodlibet.
        --
          intro h.
          match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried;
            try? [quod idem est].
          match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
          | forth _
          end.
          match (forth tried) with | e he end.
          match he with | bounded dv end.
          simpl Prime in h.
          match h with | _ only end.
          match (only (+ (Nat.Successor e)) dv) with | one | whole end.
          ++
            let proof one' := positive.injectivity one.
            ex one' quodlibet.
          ++
            let proof whole' := Nat.Law.successor.injectivity (positive.injectivity whole).
            match (Nat.Law.order.discreteness e d) with | _ up end.
            let proof strict := up bounded.
            leibniz whole' in strict.
            ex (Nat.Law.order.strict.irreflexivity (Nat.Successor d) strict) quodlibet.
Qed.

(* Nat0.Law.primality.parity *)
Theorem parity
  : \forall (p : Nat0), Prime p -> Even p -> p = + two.
Proof.
  intros p h ev.
  simpl Prime in h.
  match h with | _ only end.
  simpl Even in ev.
  match (only (+ two) ev) with | one | whole end.
  - let proof one' := positive.injectivity one.
    ex one' quodlibet.
  - ipso whole.
Qed.

(* Nat0.Law.primality.coprimality *)
Theorem coprimality
  : \forall (p : Nat0) (n : Nat0), Prime p -> \neg (Divides p n) -> Coprime p n.
Proof.
  intros p n h free.
  simpl Prime in h.
  match h with | _ only end.
  simpl Coprime in |- *.
  match (only (gcd p n) (gcd.left.divisibility p n)) with | one | whole end.
  - ipso one.
  - let proof shared := gcd.right.divisibility p n.
    leibniz whole in shared.
    ex (free shared) quodlibet.
Qed.

(* Nat0.Law.primality.dichotomy *)
Theorem dichotomy
  : \forall (n : Nat0), (+ Nat.One) < n -> Prime n \Disjunction Composite n.
Proof.
  intros n above.
  match n with | | p end.
  - simpl ( _ < _ ) in above.
    match above with | j ej end.
    ex ej quodlibet.
  - match p with | | p' end.
    + ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
    + match p' with | | d end.
      * lemma side : Prime (+ two).
        {
          per reflexionem primality.reflection.
        }
        disj &side, _.
      * match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried.
        --
          match (compositeness.reflection (+ (Nat.Successor (Nat.Successor d)))) with
          | forth _
          end.
          ipso (_ \disj (forth tried)).
        --
          lemma prime : test.prime (+ (Nat.Successor (Nat.Successor d))) = true.
          {
            simpl test.prime in |- *.
            leibniz tried in |- *.
            quod idem est.
          }
          match (primality.reflection (+ (Nat.Successor (Nat.Successor d)))) with | forth _ end.
          ipso ((forth &prime) \disj _).
Qed.

End primality. (* Nat0.Law.primality *)


Module parity. (* Nat0.Law.parity *)

(* Nat0.Law.parity.totality *)
Theorem totality : \forall (n : Nat0), Even n \Disjunction Odd n.
Proof.
  intros n.
  match n with | | p end.
  - lemma side : Even 0.
    {
      per reflexionem divisibility.reflection.
    }
    disj &side, _.
  - match p with | | p' by IH end per Nat.induction.
    + lemma side : Odd (+ Nat.One).
      {
        simpl Odd in |- *.
        exists 0.
        quod idem est.
      }
      disj _, &side.
    + match IH with | even | odd end.
      * lemma side : Odd (+ Nat.Successor &p').
        {
          simpl Even, Divides in even.
          match even with | k e end.
          simpl Odd in |- *.
          exists k.
          leibniz e, (addition.commutativity (+ &p') (+ Nat.One)) in |- *.
          quod idem est.
        }
        disj _, &side.
      * lemma side : Even (+ Nat.Successor &p').
        {
          simpl Odd in odd.
          match odd with | k e end.
          leibniz (addition.commutativity ((+ two) * &k) (+ Nat.One)) in &e.
          simpl Even in |- *.
          simpl Divides in |- *.
          exists ((+ Nat.One) + k).
          leibniz
            (multiplication.left.distributivity.over.addition
                (+ two)
                (+ Nat.One)
                k) in |- *.
          lemma facto
          : ((+ Nat.One) + (+ Nat.One)) + ((+ two) * &k)
          = (+ (Nat.Successor &p')).
          {
            leibniz (addition.associativity
                        (+ Nat.One)
                        (+ Nat.One)
                        ((+ two) * k)) in |- *.
            leibniz e in |- *.
            quod idem est.
          }
          ipso facto.
        }
        disj &side, _.
Qed.

Module even. (* Nat0.Law.parity.even *)

Module addition. (* Nat0.Law.parity.even.addition *)

(* Nat0.Law.parity.even.addition.closure *)
Theorem closure
  : \forall {m : Nat0} {n : Nat0}, Even m -> Even n -> Even (m + n).
Proof.
  intros m n h1 h2.
  simpl Even in h1, h2 |- *.
  ipso (divisibility.addition.closure h1 h2).
Qed.

End addition. (* Nat0.Law.parity.even.addition *)

(* Nat0.Law.parity.even.reflection *)
Theorem reflection : \forall (n : Nat0), test.even n = true \Biconditional Even n.
Proof.
  intros n.
  simpl test.even, Even in |- *.
  ipso (divisibility.reflection (+ two) n).
Qed.


End even. (* Nat0.Law.parity.even *)

Module odd. (* Nat0.Law.parity.odd *)

Module addition. (* Nat0.Law.parity.odd.addition *)

(* Nat0.Law.parity.odd.addition.evenness *)
Theorem evenness
  : \forall {m : Nat0} {n : Nat0}, Odd m -> Odd n -> Even (m + n).
Proof.
  intros m n h1 h2.
  simpl Odd in h1, h2.
  simpl Even in |- *.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  leibniz (addition.commutativity ((+ two) * &k1) (+ Nat.One)) in &e1.
  leibniz (addition.commutativity ((+ two) * &k2) (+ Nat.One)) in &e2.
  simpl Divides in |- *.
  exists ((+ Nat.One) + (k1 + k2)).
  symm in e1, e2.
  leibniz e1, e2 in |- *.
  leibniz (multiplication.left.distributivity.over.addition
              (+ two)
              (+ Nat.One)
              (k1 + k2)) in |- *.
  leibniz (multiplication.left.distributivity.over.addition
              (+ two)
              k1
              k2) in |- *.
  lemma facto
  : ((+ Nat.One) + (+ Nat.One)) + (((+ two) * &k1) + ((+ two) * &k2))
  = ((+ Nat.One) + ((+ two) * &k1)) + ((+ Nat.One) + ((+ two) * &k2)).
  {
    leibniz (addition.interchange
                (+ Nat.One) ((+ two) * k1)
                (+ Nat.One) ((+ two) * k2)) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End addition. (* Nat0.Law.parity.odd.addition *)

(* Nat0.Law.parity.odd.reflection *)
Theorem reflection : \forall (n : Nat0), test.odd n = true \Biconditional Odd n.
Proof.
  intros n.
  simpl test.odd in |- *.
  divide et impera.
  - intro e.
    let proof law7 := Setoid.Decidable.reflection (n %. two) (+ Nat.One).
    modus aequans
      &law7,
      e
    |- r1.
    simpl Odd in |- *.
    exists (n /. two).
    let proof r := division.dividend.reconstruction n two.
    leibniz r1 in r.
    leibniz (multiplication.commutativity
              (+ two)
              (n /. two)) in |- *.
    ipso r.
  - intro h.
    simpl Odd in h.
    match h with | k hk end.
    lemma witness
    : ((k * (+ two)) + (+ Nat.One) = n)
      \Conjunction (+ Nat.One) < (+ two).
    {
      divide et impera.
      - leibniz (multiplication.commutativity k (+ two)) in |- *.
        ipso hk.
      - simpl ( _ < _ ) in |- *.
        exists Nat.One.
        quod idem est.
    }
    match (division.uniqueness n two k (+ Nat.One) witness) with | _ rest end.
    match (Setoid.Decidable.reflection
            (n %. two)
            (+ Nat.One)) with
    | _ back
    end.
    ipso (back rest).
Qed.


End odd. (* Nat0.Law.parity.odd *)

(* Nat0.Law.parity.exclusion *)
Theorem exclusion : \forall (n : Nat0), \neg (Even n \Conjunction Odd n).
Proof.
  intros n.
  simpl (\neg _) in |- *.
  intro h.
  match h with | he ho end.
  simpl Even in he.
  modus aequans (divisibility.remainder n two), he |- zero.
  match (parity.odd.reflection n) with | _ back end.
  let proof o := back ho.
  simpl test.odd in o.
  let proof law8 := Setoid.Decidable.reflection (n %. two) (+ Nat.One).
  modus aequans
    &law8,
    o
  |- one.
  leibniz zero in one.
  ex one quodlibet.
Qed.

End parity. (* Nat0.Law.parity *)

Module fibonacci. (* Nat0.Law.fibonacci *)

(* Nat0.Law.fibonacci.zero *)
Theorem zero : fibonacci 0 = 0.
Proof.
  quod idem est.
Qed.

(* Nat0.Law.fibonacci.one *)
Theorem one : fibonacci (+ Nat.One) = + Nat.One.
Proof.
  quod idem est.
Qed.

(* Nat0.Law.fibonacci.recurrence *)
Theorem recurrence
  : \forall (n : Nat0), fibonacci (\increment (\increment n)) = fibonacci (\increment n) + fibonacci n.
Proof.
  intros n.
  match n with | | p end; try? [quod idem est].
  simpl in |- *.
  leibniz (addition.commutativity
            (\pi_1 (fibonacci_pair p))
            (\pi_2 (fibonacci_pair p))) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.fibonacci.monotonicity *)
Theorem monotonicity : \forall (n : Nat0), fibonacci n <= fibonacci (\increment n).
Proof.
  intros n.
  match n with | | p end.
  - simpl in |- *.
    simpl ( _ <= _ ) in |- *.
    lemma below : 0 < + Nat.One.
    {
      simpl ( _ < _ ) in |- *.
      exists Nat.One.
      quod idem est.
    }
    disj _, &below.
  - simpl in |- *.
    match p with | | q end.
    + simpl in |- *.
      simpl ( _ <= _ ) in |- *.
      ipso ((refl (+ Nat.One)) \disj _).
    + simpl in |- *.
      let proof facto := addition.right.order.extensivity
        (\pi_1 (fibonacci_pair q))
        (\pi_2 (fibonacci_pair q)).
      ipso facto.
Qed.

(* Nat0.Law.fibonacci.coprimality *)
Theorem coprimality : \forall (n : Nat0), Coprime (fibonacci n) (fibonacci (\increment n)).
Proof.
  intros n.
  simpl Coprime in |- *.
  lemma core
  : \forall (p : Nat) (d : Nat0),
      Divides d (\pi_1 (fibonacci_pair p))
      -> Divides d (\pi_2 (fibonacci_pair p))
      -> Divides d (+ Nat.One).
  {
    intros p.
    match p with | | q by IH end per Nat.induction.
    - ut supra.
    - intros d h1 h2.
      simpl in h1, h2.
      leibniz (addition.commutativity
                (\pi_1 (fibonacci_pair q))
                (\pi_2 (fibonacci_pair q))) in h2.
      ipso (IH d (divisibility.addition.cancellation h1 h2) h1).
  }
  match n with | | p end; try? [quod idem est].
  let proof g1 := gcd.left.divisibility (fibonacci (+ p)) (fibonacci (\increment (+ p))).
  let proof g2 := gcd.right.divisibility (fibonacci (+ p)) (fibonacci (\increment (+ p))).
  let proof unit := &core p (gcd (fibonacci (+ p)) (fibonacci (\increment (+ p)))) g1 g2.
  let proof facto := divisibility.antisymmetry
    unit
    (divisibility.bottom (gcd (fibonacci (+ p)) (fibonacci (\increment (+ p))))).
  ipso facto.
Qed.

(* Nat0.Law.fibonacci.addition *)
Theorem addition
  : \forall (m : Nat0) (n : Nat0),
      fibonacci (\increment (m + n))
      = (fibonacci (\increment m) * fibonacci (\increment n)) + (fibonacci m * fibonacci n).
Proof.
  intros m n.
  match n with | | p end.
  - leibniz (addition.right.identity m) in |- *.
    let proof f1
      : fibonacci (\increment 0) = + Nat.One
      := refl (+ Nat.One).
    leibniz f1 in |- *.
    leibniz fibonacci.zero in |- *.
    leibniz (multiplication.right.identity (fibonacci (\increment m))) in |- *.
    match (multiplication.annihilativity (fibonacci m)) with | _ none end.
    leibniz none in |- *.
    leibniz (addition.right.identity (fibonacci (\increment m))) in |- *.
    quod idem est.
  - lemma core
    : \forall (q : Nat) (a : Nat0),
        fibonacci (\increment (a + (+ q)))
        = (fibonacci (\increment a) * fibonacci (\increment (+ q))) + (fibonacci a * fibonacci (+ q)).
    {
      intros q.
      match q with | | q' by IH end per Nat.induction.
      - intro a.
        lemma shift : a + (+ Nat.One) = (\increment a).
        {
          leibniz (addition.commutativity a (+ Nat.One)) in |- *.
          leibniz <- (incrementation.specification a) in |- *.
          quod idem est.
        }
        leibniz &shift in |- *.
        leibniz (fibonacci.recurrence a) in |- *.
        let proof f2
          : fibonacci (\increment (+ Nat.One)) = + Nat.One
          := refl (+ Nat.One).
        leibniz f2 in |- *.
        leibniz fibonacci.one in |- *.
        leibniz (multiplication.right.identity (fibonacci (\increment a))) in |- *.
        leibniz (multiplication.right.identity (fibonacci a)) in |- *.
        quod idem est.
      - intro a.
        lemma shift : a + (+ (Nat.Successor q')) = (\increment a) + (+ q').
        {
          let proof s
            : (+ (Nat.Successor q')) = (+ Nat.One) + (+ q')
            := incrementation.specification (+ q').
          leibniz s in |- *.
          leibniz <- (addition.associativity a (+ Nat.One) (+ q')) in |- *.
          leibniz (addition.commutativity a (+ Nat.One)) in |- *.
          leibniz <- (incrementation.specification a) in |- *.
          quod idem est.
        }
        leibniz &shift in |- *.
        leibniz (IH (\increment a)) in |- *.
        leibniz (fibonacci.recurrence a) in |- *.
        let proof ea
          : fibonacci (\increment (+ (Nat.Successor q')))
            = fibonacci (\increment (+ q')) + fibonacci (+ q')
          := fibonacci.recurrence (+ q').
        let proof eb
          : fibonacci (+ (Nat.Successor q')) = fibonacci (\increment (+ q'))
          := refl (fibonacci (\increment (+ q'))).
        leibniz ea in |- *.
        leibniz eb in |- *.
        leibniz (multiplication.right.distributivity.over.addition
                  (fibonacci (\increment (+ q'))) (fibonacci (\increment a)) (fibonacci a)) in |- *.
        leibniz (multiplication.left.distributivity.over.addition
                  (fibonacci (\increment a)) (fibonacci (\increment (+ q'))) (fibonacci (+ q'))) in |- *.
        leibniz (addition.associativity
                  (fibonacci (\increment a) * fibonacci (\increment (+ q')))
                  (fibonacci a * fibonacci (\increment (+ q')))
                  (fibonacci (\increment a) * fibonacci (+ q'))) in |- *.
        leibniz (addition.associativity
                  (fibonacci (\increment a) * fibonacci (\increment (+ q')))
                  (fibonacci (\increment a) * fibonacci (+ q'))
                  (fibonacci a * fibonacci (\increment (+ q')))) in |- *.
        leibniz (addition.commutativity
                  (fibonacci a * fibonacci (\increment (+ q')))
                  (fibonacci (\increment a) * fibonacci (+ q'))) in |- *.
        quod idem est.
    }
    ipso (&core p m).
Qed.

(* Nat0.Law.fibonacci.divisibility *)
Theorem divisibility
  : \forall (m : Nat0) (n : Nat0), Divides m n -> Divides (fibonacci m) (fibonacci n).
Proof.
  intros m n h.
  simpl Divides in h.
  match h with | k e end.
  leibniz <- e in |- *.
  lemma core : \forall (c : Nat0) (j : Nat0), Divides (fibonacci (\increment c)) (fibonacci ((\increment c) * j)).
  {
    intros c j.
    match j with | | q end.
    - match (multiplication.annihilativity (\increment c)) with | _ none end.
      leibniz none in |- *.
      leibniz fibonacci.zero in |- *.
      ipso (divisibility.top (fibonacci (\increment c))).
    - match q with | | q' by IH end per Nat.induction.
      + leibniz (multiplication.right.identity (\increment c)) in |- *.
        ipso (divisibility.reflexivity (fibonacci (\increment c))).
      + lemma index : (\increment c) * (+ (Nat.Successor q')) = (\increment (((\increment c) * (+ q')) + c)).
        {
          let proof s
            : (+ (Nat.Successor q')) = (+ Nat.One) + (+ q')
            := incrementation.specification (+ q').
          leibniz s in |- *.
          leibniz (addition.commutativity (+ Nat.One) (+ q')) in |- *.
          leibniz (multiplication.left.distributivity.over.addition (\increment c) (+ q') (+ Nat.One))
            in |- *.
          leibniz (multiplication.right.identity (\increment c)) in |- *.
          leibniz (incrementation.specification (((\increment c) * (+ q')) + c)) in |- *.
          leibniz (incrementation.specification c) in |- *.
          leibniz (addition.left.commutativity (((+ Nat.One) + c) * (+ q')) (+ Nat.One) c)
            in |- *.
          quod idem est.
        }
        leibniz &index in |- *.
        leibniz (fibonacci.addition ((\increment c) * (+ q')) c) in |- *.
        let proof d1
          := divisibility.multiplication.closure
              (fibonacci (\increment c))
              (fibonacci (\increment c))
              (fibonacci (\increment ((\increment c) * (+ q'))))
              (divisibility.reflexivity (fibonacci (\increment c))).
        leibniz (multiplication.commutativity
                  (fibonacci (\increment c))
                  (fibonacci (\increment ((\increment c) * (+ q'))))) in d1.
        let proof d2
          := divisibility.multiplication.closure
              (fibonacci (\increment c))
              (fibonacci ((\increment c) * (+ q')))
              (fibonacci c)
              IH.
        ipso (divisibility.addition.closure d1 d2).
  }
  match m with | | r end.
  - simpl in |- *.
    ipso (divisibility.reflexivity 0).
  - match r with | | r' end.
    + ipso (&core 0 k).
    + ipso (&core (+ r') k).
Qed.

Module distributivity. (* Nat0.Law.fibonacci.distributivity *)

Module over. (* Nat0.Law.fibonacci.distributivity.over *)

(* Nat0.Law.fibonacci.distributivity.over.gcd *)
Theorem gcd
  : \forall (m : Nat0) (n : Nat0), fibonacci (gcd m n) = gcd (fibonacci m) (fibonacci n).
Proof.
  intros m n.
  lemma descent
  : Induction.Step
      (<)
      (fun (c : Nat0) .
        \forall (a : Nat0) (d : Nat0),
          Divides d (fibonacci a)
          -> Divides d (fibonacci c)
          -> Divides d (fibonacci (gcd a c))).
  {
    intros c recurse a d da dc.
    match &c with | | q end.
    - leibniz (gcd.zero a) in |- *.
      ipso da.
    - leibniz (gcd.recurrence a q) in |- *.
      lemma fb : Divides d (fibonacci ((a /. q) * (+ q))).
      {
        lemma multiple : Divides (+ q) ((a /. q) * (+ q)).
        {
          simpl Divides in |- *.
          exists (a /. q).
          leibniz (multiplication.commutativity (+ q) (a /. q)) in |- *.
          quod idem est.
        }
        let proof facto
          := divisibility.transitivity dc (fibonacci.divisibility (+ q) ((a /. q) * (+ q)) &multiple).
        ipso facto.
      }
      lemma last
      : \forall (r : Nat0),
          ((a /. q) * (+ q)) + (\increment r) = a -> Divides d (fibonacci (\increment r)).
      {
        intros r whole.
        lemma shift : ((a /. q) * (+ q)) + (\increment r) = (\increment (((a /. q) * (+ q)) + r)).
        {
          leibniz (incrementation.specification r) in |- *.
          leibniz (incrementation.specification (((a /. q) * (+ q)) + r)) in |- *.
          leibniz (addition.left.commutativity ((a /. q) * (+ q)) (+ Nat.One) r) in |- *.
          quod idem est.
        }
        leibniz &shift in whole.
        leibniz <- whole in da.
        leibniz (fibonacci.addition ((a /. q) * (+ q)) r) in da.
        leibniz (addition.commutativity
                  (fibonacci (\increment ((a /. q) * (+ q))) * fibonacci (\increment r))
                  (fibonacci ((a /. q) * (+ q)) * fibonacci r)) in da.
        let proof dp
          := divisibility.multiplication.closure
              d (fibonacci ((a /. q) * (+ q))) (fibonacci r) &fb.
        let proof dq := divisibility.addition.cancellation dp da.
        lemma unity : gcd d (fibonacci (\increment ((a /. q) * (+ q)))) = + Nat.One.
        {
          let proof g1
            := gcd.left.divisibility d (fibonacci (\increment ((a /. q) * (+ q)))).
          let proof g2
            := gcd.right.divisibility d (fibonacci (\increment ((a /. q) * (+ q)))).
          let proof g3 := divisibility.transitivity g1 &fb.
          let proof g4
            := gcd.universality
                (fibonacci ((a /. q) * (+ q)))
                (fibonacci (\increment ((a /. q) * (+ q))))
                (gcd d (fibonacci (\increment ((a /. q) * (+ q)))))
                g3 g2.
          let proof c1 := fibonacci.coprimality ((a /. q) * (+ q)).
          simpl Coprime in c1.
          leibniz c1 in g4.
          let proof facto := divisibility.antisymmetry
            g4
            (divisibility.bottom (gcd d (fibonacci (\increment ((a /. q) * (+ q)))))).
          ipso facto.
        }
        let proof facto := gcd.multiplication.cancellation
          d (fibonacci (\increment ((a /. q) * (+ q)))) (fibonacci (\increment r)) dq &unity.
        ipso facto.
      }
      lemma dr : Divides d (fibonacci (a %. q)).
      {
        let proof whole := division.dividend.reconstruction a q.
        match (a %. q) with | | s end |- rest.
        - leibniz fibonacci.zero in |- *.
          ipso (divisibility.top d).
        - match s with | | s' end.
          + ipso (&last 0 whole).
          + ipso (&last (+ s') whole).
      }
      let proof facto := recurse (a %. q) (division.remainder.boundedness a q) (+ q) d dc &dr.
      ipso facto.
  }
  let proof below
    := Accessible.recursion &descent n (order.strict.wellfoundedness n)
        m
        (gcd (fibonacci m) (fibonacci n))
        (gcd.left.divisibility (fibonacci m) (fibonacci n))
        (gcd.right.divisibility (fibonacci m) (fibonacci n)).
  let proof above
    := gcd.universality
        (fibonacci m) (fibonacci n) (fibonacci (gcd m n))
        (fibonacci.divisibility (gcd m n) m (gcd.left.divisibility m n))
        (fibonacci.divisibility (gcd m n) n (gcd.right.divisibility m n)).
  ipso (divisibility.antisymmetry above below).
Qed.

End over. (* Nat0.Law.fibonacci.distributivity.over *)

End distributivity. (* Nat0.Law.fibonacci.distributivity *)

End fibonacci. (* Nat0.Law.fibonacci *)

Module narrowing. (* Nat0.Law.narrowing *)

Module nat. (* Nat0.Law.narrowing.nat *)

(* Nat0.Law.narrowing.nat.retraction *)
Theorem retraction
  : \forall (p : Nat), convert.into.nat (+ p) = Some p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Nat0.Law.narrowing.nat.specification *)
Theorem specification
  : \forall (n : Nat0) (p : Nat), convert.into.nat n = Some p \Biconditional n = + p.
Proof.
  intros n p.
  divide et impera.
  - intro e.
    match n with | Zero | Positive q end; try? [quod est absurdum].
    simpl convert.into.nat in e.
    let proof f := Option.Law.some.injectivity e.
    leibniz f in |- *.
    quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat.retraction p).
Qed.

(* Nat0.Law.narrowing.nat.failure *)
Theorem failure
  : \forall (n : Nat0), convert.into.nat n = None \Biconditional n = 0.
Proof.
  intro n.
  divide et impera.
  - intro e.
    match n with | Zero | Positive q end; try [quod idem est | quod est absurdum].
  - intro e.
    leibniz e in |- *.
    quod idem est.
Qed.

End nat. (* Nat0.Law.narrowing.nat *)

End narrowing. (* Nat0.Law.narrowing *)

Module successor. (* Nat0.Law.successor *)

(* Nat0.Law.successor.specification *)
Theorem specification : \forall (n : Nat0), (+ (successor n)) = n + (+ Nat.One).
Proof.
  intro n.
  match &n with | | p end; try? [quod idem est].
  simpl successor in |- *.
  simpl in |- *.
  leibniz (Nat.Law.addition.commutativity &p Nat.One) in |- *.
  quod idem est.
Qed.

End successor. (* Nat0.Law.successor *)

(* [append.bit bit n] divided by two gives [n], and the bit as [1] or [0]. *)
(* Nat0.Law.appending_division *)
Local Lemma appending_division
  : \forall (bit : Bool) (n : Nat0),
      (append.bit bit n /. two = n)
      \Conjunction (append.bit bit n %. two = match bit with | true => + Nat.One | false => 0 end).
Proof.
  intros bit n.
  let proof twice := multiplication.right.doubling &n.
  match &bit with | true | false end.
  -
    lemma sum : &n * (+ two) + (+ Nat.One) = append.bit true &n.
    {
      leibniz &twice, (addition.commutativity (&n + &n) (+ Nat.One)) in |- *.
      simpl append.bit in |- *.
      ipso (incrementation.specification (&n + &n)).
    }
    lemma below : (+ Nat.One) < + two.
    {
      simpl LessThan in |- *.
      exists Nat.One.
      quod idem est.
    }
    let proof facto
      := division.uniqueness (append.bit true &n) two &n (+ Nat.One) (&sum \conj &below).
    ipso facto.
  -
    lemma sum : &n * (+ two) + 0 = append.bit false &n.
    {
      leibniz (addition.right.identity (&n * (+ two))), &twice in |- *.
      quod idem est.
    }
    let proof facto
      := division.uniqueness (append.bit false &n) two &n 0
          (&sum \conj (addition.right.order.positivity 0 two)).
    ipso facto.
Qed.

Module halving. (* Nat0.Law.halving *)

(* Nat0.Law.halving.retraction *)
Theorem retraction
  : \forall (bit : Bool) (n : Nat0), halve (append.bit bit n) = n.
Proof.
  intros bit n.
  simpl halve in |- *.
  match (appending_division &bit &n) with | quotient _ end.
  ipso &quotient.
Qed.

(* [halve n] and [halve (\increment n)] are the two halves of [n], the smaller first. *)
(* Nat0.Law.halving.partition *)
Theorem partition : \forall (n : Nat0), halve n + halve (\increment n) = n.
Proof.
  intro n.
  match &n with | Zero | Positive p end.
  - quod idem est.
  - match &p with | One | Successor (p' by IH) end per Nat.induction.
    + quod idem est.
    + lemma shift : \increment (\increment (+ &p')) = (+ &p') + (+ two).
      {
        euclid \increment (\increment (+ &p'))
          = (+ Nat.One) + (\increment (+ &p')) per incrementation.specification (\increment (+ &p'))
          = (+ Nat.One) + ((+ Nat.One) + (+ &p')) per incrementation.specification (+ &p')
          = ((+ Nat.One) + (+ Nat.One)) + (+ &p')
            per addition.associativity (+ Nat.One) (+ Nat.One) (+ &p')
          = (+ two) + (+ &p') per definitionem
          = (+ &p') + (+ two) per addition.commutativity (+ two) (+ &p').
      }
      lemma two_more : halve (\increment (\increment (+ &p'))) = halve (+ &p') + (+ Nat.One).
      {
        simpl halve in |- *.
        leibniz &shift in |- *.
        ipso (division.translation (+ &p') two).
      }
      lemma one_more : (+ &p') + (+ Nat.One) = (\increment (+ &p')).
      {
        euclid (+ &p') + (+ Nat.One)
          = (+ Nat.One) + (+ &p') per addition.commutativity (+ &p') (+ Nat.One)
          = \increment (+ &p') per incrementation.specification (+ &p').
      }
      lemma facto : halve (\increment (+ &p')) + halve (\increment (\increment (+ &p'))) = (\increment (+ &p')).
      {
        euclid halve (\increment (+ &p')) + halve (\increment (\increment (+ &p')))
          = halve (\increment (+ &p')) + (halve (+ &p') + (+ Nat.One)) per &two_more
          = halve (+ &p') + (halve (\increment (+ &p')) + (+ Nat.One))
            per addition.left.commutativity (halve (\increment (+ &p'))) (halve (+ &p')) (+ Nat.One)
          = (halve (+ &p') + halve (\increment (+ &p'))) + (+ Nat.One)
            per addition.associativity (halve (+ &p')) (halve (\increment (+ &p'))) (+ Nat.One)
          = (+ &p') + (+ Nat.One) per &IH
          = \increment (+ &p') per &one_more.
      }
      ipso facto.
Qed.

Module doubling. (* Nat0.Law.halving.doubling *)

(* Twice [halve n] is [n] without its lowest bit. *)
(* Nat0.Law.halving.doubling.boundedness *)
Theorem boundedness : \forall (n : Nat0), halve n + halve n <= n.
Proof.
  intro n.
  let proof whole := division.dividend.reconstruction &n two.
  let proof twice := multiplication.right.doubling (&n /. two).
  leibniz &twice, (addition.commutativity (&n /. two + &n /. two) (&n %. two)) in &whole.
  let proof grow := addition.right.order.extensivity (&n %. two) (&n /. two + &n /. two).
  leibniz &whole in &grow.
  simpl halve in |- *.
  ipso &grow.
Qed.

End doubling. (* Nat0.Law.halving.doubling *)

Module strict. (* Nat0.Law.halving.strict *)

(* Nat0.Law.halving.strict.boundedness *)
Theorem boundedness : \forall (p : Nat), halve (+ p) < + p.
Proof.
  intro p.
  let proof r := division.dividend.reconstruction (+ &p) two.
  simpl halve in |- *.
  match ((+ &p) /. two) with | Zero | Positive q end |- e.
  -
    ipso (addition.right.order.positivity 0 &p).
  -
    let proof twice := multiplication.right.doubling (+ &q).
    leibniz &twice in &r.
    simpl LessThan in |- *.
    match ((+ &p) %. two) with | Zero | Positive s end |- f.
    +
      leibniz (addition.right.identity ((+ &q) + (+ &q))) in &r.
      exists &q.
      ipso &r.
    +
      leibniz (addition.associativity (+ &q) (+ &q) (+ &s)) in &r.
      exists (&q + &s)%n.
      ipso &r.
Qed.

End strict. (* Nat0.Law.halving.strict *)

End halving. (* Nat0.Law.halving *)

(* The laws of [shift.left] and [shift.right]. *)
Module shifting. (* Nat0.Law.shifting *)

(* Nat0.Law.shifting.retraction *)
Theorem retraction
  : \forall (n : Nat0) (k : Nat0), shift.right (shift.left n k) k = n.
Proof.
  intros n k.
  match &k with | | k' end.
  -
    simpl shift.left, shift.right in |- *.
    simpl in |- *.
    ipso (multiplication.right.identity &n).
  -
    simpl shift.left, shift.right in |- *.
    simpl power in |- *.
    lemma sum
      : &n * (+ (two ^ &k')%n) + 0 = &n * (+ (two ^ &k')%n).
    {
      ipso (addition.right.identity (&n * (+ (two ^ &k')%n))).
    }
    match (division.uniqueness (&n * (+ (two ^ &k')%n))
      (two ^ &k')%n &n 0
      (&sum \conj (addition.right.order.positivity 0 (two ^ &k')%n)))
    with | quotient _ end.
    ipso &quotient.
Qed.

Module left. (* Nat0.Law.shifting.left *)

(* Nat0.Law.shifting.left.doubling *)
Theorem doubling
  : \forall (n : Nat0), shift.left n (+ Nat.One) = (+ two) * n.
Proof.
  intro n.
  simpl shift.left in |- *.
  simpl in |- *.
  ipso (multiplication.commutativity &n (+ two)).
Qed.

(* Nat0.Law.shifting.left.successor *)
Theorem successor
  : \forall (n : Nat0) (k : Nat),
      shift.left n (+ (Nat.Successor k))
      = shift.left ((+ two) * n) (+ k).
Proof.
  intros n k.
  lemma facto
    : &n * ((+ two) * (+ (two ^ &k)%n))
      = ((+ two) * &n) * (+ (two ^ &k)%n).
  {
    leibniz
      <- (multiplication.associativity
            &n (+ two) (+ (two ^ &k)%n)),
      (multiplication.commutativity &n (+ two))
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Nat0.Law.shifting.left.multiplication *)
Theorem multiplication
  : \forall (n : Nat0) (k : Nat0), shift.left n k = n * shift.left (+ Nat.One) k.
Proof.
  intros n k.
  simpl shift.left in |- *.
  leibniz (multiplication.left.identity ((+ two) ^ &k)) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.shifting.left.additivity *)
Theorem additivity
  : \forall (n : Nat0) (a : Nat0) (b : Nat0), shift.left n (a + b) = shift.left (shift.left n a) b.
Proof.
  intros n a b.
  simpl shift.left in |- *.
  leibniz
    (exponentiation.addition.homomorphism (+ two) &a &b),
    <- (multiplication.associativity
        &n ((+ two) ^ &a) ((+ two) ^ &b))
    in |- *.
  quod idem est.
Qed.

End left. (* Nat0.Law.shifting.left *)

Module right. (* Nat0.Law.shifting.right *)

(* Nat0.Law.shifting.right.successor *)
Theorem successor
  : \forall (n : Nat0) (i : Nat0), shift.right n (\increment i) = shift.right (halve n) i.
Proof.
  intros n i.
  match &i with | | k end; try? [quod idem est].
  simpl shift.right, halve, (\increment _), Nat0_increment, increment in |- *.
  leibniz (division.iteration &n two (two ^ &k)%n) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.shifting.right.quotient *)
Theorem quotient
  : \forall (n : Nat0) (k : Nat), shift.right n (+ k) = n /. (two ^ k)%n.
Proof.
  intros n k.
  quod idem est.
Qed.

(* Nat0.Law.shifting.right.additivity *)
Theorem additivity
  : \forall (n : Nat0) (a : Nat0) (b : Nat0),
      shift.right n (a + b) = shift.right (shift.right n a) b.
Proof.
  intros n a b.
  match &a with | | p end; match &b with | | q end; try? [quod idem est].
  simpl in |- *.
  leibniz
    (division.iteration &n (two ^ &p)%n (two ^ &q)%n),
    <- (positive.injectivity
        (simpl (exponentiation.addition.homomorphism (+ two) (+ &p) (+ &q))))
    in |- *.
  quod idem est.
Qed.

End right. (* Nat0.Law.shifting.right *)

End shifting. (* Nat0.Law.shifting *)

Module bit. (* Nat0.Law.bit *)

(* Nat0.Law.bit.absence *)
Theorem absence
  : \forall (i : Nat0), test.bit 0 i = false.
Proof.
  intro i.
  simpl test.bit, shift.right in |- *.
  match &i with | | k end; quod idem est.
Qed.

(* Nat0.Law.bit.parity *)
Theorem parity
  : \forall (bit : Bool) (n : Nat0), test.bit (append.bit bit n) 0 = bit.
Proof.
  intros bit n.
  simpl test.bit, shift.right, test.odd in |- *.
  match (appending_division &bit &n) with | _ remainder end.
  leibniz &remainder in |- *.
  match &bit with | | end; quod idem est.
Qed.

(* Nat0.Law.bit.successor *)
Theorem successor
  : \forall (bit : Bool) (n : Nat0) (i : Nat0),
      test.bit (append.bit bit n) (\increment i) = test.bit n i.
Proof.
  intros bit n i.
  simpl test.bit in |- *.
  leibniz (shifting.right.successor (append.bit &bit &n) &i), (halving.retraction &bit &n) in |- *.
  quod idem est.
Qed.

End bit. (* Nat0.Law.bit *)

(* What [false] does on each side of the three operations of [Bool]: it
 * absorbs under [\and], where no bit is kept, and is neutral under [\or] and
 * [\xor], where every bit is.
 *)
(* Nat0.Law.bitwise_and_left *)
Local Lemma bitwise_and_left : \forall (c : Bool), (false \and c) = (false \and c).
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.Law.bitwise_and_right *)
Local Lemma bitwise_and_right : \forall (b : Bool), (b \and false) = (false \and b).
Proof.
  intro b.
  match &b with | | end; quod idem est.
Qed.

(* Nat0.Law.bitwise_or_left *)
Local Lemma bitwise_or_left : \forall (c : Bool), (false \or c) = (true \and c).
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.Law.bitwise_or_right *)
Local Lemma bitwise_or_right : \forall (b : Bool), (b \or false) = (true \and b).
Proof.
  intro b.
  match &b with | | end; quod idem est.
Qed.

(* Nat0.Law.bitwise_xor_left *)
Local Lemma bitwise_xor_left : \forall (c : Bool), (false \xor c) = (true \and c).
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.Law.bitwise_xor_right *)
Local Lemma bitwise_xor_right : \forall (b : Bool), (b \xor false) = (true \and b).
Proof.
  intro b.
  match &b with | | end; quod idem est.
Qed.

Module appending. (* Nat0.Law.appending *)

(* Nat0.Law.appending.decomposition *)
Lemma decomposition : \forall (n : Nat0), append.bit (test.bit n 0) (halve n) = n.
Proof.
  intro n.
  let proof r := division.dividend.reconstruction &n two.
  let proof b := division.remainder.boundedness &n two.
  let proof twice := multiplication.right.doubling (&n /. two).
  leibniz &twice in &r.
  simpl test.bit, shift.right, test.odd, halve in |- *.
  match (&n %. two) with | Zero | Positive p end |- e.
  -
    let proof z
      : (Zero == (+ Nat.One)) = false
      := refl false.
    leibniz &z in |- *.
    simpl append.bit in |- *.
    leibniz (addition.right.identity ((&n /. two) + (&n /. two))) in &r.
    ipso &r.
  -
    lemma one : &p = Nat.One.
    {
      let proof c := modus aequans (positive.order.embedding &p two), &b.
      simpl Nat.LessThan in &c.
      match &c with | k f end.
      match &p with | One | Successor p' end; try? [quod idem est].
      simpl in &f.
      let proof g := Nat.Law.successor.injectivity &f.
      match &p' with | One | Successor p'' end; ex &g quodlibet.
    }
    leibniz &one in &r |- *.
    let proof u
      : ((+ Nat.One) == (+ Nat.One)) = true
      := refl true.
    leibniz &u in |- *.
    simpl in |- *.
    leibniz
      (incrementation.specification
        ((&n /. two) + (&n /. two))),
      (addition.commutativity
        (+ Nat.One) ((&n /. two) + (&n /. two)))
      in |- *.
    ipso &r.
Qed.

(* Every number is [0] or a number with a bit appended, the halved number
 * being the smaller.
 *)
(* Nat0.Law.appending.induction *)
Theorem induction
  : \forall (P : Nat0 -> \Prop),
      P 0 ->
      (\forall (bit : Bool) (n : Nat0), P n -> P (append.bit bit n)) ->
      \forall (n : Nat0), P n.
Proof.
  intros P zero step n.
  lemma descent : Induction.Step (<) &P.
  {
    intros x below.
    match &x with | | p end.
    - ipso &zero.
    - let proof h
        := &step (test.bit (+ &p) 0) (halve (+ &p))
          (&below (halve (+ &p)) (halving.strict.boundedness &p)).
      leibniz (appending.decomposition (+ &p)) in &h.
      ipso &h.
  }
  ipso (Accessible.recursion &descent &n (order.strict.wellfoundedness &n)).
Qed.

(* [and], [or] and [xor] run on fuel, and any fuel that covers the first
 * argument gives the same answer.
 *)
Module fuel. (* Nat0.Law.appending.fuel *)

(* Fuel [One] covers only the number one among the positives. *)
(* Nat0.Law.appending.fuel.exhaustion *)
Lemma exhaustion : \forall (p : Nat), + p <= + Nat.One -> p = Nat.One.
Proof.
  intros p h.
  simpl LessThanOrEqualTo in &h.
  match &h with | e | l end.
  - ipso (positive.injectivity &e).
  - simpl LessThan in &l.
    match &l with | k e end.
    simpl in &e.
    let proof f := positive.injectivity &e.
    match &p with | One | Successor p' end; ex &f quodlibet.
Qed.

(* One step keeps the halved argument within the remaining fuel. *)
(* Nat0.Law.appending.fuel.bound *)
Lemma bound
  : \forall (p : Nat) (f : Nat), + p <= + (Nat.Successor f) -> halve (+ p) <= + f.
Proof.
  intros p f h.
  let proof below := Closure.Reflexive.Law.right.absorption (halving.strict.boundedness &p) &h.
  lemma shifted : halve (+ &p) < (+ &f) + (+ Nat.One).
  {
    lemma facto : (+ &f) + (+ Nat.One) = + (Nat.Successor &f).
    {
      simpl in |- *.
      leibniz (Nat.Law.addition.commutativity &f Nat.One) in |- *.
      quod idem est.
    }
    leibniz &facto in |- *.
    ipso &below.
  }
  ipso (modus aequans (order.discreteness (halve (+ &p)) (+ &f)), &shifted).
Qed.

(* [halve] of one is zero. *)
(* Nat0.Law.appending.fuel.halving *)
Lemma halving : halve (+ Nat.One) = 0.
Proof.
  quod idem est.
Qed.

(* Any fuel that covers [m] gives the same answer, whatever [op] is. *)
(* Nat0.Law.appending.fuel.every_operation *)
Local Lemma every_operation
  : \forall (op : Bool -> Bool -> Bool) (keep : Bool) (f : Nat) (g : Nat) (m : Nat0) (n : Nat0),
      m <= + f -> m <= + g -> combine.bitwise.with_fuel op keep f m n
        = combine.bitwise.with_fuel op keep g m n.
Proof.
  intros op keep f.
  match &f with | One | Successor (f' by IH) end per Nat.induction.
  -
    intros g m n hf hg.
    match &m with | | p end.
    + match &g with | | g' end; quod idem est.
    + leibniz (appending.fuel.exhaustion &p &hf) in |- *.
      match &g with | | g' end; try? [quod idem est].
      simpl in |- *.
      leibniz appending.fuel.halving in |- *.
      match &g' with | | g'' end; quod idem est.
  -
    intros g m n hf hg.
    match &m with | | p end.
    + match &g with | | g' end; quod idem est.
    + match &g with | | g' end.
      * leibniz (appending.fuel.exhaustion &p &hg) in |- *.
        simpl in |- *.
        leibniz appending.fuel.halving in |- *.
        match &f' with | | f'' end; quod idem est.
      * simpl in |- *.
        leibniz
          (&IH &g' (halve (+ &p)) (halve &n)
            (appending.fuel.bound &p &f' &hf) (appending.fuel.bound &p &g' &hg))
          in |- *.
        quod idem est.
Qed.

(* Nat0.Law.appending.fuel.and *)
Lemma and
  : \forall (f : Nat) (g : Nat) (m : Nat0) (n : Nat0),
      m <= + f -> m <= + g -> and.with'.fuel f m n = and.with'.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation (\and) false).
Qed.

(* Nat0.Law.appending.fuel.or *)
Lemma or
  : \forall (f : Nat) (g : Nat) (m : Nat0) (n : Nat0),
      m <= + f -> m <= + g -> or.with'.fuel f m n = or.with'.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation (\or) true).
Qed.

(* Nat0.Law.appending.fuel.xor *)
Lemma xor
  : \forall (f : Nat) (g : Nat) (m : Nat0) (n : Nat0),
      m <= + f -> m <= + g -> xor.with'.fuel f m n = xor.with'.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation (\xor) true).
Qed.

(* The fuel [successor m] covers [m]. *)
(* Nat0.Law.appending.fuel.sufficiency *)
Lemma sufficiency : \forall (m : Nat0), m <= + (successor m).
Proof.
  intro m.
  leibniz (successor.specification &m), (addition.commutativity &m (+ Nat.One)) in |- *.
  ipso (addition.right.order.extensivity (+ Nat.One) &m).
Qed.

(* A bit appended to [m] gives a number that still covers [m]. *)
(* Nat0.Law.appending.fuel.extent *)
Lemma extent : \forall (bit : Bool) (m : Nat0), m <= append.bit bit m.
Proof.
  intros bit m.
  match &bit with | true | false end.
  - simpl append.bit in |- *.
    leibniz
      (incrementation.specification (&m + &m)),
      <- (addition.associativity (+ Nat.One) &m &m)
      in |- *.
    ipso (addition.right.order.extensivity ((+ Nat.One) + &m) &m).
  - simpl append.bit in |- *.
    ipso (addition.right.order.extensivity &m &m).
Qed.

(* Only [false] appended to [0] gives [0]. *)
(* Nat0.Law.appending.fuel.zero *)
Lemma zero
  : \forall (bit : Bool) (m : Nat0), append.bit bit m = 0 -> bit = false \Conjunction m = 0.
Proof.
  intros bit m e.
  match &bit with | true | false end.
  - simpl append.bit in &e.
    leibniz
      (incrementation.specification (&m + &m)),
      (addition.commutativity (+ Nat.One) (&m + &m))
      in &e.
    ex (addition.right.identity.absence (&m + &m) Nat.One &e) quodlibet.
  - simpl append.bit in &e.
    match (addition.conicality &m &m &e) with | z _ end.
    ipso ((Identity.reflexivity false) \conj &z).
Qed.

End fuel. (* Nat0.Law.appending.fuel *)

Module distributivity. (* Nat0.Law.appending.distributivity *)

Module over. (* Nat0.Law.appending.distributivity.over *)

Module combination. (* Nat0.Law.appending.distributivity.over.combination *)

(* A bit on each argument comes out as [op] of the two bits, for every [op]
 * whose value at [false] on the left is the one [keep] names.
 *)
(* Nat0.Law.appending.distributivity.over.combination.bitwise *)
Theorem bitwise
  : \forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (\forall (c : Bool), op false c = keep \and c) ->
      \forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
        append.bit (op b c) (combine.bitwise op keep m n)
        = combine.bitwise op keep (append.bit b m) (append.bit c n).
Proof.
  intros op keep left b c m n.
  simpl combine.bitwise in |- *.
  match (append.bit &b &m) with | Zero | Positive p end |- e.
  -
    match (appending.fuel.zero &b &m &e) with | first second end.
    leibniz &first, &second in |- *.
    simpl in |- *.
    leibniz (&left &c) in |- *.
    match &keep with | | end; quod idem est.
  -
    lemma step
      : combine.bitwise.with_fuel &op &keep (successor (+ &p)) (+ &p) (append.bit &c &n)
        = append.bit (&op (test.bit (+ &p) 0) (test.bit (append.bit &c &n) 0))
            (combine.bitwise.with_fuel &op &keep &p (halve (+ &p)) (halve (append.bit &c &n))).
    {
      quod idem est.
    }
    lemma reach : &m <= + &p.
    {
      leibniz <- &e in |- *.
      ipso (appending.fuel.extent &b &m).
    }
    leibniz &step, <- &e in |- *.
    leibniz
      (bit.parity &b &m), (bit.parity &c &n),
      (halving.retraction &b &m), (halving.retraction &c &n),
      (appending.fuel.every_operation &op &keep (successor &m) &p &m &n
        (appending.fuel.sufficiency &m) &reach)
      in |- *.
    quod idem est.
Qed.

End combination. (* Nat0.Law.appending.distributivity.over.combination *)

(* Nat0.Law.appending.distributivity.over.and *)
Theorem and
  : \forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      append.bit (b \and c) (m \and n) = append.bit b m \and append.bit c n.
Proof.
  let proof facto
    := appending.distributivity.over.combination.bitwise (\and) false bitwise_and_left.
  ipso facto.
Qed.

(* Nat0.Law.appending.distributivity.over.or *)
Theorem or
  : \forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      append.bit (b \or c) (m \or n) = append.bit b m \or append.bit c n.
Proof.
  let proof facto := appending.distributivity.over.combination.bitwise (\or) true bitwise_or_left.
  ipso facto.
Qed.

(* Nat0.Law.appending.distributivity.over.xor *)
Theorem xor
  : \forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      append.bit (b \xor c) (m \xor n) = append.bit b m \xor append.bit c n.
Proof.
  let proof facto
    := appending.distributivity.over.combination.bitwise (\xor) true bitwise_xor_left.
  ipso facto.
Qed.

End over. (* Nat0.Law.appending.distributivity.over *)

End distributivity. (* Nat0.Law.appending.distributivity *)

End appending. (* Nat0.Law.appending *)

(* A law of [op] on [Bool] is a law of [combine.bitwise op]: the laws below carry the
 * zero, the commutativity, the associativity and the diagonal over.
 *)
(* Nat0.Law.bitwise_left_zero *)
Local Lemma bitwise_left_zero
  : \forall (op : Bool -> Bool -> Bool) (keep : Bool) (n : Nat0),
      combine.bitwise op keep 0 n = combine.bitwise.rest keep n.
Proof.
  intros op keep n.
  quod idem est.
Qed.

(* The laws of [combine]. *)
Module combination. (* Nat0.Law.combination *)

Module bitwise. (* Nat0.Law.combination.bitwise *)

Module right. (* Nat0.Law.combination.bitwise.right *)

(* [0] on the right gives [n] or [0] as [keep] says, when [false] on either
 * side of [op] keeps or drops the other bit by the same [keep].
 *)
(* Nat0.Law.combination.bitwise.right.zero *)
Theorem zero
  : \forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (\forall (c : Bool), op false c = keep \and c) ->
      (\forall (b : Bool), op b false = keep \and b) ->
      \forall (n : Nat0), combine.bitwise op keep n 0 = combine.bitwise.rest keep n.
Proof.
  intros op keep left right n.
  match &n with | | b n' by IH end per appending.induction.
  - ipso (bitwise_left_zero &op &keep 0).
  -
    lemma zero : append.bit false 0 = 0.
    {
      quod idem est.
    }
    lemma split
      : combine.bitwise &op &keep (append.bit &b &n') 0
        = append.bit (&op &b false) (combine.bitwise &op &keep &n' 0).
    {
      leibniz
        (appending.distributivity.over.combination.bitwise &op &keep &left &b false &n' 0), &zero
        in |- *.
      quod idem est.
    }
    leibniz &split, &IH, (&right &b) in |- *.
    match &keep with | | end; quod idem est.
Qed.

End right. (* Nat0.Law.combination.bitwise.right *)

End bitwise. (* Nat0.Law.combination.bitwise *)

End combination. (* Nat0.Law.combination *)

(* Nat0.Law.bitwise_commutativity *)
Local Lemma bitwise_commutativity
  : \forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (\forall (c : Bool), op false c = keep \and c) ->
      (\forall (b : Bool), op b false = keep \and b) ->
      (\forall (b : Bool) (c : Bool), op b c = op c b) ->
      \forall (m : Nat0) (n : Nat0), combine.bitwise op keep m n = combine.bitwise op keep n m.
Proof.
  intros op keep left right commutes m.
  match &m with | | b m' by IH end per appending.induction.
  -
    intro n.
    leibniz
      (bitwise_left_zero &op &keep &n), (combination.bitwise.right.zero &op &keep &left &right &n)
      in |- *.
    quod idem est.
  -
    intro n.
    match &n with | | c n' by _ end per appending.induction.
    +
      leibniz
        (bitwise_left_zero &op &keep (append.bit &b &m')),
        (combination.bitwise.right.zero &op &keep &left &right (append.bit &b &m'))
        in |- *.
      quod idem est.
    +
      leibniz
        <- (appending.distributivity.over.combination.bitwise &op &keep &left &b &c &m' &n'),
        <- (appending.distributivity.over.combination.bitwise &op &keep &left &c &b &n' &m')
        in |- *.
      leibniz (&IH &n'), (&commutes &b &c) in |- *.
      quod idem est.
Qed.

(* Nat0.Law.bitwise_associativity *)
Local Lemma bitwise_associativity
  : \forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (\forall (c : Bool), op false c = keep \and c) ->
      (\forall (b : Bool), op b false = keep \and b) ->
      (\forall (b : Bool) (c : Bool) (d : Bool), op (op b c) d = op b (op c d)) ->
      \forall (m : Nat0) (n : Nat0) (o : Nat0),
        combine.bitwise op keep (combine.bitwise op keep m n) o
        = combine.bitwise op keep m (combine.bitwise op keep n o).
Proof.
  intros op keep left right associates m.
  match &m with | | b m' by IH end per appending.induction.
  -
    intros n o.
    leibniz
      (bitwise_left_zero &op &keep &n),
      (bitwise_left_zero &op &keep (combine.bitwise &op &keep &n &o))
      in |- *.
    match &keep with | | end.
    + quod idem est.
    + simpl combine.bitwise.rest in |- *.
      ipso (bitwise_left_zero &op false &o).
  -
    intros n o.
    match &n with | | c n' by _ end per appending.induction.
    +
      leibniz
        (combination.bitwise.right.zero &op &keep &left &right (append.bit &b &m')),
        (bitwise_left_zero &op &keep &o)
        in |- *.
      match &keep with | | end; try? [quod idem est].
      simpl combine.bitwise.rest in |- *.
      leibniz
        (bitwise_left_zero &op false &o),
        (combination.bitwise.right.zero &op false &left &right (append.bit &b &m'))
        in |- *.
      quod idem est.
    +
      match &o with | | d o' by _ end per appending.induction.
      *
        leibniz
          (combination.bitwise.right.zero &op &keep &left &right
            (combine.bitwise &op &keep (append.bit &b &m') (append.bit &c &n'))),
          (combination.bitwise.right.zero &op &keep &left &right (append.bit &c &n'))
          in |- *.
        match &keep with | | end; try? [quod idem est].
        simpl combine.bitwise.rest in |- *.
        leibniz
          (combination.bitwise.right.zero &op false &left &right (append.bit &b &m'))
          in |- *.
        quod idem est.
      *
        leibniz
          <- (appending.distributivity.over.combination.bitwise &op &keep &left &b &c &m' &n'),
          <- (appending.distributivity.over.combination.bitwise &op &keep &left (&op &b &c) &d
              (combine.bitwise &op &keep &m' &n') &o'),
          <- (appending.distributivity.over.combination.bitwise &op &keep &left &c &d &n' &o'),
          <- (appending.distributivity.over.combination.bitwise &op &keep &left &b (&op &c &d) &m'
              (combine.bitwise &op &keep &n' &o'))
          in |- *.
        leibniz (&IH &n' &o'), (&associates &b &c &d) in |- *.
        quod idem est.
Qed.

(* Nat0.Law.bitwise_idempotence *)
Local Lemma bitwise_idempotence
  : \forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (\forall (c : Bool), op false c = keep \and c) ->
      (\forall (b : Bool), op b b = b) ->
      \forall (n : Nat0), combine.bitwise op keep n n = n.
Proof.
  intros op keep left idempotent n.
  match &n with | | b n' by IH end per appending.induction.
  -
    leibniz (bitwise_left_zero &op &keep 0) in |- *.
    match &keep with | | end; quod idem est.
  -
    leibniz
      <- (appending.distributivity.over.combination.bitwise &op &keep &left &b &b &n' &n')
      in |- *.
    leibniz &IH, (&idempotent &b) in |- *.
    quod idem est.
Qed.

(* Nat0.Law.bitwise_nilpotence *)
Local Lemma bitwise_nilpotence
  : \forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (\forall (c : Bool), op false c = keep \and c) ->
      (\forall (b : Bool), op b b = false) ->
      \forall (n : Nat0), combine.bitwise op keep n n = 0.
Proof.
  intros op keep left nilpotent n.
  match &n with | | b n' by IH end per appending.induction.
  -
    leibniz (bitwise_left_zero &op &keep 0) in |- *.
    match &keep with | | end; quod idem est.
  -
    leibniz
      <- (appending.distributivity.over.combination.bitwise &op &keep &left &b &b &n' &n')
      in |- *.
    leibniz &IH, (&nilpotent &b) in |- *.
    quod idem est.
Qed.

Module bitwise. (* Nat0.Law.bitwise *)

Module and. (* Nat0.Law.bitwise.and *)

(* Nat0.Law.bitwise.and.annihilativity *)
Theorem annihilativity
  : \forall (n : Nat0), (0 \and n = 0) \Conjunction (n \and 0 = 0).
Proof.
  intro n.
  let proof facto
    := (bitwise_left_zero (\and) false &n) \conj
        (combination.bitwise.right.zero (\and) false bitwise_and_left bitwise_and_right &n).
  ipso facto.
Qed.

(* Nat0.Law.bitwise.and.commutativity *)
Theorem commutativity
  : \forall (m : Nat0) (n : Nat0), m \and n = n \and m.
Proof.
  let proof facto
    := bitwise_commutativity (\and) false bitwise_and_left bitwise_and_right
        Bool.Law.and.commutativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.and.associativity *)
Theorem associativity
  : \forall (m : Nat0) (n : Nat0) (o : Nat0),
      (m \and n) \and o = m \and (n \and o).
Proof.
  let proof facto
    := bitwise_associativity (\and) false bitwise_and_left bitwise_and_right
        Bool.Law.and.associativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.and.idempotence *)
Theorem idempotence
  : \forall (n : Nat0), n \and n = n.
Proof.
  let proof facto
    := bitwise_idempotence (\and) false bitwise_and_left Bool.Law.and.idempotence.
  ipso facto.
Qed.

Module remainder. (* Nat0.Law.bitwise.and.remainder *)

(* The Mersenne number [2^k - 1], whose [k] binary digits are all [1]. *)
(* Nat0.Law.bitwise.and.remainder.mersenne *)
(* [Nat -> Nat0] *)
Local Fixpoint mersenne (k : Nat) : Nat0 :=
  match k with
  | Nat.One          => + Nat.One
  | Nat.Successor k' => append.bit true (mersenne k')
  end.

(* Nat0.Law.bitwise.and.remainder.succession *)
Local Lemma succession
  : \forall (k : Nat), mersenne k + (+ Nat.One) = + (two ^ k)%n.
Proof.
  intros k.
  match k with | | k' by IH end per Nat.induction.
  - quod idem est.
  - lemma next : mersenne (Nat.Successor &k') = append.bit true (mersenne &k').
    { quod idem est. }
    lemma twice : + (two ^ Nat.Successor &k')%n = (+ (two ^ &k')%n) + (+ (two ^ &k')%n).
    { quod idem est. }
    leibniz &next, &twice, <- &IH in |- *.
    simpl append.bit in |- *.
    leibniz
      (incrementation.specification (mersenne &k' + mersenne &k')),
      (addition.commutativity (+ Nat.One) (mersenne &k' + mersenne &k')),
      (addition.associativity (mersenne &k') (mersenne &k') (+ Nat.One)),
      (addition.associativity (mersenne &k') (mersenne &k' + (+ Nat.One)) (+ Nat.One)),
      (addition.associativity (mersenne &k') (+ Nat.One) (mersenne &k' + (+ Nat.One))),
      (addition.commutativity (+ Nat.One) (mersenne &k' + (+ Nat.One)))
      in |- *.
    quod idem est.
Qed.

(* Nat0.Law.bitwise.and.remainder.rearrangement *)
Local Lemma rearrangement
  : \forall (a : Nat0) (r : Nat0), (a + a) + (r + r) = (a + r) + (a + r).
Proof.
  intros a r.
  leibniz
    (addition.associativity &a &a (&r + &r)),
    <- (addition.associativity &a &r &r),
    (addition.commutativity (&a + &r) &r),
    <- (addition.associativity &a &r (&a + &r))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Law.bitwise.and.remainder.appending *)
Local Lemma appending
  : \forall (b : Bool) (a : Nat0) (r : Nat0),
      (a + a) + append.bit b r = append.bit b (a + r).
Proof.
  intros b a r.
  match &b with | | end; simpl append.bit in |- *.
  - leibniz
      (incrementation.specification (&r + &r)),
      (incrementation.specification ((&a + &r) + (&a + &r))),
      <- (rearrangement &a &r),
      <- (addition.associativity (&a + &a) (+ Nat.One) (&r + &r)),
      (addition.commutativity (&a + &a) (+ Nat.One)),
      (addition.associativity (+ Nat.One) (&a + &a) (&r + &r))
      in |- *.
    quod idem est.
  - ipso (rearrangement &a &r).
Qed.

(* Nat0.Law.bitwise.and.remainder.boundedness *)
Local Lemma boundedness
  : \forall (b : Bool) (r : Nat0) (d : Nat0), r < d -> append.bit b r < d + d.
Proof.
  intros b r d h.
  match &b with | | end; simpl append.bit in |- *.
  - ipso (order.doubling &r &d &h).
  - ipso (order.strict.transitivity
            (incrementation.order.extensivity (&r + &r))
            (order.doubling &r &d &h)).
Qed.

(* A bit appended to [h] is appended to its remainder modulo [d], once the
 * divisor is doubled.
 *)
(* Nat0.Law.bitwise.and.remainder.doubling *)
Local Lemma doubling
  : \forall (b : Bool) (h : Nat0) (d : Nat),
      append.bit b h %. (two * d)%n = append.bit b (h %. d).
Proof.
  intros b h d.
  lemma twice : + (two * &d)%n = (+ &d) + (+ &d).
  { quod idem est. }
  lemma sum : (&h /. &d) * (+ (two * &d)%n) + append.bit &b (&h %. &d) = append.bit &b &h.
  {
    leibniz &twice,
      (multiplication.left.distributivity.over.addition (&h /. &d) (+ &d) (+ &d)),
      (appending &b (&h /. &d * (+ &d)) (&h %. &d)),
      (division.dividend.reconstruction &h &d)
      in |- *.
    quod idem est.
  }
  lemma bound : append.bit &b (&h %. &d) < + (two * &d)%n.
  {
    leibniz &twice in |- *.
    ipso (boundedness &b (&h %. &d) (+ &d) (division.remainder.boundedness &h &d)).
  }
  let proof u := division.uniqueness (append.bit &b &h) (two * &d)%n
                   (&h /. &d) (append.bit &b (&h %. &d)) (&sum \conj &bound).
  match &u with | _ r end.
  ipso &r.
Qed.

(* Nat0.Law.bitwise.and.remainder.unity *)
Local Lemma unity : \forall (h : Nat0), h %. Nat.One = 0.
Proof.
  intros h.
  lemma sum : &h * (+ Nat.One) + 0 = &h.
  {
    leibniz (addition.right.identity (&h * (+ Nat.One))),
      (multiplication.right.identity &h) in |- *.
    quod idem est.
  }
  let proof u := division.uniqueness &h Nat.One &h 0
                   (&sum \conj (incrementation.order.positivity 0)).
  match &u with | _ r end.
  ipso &r.
Qed.

(* Nat0.Law.bitwise.and.remainder.step *)
Local Lemma step
  : \forall (b : Bool) (h : Nat0) (m : Nat0) (d : Nat),
      h \and m = h %. d -> append.bit b h \and append.bit true m = append.bit b h %. (two * d)%n.
Proof.
  intros b h m d e.
  leibniz <- (appending.distributivity.over.and &b true &h &m),
    (doubling &b &h &d), &e in |- *.
  match &b with | | end; quod idem est.
Qed.

(* [n] with all but its [k] lowest bits cleared is its remainder modulo
 * [2^k].
 *)
(* Nat0.Law.bitwise.and.remainder.characterization *)
Local Lemma characterization
  : \forall (k : Nat) (n : Nat0), n \and mersenne k = n %. (two ^ k)%n.
Proof.
  intros k.
  match k with | | k' by IH end per Nat.induction.
  - intros n.
    leibniz <- (appending.decomposition &n) in |- *.
    lemma one : mersenne Nat.One = append.bit true 0.
    { quod idem est. }
    lemma two : (two ^ Nat.One)%n = (two * Nat.One)%n.
    { quod idem est. }
    leibniz &one, &two in |- *.
    lemma base : halve &n \and 0 = halve &n %. Nat.One.
    {
      leibniz (unity (halve &n)) in |- *.
      match (and.annihilativity (halve &n)) with | _ z end.
      ipso &z.
    }
    ipso (step (test.bit &n 0) (halve &n) 0 Nat.One &base).
  - intros n.
    leibniz <- (appending.decomposition &n) in |- *.
    lemma next : mersenne (Nat.Successor &k') = append.bit true (mersenne &k').
    { quod idem est. }
    lemma twice : (two ^ Nat.Successor &k')%n = (two * two ^ &k')%n.
    { quod idem est. }
    leibniz &next, &twice in |- *.
    ipso (step (test.bit &n 0) (halve &n) (mersenne &k') (two ^ &k')%n (&IH (halve &n))).
Qed.

End remainder. (* Nat0.Law.bitwise.and.remainder *)

(* A number one below [2^k] has the [k] lowest bits set, so [n] with only
 * those bits kept is its remainder modulo [2^k]: a remainder by a power of
 * two may be computed by [\and], which walks the bits once, in place of a
 * division.
 *)
(* Nat0.Law.bitwise.and.remainder *)
Theorem remainder
  : \forall (k : Nat) (m : Nat0) (n : Nat0),
      m + (+ Nat.One) = + (two ^ k)%n -> n \and m = n %. (two ^ k)%n.
Proof.
  intros k m n e.
  leibniz <- (remainder.succession &k) in &e.
  let proof same := addition.right.cancellation &e.
  leibniz &same in |- *.
  ipso (remainder.characterization &k &n).
Qed.

(* Since [2^k] is one more than [d], [n] is [(n /. 2^k) * d] plus its bits
 * above the [k] lowest, shifted down, plus those [k] bits: modulo [d] the
 * first term vanishes, so a remainder by a Mersenne number may be taken of a
 * number about [k] bits shorter.
 *)
(* Nat0.Law.bitwise.and.folding *)
Theorem folding
  : \forall (k : Nat) (d : Nat) (n : Nat0),
      (+ d) + (+ Nat.One) = + (two ^ k)%n
      -> n %. d = ((n \and (+ d)) + shift.right n (+ k)) %. d.
Proof.
  intros k d n e.
  leibniz (remainder &k (+ &d) &n &e) in |- *.
  simpl shift.right in |- *.
  let proof r := division.dividend.reconstruction &n (two ^ &k)%n.
  leibniz <- &e in &r.
  leibniz (multiplication.left.distributivity.over.addition (&n /. (two ^ &k)%n) (+ &d) (+ Nat.One)),
    (multiplication.right.identity (&n /. (two ^ &k)%n)) in &r.
  lemma multiple : ((&n /. (two ^ &k)%n) * (+ &d)) %. &d = 0.
  {
    lemma divides : Divides (+ &d) ((&n /. (two ^ &k)%n) * (+ &d)).
    {
      simpl Divides in |- *.
      exists (&n /. (two ^ &k)%n).
      ipso (multiplication.commutativity (+ &d) (&n /. (two ^ &k)%n)).
    }
    modus aequans (divisibility.remainder ((&n /. (two ^ &k)%n) * (+ &d)) &d), &divides |- m.
    ipso &m.
  }
  lemma swap
    : ((&n /. (two ^ &k)%n) * (+ &d) + (&n /. (two ^ &k)%n)) + (&n %. (two ^ &k)%n)
      = ((&n %. (two ^ &k)%n) + (&n /. (two ^ &k)%n)) + (&n /. (two ^ &k)%n) * (+ &d).
  {
    leibniz
      (addition.associativity ((&n /. (two ^ &k)%n) * (+ &d)) (&n /. (two ^ &k)%n)
         (&n %. (two ^ &k)%n)),
      (addition.commutativity ((&n /. (two ^ &k)%n) * (+ &d))
         ((&n /. (two ^ &k)%n) + (&n %. (two ^ &k)%n))),
      (addition.commutativity (&n /. (two ^ &k)%n) (&n %. (two ^ &k)%n))
      in |- *.
    quod idem est.
  }
  let proof v
    := modulo.sum.right.invariance ((&n %. (two ^ &k)%n) + (&n /. (two ^ &k)%n))
         ((&n /. (two ^ &k)%n) * (+ &d)) &d &multiple.
  leibniz <- &swap, &r in &v.
  ipso &v.
Qed.

End and. (* Nat0.Law.bitwise.and *)

Module or. (* Nat0.Law.bitwise.or *)

(* Nat0.Law.bitwise.or.identity *)
Theorem identity
  : \forall (n : Nat0), (0 \or n = n) \Conjunction (n \or 0 = n).
Proof.
  intro n.
  let proof facto
    := (bitwise_left_zero (\or) true &n) \conj
        (combination.bitwise.right.zero (\or) true bitwise_or_left bitwise_or_right &n).
  ipso facto.
Qed.

(* Nat0.Law.bitwise.or.commutativity *)
Theorem commutativity
  : \forall (m : Nat0) (n : Nat0), m \or n = n \or m.
Proof.
  let proof facto
    := bitwise_commutativity (\or) true bitwise_or_left bitwise_or_right
        Bool.Law.or.commutativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.or.associativity *)
Theorem associativity
  : \forall (m : Nat0) (n : Nat0) (o : Nat0),
      (m \or n) \or o = m \or (n \or o).
Proof.
  let proof facto
    := bitwise_associativity (\or) true bitwise_or_left bitwise_or_right
        Bool.Law.or.associativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.or.idempotence *)
Theorem idempotence
  : \forall (n : Nat0), n \or n = n.
Proof.
  let proof facto := bitwise_idempotence (\or) true bitwise_or_left Bool.Law.or.idempotence.
  ipso facto.
Qed.

End or. (* Nat0.Law.bitwise.or *)

Module xor. (* Nat0.Law.bitwise.xor *)

(* Nat0.Law.bitwise.xor.identity *)
Theorem identity
  : \forall (n : Nat0), (0 \xor n = n) \Conjunction (n \xor 0 = n).
Proof.
  intro n.
  let proof facto
    := (bitwise_left_zero (\xor) true &n) \conj
        (combination.bitwise.right.zero (\xor) true bitwise_xor_left bitwise_xor_right &n).
  ipso facto.
Qed.

(* Nat0.Law.bitwise.xor.commutativity *)
Theorem commutativity
  : \forall (m : Nat0) (n : Nat0), m \xor n = n \xor m.
Proof.
  let proof facto
    := bitwise_commutativity (\xor) true bitwise_xor_left bitwise_xor_right
        Bool.Law.xor.commutativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.xor.associativity *)
Theorem associativity
  : \forall (m : Nat0) (n : Nat0) (o : Nat0),
      (m \xor n) \xor o = m \xor (n \xor o).
Proof.
  let proof facto
    := bitwise_associativity (\xor) true bitwise_xor_left bitwise_xor_right
        Bool.Law.xor.associativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.xor.irreflexivity *)
Theorem irreflexivity
  : \forall (n : Nat0), n \xor n = 0.
Proof.
  let proof facto
    := bitwise_nilpotence (\xor) true bitwise_xor_left Bool.Law.xor.irreflexivity.
  ipso facto.
Qed.

(* [Group.inverse] for [\xor], whose inverse is the identity: both of its sides
 * are [irreflexivity], as in [Bool.Law.xor.inverse].
 *)
(* Nat0.Law.bitwise.xor.inverse *)
Theorem inverse
  : \forall (n : Nat0), (n \xor n = 0) \Conjunction (n \xor n = 0).
Proof.
  intros n.
  divide et impera; ipso (xor.irreflexivity &n).
Qed.

End xor. (* Nat0.Law.bitwise.xor *)

End bitwise. (* Nat0.Law.bitwise *)

End Law3. (* Nat0.Law *)
Import Law3.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.Law3.divisibility.reflection) :: known ().

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.Law3.coprimality.reflection) :: known ().

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.Law3.compositeness.reflection) :: known ().

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.Law3.parity.even.reflection) :: known ().

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.Law3.parity.odd.reflection) :: known ().

Module Law := Law1 <+ Law2 <+ Law3. (* Nat0.Law *)

End Nat0. (* Nat0 *)

Abbreviation Nat0 := Nat0.T.

Export (notations) Nat0.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [3%n0] or [0x1F%n0], and a closed one prints in decimal. One of
 * 5000 or more stays the call [Nat0.convert.from.numeral] on its digits, not
 * 5000 constructors, until something computes it.
 *)
Number Notation Nat0 Nat0.convert.from.numeral Nat0.convert.into.numeral (abstract after 5000)
  : principia_nat0_scope.

Bind Scope principia_nat0_scope with Nat0.

(* A [Nat] stands wherever a [Nat0] is expected, read as its
 * [Positive], and the conversion is printed where it happened.
 *)
Coercion Nat0.Positive : Nat >-> Nat0.
Add Printing Coercion Nat0.Positive.

Existing Instance Nat0.Nat0_and.
Existing Instance Nat0.Nat0_decrement.
Existing Instance Nat0.Nat0_increment.
Existing Instance Nat0.Nat0_or.
Existing Instance Nat0.Nat0_xor.
Existing Instance Nat0.Nat0_comparable.
Existing Instance Nat0.Nat0_hash.
Existing Instance Nat0.Nat0_ordered.

Instance Nat0_less_than_well_founded
  : WF (<)%n0 :=
  {| WF.accessibility := Nat0.order.strict.wellfoundedness |}.

Instance Nat0_add_monoid
  : Monoid Nat0.add Nat0.Zero := {|
    Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Nat0.Law.addition.associativity |} |}
  ; Monoid.identity := Nat0.Law.addition.identity
  |}.

Instance Nat0_add_cancellative
  : Cancellative Nat0.add := {|
    Cancellative.cancellativity := Nat0.Law.addition.cancellativity
  |}.

Instance Nat0_mul_monoid
  : Monoid Nat0.mul Nat.One := {|
    Monoid.semi_group := {|
      Semi.Group.associativity := {| Associative.associativity := Nat0.Law.multiplication.associativity |} |}
  ; Monoid.identity := Nat0.Law.multiplication.identity |}.

Instance Nat0_add_commutative
  : Commutative Nat0.add := {|
      Commutative.commutativity := Nat0.Law.addition.commutativity
  |}.

Instance Nat0_add_abelian_monoid
  : Monoid.Abelian Nat0.add Nat0.Zero :=
  {| Monoid.Abelian.monoid      := Nat0_add_monoid
   ; Monoid.Abelian.commutativity := Nat0_add_commutative |}.

Instance Nat0_mul_commutative
  : Commutative Nat0.mul := {|
    Commutative.commutativity := Nat0.Law.multiplication.commutativity
  |}.

Instance Nat0_min_semigroup
  : Semi.Group (A := Nat0) (\min) :=
  {| Semi.Group.associativity := {| Associative.associativity := Ordered.Law.minimum.associativity |} |}.

Instance Nat0_max_monoid
  : Monoid (\max) Nat0.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Ordered.Law.maximum.associativity |} |}
   ; Monoid.identity := Nat0.Law.maximum.identity |}.

Instance Nat0_min_commutative
  : Commutative (A := Nat0) (\min) :=
  {| Commutative.commutativity := Ordered.Law.minimum.commutativity |}.

Instance Nat0_max_commutative
  : Commutative (A := Nat0) (\max) :=
  {| Commutative.commutativity := Ordered.Law.maximum.commutativity |}.

Instance Nat0_min_idempotent
  : Idempotent (A := Nat0) (\min) :=
  {| Idempotent.idempotence := Ordered.Law.minimum.idempotence |}.

Instance Nat0_semiring
  : Semi.Ring Nat0.add Nat0.Zero Nat0.mul
      Nat.One :=
  {| Semi.Ring.abelian_monoid := Nat0_add_abelian_monoid
   ; Semi.Ring.monoid         := Nat0_mul_monoid
   ; Semi.Ring.distributivity := {| Distributive.distributivity := Nat0.Law.multiplication.distributivity.over.addition |}
   ; Semi.Ring.annihilativity := {| Annihilative.annihilativity := Nat0.Law.multiplication.annihilativity |} |}.

Instance Nat0_conical_semiring
  : Semi.Ring.Conical Nat0.add Nat0.Zero Nat0.mul
      Nat.One :=
  {| Semi.Ring.Conical.semi_ring   := Nat0_semiring
   ; Semi.Ring.Conical.conicality := Nat0.Law.addition.conicality |}.

Instance Nat0_integral_semiring
  : Semi.Ring.Integral Nat0.add Nat0.Zero Nat0.mul
      Nat.One :=
  {| Semi.Ring.Integral.semi_ring    := Nat0_semiring
   ; Semi.Ring.Integral.integrality := Nat0.Law.multiplication.integrality |}.

(* [+] distributes over [min], so that the tropical semiring on [Nat0], with
 * [min] as its sum, [+] as its product, [Infinity] as its zero and
 * [Finite 0] as its one, is found by its instances.
 *)
Instance Nat0_add_min_distributive
  : Distributive Nat0.add (\min) :=
  {| Distributive.distributivity := Nat0.Law.minimum.distributivity.addition |}.

Instance Nat0_divides_partial_order
  : Order.Partial Nat0.Divides :=
  {| Order.Partial.pre_order :=
      {| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := Nat0.Law.divisibility.reflexivity |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity := @Nat0.Law.divisibility.transitivity |} |}
  ; Order.Partial.antisymmetry :=
      {| Antisymmetric.antisymmetry := @Nat0.Law.divisibility.antisymmetry |} |}.

(* Under [<=], [0] is below every number. *)
#[export] Instance Nat0_min_max_bounded_below_lattice
  : Lattice.Bounded.Below (Closure.Reflexive Nat0.LessThan) (\min) (\max) Nat0.Zero :=
  {| Lattice.Bounded.Below.lattice := Ordered_min_max_lattice
  ; Lattice.Bounded.Below.bottom := Nat0.Law.order.bottom |}.

Instance Nat0_and_semigroup
  : Semi.Group (A := Nat0) (\and) :=
  {| Semi.Group.associativity :=
      {| Associative.associativity := Nat0.Law.bitwise.and.associativity |} |}.

Instance Nat0_and_commutative
  : Commutative (A := Nat0) (\and) :=
  {| Commutative.commutativity := Nat0.Law.bitwise.and.commutativity |}.

Instance Nat0_and_idempotent
  : Idempotent (A := Nat0) (\and) :=
  {| Idempotent.idempotence := Nat0.Law.bitwise.and.idempotence |}.
