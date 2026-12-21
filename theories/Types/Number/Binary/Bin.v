(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Tactic.UNFOLD.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.WF.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

Module Bin. (* Bin *)

Module Signed. (* Bin.Signed *)

(* Both sign cases wrap a [Nat.Fast], so a nonzero value carries its magnitude in
 * binary and the arithmetic reduces to [Nat.Fast]'s, as [Integer]'s reduces to
 * [Nat]'s.
 *
 * Three cases rather than a sign beside a [Nat0.Fast]: [Nat.Fast] has no zero,
 * so zero has exactly one spelling here. A sign paired with a magnitude that
 * can itself be zero admits both [+ 0] and [- 0], and equality on this type
 * is structural.
 *)
(* Bin.Signed.T *)
Inductive T : \Universe :=
  | Negative : \Nat.Fast -> T
  | Zero     : T
  | Positive : \Nat.Fast -> T.

#[export]
Abbreviation Signed := T.

(* The eliminator behind the [destruct] tactic, written out: no recursion,
 * since no constructor carries a [Signed].
 *)
(* Bin.Signed.induction *)
Definition induction
  : \forall (P : Signed -> \Prop),
      (\forall (p : \Nat.Fast), P (Negative p)) ->
      P Zero ->
      (\forall (p : \Nat.Fast), P (Positive p)) ->
      (\forall (x : Signed), P x)
  := \fun (P : Signed -> \Prop)
      (negative : \forall (p : \Nat.Fast), P (Negative p))
      (zero : P Zero)
      (positive : \forall (p : \Nat.Fast), P (Positive p))
      (x : Signed) .
      match x with
      | Negative p => negative p
      | Zero       => zero
      | Positive p => positive p
      end.

(* Short spellings for this module only. [+ p] and [- p] are prefixes,
 * distinct from the infix [+].
 *)
#[local]
Notation "0"   := Zero (only parsing).
#[local]
Notation "+ p" := (Positive p) (at level 35, right associativity, only parsing).
#[local]
Notation "- p" := (Negative p) (at level 35, right associativity, only parsing).

(* Bin.Signed.negate *)
(* [Signed -> Signed] *)
Definition negate := \fun (x : Signed) .
  match x with
  | - p => + p
  | 0   => 0
  | + p => - p
  end.

#[export]
Instance Bin_Signed_negate
  : Negate Signed Signed :=
  {| Negate.negate := negate |}.

(* Bin.Signed.abs *)
(* [Signed -> \Nat0.Fast] *)
Definition abs := \fun (x : Signed) .
  match x with
  | - p => Nat0.Fast.Positive p
  | 0   => Nat0.Fast.Zero
  | + p => Nat0.Fast.Positive p
  end.

(* The positive part, zero below it; [add] is written from it. *)
(* Bin.Signed.ramp *)
(* [Signed -> \Nat0.Fast] *)
Definition ramp := \fun (x : Signed) .
  match x with
  | - _ => Nat0.Fast.Zero
  | 0   => Nat0.Fast.Zero
  | + p => Nat0.Fast.Positive p
  end.

(* A [Nat.Fast] read as its [Positive]. *)
#[export]
Instance Nat_Fast_into_bin_signed
  : \Nat.Fast \Into Signed :=
  {| Into.into := Bin.Signed.Positive |}.

#[export]
Instance Nat0_Fast_into_bin_signed
  : \Nat0.Fast \Into Signed :=
  {| Into.into :=
      \fun (n : \Nat0.Fast) .
        match n return Signed with
        | Nat0.Fast.Zero       => 0
        | Nat0.Fast.Positive p => + p
        end |}.

Module represent. (* Bin.Signed.represent *)

(* Zero prints as [0], not [-0]: [Literal.DEC.Signed] has only the two
 * signs, so one of them carries zero.
 *)
(* Bin.Signed.represent.numeral *)
(* [Signed -> Literal.Signed] *)
Definition numeral := \fun (x : Signed) .
  match x with
  | - p =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Negative
          (Nat.Fast.represent.digits p Literal.DEC.Unsigned.End))
  | 0 =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive
          (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End))
  | + p =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive
          (Nat.Fast.represent.digits p Literal.DEC.Unsigned.End))
  end.

End represent. (* Bin.Signed.represent *)

Module interpret. (* Bin.Signed.interpret *)

(* [Nat0.Fast] reads the magnitude, the sign is applied after. [- 0] reads as
 * zero, this type having one zero and [negate] sending it to itself.
 * Hexadecimal is refused there too, so a literal carries only [0] and [1].
 *)
(* Bin.Signed.interpret.numeral *)
(* [Literal.Signed -> Option Signed] *)
Definition numeral := \fun (s : Literal.Signed) .
  match s with
  | Literal.Signed.DEC (Literal.DEC.Signed.Positive d) =>
      (\into Signed) \map (Nat0.Fast.interpret.digits Nat0.Fast.Zero d)
  | Literal.Signed.DEC (Literal.DEC.Signed.Negative d) =>
      (\fun (n : \Nat0.Fast) . \negate (n \into Signed))
        \map (Nat0.Fast.interpret.digits Nat0.Fast.Zero d)
  | Literal.Signed.HEX _ => None
  end.

End interpret. (* Bin.Signed.interpret *)

(* The conversions down: [None] below zero for [Nat0.Fast], and at or below it for [Nat.Fast],
 * which has no zero to answer with.
 *)
#[export]
Instance Bin_Signed_into_option_nat0_fast
  : Signed \Into Option \Nat0.Fast :=
  {| Into.into :=
      \fun (x : Signed) .
        match x with
        | - _ => None
        | 0   => Some Nat0.Fast.Zero
        | + p => Some (Nat0.Fast.Positive p)
        end |}.

#[export]
Instance Bin_Signed_into_option_nat_fast
  : Signed \Into Option \Nat.Fast :=
  {| Into.into :=
      \fun (x : Signed) .
        match x with
        | - _ => None
        | 0   => None
        | + p => Some p
        end |}.

(* The bridge to the unary signed type, used to state the laws: it goes through [Nat], which
 * is unary, so it is for proofs, not for computing.
 *)
#[export]
Instance Bin_Signed_into_integer
  : Signed \Into \Integer :=
  {| Into.into :=
      \fun (x : Signed) .
        match x with
        | - p => Integer.Negative (p \into \Nat)
        | 0   => Integer.Zero
        | + p => Integer.Positive (p \into \Nat)
        end |}.


Module sub. (* Bin.Signed.sub *)

Module nat. (* Bin.Signed.sub.nat *)

(* [Nat.Fast.difference p q] forgets the magnitude when [p] is the smaller of the two,
 * reporting a bare [Less], so the size of a negative answer has to be fetched
 * from the other direction. Both directions are taken and whichever reports
 * [Greater] carries the magnitude; equal arguments report [Equal] both ways and fall
 * through to zero. Total, with no unreachable branch, at the price of walking
 * the bits twice.
 *)
(* Bin.Signed.sub.nat.fast *)
(* [\Nat.Fast -> \Nat.Fast -> Signed] *)
Definition fast := \fun (p : \Nat.Fast) (q : \Nat.Fast) .
  match Nat.Fast.difference p q, Nat.Fast.difference q p with
  | Nat.Fast.Difference.Greater d, _ => + d
  | _, Nat.Fast.Difference.Greater d => - d
  | _, _                        => 0
  end.

End nat. (* Bin.Signed.sub.nat *)

Module nat0. (* Bin.Signed.sub.nat0 *)

(* Bin.Signed.sub.nat0.fast *)
(* [\Nat0.Fast -> \Nat0.Fast -> Signed] *)
Definition fast := \fun (a : \Nat0.Fast) (b : \Nat0.Fast) .
  match a, b with
  | Nat0.Fast.Zero, Nat0.Fast.Zero             => 0
  | Nat0.Fast.Zero, Nat0.Fast.Positive q       => - q
  | Nat0.Fast.Positive p, Nat0.Fast.Zero       => + p
  | Nat0.Fast.Positive p, Nat0.Fast.Positive q => sub.nat.fast p q
  end.

End nat0. (* Bin.Signed.sub.nat0 *)

End sub. (* Bin.Signed.sub *)

(* Every value is [ramp x] less [ramp (\negate x)], one of which is always
 * zero, so a sum is a single difference of two nonnegative numbers instead of
 * nine sign cases. [Integer.add] is written the same way over [Nat0].
 *)
(* Bin.Signed.add *)
(* [Signed -> Signed -> Signed] *)
Definition add := \fun (x : Signed) (y : Signed) .
  sub.nat0.fast (ramp x \add ramp y)
                          (ramp (\negate x) \add ramp (\negate y)).

#[export]
Instance Bin_Signed_add
  : Add Signed Signed Signed :=
  {| Add.add := add |}.

#[local]
Open Scope principia_bin_signed_scope.

(* Bin.Signed.sub *)
(* [Signed -> Signed -> Signed] *)
Definition sub := \fun (x : Signed) (y : Signed) . x \add (\negate y).

#[export]
Instance Bin_Signed_sub
  : Sub Signed Signed Signed :=
  {| Sub.sub := sub |}.

(* The magnitudes multiply in [Nat.Fast], and the sign is positive exactly when the
 * two signs agree.
 *)
(* Bin.Signed.mul *)
(* [Signed -> Signed -> Signed] *)
Definition mul := \fun (x : Signed) (y : Signed) .
  match x with
  | - p =>
      match y with
      | - q => + (p \mul q)
      | 0   => 0
      | + q => - (p \mul q)
      end
  | 0 => 0
  | + p =>
      match y with
      | - q => - (p \mul q)
      | 0   => 0
      | + q => + (p \mul q)
      end
  end.

#[export]
Instance Bin_Signed_mul
  : Mul Signed Signed Signed :=
  {| Mul.mul := mul |}.

(* The divisor is a [Nat.Fast], so it is never zero: the magnitude is divided and
 * the sign carried over, so the quotient rounds toward zero.
 *)
(* Bin.Signed.divide *)
(* [Signed -> \Nat.Fast -> Signed] *)
Definition divide := \fun (x : Signed) (d : \Nat.Fast) .
  match x with
  | - p => \negate (((p \into \Nat0.Fast) \div d) \into Signed)
  | 0   => 0
  | + p => ((p \into \Nat0.Fast) \div d) \into Signed
  end.

#[export]
Instance Bin_Signed_div
  : Div Signed \Nat.Fast Signed :=
  {| Div.div := divide |}.

(* The remainder of [\div], with the sign of [x]: [-7] by [3] is [-2] with
 * remainder [-1].
 *)
(* Bin.Signed.modulo *)
(* [Signed -> \Nat.Fast -> Signed] *)
Definition modulo := \fun (x : Signed) (d : \Nat.Fast) .
  match x with
  | - p => \negate (((p \into \Nat0.Fast) \modulo d) \into Signed)
  | 0   => 0
  | + p => ((p \into \Nat0.Fast) \modulo d) \into Signed
  end.

#[export]
Instance Bin_Signed_modulo
  : Modulo Signed \Nat.Fast Signed :=
  {| Modulo.modulo := modulo |}.

(* The division that rounds down, so that its remainder is never negative,
 * computed as [Integer.divide.floored] and [Integer.modulo.floored] are.
 *)

Module divide. (* Bin.Signed.divide *)

(* Bin.Signed.divide.floored *)
(* [Signed -> \Nat.Fast -> Signed] *)
Definition floored := \fun (x : Signed) (d : \Nat.Fast) .
  sub.nat0.fast
    ((ramp x
        \add (ramp (\negate x)
            \mul Nat0.Fast.sub.saturating
                (d \into \Nat0.Fast) 1%nat0_fast))
      \div d)
    (ramp (\negate x)).

End divide. (* Bin.Signed.divide *)

Module modulo. (* Bin.Signed.modulo *)

(* Bin.Signed.modulo.floored *)
(* [Signed -> \Nat.Fast -> \Nat0.Fast] *)
Definition floored := \fun (x : Signed) (d : \Nat.Fast) .
  ((ramp x
      \add (ramp (\negate x)
          \mul Nat0.Fast.sub.saturating
              (d \into \Nat0.Fast) 1%nat0_fast))
    \modulo d).

End modulo. (* Bin.Signed.modulo *)

Module Proposition. (* Bin.Signed.Proposition *)

(* The witness is a [Nat.Fast], so it is never zero and [<] is strict.
 *)
(* Bin.Signed.Proposition.LessThan *)
(* [Signed -> Signed -> \Prop] *)
Definition LessThan := \fun (x : Signed) (y : Signed) .
  \forsome (k : \Nat.Fast), x \add (+ k) = y.

(* Bin.Signed.Proposition.LessThanOrEqualTo *)
(* [Signed -> Signed -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive Proposition.LessThan.

End Proposition. (* Bin.Signed.Proposition *)

#[global]
Notation "x < y" := (Proposition.LessThan x y) (only parsing)
  : principia_bin_signed_scope.

#[global]
Notation "x <= y" := (Proposition.LessThanOrEqualTo x y) (only parsing)
  : principia_bin_signed_scope.

(* The reversed spellings name no new relation: [x > y] is [y < x] with the
 * arguments the other way round, so no law is stated for them.
 *)
#[global]
Notation "x > y" := (Proposition.LessThan y x) (only parsing)
  : principia_bin_signed_scope.
#[global]
Notation "x >= y" := (Proposition.LessThanOrEqualTo y x) (only parsing)
  : principia_bin_signed_scope.

#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_bin_signed_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_bin_signed_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_bin_signed_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_bin_signed_scope.

(* Bin.Signed.equal_to *)
(* [Signed -> Signed -> \Bool] *)
Definition equal_to := \fun (x : Signed) (y : Signed) .
  match x with
  | - p =>
      match y with
      | - q => (p == q)
      | 0   => false
      | + _ => false
      end
  | 0 =>
      match y with
      | - _ => false
      | 0   => true
      | + _ => false
      end
  | + p =>
      match y with
      | - _ => false
      | 0   => false
      | + q => (p == q)
      end
  end.

Module hash. (* Bin.Signed.hash *)

(* [x] read into a hasher as [Integer] is: [0] for zero; [10] or [11] for
 * the sign, then the magnitude by [Nat.Fast.hash.absorb].
 *)
(* Bin.Signed.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Signed -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : Signed) (s : S) .
  match x with
  | - p => Nat.Fast.hash.absorb p (Hasher.absorb true (Hasher.absorb true s))
  | 0   => Hasher.absorb false s
  | + p => Nat.Fast.hash.absorb p (Hasher.absorb false (Hasher.absorb true s))
  end.

End hash. (* Bin.Signed.hash *)

(* Between two negatives the order reverses, the larger magnitude being the
 * smaller number, so those two arguments reach [\precedes] the other way
 * round.
 *)
(* Bin.Signed.less_than *)
(* [Signed -> Signed -> \Bool] *)
Definition less_than := \fun (x : Signed) (y : Signed) .
  match x with
  | - p =>
      match y with
      | - q => (q \precedes p)
      | 0   => true
      | + _ => true
      end
  | 0 =>
      match y with
      | - _ => false
      | 0   => false
      | + _ => true
      end
  | + p =>
      match y with
      | - _ => false
      | 0   => false
      | + q => (p \precedes q)
      end
  end.


Module Law. (* Bin.Signed.Law *)

(* The laws state this type against [Integer] through the conversion into [Integer].
 * The signed laws are proved there, so agreement carries them.
 *)
Module conversion. (* Bin.Signed.Law.conversion *)

Module from. (* Bin.Signed.Law.conversion.from *)

Module nat. (* Bin.Signed.Law.conversion.from.nat *)

Module fast. (* Bin.Signed.Law.conversion.from.nat.fast *)

(* Bin.Signed.Law.conversion.from.nat.fast.computation *)
Theorem computation
  : \forall (p : \Nat.Fast), p \into Signed = + p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Bin.Signed.Law.conversion.from.nat.fast.factorization *)
Theorem factorization
  : \forall (p : \Nat.Fast), p \into Signed = p \into \Nat0.Fast \into Signed.
Proof.
  intro p.
  quod idem est.
Qed.

(* Bin.Signed.Law.conversion.from.nat.fast.addition *)
Theorem addition
  : \forall (p : \Nat.Fast) (q : \Nat.Fast),
      (p \add q) \into Signed = (p \into Signed) \add (q \into Signed).
Proof.
  intros p q.
  quod idem est.
Qed.

(* Bin.Signed.Law.conversion.from.nat.fast.order *)
Theorem order
  : \forall (p : \Nat.Fast) (q : \Nat.Fast),
      Nat.Fast.Proposition.LessThan p q \Biconditional Proposition.LessThan (p \into Signed) (q \into Signed).
Proof.
  intros p q.
  divide et impera.
  - intro h.
    match h with | k e end.
    unfold Proposition.LessThan in |- *.
    exists k.
    leibniz (symm e) in |- *.
    quod idem est.
  - intro h.
    match h with | k e end.
    exue e |- f.
    unfold Nat.Fast.Proposition.LessThan in |- *.
    exists k.
    ipso f.
Qed.

End fast. (* Bin.Signed.Law.conversion.from.nat.fast *)

End nat. (* Bin.Signed.Law.conversion.from.nat *)

End from. (* Bin.Signed.Law.conversion.from *)

(* Bin.Signed.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {x : Signed} {y : Signed},
      (x \into \Integer) = (y \into \Integer) -> x = y.
Proof.
  intros x y e.
  match x with | p | | p end.
  -
    match y with | q | | q end.
    +
      let proof f
        : Integer.Negative (p \into \Nat) = Integer.Negative (q \into \Nat)
        := e.
      leibniz (Nat.Fast.Law.conversion.injectivity
                (Integer.Law.magnitude.negative.injectivity f)) in |- *.
      quod idem est.
    +
      let proof f
        : Integer.Negative (p \into \Nat) = Integer.Zero
        := e.
      ex f quodlibet.
    +
      let proof f
        : Integer.Negative (p \into \Nat) = Integer.Positive (q \into \Nat)
        := e.
      ex f quodlibet.
  -
    match y with | q | | q end.
    +
      let proof f
        : Integer.Zero = Integer.Negative (q \into \Nat)
        := e.
      ex f quodlibet.
    +
      quod idem est.
    +
      let proof f
        : Integer.Zero = Integer.Positive (q \into \Nat)
        := e.
      ex f quodlibet.
  -
    match y with | q | | q end.
    +
      let proof f
        : Integer.Positive (p \into \Nat) = Integer.Negative (q \into \Nat)
        := e.
      ex f quodlibet.
    +
      let proof f
        : Integer.Positive (p \into \Nat) = Integer.Zero
        := e.
      ex f quodlibet.
    +
      let proof f
        : Integer.Positive (p \into \Nat) = Integer.Positive (q \into \Nat)
        := e.
      leibniz (Nat.Fast.Law.conversion.injectivity
                (Integer.Law.magnitude.positive.injectivity f)) in |- *.
      quod idem est.
Qed.

Module comparison. (* Bin.Signed.Law.conversion.comparison *)

(* Bin.Signed.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (x : Signed) (y : Signed),
      equal_to x y = ((x \into \Integer) == (y \into \Integer)).
Proof.
  intros x y.
  let proof r
    := Comparable.Law.equality.injection (\into \Nat)
        (@Nat.Fast.Law.conversion.injectivity).
  match x with | Negative p | Zero | Positive p end;
    match y with | Negative q | Zero | Positive q end.
  - ipso (r p q).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (r p q).
Qed.

(* Bin.Signed.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (x : Signed) (y : Signed),
      less_than x y = ((x \into \Integer) \precedes (y \into \Integer)).
Proof.
  intros x y.
  let proof r
    := Ordered.Law.order.strict.embedding (\into \Nat)
        Nat.Fast.Law.conversion.order.
  match x with | Negative p | Zero | Positive p end;
    match y with | Negative q | Zero | Positive q end.
  - ipso (r q p).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (r p q).
Qed.

End comparison. (* Bin.Signed.Law.conversion.comparison *)

(* Of the nine pairs of [Nat.Fast.difference] outcomes, a [Greater] in the first answers alone.
 * Four of the remaining six cannot arise: [Less] facing [Less] or [Equal] either way
 * contradicts the order on [Nat], and [Equal] facing [Greater] would need [p \add d] to
 * equal [p] in [Nat], which no [Nat.Fast] permits.
 *)
(* Bin.Signed.Law.conversion.difference *)
Theorem difference
  : \forall (p : \Nat.Fast) (q : \Nat.Fast),
      ((sub.nat.fast p q) \into \Integer)
    = Integer.sub.nat (p \into \Nat) (q \into \Nat).
Proof.
  intros p q.
  unfold sub.nat.fast in |- *.
  let proof forward := Nat.Fast.Law.conversion.difference p q.
  let proof backward := Nat.Fast.Law.conversion.difference q p.
  extros forward backward.
  match (Nat.Fast.difference p q) with | | | d end.
  -
    intro forward.
    match (Nat.Fast.difference q p) with | | | d end.
    +
      intro backward.
      ex (Nat.Law.order.strict.irreflexivity (p \into \Nat)
            (Nat.Law.order.strict.transitivity forward backward)) quodlibet.
    +
      intro backward.
      leibniz backward in forward.
      ex (Nat.Law.order.strict.irreflexivity (p \into \Nat) forward) quodlibet.
    +
      intro backward.
      symm in |- *.
      let proof facto := modus aequans
        (Integer.Law.difference.nat.negative.specification
          (p \into \Nat) (q \into \Nat)
            (d \into \Nat)),
            backward.
      ipso facto.
  -
    intro forward.
    match (Nat.Fast.difference q p) with | | | d end.
    +
      intro backward.
      leibniz forward in backward.
      ex (Nat.Law.order.strict.irreflexivity (q \into \Nat) backward) quodlibet.
    +
      intro backward.
      symm in |- *.
      let proof facto := modus aequans
        (Integer.Law.difference.nat.zero.specification
          (p \into \Nat) (q \into \Nat)), forward.
      ipso facto.
    +
      intro backward.
      leibniz (symm forward) in backward.
      let proof below :=
        Nat.Law.addition.order.extensivity (p \into \Nat)
          (d \into \Nat).
      leibniz backward in below.
      ex (Nat.Law.order.strict.irreflexivity (p \into \Nat) below) quodlibet.
  -
    intros forward backward.
    symm in |- *.
    let proof facto := modus aequans
      (Integer.Law.difference.nat.positive.specification
        (p \into \Nat) (q \into \Nat)
          (d \into \Nat)),
          forward.
    ipso facto.
Qed.

(* Bin.Signed.Law.conversion.negation *)
Theorem negation
  : \forall (x : Signed),
      ((\negate x) \into \Integer) = \negate (x \into \Integer).
Proof.
  intro x.
  match x with | p | | p end; quod idem est.
Qed.

(* Bin.Signed.Law.conversion.embedding *)
Theorem embedding
  : \forall (n : \Nat0.Fast),
      (n \into Signed \into \Integer) = (n \into \Nat0 \into \Integer).
Proof.
  intro n.
  match n with | | p end; quod idem est.
Qed.

Module difference. (* Bin.Signed.Law.conversion.difference *)

(* [difference] with the zero cases added. *)
(* Bin.Signed.Law.conversion.difference.extension *)
Theorem extension
  : \forall (a : \Nat0.Fast) (b : \Nat0.Fast),
      ((sub.nat0.fast a b) \into \Integer)
    = Integer.sub.nat0 (a \into \Nat0) (b \into \Nat0).
Proof.
  intros a b.
  match a with | | p end.
  - match b with | | q end.
    + quod idem est.
    + quod idem est.
  - match b with | | q end.
    + quod idem est.
    + ipso (conversion.difference p q).
Qed.

End difference. (* Bin.Signed.Law.conversion.difference *)

(* Bin.Signed.Law.conversion.addition *)
Theorem addition
  : \forall (x : Signed) (y : Signed),
      ((x \add y) \into \Integer) = ((x \into \Integer) \add (y \into \Integer)).
Proof.
  intros x y.
  match x with | p | | p end.
  -
    match y with | q | | q end.
    +
      ipso (congru Integer.Negative, (Nat.Fast.Law.conversion.addition p q)).
    +
      quod idem est.
    +
      ipso (conversion.difference q p).
  -
    match y with | q | | q end; quod idem est.
  -
    match y with | q | | q end.
    +
      ipso (conversion.difference p q).
    +
      quod idem est.
    +
      ipso (congru Integer.Positive, (Nat.Fast.Law.conversion.addition p q)).
Qed.

(* Bin.Signed.Law.conversion.subtraction *)
Theorem subtraction
  : \forall (x : Signed) (y : Signed),
      ((x \sub y) \into \Integer) = ((x \into \Integer) \sub (y \into \Integer)).
Proof.
  intros x y.
  euclid ((x \sub y) \into \Integer)
    = ((x \add (\negate y)) \into \Integer)
        per definitionem
    = ((x \into \Integer) \add ((\negate y) \into \Integer))
        per conversion.addition x (\negate y)
    = ((x \into \Integer) \add (\negate (y \into \Integer)))
        per conversion.negation y
    = ((x \into \Integer) \sub (y \into \Integer))
        per definitionem.
Qed.

(* Bin.Signed.Law.conversion.order *)
Theorem order
  : \forall (x : Signed) (y : Signed),
      Proposition.LessThan x y
        \Biconditional Integer.Proposition.LessThan (x \into \Integer) (y \into \Integer).
Proof.
  intros x y.
  divide et impera.
  -
    intro h.
    unfold Proposition.LessThan in h.
    match h with | k e end.
    unfold Integer.Proposition.LessThan in |- *.
    exists (k \into \Nat).
    leibniz (symm e) in |- *.
    leibniz (conversion.addition x (Positive k)) in |- *.
    quod idem est.
  -
    intro h.
    unfold Integer.Proposition.LessThan in h.
    match h with | j e end.
    unfold Proposition.LessThan in |- *.
    exists (j \into \Nat.Fast).
    lemma f : ((x \add (+ (j \into \Nat.Fast))) \into \Integer) = (y \into \Integer).
    {
      leibniz (conversion.addition x (Positive (j \into \Nat.Fast))) in |- *.
      let proof g
        : ((Positive (j \into \Nat.Fast)) \into \Integer) = Integer.Positive j
        := congru Integer.Positive, (Nat.Fast.Law.conversion.retraction j).
      leibniz g in |- *.
      ipso e.
    }
    ipso (conversion.injectivity f).
Qed.

Module reflexive. (* Bin.Signed.Law.conversion.reflexive *)

(* Bin.Signed.Law.conversion.reflexive.order *)
Theorem order
  : \forall (x : Signed) (y : Signed),
      Proposition.LessThanOrEqualTo x y
      \Biconditional Integer.Proposition.LessThanOrEqualTo (x \into \Integer) (y \into \Integer).
Proof.
  intros x y.
  unfold Proposition.LessThanOrEqualTo, Integer.Proposition.LessThanOrEqualTo in |- *.
  divide et impera.
  -
    intro h.
    match h with | e | l end.
    + ipso (Closure.Reflexive.Same (congru (\into \Integer), e)).
    + ipso (Closure.Reflexive.Step (modus aequans (conversion.order x y), l)).
  -
    intro h.
    match h with | e | l end.
    + ipso (Closure.Reflexive.Same (conversion.injectivity e)).
    + ipso (Closure.Reflexive.Step (modus aequans (conversion.order x y), l)).
Qed.

End reflexive. (* Bin.Signed.Law.conversion.reflexive *)

(* Bin.Signed.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (x : Signed) (y : Signed),
      ((x \mul y) \into \Integer) = ((x \into \Integer) \mul (y \into \Integer)).
Proof.
  intros x y.
  match x with | p | | p end; match y with | q | | q end.
  -
    ipso (congru Integer.Positive, (Nat.Fast.Law.conversion.multiplication p q)).
  -
    quod idem est.
  -
    ipso (congru Integer.Negative, (Nat.Fast.Law.conversion.multiplication p q)).
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    ipso (congru Integer.Negative, (Nat.Fast.Law.conversion.multiplication p q)).
  -
    quod idem est.
  -
    ipso (congru Integer.Positive, (Nat.Fast.Law.conversion.multiplication p q)).
Qed.

(* Bin.Signed.Law.conversion.division *)
Theorem division
  : \forall (x : Signed) (d : \Nat.Fast),
      ((x \div d) \into \Integer) = ((x \into \Integer) \div (d \into \Nat)).
Proof.
  intros x d.
  match x with | p | | p end.
  -
    let proof c
      : (((p \into \Nat0.Fast) \div d) \into \Nat0)
        = ((p \into \Nat0.Fast \into \Nat0) \div (d \into \Nat))
      := Nat0.Fast.Law.conversion.division (p \into \Nat0.Fast) d.
    let proof g
      : ((Negative p \div d) \into \Integer)
        = \negate (((p \into \Nat0.Fast) \div d) \into Signed \into \Integer)
      := conversion.negation (((p \into \Nat0.Fast) \div d) \into Signed).
    leibniz
      -> g,
      -> (conversion.embedding ((p \into \Nat0.Fast) \div d)),
      -> c
      in |- *.
    quod idem est.
  -
    quod idem est.
  -
    let proof c
      : (((p \into \Nat0.Fast) \div d) \into \Nat0)
        = ((p \into \Nat0.Fast \into \Nat0) \div (d \into \Nat))
      := Nat0.Fast.Law.conversion.division (p \into \Nat0.Fast) d.
    let proof g
      : ((Positive p \div d) \into \Integer)
        = (((p \into \Nat0.Fast) \div d) \into Signed \into \Integer)
      := refl _.
    leibniz
      -> g,
      -> (conversion.embedding ((p \into \Nat0.Fast) \div d)),
      -> c
      in |- *.
    quod idem est.
Qed.

(* Bin.Signed.Law.conversion.modulo *)
Theorem modulo
  : \forall (x : Signed) (d : \Nat.Fast),
      ((x \modulo d) \into \Integer)
        = ((x \into \Integer) \modulo (d \into \Nat)).
Proof.
  intros x d.
  match x with | p | | p end.
  -
    let proof c
      : (((p \into \Nat0.Fast) \modulo d) \into \Nat0)
        = ((p \into \Nat0.Fast \into \Nat0) \modulo (d \into \Nat))
      := Nat0.Fast.Law.conversion.modulo (p \into \Nat0.Fast) d.
    let proof g
      : ((Negative p \modulo d) \into \Integer)
        = \negate (((p \into \Nat0.Fast) \modulo d) \into Signed \into \Integer)
      := conversion.negation (((p \into \Nat0.Fast) \modulo d) \into Signed).
    leibniz
      -> g,
      -> (conversion.embedding ((p \into \Nat0.Fast) \modulo d)),
      -> c
      in |- *.
    quod idem est.
  -
    quod idem est.
  -
    let proof c
      : (((p \into \Nat0.Fast) \modulo d) \into \Nat0)
        = ((p \into \Nat0.Fast \into \Nat0) \modulo (d \into \Nat))
      := Nat0.Fast.Law.conversion.modulo (p \into \Nat0.Fast) d.
    let proof g
      : ((Positive p \modulo d) \into \Integer)
        = (((p \into \Nat0.Fast) \modulo d) \into Signed \into \Integer)
      := refl _.
    leibniz
      -> g,
      -> (conversion.embedding ((p \into \Nat0.Fast) \modulo d)),
      -> c
      in |- *.
    quod idem est.
Qed.

(* Bin.Signed.Law.conversion.ramp *)
Theorem ramp
  : \forall (x : Signed),
        ((ramp x) \into \Nat0) = Integer.ramp (x \into \Integer).
Proof.
  intros x.
  match x with | Negative p | Zero | Positive p end; quod idem est.
Qed.

(* Bin.Signed.Law.conversion.magnitude *)
Theorem magnitude
  : \forall (x : Signed),
        ((abs x) \into \Nat0) = Integer.abs (x \into \Integer).
Proof.
  intros x.
  match x with | Negative p | Zero | Positive p end; quod idem est.
Qed.

(* The number that [divide.floored] and [modulo.floored] divide is the one
 * [Integer]'s divide.
 *)
(* Bin.Signed.Law.conversion.floored_dividend *)
#[local]
Lemma floored_dividend
  : \forall (x : Signed) (d : \Nat.Fast),
      ((Signed.ramp x
          \add (Signed.ramp (\negate x)
              \mul Nat0.Fast.sub.saturating
                  (d \into \Nat0.Fast) 1%nat0_fast))
        \into \Nat0)
      = (Integer.ramp (x \into \Integer)
          \add (Integer.ramp (\negate (x \into \Integer))
              \mul Nat0.sub.saturating
                  (d \into \Nat \into \Nat0) 1%n0)).
Proof.
  intros x d.
  leibniz
    -> (Nat0.Fast.Law.conversion.addition
      (Signed.ramp x)
      (Signed.ramp (\negate x)
        \mul Nat0.Fast.sub.saturating
            (d \into \Nat0.Fast) 1%nat0_fast)),
    -> (Nat0.Fast.Law.conversion.multiplication
      (Signed.ramp (\negate x))
      (Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast)),
    -> (Nat0.Fast.Law.conversion.subtraction.saturating
      (d \into \Nat0.Fast) 1%nat0_fast),
    -> (conversion.ramp (\negate x)),
    -> (conversion.ramp x),
    -> (conversion.negation x)
    in |- *.
  quod idem est.
Qed.

Module division. (* Bin.Signed.Law.conversion.division *)

(* Bin.Signed.Law.conversion.division.floored *)
Theorem floored
  : \forall (x : Signed) (d : \Nat.Fast),
      ((divide.floored x d) \into \Integer)
      = Integer.divide.floored (x \into \Integer) (d \into \Nat).
Proof.
  intros x d.
  unfold divide.floored, Integer.divide.floored in |- *.
  leibniz
    -> (conversion.difference.extension
      ((Signed.ramp x
          \add (Signed.ramp (\negate x)
              \mul Nat0.Fast.sub.saturating
                  (d \into \Nat0.Fast) 1%nat0_fast))
        \div d)
      (Signed.ramp (\negate x))),
    -> (Nat0.Fast.Law.conversion.division
      (Signed.ramp x
        \add (Signed.ramp (\negate x)
            \mul Nat0.Fast.sub.saturating
                (d \into \Nat0.Fast) 1%nat0_fast))
      d),
    -> (floored_dividend x d),
    -> (conversion.ramp (\negate x)),
    -> (conversion.negation x)
    in |- *.
  quod idem est.
Qed.

End division. (* Bin.Signed.Law.conversion.division *)

Module modulo. (* Bin.Signed.Law.conversion.modulo *)

(* Bin.Signed.Law.conversion.modulo.floored *)
Theorem floored
  : \forall (x : Signed) (d : \Nat.Fast),
      ((modulo.floored x d) \into \Nat0)
      = Integer.modulo.floored (x \into \Integer) (d \into \Nat).
Proof.
  intros x d.
  unfold modulo.floored, Integer.modulo.floored in |- *.
  leibniz
    -> (Nat0.Fast.Law.conversion.modulo
      (Signed.ramp x
        \add (Signed.ramp (\negate x)
            \mul Nat0.Fast.sub.saturating
                (d \into \Nat0.Fast) 1%nat0_fast))
      d),
    -> (floored_dividend x d)
    in |- *.
  quod idem est.
Qed.

End modulo. (* Bin.Signed.Law.conversion.modulo *)

(* The laws [mutatis mutandis] reads: from here on a statement of this type is
 * moved into [Integer] and proved by [Integer]'s laws.
 *)
#[global]
Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Into.into Signed \Integer Bin_Signed_into_integer),
      constr:(@Bin.Signed.Law.conversion.injectivity))
    :: known ().

#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Bin.Signed.Law.conversion.negation)
    :: constr:(@Bin.Signed.Law.conversion.embedding)
    :: constr:(@Bin.Signed.Law.conversion.difference)
    :: constr:(@Bin.Signed.Law.conversion.difference.extension)
    :: constr:(@Bin.Signed.Law.conversion.addition)
    :: constr:(@Bin.Signed.Law.conversion.subtraction)
    :: constr:(@Bin.Signed.Law.conversion.multiplication)
    :: constr:(@Bin.Signed.Law.conversion.division)
    :: constr:(@Bin.Signed.Law.conversion.division.floored)
    :: constr:(@Bin.Signed.Law.conversion.modulo)
    :: constr:(@Bin.Signed.Law.conversion.modulo.floored)
    :: constr:(@Bin.Signed.Law.conversion.ramp)
    :: constr:(@Bin.Signed.Law.conversion.magnitude)
    :: constr:(@Bin.Signed.Law.conversion.comparison.equality)
    :: constr:(@Bin.Signed.Law.conversion.comparison.strict)
    :: constr:(@Bin.Signed.Law.conversion.order)
    :: constr:(@Bin.Signed.Law.conversion.reflexive.order)
    :: known ().

End conversion. (* Bin.Signed.Law.conversion *)

Module narrowing. (* Bin.Signed.Law.narrowing *)

Module nat0. (* Bin.Signed.Law.narrowing.nat0 *)

Module fast. (* Bin.Signed.Law.narrowing.nat0.fast *)

(* Bin.Signed.Law.narrowing.nat0.fast.retraction *)
Theorem retraction : \forall (n : \Nat0.Fast),
  n \into Signed \into Option \Nat0.Fast = Some n.
Proof.
  intro n.
  match n with | | p end; quod idem est.
Qed.

(* Bin.Signed.Law.narrowing.nat0.fast.specification *)
Theorem specification : \forall (x : Signed) (n : \Nat0.Fast),
  (x \into Option \Nat0.Fast) = Some n \Biconditional x = (n \into Signed).
Proof.
  intros x n.
  divide et impera.
  - intro e.
    match x with | p | | p end.
    + let proof f
        : None = Some n
        := e.
      ex f quodlibet.
    + let proof f
        : Some Nat0.Fast.Zero = Some n
        := e.
      leibniz (symm (Option.Law.some.injectivity f)) in |- *.
      quod idem est.
    + let proof f
        : Some (Nat0.Fast.Positive p) = Some n
        := e.
      leibniz (symm (Option.Law.some.injectivity f)) in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat0.fast.retraction n).
Qed.

End fast. (* Bin.Signed.Law.narrowing.nat0.fast *)

End nat0. (* Bin.Signed.Law.narrowing.nat0 *)

End narrowing. (* Bin.Signed.Law.narrowing *)

Module difference. (* Bin.Signed.Law.difference *)

Module nat0. (* Bin.Signed.Law.difference.nat0 *)

Module fast. (* Bin.Signed.Law.difference.nat0.fast *)

Module right. (* Bin.Signed.Law.difference.nat0.fast.right *)

(* Bin.Signed.Law.difference.nat0.fast.right.identity *)
Theorem identity
  : \forall (a : \Nat0.Fast), sub.nat0.fast a 0%nat0_fast = a \into Signed.
Proof.
  intro a.
  match a : Nat0.Fast with | Zero | Positive p end; quod idem est.
Qed.

End right. (* Bin.Signed.Law.difference.nat0.fast.right *)

End fast. (* Bin.Signed.Law.difference.nat0.fast *)

End nat0. (* Bin.Signed.Law.difference.nat0 *)

End difference. (* Bin.Signed.Law.difference *)

Module ramp. (* Bin.Signed.Law.ramp *)

(* Bin.Signed.Law.ramp.negative *)
Theorem negative : \forall (p : \Nat.Fast), ramp (- p) = 0%nat0_fast.
Proof.
  intro p.
  quod idem est.
Qed.

(* Bin.Signed.Law.ramp.positive *)
Theorem positive : \forall (p : \Nat.Fast), ramp (+ p) = p \into \Nat0.Fast.
Proof.
  intro p.
  quod idem est.
Qed.

(* Bin.Signed.Law.ramp.retraction *)
Theorem retraction : \forall (n : \Nat0.Fast), ramp (n \into Signed) = n.
Proof.
  intro n.
  match n : Nat0.Fast with | Zero | Positive p end; quod idem est.
Qed.

End ramp. (* Bin.Signed.Law.ramp *)

Module negation. (* Bin.Signed.Law.negation *)

(* Bin.Signed.Law.negation.zero *)
Theorem zero : \negate 0 = 0.
Proof.
  quod idem est.
Qed.

(* Bin.Signed.Law.negation.negative *)
Theorem negative : \forall (p : \Nat.Fast), \negate (- p) = + p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Bin.Signed.Law.negation.positive *)
Theorem positive : \forall (p : \Nat.Fast), \negate (+ p) = - p.
Proof.
  intro p.
  quod idem est.
Qed.

End negation. (* Bin.Signed.Law.negation *)

Module addition. (* Bin.Signed.Law.addition *)

(* Bin.Signed.Law.addition.associativity *)
Theorem associativity
  : \forall (x : Signed) (y : Signed) (z : Signed),
      (x \add y) \add z = x \add (y \add z).
Proof.
  intros x y z.
  mutatis mutandis (Signed -> \Integer) in |- *.
  ipso (Integer.Law.addition.associativity _ _ _).
Qed.

(* Bin.Signed.Law.addition.commutativity *)
Theorem commutativity
  : \forall (x : Signed) (y : Signed), x \add y = y \add x.
Proof.
  intros x y.
  mutatis mutandis (Signed -> \Integer) in |- *.
  ipso (Integer.Law.addition.commutativity _ _).
Qed.

(* Bin.Signed.Law.addition.identity *)
Theorem identity
  : \forall (x : Signed), (0 \add x = x) \Conjunction (x \add 0 = x).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis (Signed -> \Integer) in |- *.
    ipso (Integer.Law.addition.left.identity _).
  - mutatis mutandis (Signed -> \Integer) in |- *.
    ipso (Integer.Law.addition.right.identity _).
Qed.

(* Bin.Signed.Law.addition.inverse *)
Theorem inverse
  : \forall (x : Signed), ((\negate x) \add x = 0) \Conjunction (x \add (\negate x) = 0).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis (Signed -> \Integer) in |- *.
    ipso (Integer.Law.addition.left.inverse _).
  - mutatis mutandis (Signed -> \Integer) in |- *.
    ipso (Integer.Law.addition.right.inverse _).
Qed.

End addition. (* Bin.Signed.Law.addition *)

Module order. (* Bin.Signed.Law.order *)

Module strict. (* Bin.Signed.Law.order.strict *)

(* Bin.Signed.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {x : Signed} {y : Signed} {z : Signed},
      x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  mutatis mutandis (Signed -> \Integer) in h1, h2 |- *.
  ipso (Integer.Law.order.strict.transitivity h1 h2).
Qed.

(* Bin.Signed.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : Signed), \neg (x < x).
Proof.
  intro x.
  mutatis mutandis (Signed -> \Integer) in |- *.
  ipso (Integer.Law.order.strict.irreflexivity (x \into \Integer)).
Qed.

(* Bin.Signed.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (x : Signed) (y : Signed), (x < y) \Disjunction (x = y) \Disjunction (y < x).
Proof.
  intros x y.
  let proof t
    := Integer.Law.order.strict.trichotomy (x \into \Integer) (y \into \Integer).
  match t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj (modus aequans (conversion.order x y), less), _.
  - match rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.injectivity equal) \disj _)).
    + ipso (_ \disj (_ \disj (modus aequans (conversion.order y x), greater))).
Qed.

(* Bin.Signed.Law.order.strict.reflection *)
Theorem reflection
  : \forall (x : Signed) (y : Signed), less_than x y = true \Biconditional x < y.
Proof.
  intros x y.
  leibniz (conversion.comparison.strict x y) in |- *.
  let proof r := Ordered.reflection (x \into \Integer) (y \into \Integer).
  divide et impera.
  - intro c.
    ipso (modus aequans (conversion.order x y), (modus aequans r, c)).
  - intro h.
    ipso (modus aequans r, (modus aequans (conversion.order x y), h)).
Qed.

End strict. (* Bin.Signed.Law.order.strict *)

End order. (* Bin.Signed.Law.order *)

Module multiplication. (* Bin.Signed.Law.multiplication *)

(* Bin.Signed.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall (x : Signed) (y : Signed), x \mul y = y \mul x.
Proof.
  intros x y.
  mutatis mutandis (Signed -> \Integer) in |- *.
  ipso (Integer.Law.multiplication.commutativity _ _).
Qed.

(* Bin.Signed.Law.multiplication.associativity *)
Theorem associativity
  : \forall (x : Signed) (y : Signed) (z : Signed),
      (x \mul y) \mul z = x \mul (y \mul z).
Proof.
  intros x y z.
  mutatis mutandis (Signed -> \Integer) in |- *.
  ipso (Integer.Law.multiplication.associativity _ _ _).
Qed.

(* Bin.Signed.Law.multiplication.identity *)
Theorem identity
  : \forall (x : Signed),
        ((+ Nat.Fast.Unity) \mul x = x) \Conjunction (x \mul (+ Nat.Fast.Unity) = x).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis (Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.multiplication.left.identity _).
  - mutatis mutandis (Signed -> \Integer), (\Nat.Fast -> \Nat) in |- *.
    ipso (Integer.Law.multiplication.right.identity _).
Qed.

Module distributivity. (* Bin.Signed.Law.multiplication.distributivity *)

Module over. (* Bin.Signed.Law.multiplication.distributivity.over *)

(* Bin.Signed.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : Signed) (y : Signed) (z : Signed),
      (x \mul (y \add z) = (x \mul y) \add (x \mul z))
        \Conjunction ((y \add z) \mul x = (y \mul x) \add (z \mul x)).
Proof.
  intros x y z.
  divide et impera.
  - mutatis mutandis (Signed -> \Integer) in |- *.
    ipso (Integer.Law.multiplication.left.distributivity.over.addition _ _ _).
  - mutatis mutandis (Signed -> \Integer) in |- *.
    ipso (Integer.Law.multiplication.right.distributivity.over.addition _ _ _).
Qed.

End over. (* Bin.Signed.Law.multiplication.distributivity.over *)

End distributivity. (* Bin.Signed.Law.multiplication.distributivity *)

End multiplication. (* Bin.Signed.Law.multiplication *)

Module equality. (* Bin.Signed.Law.equality *)

(* Bin.Signed.Law.equality.reflection *)
Theorem reflection
  : \forall (x : Signed) (y : Signed), equal_to x y = true \Biconditional x = y.
Proof.
  intros x y.
  leibniz (conversion.comparison.equality x y) in |- *.
  let proof r := Setoid.Decidable.reflection (x \into \Integer) (y \into \Integer).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity (modus aequans r, e)).
  - intro e.
    ipso (modus aequans r, (congru (\into \Integer), e)).
Qed.

End equality. (* Bin.Signed.Law.equality *)

End Law. (* Bin.Signed.Law *)

End Signed. (* Bin.Signed *)

#[export]
Abbreviation Signed := Signed.T.

End Bin. (* Bin *)

Export (notations) Bin.Signed.

#[export]
Existing Instance Bin.Signed.Bin_Signed_add.
#[export]
Existing Instance Bin.Signed.Bin_Signed_div.
#[export]
Existing Instance Bin.Signed.Bin_Signed_modulo.
#[export]
Existing Instance Bin.Signed.Bin_Signed_mul.
#[export]
Existing Instance Bin.Signed.Bin_Signed_negate.
#[export]
Existing Instance Bin.Signed.Bin_Signed_sub.

(* A number of the type is written in binary digits under its scope,
 * [1011%b] for eleven and [(-1011)%b] for minus eleven, and a
 * closed one prints that way; a literal with any other digit is refused.
 *)
#[global]
Number Notation Bin.Signed Bin.Signed.interpret.numeral Bin.Signed.represent.numeral
  : principia_bin_signed_scope.

#[export]
Existing Instance Bin.Signed.Nat_Fast_into_bin_signed.
#[export]
Existing Instance Bin.Signed.Nat0_Fast_into_bin_signed.
#[export]
Existing Instance Bin.Signed.Bin_Signed_into_option_nat0_fast.
#[export]
Existing Instance Bin.Signed.Bin_Signed_into_option_nat_fast.
#[export]
Existing Instance Bin.Signed.Bin_Signed_into_integer.

(* [<] is not well founded on a signed type, there being no least value, so
 * the descent is on the magnitude: [abs] lands in [Nat0.Fast], where [<]
 * is well founded, and [Induced] pulls that back. [Integer] descends the same
 * way over [Nat0].
 *)
#[export]
Instance Bin_Signed_magnitude_well_founded
  : WF (Induced (<)%nat0_fast Bin.Signed.abs) :=
  WF.induced.preservation (<)%nat0_fast Bin.Signed.abs
    Nat0_Fast_less_than_well_founded.

#[export]
Instance Bin_Signed_comparable
  : Comparable Bin.Signed :=
  {| Setoid.Decidable.equal_to   := Bin.Signed.equal_to
   ; Setoid.Decidable.reflection := Bin.Signed.Law.equality.reflection |}.

#[export]
Instance Bin_Signed_hash
  : Hash Bin.Signed :=
  {| Hash.absorb :=
    \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . Bin.Signed.hash.absorb |}.

#[export]
Instance Bin_Signed_ordered
  : Ordered (<)%b :=
  {| Ordered.precedes      := Bin.Signed.less_than
   ; Ordered.reflection    := Bin.Signed.Law.order.strict.reflection
   ; Ordered.irreflexivity := Bin.Signed.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @Bin.Signed.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Bin.Signed.Law.order.strict.trichotomy |}.

#[export]
Instance Bin_Signed_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Bin.Signed.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

(* The tests, [compare], [min] and [max] as the instances above write them, moved into
 * [Integer] by [mutatis mutandis] along the conversion into [Integer], an order embedding.
 *)
#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(Comparable.Law.equality.injection
              (CA := Bin_Signed_comparable) (CB := Integer.Integer_comparable)
              (\into \Integer) (@Bin.Signed.Law.conversion.injectivity))
    :: constr:(Ordered.Law.order.strict.embedding
                  (OA := Bin_Signed_ordered) (OB := Integer.Integer_ordered)
                  (\into \Integer) Bin.Signed.Law.conversion.order)
    :: constr:(Ordered.Law.minimum.embedding
                  (OA := Bin_Signed_ordered) (OB := Integer.Integer_ordered)
                  (\into \Integer) Bin.Signed.Law.conversion.order)
    :: constr:(Ordered.Law.maximum.embedding
                  (OA := Bin_Signed_ordered) (OB := Integer.Integer_ordered)
                  (\into \Integer) Bin.Signed.Law.conversion.order)
    :: constr:(Ordered.Law.comparison.embedding
                  (OA := Bin_Signed_ordered) (OB := Integer.Integer_ordered)
                  (\into \Integer) Bin.Signed.Law.conversion.order)
    :: known ().

#[export]
Instance Bin_Signed_add_monoid
  : Monoid (\add) Bin.Signed.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Bin.Signed.Law.addition.associativity |} |}
   ; Monoid.identity := Bin.Signed.Law.addition.identity |}.

#[export]
Instance Bin_Signed_add_commutative : Commutative (A := Bin.Signed) (\add) :=
  {| Commutative.commutativity := Bin.Signed.Law.addition.commutativity |}.

(* What the signed type buys over [Nat0.Fast]: every value has an inverse,
 * so the additive monoid becomes a group.
 *)
#[export]
Instance Bin_Signed_add_group
  : Group (\add) Bin.Signed.Zero (\negate) :=
  {| Group.monoid  := Bin_Signed_add_monoid
   ; Group.inverse := Bin.Signed.Law.addition.inverse |}.

#[export]
Instance Bin_Signed_add_abelian_group
  : Group.Abelian (\add) Bin.Signed.Zero (\negate) :=
  {| Group.Abelian.group       := Bin_Signed_add_group
   ; Group.Abelian.commutativity := Bin_Signed_add_commutative |}.

#[export]
Instance Bin_Signed_mul_monoid
  : Monoid (A := Bin.Signed) (\mul) 1%b :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Bin.Signed.Law.multiplication.associativity |} |}
   ; Monoid.identity := Bin.Signed.Law.multiplication.identity |}.

#[export]
Instance Bin_Signed_mul_commutative : Commutative (A := Bin.Signed) (\mul) :=
  {| Commutative.commutativity := Bin.Signed.Law.multiplication.commutativity |}.

#[export]
Instance Bin_Signed_ring
  : Ring (\add) Bin.Signed.Zero (\negate) (\mul)
      1%b :=
  {| Ring.abelian_group  := Bin_Signed_add_abelian_group
   ; Ring.monoid         := Bin_Signed_mul_monoid
   ; Ring.distributivity :=
      {| Distributive.distributivity :=
        Bin.Signed.Law.multiplication.distributivity.over.addition |}
        |}.
