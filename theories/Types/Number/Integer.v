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
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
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

Module Integer. (* Integer *)

(* Integer.T *)
Inductive T : \Universe :=
  | Negative : Nat -> T
  | Zero     : T
  | Positive : Nat -> T.

#[export]
Abbreviation Integer := T.

(* The type written as a word. *)
#[global]
Notation "\Integer" := T (only parsing)
  : principia_type_scope.

(* The eliminator behind the [destruct] tactic, written out: no recursion,
 * since no constructor carries an [Integer].
 *)
(* Integer.induction *)
Definition induction
  : \forall (P : \Integer -> \Prop),
      (\forall (p : \Nat), P (Negative p)) ->
      P Zero ->
      (\forall (p : \Nat), P (Positive p)) ->
      (\forall (x : \Integer), P x)
  := \fun (P : \Integer -> \Prop)
      (negative : \forall (p : \Nat), P (Negative p))
      (zero : P Zero)
      (positive : \forall (p : \Nat), P (Positive p))
      (x : \Integer) .
      match x with
      | Negative p => negative p
      | Zero       => zero
      | Positive p => positive p
      end.

(* Short spellings for this module only. [+ p] and [- p] are prefixes, apart
 * from the infix [+]; the constructors of [Nat0] keep their qualified names.
 *)
#[local]
Notation "0"   := Zero (only parsing).
#[local]
Notation "+ p" := (Positive p) (at level 35, right associativity, only parsing).
#[local]
Notation "- p" := (Negative p) (at level 35, right associativity, only parsing).

#[local]
Abbreviation two := (Nat.Successor Nat.One) (only parsing).

(* Integer.negate *)
(* [\Integer -> \Integer] *)
Definition negate := \fun (x : \Integer) .
  match x with
  | - p => + p
  | 0   => 0
  | + p => - p
  end.

#[export]
Instance Integer_negate
  : Negate \Integer \Integer :=
  {| Negate.negate := negate |}.

(* Integer.abs *)
(* [\Integer -> \Nat0] *)
Definition abs := \fun (x : \Integer) .
  match x with
  | - p => Nat0.Positive p
  | 0   => Nat0.Zero
  | + p => Nat0.Positive p
  end.

(* Integer.ramp *)
(* [\Integer -> \Nat0] *)
Definition ramp := \fun (x : \Integer) .
  match x with
  | - _ => Nat0.Zero
  | 0   => Nat0.Zero
  | + p => Nat0.Positive p
  end.

Module represent. (* Integer.represent *)

(* [x] as a literal, in decimal; zero prints as [0], not [-0]. *)
(* Integer.represent.numeral *)
(* [\Integer -> Literal.Signed] *)
Definition numeral := \fun (x : \Integer) .
  match x with
  | - p => Literal.Signed.DEC (Literal.DEC.Signed.Negative (Nat.represent.digits p))
  | 0 =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive
          (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End))
  | + p => Literal.Signed.DEC (Literal.DEC.Signed.Positive (Nat.represent.digits p))
  end.

End represent. (* Integer.represent *)

Module interpret. (* Integer.interpret *)

Module numeral. (* Integer.interpret.numeral *)

(* The magnitude [u] that [Nat] reads, negative when [negative] holds; [0]
 * where [Nat] reads none, so [-0] is zero.
 *)
(* Integer.interpret.numeral.unsigned *)
(* [\Bool -> Literal.Unsigned -> \Integer] *)
Definition unsigned := \fun (negative : \Bool) (u : Literal.Unsigned) .
  match Nat.interpret.numeral u, negative with
  | None,   _     => 0
  | Some p, false => + p
  | Some p, true  => - p
  end.

End numeral. (* Integer.interpret.numeral *)

(* The number a signed literal spells, in decimal or hexadecimal. *)
(* Integer.interpret.numeral *)
(* [Literal.Signed -> \Integer] *)
Definition numeral := \fun (s : Literal.Signed) .
  match s with
  | Literal.Signed.DEC (Literal.DEC.Signed.Positive d) =>
      interpret.numeral.unsigned false (Literal.Unsigned.DEC d)
  | Literal.Signed.DEC (Literal.DEC.Signed.Negative d) =>
      interpret.numeral.unsigned true (Literal.Unsigned.DEC d)
  | Literal.Signed.HEX (Literal.HEX.Signed.Positive h) =>
      interpret.numeral.unsigned false (Literal.Unsigned.HEX h)
  | Literal.Signed.HEX (Literal.HEX.Signed.Negative h) =>
      interpret.numeral.unsigned true (Literal.Unsigned.HEX h)
  end.

End interpret. (* Integer.interpret *)

(* A [Nat] read as its [Positive]. *)
#[export]
Instance Nat_into_integer
  : \Nat \Into \Integer :=
  {| Into.into := Integer.Positive |}.

#[export]
Instance Nat0_into_integer
  : \Nat0 \Into \Integer :=
  {| Into.into :=
      \fun (n : \Nat0) .
        match n return \Integer with
        | Nat0.Zero       => 0
        | Nat0.Positive p => + p
        end |}.

(* The conversions down: [None] below [0] for [Nat0], and at or below it for [Nat], where
 * [ramp] answers [Nat0.Zero] instead.
 *)
#[export]
Instance Integer_into_option_nat0
  : \Integer \Into Option \Nat0 :=
  {| Into.into :=
      \fun (x : \Integer) .
        match x with
        | - _ => None
        | 0   => Some Nat0.Zero
        | + p => Some (Nat0.Positive p)
        end |}.

#[export]
Instance Integer_into_option_nat
  : \Integer \Into Option \Nat :=
  {| Into.into :=
      \fun (x : \Integer) .
        match x with
        | - _ => None
        | 0   => None
        | + p => Some p
        end |}.

Module sub. (* Integer.sub *)

(* Integer.sub.nat *)
(* [\Nat -> \Nat -> \Integer] *)
Fixpoint nat (p : \Nat) (q : \Nat) : \Integer :=
  match p, q with
  | Nat.One, Nat.One                   => 0
  | Nat.One, Nat.Successor q'          => - q'
  | Nat.Successor p', Nat.One          => + p'
  | Nat.Successor p', Nat.Successor q' => nat p' q'
  end.

(* Integer.sub.nat0 *)
(* [\Nat0 -> \Nat0 -> \Integer] *)
Definition nat0 := \fun (a : \Nat0) (b : \Nat0) .
  match a, b with
  | Nat0.Zero, Nat0.Zero             => 0
  | Nat0.Zero, Nat0.Positive q       => - q
  | Nat0.Positive p, Nat0.Zero       => + p
  | Nat0.Positive p, Nat0.Positive q => sub.nat p q
  end.

End sub. (* Integer.sub *)

(* Integer.add *)
(* [\Integer -> \Integer -> \Integer] *)
Definition add := \fun (m : \Integer) (n : \Integer) .
  sub.nat0 (ramp m \add ramp n)
                          (ramp (\negate m) \add ramp (\negate n)).

#[export]
Instance Integer_add
  : Add \Integer \Integer \Integer :=
  {| Add.add := add |}.

#[local]
Open Scope principia_integer_scope.

(* Integer.sub *)
(* [\Integer -> \Integer -> \Integer] *)
Definition sub := \fun (m : \Integer) (n : \Integer) . m \add (\negate n).

#[export]
Instance Integer_sub
  : Sub \Integer \Integer \Integer :=
  {| Sub.sub := sub |}.

(* Integer.mul *)
(* [\Integer -> \Integer -> \Integer] *)
Definition mul := \fun (m : \Integer) (n : \Integer) .
  match m with
  | - p =>
      match n with
      | - q => + (p \mul q)
      | 0   => 0
      | + q => - (p \mul q)
      end
  | 0 => 0
  | + p =>
      match n with
      | - q => - (p \mul q)
      | 0   => 0
      | + q => + (p \mul q)
      end
  end.

#[export]
Instance Integer_mul
  : Mul \Integer \Integer \Integer :=
  {| Mul.mul := mul |}.

(* The divisor is a [Nat], so it is never zero and no case is missing: the
 * magnitude is divided and the sign carried over.
 *)
(* Integer.divide *)
(* [\Integer -> \Nat -> \Integer] *)
Definition divide := \fun (x : \Integer) (d : \Nat) .
  match x with
  | - p => \negate (((p \into \Nat0) \div d) \into \Integer)
  | 0   => 0
  | + p => ((p \into \Nat0) \div d) \into \Integer
  end.

#[export]
Instance Integer_div
  : Div \Integer \Nat \Integer :=
  {| Div.div := divide |}.

(* The remainder of [\div], with the sign of [x]: [-7] by [3] is [-2] with
 * remainder [-1].
 *)
(* Integer.modulo *)
(* [\Integer -> \Nat -> \Integer] *)
Definition modulo := \fun (x : \Integer) (d : \Nat) .
  match x with
  | - p => \negate (((p \into \Nat0) \modulo d) \into \Integer)
  | 0   => 0
  | + p => ((p \into \Nat0) \modulo d) \into \Integer
  end.

#[export]
Instance Integer_modulo
  : Modulo \Integer \Nat \Integer :=
  {| Modulo.modulo := modulo |}.

(* The division that rounds down, so that its remainder is never negative:
 * [-7] by [3] is [-3] with remainder [2]. A negative [x] is first raised by
 * [d] once for each unit it lies below zero, [-7 \add (7 \mul 3)] being [14]; that
 * leaves the remainder as it was and makes the quotient larger by as many, so
 * [14] is divided as a [Nat0], [4] with remainder [2], and the [7] is taken
 * from the quotient again.
 *)

Module divide. (* Integer.divide *)

(* Integer.divide.floored *)
(* [\Integer -> \Nat -> \Integer] *)
Definition floored := \fun (x : \Integer) (d : \Nat) .
  sub.nat0
    ((ramp x
        \add (ramp (\negate x) \mul Nat0.sub.saturating (Nat0.Positive d) (Nat0.Positive Nat.One)))
      \div d)
    (ramp (\negate x)).

End divide. (* Integer.divide *)

Module modulo. (* Integer.modulo *)

(* Integer.modulo.floored *)
(* [\Integer -> \Nat -> \Nat0] *)
Definition floored := \fun (x : \Integer) (d : \Nat) .
  ((ramp x
      \add (ramp (\negate x) \mul Nat0.sub.saturating (Nat0.Positive d) (Nat0.Positive Nat.One)))
    \modulo d).

End modulo. (* Integer.modulo *)

Module Proposition. (* Integer.Proposition *)

(* Integer.Proposition.LessThan *)
(* [\Integer -> \Integer -> \Prop] *)
Definition LessThan := \fun (m : \Integer) (n : \Integer) .
  \forsome (k : \Nat), m \add (+ k) = n.

(* Integer.Proposition.LessThanOrEqualTo *)
(* [\Integer -> \Integer -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive Proposition.LessThan.

(* Integer.Proposition.Divides *)
(* [\Integer -> \Integer -> \Prop] *)
Definition Divides := \fun (d : \Integer) (n : \Integer) . \forsome (k : \Integer), d \mul k = n.

(* Integer.Proposition.Even *)
(* [\Integer -> \Prop] *)
Definition Even := \fun (n : \Integer) . Proposition.Divides (+ two) n.

(* Integer.Proposition.Odd *)
(* [\Integer -> \Prop] *)
Definition Odd := \fun (n : \Integer) .
  \forsome (k : \Integer), ((+ two) \mul k) \add (+ Nat.One) = n.

(* Integer.Proposition.Coprime *)
(* [\Integer -> \Integer -> \Prop] *)
Definition Coprime := \fun (a : \Integer) (b : \Integer) .
  Nat0.Proposition.Coprime (abs a) (abs b).

End Proposition. (* Integer.Proposition *)

#[global]
Notation "m < n" := (Proposition.LessThan m n) (only parsing)
  : principia_integer_scope.

#[global]
Notation "m <= n" := (Proposition.LessThanOrEqualTo m n) (only parsing)
  : principia_integer_scope.

(* The reversed spellings name no new relation: [m > n] is [n < m] with the
 * arguments the other way round, so no law is stated for them.
 *)
#[global]
Notation "m > n" := (Proposition.LessThan n m) (only parsing)
  : principia_integer_scope.
#[global]
Notation "m >= n" := (Proposition.LessThanOrEqualTo n m) (only parsing)
  : principia_integer_scope.

#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_integer_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_integer_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_integer_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_integer_scope.

(* Integer.equal_to *)
(* [\Integer -> \Integer -> \Bool] *)
Definition equal_to := \fun (m : \Integer) (n : \Integer) .
  match m with
  | - p =>
      match n with
      | - q => (p == q)
      | 0   => false
      | + _ => false
      end
  | 0 =>
      match n with
      | - _ => false
      | 0   => true
      | + _ => false
      end
  | + p =>
      match n with
      | - _ => false
      | 0   => false
      | + q => (p == q)
      end
  end.

Module hash. (* Integer.hash *)

(* [z] read into a hasher: [0] for zero; [10] or [11] for the sign, then the
 * magnitude by [Nat.hash.absorb].
 *)
(* Integer.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> \Integer -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (z : \Integer) (s : S) .
  match z with
  | - p => Nat.hash.absorb p (Hasher.absorb true (Hasher.absorb true s))
  | 0   => Hasher.absorb false s
  | + p => Nat.hash.absorb p (Hasher.absorb false (Hasher.absorb true s))
  end.

End hash. (* Integer.hash *)

(* Integer.less_than *)
(* [\Integer -> \Integer -> \Bool] *)
Definition less_than := \fun (m : \Integer) (n : \Integer) .
  match m with
  | - p =>
      match n with
      | - q => (q \precedes p)
      | 0   => true
      | + _ => true
      end
  | 0 =>
      match n with
      | - _ => false
      | 0   => false
      | + _ => true
      end
  | + p =>
      match n with
      | - _ => false
      | 0   => false
      | + q => (p \precedes q)
      end
  end.


(* Divisibility, parity and coprimality do not see the sign, so the deciders ask
 * [Nat0] about the magnitudes.
 *)
(* Integer.divides *)
(* [\Integer -> \Integer -> \Bool] *)
Definition divides := \fun (d : \Integer) (n : \Integer) . Nat0.divides (abs d) (abs n).

Module test. (* Integer.test *)

(* Integer.test.even *)
(* [\Integer -> \Bool] *)
Definition even := Nat0.test.even \compose abs.

(* Integer.test.odd *)
(* [\Integer -> \Bool] *)
Definition odd := Nat0.test.odd \compose abs.

(* Integer.test.coprime *)
(* [\Integer -> \Integer -> \Bool] *)
Definition coprime := \fun (a : \Integer) (b : \Integer) . Nat0.test.coprime (abs a) (abs b).

End test. (* Integer.test *)

Module Law1. (* Integer.Law *)

Module conversion. (* Integer.Law.conversion *)

Module from. (* Integer.Law.conversion.from *)

Module nat. (* Integer.Law.conversion.from.nat *)

(* Integer.Law.conversion.from.nat.computation *)
Theorem computation
  : \forall (p : \Nat), p \into \Integer = + p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Converting a [Nat] into an [Integer] through [Nat0] gives what the conversion straight into
 * [Integer] gives.
 *)
(* Integer.Law.conversion.from.nat.factorization *)
Theorem factorization
  : \forall (p : \Nat), p \into \Nat0 \into \Integer = p \into \Integer.
Proof.
  intro p.
  quod idem est.
Qed.

End nat. (* Integer.Law.conversion.from.nat *)

End from. (* Integer.Law.conversion.from *)
End conversion. (* Integer.Law.conversion *)

Module magnitude. (* Integer.Law.magnitude *)

Module negative. (* Integer.Law.magnitude.negative *)

(* Integer.Law.magnitude.negative.injectivity *)
Lemma injectivity
  : \forall {p : \Nat} {q : \Nat}, (- p) = - q -> p = q.
Proof.
  intros p q e.
  congru (\fun (x : \Integer) . match x with | - r => r | 0 => p | + _ => p end), e |- e'.
  simpl e'.
  ipso e'.
Qed.

End negative. (* Integer.Law.magnitude.negative *)

Module positive. (* Integer.Law.magnitude.positive *)

(* Integer.Law.magnitude.positive.injectivity *)
Lemma injectivity
  : \forall {p : \Nat} {q : \Nat}, (+ p) = + q -> p = q.
Proof.
  intros p q e.
  congru (\fun (x : \Integer) . match x with | - _ => p | 0 => p | + r => r end), e |- e'.
  simpl e'.
  ipso e'.
Qed.

End positive. (* Integer.Law.magnitude.positive *)

(* Integer.Law.magnitude.injectivity *)
Theorem injectivity
  : \forall (p : \Nat) (q : \Nat),
      (- p = - q -> p = q) \Conjunction (+ p = + q -> p = q).
Proof.
  intros p q.
  divide et impera.
  - ipso (@magnitude.negative.injectivity p q).
  - ipso (@magnitude.positive.injectivity p q).
Qed.

End magnitude. (* Integer.Law.magnitude *)

Module embedding. (* Integer.Law.embedding *)

(* Integer.Law.embedding.injectivity *)
Theorem injectivity
  : \forall {m : \Nat0} {n : \Nat0},
      (m \into \Integer) = (n \into \Integer) -> m = n.
Proof.
  intros m n e.
  match m with | | p end; match n with | | q end.
  - quod idem est.
  - ex e quodlibet.
  - ex e quodlibet.
  - let proof e' := magnitude.positive.injectivity e.
    leibniz e' in |- *.
    quod idem est.
Qed.

End embedding. (* Integer.Law.embedding *)

Module difference. (* Integer.Law.difference *)

Module nat. (* Integer.Law.difference.nat *)

(* Integer.Law.difference.nat.reflexivity *)
Lemma reflexivity : \forall (n : \Nat), sub.nat n n = 0.
Proof.
  intros n.
  match n with | | n' by IH end by Nat.induction.
  - quod idem est.
  - simpl.
    ipso IH.
Qed.

Module left. (* Integer.Law.difference.nat.left *)

Module inversion. (* Integer.Law.difference.nat.left.inversion *)

(* Integer.Law.difference.nat.left.inversion.addition *)
Lemma addition
  : \forall (k : \Nat) (p : \Nat), sub.nat (k \add p) p = + k.
Proof.
  intros k p.
  match p with | | p' by IH end by Nat.induction.
  - leibniz (Nat.Law.addition.commutativity k Nat.One) in |- *.
    quod idem est.
  - leibniz (Nat.Law.addition.commutativity k (Nat.Successor p')) in |- *.
    leibniz (Nat.Law.addition.commutativity k p') in IH.
    ipso IH.
Qed.

End inversion. (* Integer.Law.difference.nat.left.inversion *)

End left. (* Integer.Law.difference.nat.left *)

Module right. (* Integer.Law.difference.nat.right *)

Module inversion. (* Integer.Law.difference.nat.right.inversion *)

(* Integer.Law.difference.nat.right.inversion.addition *)
Lemma addition
  : \forall (k : \Nat) (p : \Nat), sub.nat p (k \add p) = - k.
Proof.
  intros k p.
  match p with | | p' by IH end by Nat.induction.
  - leibniz (Nat.Law.addition.commutativity k Nat.One) in |- *.
    quod idem est.
  - leibniz (Nat.Law.addition.commutativity k (Nat.Successor p')) in |- *.
    leibniz (Nat.Law.addition.commutativity k p') in IH.
    ipso IH.
Qed.

End inversion. (* Integer.Law.difference.nat.right.inversion *)

End right. (* Integer.Law.difference.nat.right *)

(* The three cases of [p] against [q], with the value of [sub.nat p q] in
 * each: a law of [sub.nat] holds when it holds below, at and above.
 *)
(* Integer.Law.difference.nat.analysis *)
#[local]
Lemma analysis
  : \forall (P : \Nat -> \Nat -> \Integer -> \Prop),
      (\forall (k : \Nat) (p : \Nat), P p (k \add p) (- k)) ->
      (\forall (p : \Nat), P p p 0) ->
      (\forall (k : \Nat) (q : \Nat), P (k \add q) q (+ k)) ->
      \forall (p : \Nat) (q : \Nat), P p q (sub.nat p q).
Proof.
  intros P below same above p q.
  match (Nat.Law.order.strict.trichotomy p q) with | lt | rest end.
  - unfold ( _ < _ )%n in lt.
    match lt with | k e end.
    leibniz?
      e,
      (Nat.Law.addition.commutativity p k)
      in |- *.
    leibniz (difference.nat.right.inversion.addition k p) in |- *.
    ipso (below k p).
  - match rest with | eq | gt end.
    + leibniz eq in |- *.
      leibniz (difference.nat.reflexivity q) in |- *.
      ipso (same q).
    + unfold ( _ < _ )%n in gt.
      match gt with | k e end.
      leibniz?
        e,
        (Nat.Law.addition.commutativity q k)
        in |- *.
      leibniz (difference.nat.left.inversion.addition k q) in |- *.
      ipso (above k q).
Qed.

(* Integer.Law.difference.nat.invariance *)
Lemma invariance
  : \forall {p : \Nat} {q : \Nat} {r : \Nat} {s : \Nat},
      (p \add s) = (r \add q) -> sub.nat p q = sub.nat r s.
Proof.
  lemma below
    : \forall (k : \Nat) (p : \Nat) (r : \Nat) (s : \Nat),
        (p \add s) = (r \add (k \add p)) -> - k = sub.nat r s.
  {
    intros k p r s h.
    leibniz
      -> (Nat.Law.addition.commutativity k p),
      -> (Nat.Law.addition.left.commutativity r p k)
      in h.
    leibniz
      -> (Nat.Law.addition.left.cancellation h),
      -> (Nat.Law.addition.commutativity r k)
      in |- *.
    leibniz (difference.nat.right.inversion.addition k r) in |- *.
    quod idem est.
  }
  lemma same
    : \forall (p : \Nat) (r : \Nat) (s : \Nat), (p \add s) = (r \add p) -> 0 = sub.nat r s.
  {
    intros p r s h.
    leibniz (Nat.Law.addition.commutativity r p) in h.
    leibniz
      -> (Nat.Law.addition.left.cancellation h),
      -> (difference.nat.reflexivity r)
      in |- *.
    quod idem est.
  }
  lemma above
    : \forall (k : \Nat) (q : \Nat) (r : \Nat) (s : \Nat),
        ((k \add q) \add s) = (r \add q) -> + k = sub.nat r s.
  {
    intros k q r s h.
    leibniz
      -> (Nat.Law.addition.commutativity k q),
      -> (Nat.Law.addition.associativity q k s),
      -> (Nat.Law.addition.commutativity r q)
      in h.
    leibniz (symm (Nat.Law.addition.left.cancellation h)) in |- *.
    leibniz (difference.nat.left.inversion.addition k s) in |- *.
    quod idem est.
  }
  intros p q r s h.
  ipso
    (difference.nat.analysis
      (\fun (p : \Nat) (q : \Nat) (d : \Integer) .
        \forall (r : \Nat) (s : \Nat), (p \add s) = (r \add q) -> d = sub.nat r s)
      below same above p q r s h).
Qed.

(* Integer.Law.difference.nat.negation *)
Lemma negation
  : \forall (p : \Nat) (q : \Nat), \negate (sub.nat p q) = sub.nat q p.
Proof.
  lemma below : \forall (k : \Nat) (p : \Nat), \negate (- k) = sub.nat (k \add p) p.
  {
    intros k p.
    leibniz (difference.nat.left.inversion.addition k p) in |- *.
    quod idem est.
  }
  lemma same : \forall (p : \Nat), \negate 0 = sub.nat p p.
  {
    intro p.
    leibniz (difference.nat.reflexivity p) in |- *.
    quod idem est.
  }
  lemma above : \forall (k : \Nat) (q : \Nat), \negate (+ k) = sub.nat q (k \add q).
  {
    intros k q.
    leibniz (difference.nat.right.inversion.addition k q) in |- *.
    quod idem est.
  }
  ipso
    (difference.nat.analysis (\fun (p : \Nat) (q : \Nat) (d : \Integer) . \negate d = sub.nat q p)
      below same above).
Qed.

(* Integer.Law.difference.nat.specification *)
Lemma specification
  : \forall (p : \Nat) (q : \Nat),
      (ramp (sub.nat p q) \add (q \into \Nat0))
    = (ramp (\negate (sub.nat p q)) \add (p \into \Nat0)).
Proof.
  lemma below
    : \forall (k : \Nat) (p : \Nat),
        (ramp (- k) \add ((k \add p : \Nat) \into \Nat0))%n0
          = (ramp (\negate (- k))\add (p \into \Nat0))%n0.
  {
    intros k p.
    quod idem est.
  }
  lemma same : \forall (p : \Nat),
    (ramp Zero \add (p \into \Nat0)) = (ramp (\negate Zero) \add (p \into \Nat0)).
  {
    intro p.
    quod idem est.
  }
  lemma above
    : \forall (k : \Nat) (q : \Nat),
        (ramp (+ k) \add (q \into \Nat0))%n0
          = (ramp (\negate (+ k)) \add ((k \add q : \Nat) \into \Nat0))%n0.
  {
    intros k q.
    quod idem est.
  }
  ipso
    (difference.nat.analysis
      (\fun (p : \Nat) (q : \Nat) (d : \Integer) . (ramp d \add (q \into \Nat0))
        = (ramp (\negate d) \add (p \into \Nat0)))
      below same above).
Qed.

Module negative. (* Integer.Law.difference.nat.negative *)

(* Integer.Law.difference.nat.negative.specification *)
Lemma specification
  : \forall (p : \Nat) (q : \Nat) (k : \Nat), sub.nat p q = - k \Biconditional (p \add k) = q.
Proof.
  intros p q k.
  divide et impera.
  - intro e.
    let proof s := difference.nat.specification p q.
    leibniz e in s.
    simpl s.
    let proof e' := Nat0.Law.positive.injectivity s.
    leibniz (Nat.Law.addition.commutativity p k) in |- *.
    ipso e'.
  - intro e.
    symm in e.
    leibniz e in |- *.
    leibniz (Nat.Law.addition.commutativity p k) in |- *.
    ipso (difference.nat.right.inversion.addition k p).
Qed.

End negative. (* Integer.Law.difference.nat.negative *)

Module zero. (* Integer.Law.difference.nat.zero *)

(* Integer.Law.difference.nat.zero.specification *)
Lemma specification
  : \forall (p : \Nat) (q : \Nat), sub.nat p q = 0 \Biconditional p = q.
Proof.
  intros p q.
  divide et impera.
  - intro e.
    let proof s := difference.nat.specification p q.
    leibniz e in s.
    simpl s.
    let proof e' := Nat0.Law.positive.injectivity s.
    ipso e'.
  - intro e.
    leibniz e in |- *.
    ipso (difference.nat.reflexivity q).
Qed.

End zero. (* Integer.Law.difference.nat.zero *)

Module positive. (* Integer.Law.difference.nat.positive *)

(* Integer.Law.difference.nat.positive.specification *)
Lemma specification
  : \forall (p : \Nat) (q : \Nat) (k : \Nat), sub.nat p q = + k \Biconditional (q \add k) = p.
Proof.
  intros p q k.
  divide et impera.
  - intro e.
    let proof s := difference.nat.specification p q.
    leibniz e in s.
    simpl s.
    let proof e' := Nat0.Law.positive.injectivity s.
    leibniz (Nat.Law.addition.commutativity q k) in |- *.
    ipso e'.
  - intro e.
    symm in e.
    leibniz e in |- *.
    leibniz (Nat.Law.addition.commutativity q k) in |- *.
    ipso (difference.nat.left.inversion.addition k q).
Qed.

End positive. (* Integer.Law.difference.nat.positive *)

(* Integer.Law.difference.nat.scaling *)
Lemma scaling
  : \forall (k : \Nat) (p : \Nat) (q : \Nat),
      (+ k) \mul sub.nat p q = sub.nat (k \mul p) (k \mul q).
Proof.
  intro k.
  lemma below
    : \forall (j : \Nat) (p : \Nat), (+ k) \mul (- j) = sub.nat (k \mul p) (k \mul (j \add p)).
  {
    intros j p.
    leibniz (Nat.Law.multiplication.left.distributivity.over.addition k j p) in |- *.
    leibniz (difference.nat.right.inversion.addition (k \mul j) (k \mul p)) in |- *.
    quod idem est.
  }
  lemma same : \forall (p : \Nat), (+ k) \mul 0 = sub.nat (k \mul p) (k \mul p).
  {
    intro p.
    leibniz (difference.nat.reflexivity (k \mul p)) in |- *.
    quod idem est.
  }
  lemma above
    : \forall (j : \Nat) (q : \Nat), (+ k) \mul (+ j) = sub.nat (k \mul (j \add q)) (k \mul q).
  {
    intros j q.
    leibniz (Nat.Law.multiplication.left.distributivity.over.addition k j q) in |- *.
    leibniz (difference.nat.left.inversion.addition (k \mul j) (k \mul q)) in |- *.
    quod idem est.
  }
  ipso
    (difference.nat.analysis
      (\fun (p : \Nat) (q : \Nat) (d : \Integer) . (+ k) \mul d = sub.nat (k \mul p) (k \mul q))
      below same above).
Qed.

End nat. (* Integer.Law.difference.nat *)

Module nat0. (* Integer.Law.difference.nat0 *)

(* Integer.Law.difference.nat0.canonicity *)
Lemma canonicity
  : \forall (x : \Integer), sub.nat0 (ramp x) (ramp (\negate x)) = x.
Proof.
  intros x.
  match x with | p | | p end; quod idem est.
Qed.

(* Integer.Law.difference.nat0.reflexivity *)
Lemma reflexivity
  : \forall (n : \Nat0), sub.nat0 n n = 0.
Proof.
  intros n.
  match n with | | p end.
  - quod idem est.
  - simpl.
    ipso (difference.nat.reflexivity p).
Qed.

Module left. (* Integer.Law.difference.nat0.left *)

Module inversion. (* Integer.Law.difference.nat0.left.inversion *)

(* Integer.Law.difference.nat0.left.inversion.addition *)
Lemma addition
  : \forall (k : \Nat) (a : \Nat0),
      sub.nat0 ((k \into \Nat0) \add a) a = + k.
Proof.
  intros k a.
  match a with | | q end.
  - quod idem est.
  - simpl.
    ipso (difference.nat.left.inversion.addition k q).
Qed.

End inversion. (* Integer.Law.difference.nat0.left.inversion *)

(* Integer.Law.difference.nat0.left.negation *)
Theorem negation : \forall (b : \Nat0), sub.nat0 Nat0.Zero b = \negate (b \into \Integer).
Proof.
  intro b.
  match b with | | q end; quod idem est.
Qed.

End left. (* Integer.Law.difference.nat0.left *)

Module right. (* Integer.Law.difference.nat0.right *)

Module inversion. (* Integer.Law.difference.nat0.right.inversion *)

(* Integer.Law.difference.nat0.right.inversion.addition *)
Lemma addition
  : \forall (k : \Nat) (a : \Nat0),
      sub.nat0 a ((k \into \Nat0) \add a) = - k.
Proof.
  intros k a.
  match a with | | q end.
  - quod idem est.
  - simpl.
    ipso (difference.nat.right.inversion.addition k q).
Qed.

End inversion. (* Integer.Law.difference.nat0.right.inversion *)

(* Integer.Law.difference.nat0.right.identity *)
Theorem identity : \forall (a : \Nat0), sub.nat0 a Nat0.Zero = a \into \Integer.
Proof.
  intro a.
  match a with | | p end; quod idem est.
Qed.

End right. (* Integer.Law.difference.nat0.right *)

(* Integer.Law.difference.nat0.specification *)
Theorem specification
  : \forall (a : \Nat0) (b : \Nat0),
      (ramp (sub.nat0 a b) \add b)
      = (ramp (\negate (sub.nat0 a b)) \add a).
Proof.
  intros a b.
  match a with | | p end; match b with | | q end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - simpl.
    ipso (difference.nat.specification p q).
Qed.

(* Integer.Law.difference.nat0.invariance *)
Theorem invariance
  : \forall {a : \Nat0} {b : \Nat0} {c : \Nat0} {d : \Nat0},
      (a \add d) = (c \add b) ->
      sub.nat0 a b = sub.nat0 c d.
Proof.
  intros a b c d h.
  match a with | | p end; match b with | | q end.
  - leibniz
      -> (Nat0.Law.addition.left.identity d),
      -> (Nat0.Law.addition.right.identity c)
      in h.
    leibniz h in |- *.
    leibniz (difference.nat0.reflexivity c) in |- *.
    quod idem est.
  - leibniz (Nat0.Law.addition.left.identity d) in h.
    euclid sub.nat0 Nat0.Zero (Nat0.Positive q)
      = - q                                   per definitionem
      = sub.nat0 c ((Nat0.Positive q) \add c) per difference.nat0.right.inversion.addition q c
      = sub.nat0 c (c \add (Nat0.Positive q)) per Nat0.Law.addition.commutativity c (Nat0.Positive q)
      = sub.nat0 c d                          per h.
  - leibniz (Nat0.Law.addition.commutativity c Nat0.Zero) in h.
    let proof h
      : ((p \into \Nat0) \add d) = c
      := h.
    symm in h.
    leibniz h in |- *.
    leibniz (difference.nat0.left.inversion.addition p d) in |- *.
    quod idem est.
  - match c with | | r end; match d with | | s end.
    + let proof e := Nat0.Law.positive.injectivity h.
      leibniz e in |- *.
      simpl.
      leibniz (difference.nat.reflexivity q) in |- *.
      quod idem est.
    + let proof e := Nat0.Law.positive.injectivity h.
      symm in e.
      leibniz e in |- *.
      simpl.
      leibniz (Nat.Law.addition.commutativity p s) in |- *.
      leibniz (difference.nat.right.inversion.addition s p) in |- *.
      quod idem est.
    + let proof e := Nat0.Law.positive.injectivity h.
      leibniz e in |- *.
      simpl.
      leibniz (difference.nat.left.inversion.addition r q) in |- *.
      quod idem est.
    + let proof e := Nat0.Law.positive.injectivity h.
      simpl.
      ipso (difference.nat.invariance e).
Qed.

(* Integer.Law.difference.nat0.negation *)
Lemma negation
  : \forall (a : \Nat0) (b : \Nat0),
      \negate (sub.nat0 a b) = sub.nat0 b a.
Proof.
  intros a b.
  match a with | | p end; match b with | | q end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - simpl.
    ipso (difference.nat.negation p q).
Qed.

(* Integer.Law.difference.nat0.additivity *)
Theorem additivity
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0) (d : \Nat0),
      (sub.nat0 a b) \add (sub.nat0 c d)
    = sub.nat0 (a \add c) (b \add d).
Proof.
  intros a b c d.
  lemma facto
    : (ramp (sub.nat0 a b) \add ramp (sub.nat0 c d)
      \add (b \add d))
      = (a \add c
        \add (ramp (\negate (sub.nat0 a b))
            \add ramp (\negate (sub.nat0 c d)))).
  {
    leibniz (Nat0.Law.addition.interchange
              (ramp (sub.nat0 a b))
              (ramp (sub.nat0 c d))
              b d) in |- *.
    leibniz (difference.nat0.specification a b) in |- *.
    leibniz (difference.nat0.specification c d) in |- *.
    leibniz (Nat0.Law.addition.interchange
              (ramp (\negate (sub.nat0 a b))) a
              (ramp (\negate (sub.nat0 c d))) c) in |- *.
    leibniz (Nat0.Law.addition.commutativity
              (ramp (\negate (sub.nat0 a b))
                \add ramp (\negate (sub.nat0 c d)))
              (a \add c)) in |- *.
    quod idem est.
  }
  let proof facto := @difference.nat0.invariance
    (ramp (sub.nat0 a b) \add ramp (sub.nat0 c d))
    (ramp (\negate (sub.nat0 a b))
      \add ramp (\negate (sub.nat0 c d)))
    (a \add c)
    (b \add d)
    facto.
  ipso facto.
Qed.

(* Integer.Law.difference.nat0.scaling *)
Lemma scaling
  : \forall (k : \Nat) (a : \Nat0) (b : \Nat0),
      (+ k) \mul sub.nat0 a b
      = sub.nat0
          ((k \into \Nat0) \mul a)
          ((k \into \Nat0) \mul b).
Proof.
  intros k a b.
  match a with | | p end; match b with | | q end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - lemma facto
      : (+ k) \mul sub.nat p q = sub.nat (k \mul p) (k \mul q).
    {
      ipso (difference.nat.scaling k p q).
    }
    let proof facto
      : (+ k) \mul sub.nat0 (p \into \Nat0) (q \into \Nat0)
        = sub.nat (k \mul p) (k \mul q)
      := facto.
    ipso facto.
Qed.

End nat0. (* Integer.Law.difference.nat0 *)

End difference. (* Integer.Law.difference *)

Module ramp. (* Integer.Law.ramp *)

(* Integer.Law.ramp.scaling *)
Lemma scaling
  : \forall (k : \Nat) (x : \Integer),
      ramp ((+ k) \mul x) = ((k \into \Nat0) \mul ramp x).
Proof.
  intros k x.
  match x with | x' | | x' end; quod idem est.
Qed.

End ramp. (* Integer.Law.ramp *)

Module negation. (* Integer.Law.negation *)

(* Integer.Law.negation.involution *)
Theorem involution : \forall (x : \Integer), \negate (\negate x) = x.
Proof.
  intros x.
  match x with | p | | n end; quod idem est.
Qed.

(* Integer.Law.negation.additivity *)
Theorem additivity
  : \forall (m : \Integer) (n : \Integer), \negate (m \add n) = (\negate m) \add (\negate n).
Proof.
  intros m n.
  symm in |- *.
  euclid (\negate m) \add (\negate n)
    = sub.nat0
        (ramp (\negate m) \add ramp (\negate n))
        (ramp (\negate (\negate m)) \add ramp (\negate (\negate n)))
        per definitionem
    = sub.nat0 (ramp (\negate m) \add ramp (\negate n)) (ramp m \add ramp n)
        per negation.involution m, negation.involution n
    = \negate (sub.nat0 (ramp m \add ramp n) (ramp (\negate m) \add ramp (\negate n)))
        per difference.nat0.negation
              (ramp m \add ramp n) (ramp (\negate m) \add ramp (\negate n))
    = \negate (m \add n)
        per definitionem.
Qed.

End negation. (* Integer.Law.negation *)

Module addition. (* Integer.Law.addition *)

(* Integer.Law.addition.associativity *)
Theorem associativity
  : \forall (l : \Integer) (m : \Integer) (n : \Integer),
      (l \add m) \add n = l \add (m \add n).
Proof.
  intros l m n.
  let proof el := symm (difference.nat0.canonicity l).
  let proof em := symm (difference.nat0.canonicity m).
  let proof en := symm (difference.nat0.canonicity n).
  leibniz el in |- *.
  leibniz em in |- *.
  leibniz en in |- *.
  leibniz (difference.nat0.additivity
            (ramp l)
            (ramp (\negate l))
            (ramp m)
            (ramp (\negate m))) in |- *.
  leibniz (difference.nat0.additivity
            (ramp l \add ramp m)
            (ramp (\negate l) \add ramp (\negate m))
            (ramp n)
            (ramp (\negate n))) in |- *.
  leibniz (difference.nat0.additivity
            (ramp m)
            (ramp (\negate m))
            (ramp n)
            (ramp (\negate n))) in |- *.
  leibniz (difference.nat0.additivity
            (ramp l)
            (ramp (\negate l))
            (ramp m \add ramp n)
            (ramp (\negate m) \add ramp (\negate n))) in |- *.
  leibniz (Nat0.Law.addition.associativity
            (ramp l)
            (ramp m)
            (ramp n)) in |- *.
  leibniz (Nat0.Law.addition.associativity
            (ramp (\negate l))
            (ramp (\negate m))
            (ramp (\negate n))) in |- *.
  quod idem est.
Qed.

(* Integer.Law.addition.commutativity *)
Theorem commutativity
  : \forall (m : \Integer) (n : \Integer), m \add n = n \add m.
Proof.
  intros m n.
  euclid m \add n
    = sub.nat0 (ramp m \add ramp n) (ramp (\negate m) \add ramp (\negate n))
        per definitionem
    = sub.nat0 (ramp n \add ramp m) (ramp (\negate n) \add ramp (\negate m))
        per Nat0.Law.addition.commutativity (ramp m) (ramp n),
            Nat0.Law.addition.commutativity (ramp (\negate m)) (ramp (\negate n))
    = n \add m
        per definitionem.
Qed.

Module left. (* Integer.Law.addition.left *)

(* Integer.Law.addition.left.identity *)
Theorem identity : \forall (n : \Integer), 0 \add n = n.
Proof.
  intros n.
  match n with | n' | | n' end; quod idem est.
Qed.

(* Integer.Law.addition.left.commutativity *)
Lemma commutativity
  : \forall (l : \Integer) (m : \Integer) (n : \Integer), l \add (m \add n) = m \add (l \add n).
Proof.
  intros l m n.
  euclid l \add (m \add n)
    = (m \add n) \add l per addition.commutativity l (m \add n)
    = m \add (n \add l) per addition.associativity m n l
    = m \add (l \add n) per addition.commutativity n l.
Qed.

(* Integer.Law.addition.left.inverse *)
Theorem inverse : \forall (n : \Integer), (\negate n) \add n = 0.
Proof.
  intros n.
  match n with | p | | p end.
  - ipso (difference.nat.reflexivity p).
  - quod idem est.
  - ipso (difference.nat.reflexivity p).
Qed.

(* Integer.Law.addition.left.cancellation *)
Theorem cancellation
  : \forall {k : \Integer} {m : \Integer} {n : \Integer}, k \add m = k \add n -> m = n.
Proof.
  intros k m n h.
  congru ((\add) (\negate k)), h |- h'.
  leibniz (symm (addition.associativity (\negate k) k m)) in h'.
  leibniz (symm (addition.associativity (\negate k) k n)) in h'.
  leibniz (addition.left.inverse k)  in h'.
  leibniz (addition.left.identity m) in h'.
  leibniz (addition.left.identity n) in h'.
  ipso h'.
Qed.

End left. (* Integer.Law.addition.left *)

Module right. (* Integer.Law.addition.right *)

(* Integer.Law.addition.right.identity *)
Theorem identity : \forall (n : \Integer), n \add 0 = n.
Proof.
  intros n.
  leibniz (addition.commutativity n 0) in |- *.
  ipso (addition.left.identity n).
Qed.

(* Integer.Law.addition.right.inverse *)
Theorem inverse : \forall (n : \Integer), n \add (\negate n) = 0.
Proof.
  intros n.
  leibniz (addition.commutativity n (\negate n)) in |- *.
  ipso (addition.left.inverse n).
Qed.

(* Integer.Law.addition.right.cancellation *)
Theorem cancellation
  : \forall {m : \Integer} {n : \Integer} {k : \Integer}, m \add k = n \add k -> m = n.
Proof.
  intros m n k h.
  leibniz (addition.commutativity m k) in h.
  leibniz (addition.commutativity n k) in h.
  ipso (addition.left.cancellation h).
Qed.

End right. (* Integer.Law.addition.right *)

(* Integer.Law.addition.interchange *)
Theorem interchange
  : \forall (a : \Integer) (b : \Integer) (c : \Integer) (d : \Integer),
      (a \add b) \add (c \add d) = (a \add c) \add (b \add d).
Proof.
  intros a b c d.
  euclid (a \add b) \add (c \add d)
    = a \add (b \add (c \add d)) per addition.associativity a b (c \add d)
    = a \add (c \add (b \add d)) per addition.left.commutativity b c d
    = (a \add c) \add (b \add d) per addition.associativity a c (b \add d).
Qed.

(* Integer.Law.addition.identity *)
Theorem identity
  : \forall (n : \Integer), (0 \add n = n) \Conjunction (n \add 0 = n).
Proof.
  intros n.
  divide et impera.
  - ipso (addition.left.identity  n).
  - ipso (addition.right.identity n).
Qed.

(* Integer.Law.addition.inverse *)
Theorem inverse
  : \forall (n : \Integer), ((\negate n) \add n = 0) \Conjunction (n \add (\negate n) = 0).
Proof.
  intros n.
  divide et impera.
  - ipso (addition.left.inverse  n).
  - ipso (addition.right.inverse n).
Qed.

(* Integer.Law.addition.cancellativity *)
Theorem cancellativity
  : \forall (m : \Integer) (n : \Integer) (k : \Integer),
    (m \add n = m \add k -> n = k) \Conjunction (m \add n = k \add n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m k n).
Qed.

Module inversion. (* Integer.Law.addition.inversion *)

(* Integer.Law.addition.inversion.subtraction *)
Theorem subtraction
  : \forall (m : \Integer) (n : \Integer), (m \sub n) \add n = m.
Proof.
  intros m n.
  let proof s
    : m \sub n = m \add (\negate n)
    := refl _.
  euclid (m \sub n) \add n
    = (m \add (\negate n)) \add n per s
    = m \add ((\negate n) \add n) per addition.associativity m (\negate n) n
    = m \add 0                      per addition.left.inverse n
    = m                             per addition.right.identity m.
Qed.

End inversion. (* Integer.Law.addition.inversion *)

Module order. (* Integer.Law.addition.order *)

Module strict. (* Integer.Law.addition.order.strict *)

(* Integer.Law.addition.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (k : \Integer) (m : \Integer) (n : \Integer),
      m < n -> k \add m < k \add n.
Proof.
  intros k m n h.
  unfold ( _ < _ ) in h.
  match h with | d e end.
  unfold ( _ < _ ) in |- *.
  exists d.
  leibniz (addition.associativity k m (+ d)) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

(* Adding [\negate x] to both sides takes [x] away again. *)
(* Integer.Law.addition.order.strict.cancellation *)
Theorem cancellation : \forall (x : \Integer) (y : \Integer) (z : \Integer),
  x \add y < x \add z -> y < z.
Proof.
  intros x y z h.
  let proof s := addition.order.strict.monotonicity (\negate x) (x \add y) (x \add z) h.
  leibniz?
    (addition.associativity (\negate x) x y),
    (addition.associativity (\negate x) x z),
    (addition.left.inverse x),
    (addition.left.identity y),
    (addition.left.identity z)
    in s.
  ipso s.
Qed.

End strict. (* Integer.Law.addition.order.strict *)

(* Integer.Law.addition.order.monotonicity *)
Theorem monotonicity : \forall (x : \Integer) (y : \Integer) (z : \Integer),
  y <= z -> x \add y <= x \add z.
Proof.
  intros x y z h.
  match h with | e | smaller end.
  - leibniz e in |- *.
    ipso (Closure.Reflexive.Same (refl (x \add z))).
  - ipso (Closure.Reflexive.Step (addition.order.strict.monotonicity x y z smaller)).
Qed.

Module mixed. (* Integer.Law.addition.order.mixed *)

(* [a \add b] is [a \add d] less a gap, and [a \add d] is [c \add d] less another, so the
 * two gaps added are the gap of [a \add b] below [c \add d].
 *)
(* Integer.Law.addition.order.mixed.monotonicity *)
Theorem monotonicity
  : \forall (a : \Integer) (b : \Integer) (c : \Integer) (d : \Integer),
      a <= c -> b < d -> a \add b < c \add d.
Proof.
  intros a b c d h k.
  let proof first := addition.order.strict.monotonicity a b d k.
  match h with | e | smaller end.
  - leibniz (symm e) in |- *.
    ipso first.
  - unfold ( _ < _ ) in smaller, first |- *.
    match smaller with | p ep end.
    match first with | q eq end.
    exists (q \add p).
    lemma facto : (a \add b) \add ((+ q) \add (+ p)) = c \add d.
    {
      euclid (a \add b) \add ((+ q) \add (+ p))
        = ((a \add b) \add (+ q))
          \add (+ p)   per addition.associativity (a \add b) (+ q) (+ p)
        = (a \add d) \add (+ p)              per eq
        = a \add (d \add (+ p))              per addition.associativity a d (+ p)
        = a \add ((+ p) \add d)              per addition.commutativity d (+ p)
        = (a \add (+ p)) \add d              per addition.associativity a (+ p) d
        = c \add d                         per ep.
    }
    ipso facto.
Qed.

End mixed. (* Integer.Law.addition.order.mixed *)

(* Equal right summands leave the left ones' order; a smaller right one makes
 * the sum smaller by [addition.order.mixed.monotonicity].
 *)
(* Integer.Law.addition.order.accumulation *)
Theorem accumulation
  : \forall (a : \Integer) (b : \Integer) (c : \Integer) (d : \Integer),
      a <= c -> b <= d -> a \add b <= c \add d.
Proof.
  intros a b c d h k.
  match k with | e | smaller end.
  - leibniz e in |- *.
    let proof s := addition.order.monotonicity d a c h.
    leibniz
      -> (addition.commutativity d a),
      -> (addition.commutativity d c)
      in s.
    ipso s.
  - ipso (Closure.Reflexive.Step (addition.order.mixed.monotonicity a b c d h smaller)).
Qed.

End order. (* Integer.Law.addition.order *)

End addition. (* Integer.Law.addition *)

Module subtraction. (* Integer.Law.subtraction *)

(* Integer.Law.subtraction.specification *)
Theorem specification
  : \forall (m : \Integer) (n : \Integer), m \sub n = m \add (\negate n).
Proof.
  intros m n.
  quod idem est.
Qed.

Module inversion. (* Integer.Law.subtraction.inversion *)

(* Integer.Law.subtraction.inversion.addition *)
Theorem addition
  : \forall (m : \Integer) (n : \Integer), (m \add n) \sub n = m.
Proof.
  intros m n.
  euclid (m \add n) \sub n
    = (m \add n) \add (\negate n)   per definitionem
    = m \add (n \add (\negate n))   per addition.associativity m n (\negate n)
    = m \add 0                        per addition.right.inverse n
    = m                               per addition.right.identity m.
Qed.

End inversion. (* Integer.Law.subtraction.inversion *)

Module right. (* Integer.Law.subtraction.right *)

(* [n \sub 0] is [n \add (\negate 0)]; reading it through [addition.inversion]
 * instead needs no fact about [\negate 0].
 *)
(* Integer.Law.subtraction.right.identity *)
Theorem identity : \forall (n : \Integer), n \sub 0 = n.
Proof.
  intros n.
  leibniz (symm (addition.right.identity (n \sub 0))) in |- *.
  ipso (addition.inversion.subtraction n 0).
Qed.

End right. (* Integer.Law.subtraction.right *)

(* Integer.Law.subtraction.anticommutativity *)
Theorem anticommutativity : \forall (x : \Integer) (y : \Integer), \negate (x \sub y) = y \sub x.
Proof.
  intros x y.
  euclid \negate (x \sub y)
    = \negate (x \add (\negate y))          per subtraction.specification x y
    = (\negate x) \add (\negate (\negate y))   per negation.additivity x (\negate y)
    = (\negate x) \add y                   per negation.involution y
    = y \add (\negate x)                   per addition.commutativity (\negate x) y
    = y \sub x                          per subtraction.specification y x.
Qed.

End subtraction. (* Integer.Law.subtraction *)

Module order. (* Integer.Law.order *)

Module strict. (* Integer.Law.order.strict *)

(* Integer.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (n : \Integer), \neg (n < n).
Proof.
  intros n.
  intro h.
  unfold ( _ < _ ) in h.
  match h with | k e end.
  let proof e' := trans e, (symm (addition.right.identity n)).
  let proof f := addition.left.cancellation e'.
  ex f quodlibet.
Qed.

(* Integer.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {l : \Integer} {m : \Integer} {n : \Integer},
      l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  unfold ( _ < _ ) in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  unfold ( _ < _ ) in |- *.
  exists (k1 \add k2).
  lemma facto : l \add ((+ k1) \add (+ k2)) = n.
  {
    leibniz (symm (addition.associativity l (+ k1) (+ k2))) in |- *.
    leibniz e1 in |- *.
    ipso e2.
  }
  ipso facto.
Qed.

(* Integer.Law.order.strict.reflection *)
Theorem reflection
  : \forall (m : \Integer) (n : \Integer), less_than m n = true \Biconditional m < n.
Proof.
  intros m n.
  unfold ( _ < _ ) in |- *.
  unfold (_ \add _) in |- *.
  match m with | Negative m' | Zero | Positive m' end;
    match n with | Negative n' | Zero | Positive n' end; divide et impera; simpl.
  - intro c.
    let proof lt := modus aequans (Ordered.reflection n' m'), c.
    unfold ( _ < _ )%n in lt.
    match lt : Exists with | introduction k e end.
    exists k.
    leibniz (Nat.Law.addition.commutativity n' k) in e.
    ipso (modus aequans (difference.nat.negative.specification k m' n'), e).
  - intro h.
    match h : Exists with | introduction k e end.
    modus aequans (difference.nat.negative.specification k m' n'), e |- e'.
    lemma smaller : (n' < m')%n.
    {
      unfold ( _ < _ )%n in |- *.
      exists k.
      leibniz (Nat.Law.addition.commutativity n' k) in |- *.
      ipso e'.
    }
    ipso (modus aequans (Ordered.reflection n' m'), smaller).
  - intro c.
    exists m'.
    ipso (difference.nat.reflexivity m').
  - intro h.
    quod idem est.
  - intro c.
    exists (n' \add m').
    ipso (difference.nat.left.inversion.addition n' m').
  - intro h.
    quod idem est.
  - quod est absurdum.
  - intro h.
    match h : Exists with | introduction k e end.
    ex e quodlibet.
  - quod est absurdum.
  - intro h.
    match h : Exists with | introduction k e end.
    ex e quodlibet.
  - intro c.
    exists n'.
    quod idem est.
  - intro h.
    quod idem est.
  - quod est absurdum.
  - intro h.
    match h : Exists with | introduction k e end.
    ex e quodlibet.
  - quod est absurdum.
  - intro h.
    match h : Exists with | introduction k e end.
    ex e quodlibet.
  - intro c.
    let proof lt := modus aequans (Ordered.reflection m' n'), c.
    unfold ( _ < _ )%n in lt.
    match lt : Exists with | introduction k e end.
    exists k.
    leibniz (symm e) in |- *.
    quod idem est.
  - intro h.
    match h : Exists with | introduction k e end.
    let proof e' := magnitude.positive.injectivity e.
    lemma smaller : (m' < n')%n.
    {
      unfold ( _ < _ )%n in |- *.
      exists k.
      ipso e'.
    }
    ipso (modus aequans (Ordered.reflection m' n'), smaller).
Qed.

(* Integer.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (m : \Integer) (n : \Integer), (m < n) \Disjunction (m = n) \Disjunction (n < m).
Proof.
  intros m n.
  lemma below : \forall (x : \Integer) (y : \Integer), less_than x y = true -> x < y.
  {
    intros x y c.
    ipso (modus aequans (order.strict.reflection x y), c).
  }
  match m with | Negative p | Zero | Positive p end;
    match n with | Negative q | Zero | Positive q end.
  - match (Nat.Law.order.strict.trichotomy q p) : Disjunction with
    | introduction_left l | introduction_right rest
    end.
    + disj (below (- p) (- q) (modus aequans (Ordered.reflection q p), l)), _.
    + match rest : Disjunction with | introduction_left e | introduction_right g end.
      * leibniz e in |- *.
        ipso (_ \disj ((refl (- p)) \disj _)).
      * let proof facto := below (- q) (- p) (modus aequans (Ordered.reflection p q), g).
        ipso (_ \disj (_ \disj facto)).
  - disj (below (- p) 0 (refl true)), _.
  - disj (below (- p) (+ q) (refl true)), _.
  - ipso (_ \disj (_ \disj (below (- q) 0 (refl true)))).
  - ipso (_ \disj ((refl 0) \disj _)).
  - disj (below 0 (+ q) (refl true)), _.
  - ipso (_ \disj (_ \disj (below (- q) (+ p) (refl true)))).
  - ipso (_ \disj (_ \disj (below 0 (+ p) (refl true)))).
  - match (Nat.Law.order.strict.trichotomy p q) : Disjunction with
    | introduction_left l | introduction_right rest
    end.
    + disj (below (+ p) (+ q) (modus aequans (Ordered.reflection p q), l)), _.
    + match rest : Disjunction with | introduction_left e | introduction_right g end.
      * leibniz e in |- *.
        ipso (_ \disj ((refl (+ q)) \disj _)).
      * let proof facto := below (+ q) (+ p) (modus aequans (Ordered.reflection q p), g).
        ipso (_ \disj (_ \disj facto)).
Qed.

End strict. (* Integer.Law.order.strict *)

Module sign. (* Integer.Law.order.sign *)

(* [- p] plus [+ p] is 0. *)
(* Integer.Law.order.sign.negativity *)
Theorem negativity : \forall (p : \Nat), - p < 0.
Proof.
  intro p.
  unfold ( _ < _ ) in |- *.
  exists p.
  ipso (addition.left.inverse (+ p)).
Qed.

(* Integer.Law.order.sign.positivity *)
Theorem positivity : \forall (p : \Nat), 0 < + p.
Proof.
  intro p.
  unfold ( _ < _ ) in |- *.
  exists p.
  quod idem est.
Qed.

End sign. (* Integer.Law.order.sign *)

Module negation. (* Integer.Law.order.negation *)

Module strict. (* Integer.Law.order.negation.strict *)

(* Adding [(\negate x) \add (\negate y)] to both sides of [x < y] leaves
 * [(\negate y) < (\negate x)].
 *)
(* Integer.Law.order.negation.strict.reversal *)
Theorem reversal : \forall (x : \Integer) (y : \Integer),
  x < y \Biconditional \negate y < \negate x.
Proof.
  intros x y.
  lemma forward : \forall (a : \Integer) (b : \Integer), a < b -> \negate b < \negate a.
  {
    intros a b h.
    let proof s := addition.order.strict.monotonicity ((\negate a) \add (\negate b)) a b h.
    leibniz?
      (addition.associativity (\negate a) (\negate b) a),
      (addition.associativity (\negate a) (\negate b) b),
      (addition.commutativity (\negate b) a),
      (addition.associativity (\negate a) a (\negate b)),
      (addition.left.inverse a),
      (addition.left.inverse b),
      (addition.left.identity (\negate b)),
      (addition.right.identity (\negate a))
      in s.
    ipso s.
  }
  divide et impera.
  - ipso (forward x y).
  - intro h.
    let proof s := forward (\negate y) (\negate x) h.
    leibniz
      -> (negation.involution x),
      -> (negation.involution y)
      in s.
    ipso s.
Qed.

End strict. (* Integer.Law.order.negation.strict *)

(* Equal sides stay equal, and a strict order reverses by
 * [order.negation.strict.reversal].
 *)
(* Integer.Law.order.negation.reversal *)
Theorem reversal : \forall (x : \Integer) (y : \Integer), x <= y -> \negate y <= \negate x.
Proof.
  intros x y h.
  match h with | e | smaller end.
  - leibniz e in |- *.
    ipso (Closure.Reflexive.Same (refl (\negate y))).
  - ipso (Closure.Reflexive.Step (modus aequans (order.negation.strict.reversal x y), smaller)).
Qed.

End negation. (* Integer.Law.order.negation *)

Module subtraction. (* Integer.Law.order.subtraction *)

Module left. (* Integer.Law.order.subtraction.left *)

(* Integer.Law.order.subtraction.left.monotonicity *)
Theorem monotonicity : \forall (x : \Integer) (y : \Integer) (z : \Integer),
  y < z -> y \sub x < z \sub x.
Proof.
  intros x y z h.
  leibniz
    -> (subtraction.specification y x),
    -> (subtraction.specification z x)
    in |- *.
  leibniz
    -> (addition.commutativity y (\negate x)),
    -> (addition.commutativity z (\negate x))
    in |- *.
  ipso (addition.order.strict.monotonicity (\negate x) y z h).
Qed.

End left. (* Integer.Law.order.subtraction.left *)

Module right. (* Integer.Law.order.subtraction.right *)

(* Integer.Law.order.subtraction.right.antitonicity *)
Theorem antitonicity : \forall (x : \Integer) (y : \Integer) (z : \Integer),
  y < z -> x \sub z < x \sub y.
Proof.
  intros x y z h.
  leibniz
    -> (subtraction.specification x z),
    -> (subtraction.specification x y)
    in |- *.
  let proof facto := addition.order.strict.monotonicity x (\negate z) (\negate y)
    (modus aequans (order.negation.strict.reversal y z), h).
  ipso facto.
Qed.

End right. (* Integer.Law.order.subtraction.right *)

(* Integer.Law.order.subtraction.positivity *)
Theorem positivity : \forall (x : \Integer) (y : \Integer), x < y \Biconditional 0 < y \sub x.
Proof.
  intros x y.
  leibniz (subtraction.specification y x) in |- *.
  divide et impera.
  - intro h.
    let proof s := addition.order.strict.monotonicity (\negate x) x y h.
    leibniz
      -> (addition.left.inverse x),
      -> (addition.commutativity (\negate x) y)
      in s.
    ipso s.
  - intro h.
    let proof s := addition.order.strict.monotonicity x 0 (y \add (\negate x)) h.
    leibniz?
      (addition.right.identity x),
      (addition.commutativity y (\negate x)),
      (addition.associativity x (\negate x) y),
      (addition.right.inverse x),
      (addition.left.identity y)
      in s.
    ipso s.
Qed.

(* Integer.Law.order.subtraction.nonnegativity *)
Theorem nonnegativity : \forall (x : \Integer) (y : \Integer), x <= y \Biconditional 0 <= y \sub x.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    match h with | same | less end.
    + leibniz
        -> same,
        -> (subtraction.specification y y),
        -> (addition.right.inverse y)
        in |- *.
      ipso (Closure.Reflexive.Law.reflexivity 0).
    + ipso
        (Closure.Reflexive.Law.inclusion _ _
          (modus aequans (order.subtraction.positivity x y), less)).
  - intro h.
    match h with | same | above end.
    + let proof r := addition.inversion.subtraction y x.
      leibniz?
        same,
        (addition.left.identity x)
        in r.
      leibniz r in |- *.
      ipso (Closure.Reflexive.Law.reflexivity y).
    + ipso
        (Closure.Reflexive.Law.inclusion _ _
          (modus aequans (order.subtraction.positivity x y), above)).
Qed.

End subtraction. (* Integer.Law.order.subtraction *)

Module incrementation. (* Integer.Law.order.incrementation *)

(* Integer.Law.order.incrementation.extensivity *)
Theorem extensivity : \forall (x : \Integer), x < x \add (+ Nat.One).
Proof.
  intro x.
  unfold ( _ < _ ) in |- *.
  exists Nat.One.
  quod idem est.
Qed.

(* A difference [k] is [1] or the successor of another, [j]; [1] gives
 * [x \add 1 = y], the successor gives [(x \add 1) \add j = y].
 *)
(* Integer.Law.order.incrementation.specification *)
Theorem specification : \forall (x : \Integer) (y : \Integer),
  x < y \Biconditional x \add (+ Nat.One) <= y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    unfold ( _ < _ ) in h.
    match h with | k e end.
    match k with | One | Successor j end.
    + ipso (Closure.Reflexive.Same e).
    + lemma facto : (x \add (+ Nat.One)) \add (+ j) = y.
      {
        leibniz (addition.associativity x (+ Nat.One) (+ j)) in |- *.
        ipso e.
      }
      lemma later : x \add (+ Nat.One) < y.
      {
        unfold ( _ < _ ) in |- *.
        exists j.
        ipso facto.
      }
      ipso (Closure.Reflexive.Step later).
  - intro h.
    match h with | e | later end.
    + leibniz (symm e) in |- *.
      ipso (order.incrementation.extensivity x).
    + ipso (order.strict.transitivity (order.incrementation.extensivity x) later).
Qed.

(* Integer.Law.order.incrementation.adjacency *)
Theorem adjacency : \forall (x : \Integer) (y : \Integer),
  \neg (x < y \Conjunction y < x \add (+ Nat.One)).
Proof.
  intros x y.
  intro h.
  match h with | above below end.
  match (modus aequans (order.incrementation.specification x y), above) with | e | later end.
  - leibniz (symm e) in below.
    ipso (order.strict.irreflexivity (x \add (+ Nat.One)) below).
  - ipso (order.strict.irreflexivity y (order.strict.transitivity below later)).
Qed.

End incrementation. (* Integer.Law.order.incrementation *)

Module decrementation. (* Integer.Law.order.decrementation *)

(* Integer.Law.order.decrementation.extensivity *)
Theorem extensivity : \forall (x : \Integer), x \sub (+ Nat.One) < x.
Proof.
  intro x.
  unfold ( _ < _ ) in |- *.
  exists Nat.One.
  euclid (x \sub (+ Nat.One)) \add (+ Nat.One)
    = (x \add (\negate (+ Nat.One)))
      \add (+ Nat.One)   per subtraction.specification x (+ Nat.One)
    = x \add ((\negate (+ Nat.One)) \add (+ Nat.One))
        per addition.associativity x (\negate (+ Nat.One)) (+ Nat.One)
    = x \add 0                                    per addition.left.inverse (+ Nat.One)
    = x                                        per addition.right.identity x.
Qed.

End decrementation. (* Integer.Law.order.decrementation *)

(* [x < y \add 1] is [x \add 1 <= y \add 1], and [1] cancels from both sides. *)
(* Integer.Law.order.discreteness *)
Theorem discreteness : \forall (x : \Integer) (y : \Integer),
  x < y \add (+ Nat.One) \Biconditional x <= y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    match (modus aequans (order.incrementation.specification x (y \add (+ Nat.One))), h)
      with | e | smaller end.
    + ipso (Closure.Reflexive.Same (addition.right.cancellation e)).
    + leibniz
        -> (addition.commutativity x (+ Nat.One)),
        -> (addition.commutativity y (+ Nat.One))
        in smaller.
      ipso (Closure.Reflexive.Step (addition.order.strict.cancellation (+ Nat.One) x y smaller)).
  - intro h.
    match h with | e | smaller end.
    + leibniz e in |- *.
      ipso (order.incrementation.extensivity y).
    + ipso (order.strict.transitivity smaller (order.incrementation.extensivity y)).
Qed.

Module embedding. (* Integer.Law.order.embedding *)

(* Both orders are a positive difference added, and the conversion of a [Nat0] to
 * an [Integer] carries a sum with a positive [k] to the same sum, case by case.
 *)
(* Integer.Law.order.embedding.preservation *)
Theorem preservation
  : \forall (m : \Nat0) (n : \Nat0),
      Nat0.Proposition.LessThan m n \Biconditional Proposition.LessThan (m \into \Integer) (n \into \Integer).
Proof.
  intros m n.
  lemma additivity
    : \forall (a : \Nat0) (k : \Nat),
        ((a \add (k \into \Nat0)) \into \Integer) = (a \into \Integer) \add (+ k).
  {
    intros a k.
    match a with | | p end; quod idem est.
  }
  divide et impera.
  - intro h.
    unfold Nat0.Proposition.LessThan in h.
    match h with | k e end.
    unfold Proposition.LessThan in |- *.
    exists k.
    leibniz?
      (additivity m k),
      e
      in |- *.
    quod idem est.
  - intro h.
    unfold Proposition.LessThan in h.
    match h with | k e end.
    unfold Nat0.Proposition.LessThan in |- *.
    exists k.
    leibniz (symm (additivity m k)) in e.
    ipso (embedding.injectivity e).
Qed.

(* Integer.Law.order.embedding.nonnegativity *)
Theorem nonnegativity : \forall (n : \Nat0), 0 <= (n \into \Integer).
Proof.
  intro n.
  match n with | | p end.
  - ipso (Closure.Reflexive.Same (refl 0)).
  - ipso (Closure.Reflexive.Step (order.sign.positivity p)).
Qed.

End embedding. (* Integer.Law.order.embedding *)

End order. (* Integer.Law.order *)

Module equality. (* Integer.Law.equality *)

(* Integer.Law.equality.reflection *)
Theorem reflection
  : \forall (m : \Integer) (n : \Integer), equal_to m n = true \Biconditional m = n.
Proof.
  intros m n.
  match m with | Negative m' | Zero | Positive m' end;
    match n with | Negative n' | Zero | Positive n' end; divide et impera; simpl.
  - intro c.
    leibniz (modus aequans (Setoid.Decidable.reflection m' n'), c) in |- *.
    quod idem est.
  - intro e.
    leibniz (magnitude.negative.injectivity e) in |- *.
    ipso (Setoid.Decidable.Law.equality.reflexivity n').
  - quod est absurdum.
  - quod est absurdum.
  - quod est absurdum.
  - quod est absurdum.
  - quod est absurdum.
  - quod est absurdum.
  - intro c.
    quod idem est.
  - intro e.
    quod idem est.
  - quod est absurdum.
  - quod est absurdum.
  - quod est absurdum.
  - quod est absurdum.
  - quod est absurdum.
  - quod est absurdum.
  - intro c.
    leibniz (modus aequans (Setoid.Decidable.reflection m' n'), c) in |- *.
    quod idem est.
  - intro e.
    leibniz (magnitude.positive.injectivity e) in |- *.
    ipso (Setoid.Decidable.Law.equality.reflexivity n').
Qed.

End equality. (* Integer.Law.equality *)

Module multiplication. (* Integer.Law.multiplication *)

(* Integer.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall (m : \Integer) (n : \Integer), m \mul n = n \mul m.
Proof.
  intros m n.
  match m with | m' | | m' end; match n with | n' | | n' end.
  - ipso (congru Positive, (Nat.Law.multiplication.commutativity m' n')).
  - quod idem est.
  - ipso (congru Negative, (Nat.Law.multiplication.commutativity m' n')).
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (congru Negative, (Nat.Law.multiplication.commutativity m' n')).
  - quod idem est.
  - ipso (congru Positive, (Nat.Law.multiplication.commutativity m' n')).
Qed.

(* Integer.Law.multiplication.associativity *)
Theorem associativity
  : \forall (l : \Integer) (m : \Integer) (n : \Integer), (l \mul m) \mul n = l \mul (m \mul n).
Proof.
  intros l m n.
  match l with | l' | | l' end.
  - match m with | m' | | m' end.
    + match n with | n' | | n' end.
      * ipso (congru Negative, (Nat.Law.multiplication.associativity l' m' n')).
      * quod idem est.
      * ipso (congru Positive, (Nat.Law.multiplication.associativity l' m' n')).
    + quod idem est.
    + match n with | n' | | n' end.
      * ipso (congru Positive, (Nat.Law.multiplication.associativity l' m' n')).
      * quod idem est.
      * ipso (congru Negative, (Nat.Law.multiplication.associativity l' m' n')).
  - quod idem est.
  - match m with | m' | | m' end.
    + match n with | n' | | n' end.
      * ipso (congru Positive, (Nat.Law.multiplication.associativity l' m' n')).
      * quod idem est.
      * ipso (congru Negative, (Nat.Law.multiplication.associativity l' m' n')).
    + quod idem est.
    + match n with | n' | | n' end.
      * ipso (congru Negative, (Nat.Law.multiplication.associativity l' m' n')).
      * quod idem est.
      * ipso (congru Positive, (Nat.Law.multiplication.associativity l' m' n')).
Qed.

Module left. (* Integer.Law.multiplication.left *)

(* Integer.Law.multiplication.left.identity *)
Theorem identity : \forall (n : \Integer), (+ Nat.One) \mul n = n.
Proof.
  intros n.
  match n with | n' | | n' end; quod idem est.
Qed.

(* Integer.Law.multiplication.left.annihilation *)
Theorem annihilation : \forall (n : \Integer), 0 \mul n = 0.
Proof.
  intros n.
  quod idem est.
Qed.

(* Negating a factor negates the product: the signs say so under every pair
 * of constructors.
 *)
(* Integer.Law.multiplication.left.negation *)
Theorem negation
  : \forall (m : \Integer) (n : \Integer), (\negate m) \mul n = \negate (m \mul n).
Proof.
  intros m n.
  match m with | m' | | m' end.
  - match n with | n' | | n' end; quod idem est.
  - quod idem est.
  - match n with | n' | | n' end; quod idem est.
Qed.

Module positive. (* Integer.Law.multiplication.left.positive *)

Module distributivity. (* Integer.Law.multiplication.left.positive.distributivity *)

Module over. (* Integer.Law.multiplication.left.positive.distributivity.over *)

(* The positive case, which the general one below reduces to. It takes the
 * negation law from [left] rather than from [right]: [right.negation] is
 * proved from this module's own [negation], so reaching for it here would
 * make the two side modules need each other.
 *)
(* Integer.Law.multiplication.left.positive.distributivity.over.addition *)
Lemma addition
  : \forall (k : \Nat) (m : \Integer) (n : \Integer),
      (+ k) \mul (m \add n) = ((+ k) \mul m) \add ((+ k) \mul n).
Proof.
  intros k m n.
  unfold (_ \add _) in |- *.
  simpl.
  unfold add in |- *.
  leibniz (difference.nat0.scaling k
            (ramp m \add ramp n)
            (ramp (\negate m) \add ramp (\negate n))) in |- *.
  leibniz (Nat0.Law.multiplication.left.distributivity.over.addition
            (k \into \Nat0)
            (ramp m)
            (ramp n)) in |- *.
  leibniz (Nat0.Law.multiplication.left.distributivity.over.addition
            (k \into \Nat0)
            (ramp (\negate m))
            (ramp (\negate n))) in |- *.
  leibniz (ramp.scaling k m) in |- *.
  leibniz (ramp.scaling k n) in |- *.
  let proof nm := trans
                (trans
                  (multiplication.commutativity (+ k) (\negate m)),
                  (multiplication.left.negation m (+ k))),
                (congru (\negate), (multiplication.commutativity m (+ k))).
  let proof nn := trans
                (trans
                  (multiplication.commutativity (+ k) (\negate n)),
                  (multiplication.left.negation n (+ k))),
                (congru (\negate), (multiplication.commutativity n (+ k))).
  leibniz (symm nm) in |- *.
  leibniz (symm nn) in |- *.
  leibniz (ramp.scaling k (\negate m)) in |- *.
  leibniz (ramp.scaling k (\negate n)) in |- *.
  quod idem est.
Qed.

End over. (* Integer.Law.multiplication.left.positive.distributivity.over *)

End distributivity. (* Integer.Law.multiplication.left.positive.distributivity *)

End positive. (* Integer.Law.multiplication.left.positive *)

Module distributivity. (* Integer.Law.multiplication.left.distributivity *)

Module over. (* Integer.Law.multiplication.left.distributivity.over *)

(* Integer.Law.multiplication.left.distributivity.over.addition *)
Theorem addition
  : \forall (l : \Integer) (m : \Integer) (n : \Integer),
      l \mul (m \add n) = (l \mul m) \add (l \mul n).
Proof.
  intros l m n.
  match l with | p | | p end.
  - lemma facto
      : (\negate (+ p)) \mul (m \add n)
        = ((\negate (+ p)) \mul m) \add ((\negate (+ p)) \mul n).
    {
      euclid (\negate (+ p)) \mul (m \add n)
        = \negate ((+ p) \mul (m \add n))
            per multiplication.left.negation (+ p) (m \add n)
        = \negate (((+ p) \mul m) \add ((+ p) \mul n))
            per multiplication.left.positive.distributivity.over.addition p m n
        = (\negate ((+ p) \mul m)) \add (\negate ((+ p) \mul n))
            per negation.additivity ((+ p) \mul m) ((+ p) \mul n)
        = ((\negate (+ p)) \mul m) \add (\negate ((+ p) \mul n))
            per multiplication.left.negation (+ p) m
        = ((\negate (+ p)) \mul m) \add ((\negate (+ p)) \mul n)
            per multiplication.left.negation (+ p) n.
    }
    ipso facto.
  - quod idem est.
  - ipso (multiplication.left.positive.distributivity.over.addition p m n).
Qed.

End over. (* Integer.Law.multiplication.left.distributivity.over *)

End distributivity. (* Integer.Law.multiplication.left.distributivity *)

Module order. (* Integer.Law.multiplication.left.order *)

Module strict. (* Integer.Law.multiplication.left.order.strict *)

(* A positive [k] is [+ p], and [+ p] times the gap [d] is the gap [p \mul d]. *)
(* Integer.Law.multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (k : \Integer) (m : \Integer) (n : \Integer), 0 < k -> m < n -> k \mul m < k \mul n.
Proof.
  intros k m n hk h.
  unfold ( _ < _ ) in hk.
  match hk with | p positive end.
  leibniz (symm positive) in |- *.
  unfold ( _ < _ ) in h.
  match h with | d e end.
  unfold ( _ < _ ) in |- *.
  exists (p \mul d).
  lemma facto : ((+ p) \mul m) \add ((+ p) \mul (+ d)) = (+ p) \mul n.
  {
    leibniz (symm (multiplication.left.distributivity.over.addition (+ p) m (+ d))) in |- *.
    leibniz e in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* [\negate k] is positive, and [(\negate k) \mul m] is [\negate (k \mul m)]. *)
(* Integer.Law.multiplication.left.order.strict.reversal *)
Theorem reversal
  : \forall (k : \Integer) (m : \Integer) (n : \Integer), k < 0 -> m < n -> k \mul n < k \mul m.
Proof.
  intros k m n hk h.
  lemma positive : 0 < \negate k.
  {
    ipso (modus aequans (order.negation.strict.reversal k 0), hk).
  }
  let proof s := multiplication.left.order.strict.monotonicity (\negate k) m n positive h.
  leibniz
    -> (multiplication.left.negation k m),
    -> (multiplication.left.negation k n)
    in s.
  ipso (modus aequans (order.negation.strict.reversal (k \mul n) (k \mul m)), s).
Qed.

End strict. (* Integer.Law.multiplication.left.order.strict *)

(* Integer.Law.multiplication.left.order.monotonicity *)
Theorem monotonicity
  : \forall (k : \Integer) (m : \Integer) (n : \Integer), 0 <= k -> m <= n -> k \mul m <= k \mul n.
Proof.
  intros k m n hk h.
  match hk with | zero | positive end.
  - leibniz (symm zero) in |- *.
    leibniz
      -> (multiplication.left.annihilation m),
      -> (multiplication.left.annihilation n)
      in |- *.
    ipso (Closure.Reflexive.Same (refl 0)).
  - match h with | e | smaller end.
    + leibniz e in |- *.
      ipso (Closure.Reflexive.Same (refl (k \mul n))).
    + ipso (Closure.Reflexive.Step
              (multiplication.left.order.strict.monotonicity k m n positive smaller)).
Qed.

End order. (* Integer.Law.multiplication.left.order *)

End left. (* Integer.Law.multiplication.left *)

Module right. (* Integer.Law.multiplication.right *)

(* Integer.Law.multiplication.right.identity *)
Theorem identity : \forall (n : \Integer), n \mul (+ Nat.One) = n.
Proof.
  intros n.
  leibniz (multiplication.commutativity n (+ Nat.One)) in |- *.
  ipso (multiplication.left.identity n).
Qed.

(* Integer.Law.multiplication.right.annihilation *)
Theorem annihilation : \forall (n : \Integer), n \mul 0 = 0.
Proof.
  intros n.
  leibniz (multiplication.commutativity n 0) in |- *.
  ipso (multiplication.left.annihilation n).
Qed.

(* Integer.Law.multiplication.right.negation *)
Theorem negation
  : \forall (m : \Integer) (n : \Integer), m \mul (\negate n) = \negate (m \mul n).
Proof.
  intros m n.
  euclid m \mul (\negate n)
    = (\negate n) \mul m per multiplication.commutativity m (\negate n)
    = \negate (n \mul m) per multiplication.left.negation n m
    = \negate (m \mul n) per multiplication.commutativity n m.
Qed.

Module distributivity. (* Integer.Law.multiplication.right.distributivity *)

Module over. (* Integer.Law.multiplication.right.distributivity.over *)

(* Integer.Law.multiplication.right.distributivity.over.addition *)
Theorem addition
  : \forall (l : \Integer) (m : \Integer) (n : \Integer),
      (m \add n) \mul l = (m \mul l) \add (n \mul l).
Proof.
  intros l m n.
  euclid (m \add n) \mul l
    = l \mul (m \add n)          per multiplication.commutativity (m \add n) l
    = (l \mul m) \add (l \mul n) per multiplication.left.distributivity.over.addition l m n
    = (m \mul l) \add (l \mul n) per multiplication.commutativity l m
    = (m \mul l) \add (n \mul l) per multiplication.commutativity l n.
Qed.

End over. (* Integer.Law.multiplication.right.distributivity.over *)

End distributivity. (* Integer.Law.multiplication.right.distributivity *)

End right. (* Integer.Law.multiplication.right *)

(* Integer.Law.multiplication.identity *)
Theorem identity
  : \forall (n : \Integer), ((+ Nat.One) \mul n = n) \Conjunction (n \mul (+ Nat.One) = n).
Proof.
  intros n.
  divide et impera.
  - ipso (multiplication.left.identity  n).
  - ipso (multiplication.right.identity n).
Qed.

(* Integer.Law.multiplication.annihilativity *)
Theorem annihilativity
  : \forall (n : \Integer), (0 \mul n = 0) \Conjunction (n \mul 0 = 0).
Proof.
  intro n.
  divide et impera.
  - ipso (multiplication.left.annihilation n).
  - ipso (multiplication.right.annihilation n).
Qed.

Module distributivity. (* Integer.Law.multiplication.distributivity *)

Module over. (* Integer.Law.multiplication.distributivity.over *)

(* Integer.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : \Integer) (y : \Integer) (z : \Integer),
      (x \mul (y \add z) = (x \mul y) \add (x \mul z))
    \Conjunction ((y \add z) \mul x = (y \mul x) \add (z \mul x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (multiplication.left.distributivity.over.addition  x y z).
  - ipso (multiplication.right.distributivity.over.addition x y z).
Qed.

End over. (* Integer.Law.multiplication.distributivity.over *)

End distributivity. (* Integer.Law.multiplication.distributivity *)

(* Integer.Law.multiplication.interchange *)
Theorem interchange
  : \forall (a : \Integer) (b : \Integer) (c : \Integer) (d : \Integer),
      (a \mul b) \mul (c \mul d) = (a \mul c) \mul (b \mul d).
Proof.
  intros a b c d.
  leibniz (multiplication.associativity a b (c \mul d)) in |- *.
  let proof inner := symm (multiplication.associativity b c d).
  leibniz inner in |- *.
  leibniz (multiplication.commutativity b c) in |- *.
  leibniz (multiplication.associativity c b d) in |- *.
  let proof outer := symm (multiplication.associativity a c (b \mul d)).
  leibniz outer in |- *.
  quod idem est.
Qed.

(* Integer.Law.multiplication.cancellation *)
Theorem cancellation
  : \forall (k : \Integer) (m : \Integer) (n : \Integer),
      \neg (k = 0) -> k \mul m = k \mul n -> m = n.
Proof.
  intros k m n nonzero e.
  match k with | p | | p end.
  - match m with | a | | a end; match n with | b | | b end.
    + match (Nat.Law.multiplication.cancellativity p a b) with | cancel _ end.
      leibniz (cancel (magnitude.positive.injectivity e)) in |- *.
      quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + ex e quodlibet.
    + quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + ex e quodlibet.
    + match (Nat.Law.multiplication.cancellativity p a b) with | cancel _ end.
      leibniz (cancel (magnitude.negative.injectivity e)) in |- *.
      quod idem est.
  - unfold (\neg _) in nonzero.
    modus ponens nonzero, (refl 0) |- f.
    ex f quodlibet.
  - match m with | a | | a end; match n with | b | | b end.
    + match (Nat.Law.multiplication.cancellativity p a b) with | cancel _ end.
      leibniz (cancel (magnitude.negative.injectivity e)) in |- *.
      quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + ex e quodlibet.
    + quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + ex e quodlibet.
    + match (Nat.Law.multiplication.cancellativity p a b) with | cancel _ end.
      leibniz (cancel (magnitude.positive.injectivity e)) in |- *.
      quod idem est.
Qed.

(* Integer.Law.multiplication.magnitude *)
Theorem magnitude
  : \forall (m : \Integer) (n : \Integer),
      abs (m \mul n) = (abs m \mul abs n).
Proof.
  intros m n.
  match m with | m' | | m' end; match n with | n' | | n' end; quod idem est.
Qed.

Module positive. (* Integer.Law.multiplication.positive *)

(* Integer.Law.multiplication.positive.homomorphism *)
Theorem homomorphism
  : \forall (m : \Nat) (n : \Nat),
      (+ m) \mul (+ n) = + (m \mul n).
Proof.
  intros m n.
  quod idem est.
Qed.

End positive. (* Integer.Law.multiplication.positive *)

Module sign. (* Integer.Law.multiplication.sign *)

(* Each sign law multiplies an inequality by the first factor and rewrites
 * [x \mul 0] to [0].
 *)
(* Integer.Law.multiplication.sign.positivity *)
Theorem positivity : \forall (x : \Integer) (y : \Integer), 0 < x -> 0 < y -> 0 < x \mul y.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.monotonicity x 0 y hx hy.
  leibniz (multiplication.right.annihilation x) in s.
  ipso s.
Qed.

Module negation. (* Integer.Law.multiplication.sign.negation *)

(* Integer.Law.multiplication.sign.negation.positivity *)
Theorem positivity : \forall (x : \Integer) (y : \Integer), x < 0 -> y < 0 -> 0 < x \mul y.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.reversal x y 0 hx hy.
  leibniz (multiplication.right.annihilation x) in s.
  ipso s.
Qed.

End negation. (* Integer.Law.multiplication.sign.negation *)

Module left. (* Integer.Law.multiplication.sign.left *)

(* Integer.Law.multiplication.sign.left.negativity *)
Theorem negativity : \forall (x : \Integer) (y : \Integer), x < 0 -> 0 < y -> x \mul y < 0.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.reversal x 0 y hx hy.
  leibniz (multiplication.right.annihilation x) in s.
  ipso s.
Qed.

End left. (* Integer.Law.multiplication.sign.left *)

Module right. (* Integer.Law.multiplication.sign.right *)

(* Integer.Law.multiplication.sign.right.negativity *)
Theorem negativity : \forall (x : \Integer) (y : \Integer), 0 < x -> y < 0 -> x \mul y < 0.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.monotonicity x y 0 hx hy.
  leibniz (multiplication.right.annihilation x) in s.
  ipso s.
Qed.

End right. (* Integer.Law.multiplication.sign.right *)

End sign. (* Integer.Law.multiplication.sign *)

End multiplication. (* Integer.Law.multiplication *)

End Law1. (* Integer.Law *)
Import Law1.

#[export]
Instance Integer_comparable
  : Comparable \Integer :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := equality.reflection |}.

#[export]
Instance Integer_hash
  : Hash \Integer :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Integer_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := order.strict.reflection
   ; Ordered.irreflexivity := order.strict.irreflexivity
   ; Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.trichotomy    := order.strict.trichotomy |}.

Module Law2. (* Integer.Law *)

Module comparison. (* Integer.Law.comparison *)

(* Adding [z] on the left keeps each of the three answers. *)
(* Integer.Law.comparison.translation *)
Theorem translation
  : \forall (z : \Integer) (x : \Integer) (y : \Integer),
      ((z \add x) <=> (z \add y)) = (x <=> y).
Proof.
  intros z x y.
  let proof strict := Ordered.Law.comparison.strict.specification (A := \Integer).
  let proof greater := Ordered.Law.comparison.strict.transposition.specification (A := \Integer).
  match (x <=> y) with | Less | Equal | Greater end |- c.
  - let proof l := modus aequans (strict x y), c.
    let proof shifted := addition.order.strict.monotonicity z x y l.
    ipso (modus aequans (strict (z \add x) (z \add y)), shifted).
  - leibniz (modus aequans (Ordered.Law.comparison.equality.specification x y), c) in |- *.
    ipso (Ordered.Law.comparison.reflexivity (z \add y)).
  - let proof g := modus aequans (greater x y), c.
    let proof shifted := addition.order.strict.monotonicity z y x g.
    ipso (modus aequans (greater (z \add x) (z \add y)), shifted).
Qed.

Module right. (* Integer.Law.comparison.right *)

(* Integer.Law.comparison.right.translation *)
Theorem translation
  : \forall (x : \Integer) (y : \Integer) (z : \Integer),
      ((x \add z) <=> (y \add z)) = (x <=> y).
Proof.
  intros x y z.
  leibniz
    -> (addition.commutativity x z),
    -> (addition.commutativity y z)
    in |- *.
  ipso (comparison.translation z x y).
Qed.

End right. (* Integer.Law.comparison.right *)

(* Negation reverses each of the three answers, by [order.negation.strict.reversal]. *)
(* Integer.Law.comparison.negation *)
Theorem negation
  : \forall (x : \Integer) (y : \Integer), ((\negate x) <=> (\negate y)) = (y <=> x).
Proof.
  intros x y.
  let proof strict := Ordered.Law.comparison.strict.specification (A := \Integer).
  let proof greater := Ordered.Law.comparison.strict.transposition.specification (A := \Integer).
  match (y <=> x) with | Less | Equal | Greater end |- c.
  - let proof l := modus aequans (strict y x), c.
    let proof n := modus aequans (order.negation.strict.reversal y x), l.
    ipso (modus aequans (strict (\negate x) (\negate y)), n).
  - leibniz (modus aequans (Ordered.Law.comparison.equality.specification y x), c) in |- *.
    ipso (Ordered.Law.comparison.reflexivity (\negate x)).
  - let proof g := modus aequans (greater y x), c.
    let proof n := modus aequans (order.negation.strict.reversal x y), g.
    ipso (modus aequans (greater (\negate x) (\negate y)), n).
Qed.

End comparison. (* Integer.Law.comparison *)

Module minimum. (* Integer.Law.minimum *)

Module left. (* Integer.Law.minimum.left *)

Module distributivity. (* Integer.Law.minimum.left.distributivity *)

(* [z \add _] keeps and reflects the order, so it carries [min] over. *)
(* Integer.Law.minimum.left.distributivity.addition *)
Theorem addition
  : \forall (z : \Integer) (x : \Integer) (y : \Integer),
      z \add (\min) x y = \min (z \add x) (z \add y).
Proof.
  intros z x y.
  lemma shift : \forall (a : \Integer) (b : \Integer), a < b \Biconditional z \add a < z \add b.
  {
    intros a b.
    divide et impera.
    - intro h.
      ipso (addition.order.strict.monotonicity z a b h).
    - intro h.
      ipso (addition.order.strict.cancellation z a b h).
  }
  let proof facto := Ordered.Law.minimum.embedding (\fun (t : \Integer) . z \add t) shift x y.
  ipso facto.
Qed.

End distributivity. (* Integer.Law.minimum.left.distributivity *)

End left. (* Integer.Law.minimum.left *)

Module right. (* Integer.Law.minimum.right *)

Module distributivity. (* Integer.Law.minimum.right.distributivity *)

(* Integer.Law.minimum.right.distributivity.addition *)
Theorem addition
  : \forall (z : \Integer) (x : \Integer) (y : \Integer),
      \min x y \add z = \min (x \add z) (y \add z).
Proof.
  intros z x y.
  euclid (\min) x y \add z
    = z \add (\min) x y            per addition.commutativity (\min x y) z
    = \min (z \add x) (z \add y)   per minimum.left.distributivity.addition z x y
    = \min (x \add z) (z \add y)   per addition.commutativity z x
    = \min (x \add z) (y \add z)   per addition.commutativity z y.
Qed.

End distributivity. (* Integer.Law.minimum.right.distributivity *)

End right. (* Integer.Law.minimum.right *)

Module distributivity. (* Integer.Law.minimum.distributivity *)

(* Addition distributes over [min] from both sides, so that [Integer] with
 * [min] as its sum and [\add] as its product is a tropical semifield.
 *)
(* Integer.Law.minimum.distributivity.addition *)
Theorem addition
  : \forall (z : \Integer) (x : \Integer) (y : \Integer),
      z \add (\min) x y = \min (z \add x) (z \add y)
      \Conjunction \min x y \add z = \min (x \add z) (y \add z).
Proof.
  intros z x y.
  divide et impera.
  - ipso (minimum.left.distributivity.addition z x y).
  - ipso (minimum.right.distributivity.addition z x y).
Qed.

End distributivity. (* Integer.Law.minimum.distributivity *)

(* [negate] reverses the order, so the smaller of two values turns into the greater of
 * their negations.
 *)
(* Integer.Law.minimum.duality *)
Theorem duality
  : \forall (x : \Integer) (y : \Integer),
      \negate (\min x y) = \max (\negate x) (\negate y).
Proof.
  intros x y.
  lemma flipped : ((\negate x) \precedes (\negate y)) = (y \precedes x).
  {
    match (y \precedes x) with | true | false end |- c.
    - let proof l := modus aequans (Ordered.reflection y x), c.
      let proof n := modus aequans (order.negation.strict.reversal y x), l.
      ipso (modus aequans (Ordered.reflection (\negate x) (\negate y)), n).
    - let proof l := modus aequans (Ordered.Law.order.strict.refutation y x), c.
      let proof n := order.negation.reversal x y l.
      ipso (modus aequans (Ordered.Law.order.strict.refutation (\negate x) (\negate y)), n).
  }
  unfold (\min), (\max) in |- *.
  leibniz flipped in |- *.
  match (y \precedes x) with | true | false end; quod idem est.
Qed.

End minimum. (* Integer.Law.minimum *)

Module maximum. (* Integer.Law.maximum *)

Module left. (* Integer.Law.maximum.left *)

Module distributivity. (* Integer.Law.maximum.left.distributivity *)

(* Integer.Law.maximum.left.distributivity.addition *)
Theorem addition
  : \forall (z : \Integer) (x : \Integer) (y : \Integer),
      z \add (\max) x y = \max (z \add x) (z \add y).
Proof.
  intros z x y.
  lemma shift : \forall (a : \Integer) (b : \Integer), a < b \Biconditional z \add a < z \add b.
  {
    intros a b.
    divide et impera.
    - intro h.
      ipso (addition.order.strict.monotonicity z a b h).
    - intro h.
      ipso (addition.order.strict.cancellation z a b h).
  }
  let proof facto := Ordered.Law.maximum.embedding (\fun (t : \Integer) . z \add t) shift x y.
  ipso facto.
Qed.

End distributivity. (* Integer.Law.maximum.left.distributivity *)

End left. (* Integer.Law.maximum.left *)

End maximum. (* Integer.Law.maximum *)

Module division. (* Integer.Law.division *)

(* Integer.Law.division.magnitude *)
Theorem magnitude
  : \forall (x : \Integer) (d : \Nat),
      abs (x \div d) = (abs x \div d).
Proof.
  intros x d.
  match x with | p | | p end.
  - unfold (_ \div _) at 1 in |- *.
    simpl.
    leibniz (Nat0.Law.conversion.from.nat.computation p) in |- *.
    match ((Nat0.Positive p) \div d) with | | k end;
      quod idem est.
  - quod idem est.
  - unfold (_ \div _) at 1 in |- *.
    simpl.
    leibniz (Nat0.Law.conversion.from.nat.computation p) in |- *.
    match ((Nat0.Positive p) \div d) with | | k end;
      quod idem est.
Qed.

(* Integer.Law.division.exactness *)
Theorem exactness
  : \forall (x : \Integer) (d : \Nat),
      Nat0.Proposition.Divides (d \into \Nat0) (abs x)
      -> (x \div d) \mul (+ d) = x.
Proof.
  intros x d h.
  match x with | x' | | x' end.
  - unfold (_ \div _) in |- *.
    simpl.
    let proof e := Nat0.Law.division.exactness
                  (x' \into \Nat0) d h.
    match ((x' \into \Nat0) \div d) with | | m end.
    + ex e quodlibet.
    + ipso (congru Negative, (Nat0.Law.positive.injectivity e)).
  - quod idem est.
  - unfold (_ \div _) in |- *.
    simpl.
    let proof e := Nat0.Law.division.exactness
                  (x' \into \Nat0) d h.
    match ((x' \into \Nat0) \div d) with | | m end.
    + ex e quodlibet.
    + ipso (congru Positive, (Nat0.Law.positive.injectivity e)).
Qed.

(* Integer.Law.division.exhaustiveness *)
Theorem exhaustiveness
  : \forall (x : \Integer) (d : \Nat),
      Nat0.gcd.nat
        (abs (x \div (Nat0.gcd.nat (abs x) d)))
        (Nat0.quotient.nat.exact
          d (Nat0.gcd.nat (abs x) d)
          (Nat0.Law.gcd.nat.right.divisibility (abs x) d))
      = Nat.One.
Proof.
  intros x d.
  leibniz (division.magnitude x (Nat0.gcd.nat (abs x) d)) in |- *.
  ipso (Nat0.Law.gcd.nat.exhaustiveness (abs x) d).
Qed.

(* Integer.Law.division.invariance *)
Theorem invariance
  : \forall (x : \Integer) (d : \Nat) (k : \Nat),
      ((+ k) \mul x) \div (k \mul d) = x \div d.
Proof.
  intros x d k.
  match x with | p | | p end.
  - lemma facto : (- (k \mul p)) \div (k \mul d) = (- p) \div d.
    {
      unfold (_ \div _) in |- *.
      simpl.
      let proof h := Nat0.Law.division.invariance
                    (p \into \Nat0) d k.
      let proof h
        : (((k \mul p : \Nat) \into \Nat0) \div (k \mul d))
          = ((p \into \Nat0) \div d)
        := h.
      leibniz h in |- *.
      quod idem est.
    }
    ipso facto.
  - quod idem est.
  - lemma facto : (+ (k \mul p)) \div (k \mul d) = (+ p) \div d.
    {
      unfold (_ \div _) in |- *.
      simpl.
      let proof h := Nat0.Law.division.invariance
                    (p \into \Nat0) d k.
      let proof h
        : (((k \mul p : \Nat) \into \Nat0) \div (k \mul d))
          = ((p \into \Nat0) \div d)
        := h.
      leibniz h in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

Module dividend. (* Integer.Law.division.dividend *)

(* Integer.Law.division.dividend.reconstruction *)
Theorem reconstruction
  : \forall (x : \Integer) (d : \Nat), ((x \div d) \mul (+ d)) \add (x \modulo d) = x.
Proof.
  intros x d.
  lemma embedded
    : \forall (q : \Nat0) (r : \Nat0),
        ((q \into \Integer) \mul (+ d)) \add (r \into \Integer)
        = (((q \mul Nat0.Positive d) \add r) \into \Integer).
  {
    intros q r.
    match q with | | q' end; match r with | | r' end; quod idem est.
  }
  match x with | p | | p end.
  - let proof whole := Nat0.Law.division.dividend.reconstruction (p \into \Nat0) d.
    euclid (((- p) \div d) \mul (+ d)) \add ((- p) \modulo d)
      = ((\negate (((p \into \Nat0) \div d) \into \Integer)) \mul (+ d))
          \add (\negate (((p \into \Nat0) \modulo d) \into \Integer))
          per definitionem
      = \negate ((((p \into \Nat0) \div d) \into \Integer) \mul (+ d))
          \add (\negate (((p \into \Nat0) \modulo d) \into \Integer))
          per multiplication.left.negation (((p \into \Nat0) \div d) \into \Integer) (+ d)
      = \negate (((((p \into \Nat0) \div d) \into \Integer) \mul (+ d))
        \add (((p \into \Nat0) \modulo d) \into \Integer))
          per negation.additivity
                ((((p \into \Nat0) \div d) \into \Integer) \mul (+ d))
                  (((p \into \Nat0) \modulo d) \into \Integer)
      = \negate (
        ((((p \into \Nat0) \div d) \mul Nat0.Positive d) \add ((p \into \Nat0) \modulo d))
          \into \Integer)
          per embedded ((p \into \Nat0) \div d) ((p \into \Nat0) \modulo d)
      = \negate (p \into \Nat0 \into \Integer)
          per whole
      = - p
          per definitionem.
  - quod idem est.
  - let proof whole := Nat0.Law.division.dividend.reconstruction (p \into \Nat0) d.
    euclid (((+ p) \div d) \mul (+ d)) \add ((+ p) \modulo d)
      = ((((p \into \Nat0) \div d) \into \Integer) \mul (+ d))
        \add (((p \into \Nat0) \modulo d) \into \Integer)
          per definitionem
      = (((((p \into \Nat0) \div d) \mul Nat0.Positive d) \add ((p \into \Nat0) \modulo d))
          \into \Integer)
          per embedded ((p \into \Nat0) \div d) ((p \into \Nat0) \modulo d)
      = (p \into \Nat0 \into \Integer)
          per whole
      = + p
          per definitionem.
Qed.

End dividend. (* Integer.Law.division.dividend *)

Module remainder. (* Integer.Law.division.remainder *)

(* Integer.Law.division.remainder.magnitude *)
Theorem magnitude
  : \forall (x : \Integer) (d : \Nat),
      abs (x \modulo d) = (abs x \modulo d).
Proof.
  intros x d.
  match x with | p | | p end.
  - unfold (_ \modulo _) at 1 in |- *.
    simpl.
    leibniz (Nat0.Law.conversion.from.nat.computation p) in |- *.
    match ((Nat0.Positive p) \modulo d) with | | k end;
      quod idem est.
  - quod idem est.
  - unfold (_ \modulo _) at 1 in |- *.
    simpl.
    leibniz (Nat0.Law.conversion.from.nat.computation p) in |- *.
    match ((Nat0.Positive p) \modulo d) with | | k end;
      quod idem est.
Qed.

End remainder. (* Integer.Law.division.remainder *)

Module floored. (* Integer.Law.division.floored *)

Module dividend. (* Integer.Law.division.floored.dividend *)

(* Integer.Law.division.floored.dividend.reconstruction *)
Theorem reconstruction
  : \forall (x : \Integer) (d : \Nat),
      (divide.floored x d \mul (+ d)) \add (modulo.floored x d \into \Integer) = x.
Proof.
  intros x d.
  unfold divide.floored, modulo.floored in |- *.
  let below := ramp (\negate x) in |- *.
  let above := ramp x in |- *.
  let less := Nat0.sub.saturating (Nat0.Positive d) (Nat0.Positive Nat.One) in |- *.
  lemma canon : sub.nat0 above below = x.
  {
    ipso (difference.nat0.canonicity x).
  }
  lemma positive : (Nat0.Zero < Nat0.Positive d)%n0.
  {
    unfold Nat0.Proposition.LessThan in |- *.
    exists d.
    quod idem est.
  }
  lemma unit : (less \add Nat0.Positive Nat.One) = Nat0.Positive d.
  {
    leibniz (Nat0.Law.addition.commutativity less (Nat0.Positive Nat.One)) in |- *.
    ipso (Nat0.Law.subtraction.saturating.specification (Nat0.Law.order.succession _ _ positive)).
  }
  lemma grown : ((below \mul less) \add below) = (below \mul Nat0.Positive d).
  {
    leibniz (symm unit) in |- *.
    leibniz
      -> (Nat0.Law.multiplication.left.distributivity.over.addition below less
        (Nat0.Positive Nat.One)),
      -> (Nat0.Law.multiplication.right.identity below)
      in |- *.
    quod idem est.
  }
  lemma shifted
    : (((Nat0.Positive d \mul ((above \add (below \mul less)) \div d))
          \add ((above \add (below \mul less)) \modulo d))
        \add below)
      = (above \add ((Nat0.Positive d \mul below) \add Nat0.Zero)).
  {
    euclid (((Nat0.Positive d \mul ((above \add (below \mul less)) \div d))
              \add ((above \add (below \mul less)) \modulo d))
            \add below)
      = (((((above \add (below \mul less)) \div d) \mul Nat0.Positive d)
            \add ((above \add (below \mul less)) \modulo d))
          \add below)
          per Nat0.Law.multiplication.commutativity
                (Nat0.Positive d) ((above \add (below \mul less)) \div d)
      = ((above \add (below \mul less)) \add below)
          per Nat0.Law.division.dividend.reconstruction (above \add (below \mul less)) d
      = (above \add ((below \mul less) \add below))
          per Nat0.Law.addition.associativity above (below \mul less) below
      = (above \add (below \mul Nat0.Positive d))
          per grown
      = (above \add (Nat0.Positive d \mul below))
          per Nat0.Law.multiplication.commutativity below (Nat0.Positive d)
      = (above \add ((Nat0.Positive d \mul below) \add Nat0.Zero))
          per Nat0.Law.addition.right.identity (Nat0.Positive d \mul below).
  }
  leibniz
    -> (multiplication.commutativity
      (sub.nat0 ((above \add (below \mul less)) \div d) below) (+ d)),
    -> (difference.nat0.scaling d ((above \add (below \mul less)) \div d) below)
    in |- *.
  leibniz (symm
    (difference.nat0.right.identity ((above \add (below \mul less)) \modulo d))) in |- *.
  leibniz
    (difference.nat0.additivity
      ((d \into \Nat0) \mul ((above \add (below \mul less)) \div d))
      ((d \into \Nat0) \mul below)
      ((above \add (below \mul less)) \modulo d)
      Nat0.Zero)
    in |- *.
  let proof shifted'
    : ((((d \into \Nat0) \mul ((above \add (below \mul less)) \div d))
          \add ((above \add (below \mul less)) \modulo d))
        \add below)
      = (above \add (((d \into \Nat0) \mul below) \add Nat0.Zero))
    := shifted.
  leibniz (difference.nat0.invariance shifted') in |- *.
  ipso canon.
Qed.

End dividend. (* Integer.Law.division.floored.dividend *)

Module remainder. (* Integer.Law.division.floored.remainder *)

(* Integer.Law.division.floored.remainder.boundedness *)
Theorem boundedness
  : \forall (x : \Integer) (d : \Nat), (modulo.floored x d < (d \into \Nat0))%n0.
Proof.
  intros x d.
  unfold modulo.floored in |- *.
  ipso (Nat0.Law.division.remainder.boundedness _ _).
Qed.

End remainder. (* Integer.Law.division.floored.remainder *)

(* A smaller quotient gives a smaller number, whatever the remainders: the
 * next multiple of [d] is already beyond the reach of a remainder below [d].
 *)
(* Integer.Law.division.floored.quotient_separation *)
#[local]
Lemma quotient_separation
  : \forall (d : \Nat) (q1 : \Integer) (r1 : \Nat0) (q2 : \Integer) (r2 : \Nat0),
      q1 < q2 -> (r1 < (d \into \Nat0))%n0
      -> (q1 \mul (+ d)) \add (r1 \into \Integer) < (q2 \mul (+ d)) \add (r2 \into \Integer).
Proof.
  intros d q1 r1 q2 r2 h b.
  lemma absorbed : \forall (u : \Integer) (v : \Integer) (w : \Integer), u < v -> v <= w -> u < w.
  {
    intros u v w s t.
    match t with | same | smaller end.
    - leibniz (symm same) in |- *.
      ipso s.
    - ipso (order.strict.transitivity s smaller).
  }
  lemma bound : (r1 \into \Integer) < + d.
  {
    ipso (modus aequans (order.embedding.preservation r1 (Nat0.Positive d)), b).
  }
  let proof first := addition.order.strict.monotonicity (q1 \mul (+ d)) _ _ bound.
  lemma expanded : (q1 \add (+ Nat.One)) \mul (+ d) = (q1 \mul (+ d)) \add (+ d).
  {
    leibniz
      -> (multiplication.right.distributivity.over.addition (+ d) q1 (+ Nat.One)),
      -> (multiplication.left.identity (+ d))
      in |- *.
    quod idem est.
  }
  lemma next : (q1 \mul (+ d)) \add (+ d) <= q2 \mul (+ d).
  {
    let proof scaled
      := multiplication.left.order.monotonicity (+ d) _ _
        (order.embedding.nonnegativity (Nat0.Positive d))
        (modus aequans (order.incrementation.specification q1 q2), h).
    leibniz
      -> (multiplication.commutativity (+ d) (q1 \add (+ Nat.One))),
      -> (multiplication.commutativity (+ d) q2),
      -> expanded
      in scaled.
    ipso scaled.
  }
  lemma last : q2 \mul (+ d) <= (q2 \mul (+ d)) \add (r2 \into \Integer).
  {
    let proof grown
      := addition.order.monotonicity (q2 \mul (+ d)) _ _ (order.embedding.nonnegativity r2).
    leibniz (addition.right.identity (q2 \mul (+ d))) in grown.
    ipso grown.
  }
  ipso (absorbed _ _ _ (absorbed _ _ _ first next) last).
Qed.

(* Integer.Law.division.floored.uniqueness *)
Theorem uniqueness
  : \forall (x : \Integer) (d : \Nat) (q : \Integer) (r : \Nat0),
      (q \mul (+ d)) \add (r \into \Integer) = x -> (r < (d \into \Nat0))%n0
      -> divide.floored x d = q \Conjunction modulo.floored x d = r.
Proof.
  intros x d q r e b.
  let proof e0 := dividend.reconstruction x d.
  let proof b0 := remainder.boundedness x d.
  lemma quotient : divide.floored x d = q.
  {
    match (order.strict.trichotomy (divide.floored x d) q) : Disjunction with
    | introduction_left smaller | introduction_right rest
    end.
    - let proof gap
        := quotient_separation d _ (modulo.floored x d) q r smaller b0.
      leibniz
        -> e0,
        -> e
        in gap.
      ex (order.strict.irreflexivity _ gap) quodlibet.
    - match rest : Disjunction with | introduction_left same | introduction_right greater end.
      + ipso same.
      + let proof gap
          := quotient_separation d q r _ (modulo.floored x d) greater b.
        leibniz
          -> e0,
          -> e
          in gap.
        ex (order.strict.irreflexivity _ gap) quodlibet.
  }
  divide et impera.
  - ipso quotient.
  - leibniz quotient in e0.
    ipso (embedding.injectivity (addition.left.cancellation (trans e0, (symm e)))).
Qed.

End floored. (* Integer.Law.division.floored *)

End division. (* Integer.Law.division *)

Module divisibility. (* Integer.Law.divisibility *)

(* Integer.Law.divisibility.reflexivity *)
Theorem reflexivity : \forall (n : \Integer), Proposition.Divides n n.
Proof.
  intros n.
  unfold Proposition.Divides in |- *.
  exists (+ Nat.One).
  ipso (multiplication.right.identity n).
Qed.

(* Integer.Law.divisibility.transitivity *)
Theorem transitivity
  : \forall {l : \Integer} {m : \Integer} {n : \Integer},
      Proposition.Divides l m -> Proposition.Divides m n -> Proposition.Divides l n.
Proof.
  intros l m n h1 h2.
  unfold Proposition.Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  unfold Proposition.Divides in |- *.
  exists (k1 \mul k2).
  leibniz (symm (multiplication.associativity l k1 k2)) in |- *.
  leibniz e1 in |- *.
  ipso e2.
Qed.

Module addition. (* Integer.Law.divisibility.addition *)

(* Integer.Law.divisibility.addition.closure *)
Theorem closure
  : \forall {d : \Integer} {m : \Integer} {n : \Integer},
      Proposition.Divides d m -> Proposition.Divides d n -> Proposition.Divides d (m \add n).
Proof.
  intros d m n h1 h2.
  unfold Proposition.Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  unfold Proposition.Divides in |- *.
  exists (k1 \add k2).
  euclid d \mul (k1 \add k2)
    = (d \mul k1) \add (d \mul k2)
        per multiplication.left.distributivity.over.addition d k1 k2
    = m \add (d \mul k2) per e1
    = m \add n           per e2.
Qed.

End addition. (* Integer.Law.divisibility.addition *)

Module multiplication. (* Integer.Law.divisibility.multiplication *)

(* Integer.Law.divisibility.multiplication.closure *)
Theorem closure
  : \forall (d : \Integer) (m : \Integer) (n : \Integer), Proposition.Divides d m -> Proposition.Divides d (m \mul n).
Proof.
  intros d m n h.
  unfold Proposition.Divides in h.
  match h with | k e end.
  unfold Proposition.Divides in |- *.
  exists (k \mul n).
  leibniz (symm (multiplication.associativity d k n)) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

End multiplication. (* Integer.Law.divisibility.multiplication *)

(* Integer.Law.divisibility.magnitude *)
Theorem magnitude
  : \forall (d : \Integer) (n : \Integer), Proposition.Divides d n \Biconditional Nat0.Proposition.Divides (abs d) (abs n).
Proof.
  intros d n.
  divide et impera.
  - intro h.
    unfold Proposition.Divides in h.
    match h with | k hk end.
    unfold Nat0.Proposition.Divides in |- *.
    exists (abs k).
    leibniz (symm hk) in |- *.
    ipso (multiplication.magnitude d k).
  - intro h.
    match d with | p | | p end.
    + let proof x
        : (n \div p) \mul (+ p) = n
        := division.exactness n p h.
      let proof flip
        : (- p) \mul (n \div p) = \negate ((+ p) \mul (n \div p))
        := multiplication.left.negation (+ p) (n \div p).
      unfold Proposition.Divides in |- *.
      exists (\negate (n \div p)).
      euclid (- p) \mul (\negate (n \div p))
        = \negate ((- p) \mul (n \div p))
            per multiplication.right.negation (- p) (n \div p)
        = \negate (\negate ((+ p) \mul (n \div p))) per flip
        = (+ p) \mul (n \div p)
            per negation.involution ((+ p) \mul (n \div p))
        = (n \div p) \mul (+ p)
            per multiplication.commutativity (+ p) (n \div p)
        = n per x.
    + unfold Nat0.Proposition.Divides in h.
      match h with | k hk end.
      match n with | q | | q end.
      * ex hk quodlibet.
      * unfold Proposition.Divides in |- *.
        exists 0.
        quod idem est.
      * ex hk quodlibet.
    + let proof x
        : (n \div p) \mul (+ p) = n
        := division.exactness n p h.
      unfold Proposition.Divides in |- *.
      exists (n \div p).
      leibniz (multiplication.commutativity (+ p) (n \div p)) in |- *.
      ipso x.
Qed.

(* Integer.Law.divisibility.reflection *)
Theorem reflection
  : \forall (d : \Integer) (n : \Integer), divides d n = true \Biconditional Proposition.Divides d n.
Proof.
  intros d n.
  unfold divides in |- *.
  let proof facto := Biconditional.Law.transitivity
    (Nat0.Law.divisibility.reflection (abs d) (abs n))
    (Biconditional.Law.symmetry (divisibility.magnitude d n)).
  ipso facto.
Qed.

End divisibility. (* Integer.Law.divisibility *)

Module parity. (* Integer.Law.parity *)

(* Integer.Law.parity.totality *)
Theorem totality : \forall (n : \Integer), Proposition.Even n \Disjunction Proposition.Odd n.
Proof.
  intros n.
  match n with | p | | p end.
  - match p with | | p' by IH end by Nat.induction.
    + lemma side : Proposition.Odd (- Nat.One).
      {
        unfold Proposition.Odd in |- *.
        exists (- Nat.One).
        quod idem est.
      }
      disj _, side.
    + match IH with | ev | od end.
      * lemma side : Proposition.Odd (- (Nat.Successor p')).
        {
          unfold Proposition.Even, Proposition.Divides in ev.
          match ev with | k e end.
          unfold Proposition.Odd in |- *.
          exists (k \add (- Nat.One)).
          leibniz (multiplication.left.distributivity.over.addition (+ two) k (- Nat.One))
            in |- *.
          lemma facto
            : (((+ two) \mul k) \add (- two)) \add (+ Nat.One)
              = (- (Nat.Successor p')).
          {
            leibniz e in |- *.
            leibniz (addition.associativity (- p') (- two) (+ Nat.One))
              in |- *.
            lemma facto : (- p') \add (- Nat.One) = (- (Nat.Successor p')).
            {
              ipso (congru Negative, (Nat.Law.addition.commutativity p' Nat.One)).
            }
            ipso facto.
          }
          ipso facto.
        }
        disj _, side.
      * lemma side : Proposition.Even (- (Nat.Successor p')).
        {
          unfold Proposition.Odd in od.
          match od with | k e end.
          unfold Proposition.Even, Proposition.Divides in |- *.
          exists k.
          congru (\fun (x : \Integer) . x \add (- Nat.One)), e |- e'.
          let proof e'
            : (((+ two) \mul k) \add (+ Nat.One)) \add (- Nat.One) = (- p') \add (- Nat.One)
            := e'.
          leibniz (addition.associativity ((+ two) \mul k) (+ Nat.One) (- Nat.One))
            in e'.
          let proof e'
            : ((+ two) \mul k) \add 0 = (- p') \add (- Nat.One)
            := e'.
          leibniz (addition.right.identity ((+ two) \mul k)) in e'.
          leibniz e' in |- *.
          ipso (congru Negative, (Nat.Law.addition.commutativity p' Nat.One)).
        }
        disj side, _.
  - lemma side : Proposition.Even 0.
    {
      per reflexionem divisibility.reflection.
    }
    disj side, _.
  - match p with | | p' by IH end by Nat.induction.
    + lemma side : Proposition.Odd (+ Nat.One).
      {
        unfold Proposition.Odd in |- *.
        exists 0.
        quod idem est.
      }
      disj _, side.
    + match IH with | ev | od end.
      * lemma side : Proposition.Odd (+ (Nat.Successor p')).
        {
          unfold Proposition.Even, Proposition.Divides in ev.
          match ev with | k e end.
          unfold Proposition.Odd in |- *.
          exists k.
          leibniz e in |- *.
          ipso (congru Positive, (Nat.Law.addition.commutativity p' Nat.One)).
        }
        disj _, side.
      * lemma side : Proposition.Even (+ (Nat.Successor p')).
        {
          unfold Proposition.Odd in od.
          match od with | k e end.
          unfold Proposition.Even, Proposition.Divides in |- *.
          exists (k \add (+ Nat.One)).
          leibniz (multiplication.left.distributivity.over.addition
                    (+ two) k (+ Nat.One)) in |- *.
          lemma facto
            : ((+ two) \mul k) \add ((+ Nat.One) \add (+ Nat.One))
              = (+ (Nat.Successor p')).
          {
            leibniz (symm (addition.associativity
                          ((+ two) \mul k)
                          (+ Nat.One)
                          (+ Nat.One))) in |- *.
            leibniz e in |- *.
            ipso (congru Positive, (Nat.Law.addition.commutativity p' Nat.One)).
          }
          ipso facto.
        }
        disj side, _.
Qed.

Module even. (* Integer.Law.parity.even *)

Module addition. (* Integer.Law.parity.even.addition *)

(* Integer.Law.parity.even.addition.closure *)
Theorem closure
  : \forall {m : \Integer} {n : \Integer}, Proposition.Even m -> Proposition.Even n -> Proposition.Even (m \add n).
Proof.
  intros m n h1 h2.
  unfold Proposition.Even in h1.
  unfold Proposition.Even in h2.
  unfold Proposition.Even in |- *.
  ipso (divisibility.addition.closure h1 h2).
Qed.

End addition. (* Integer.Law.parity.even.addition *)

(* Integer.Law.parity.even.magnitude *)
Theorem magnitude : \forall (n : \Integer), Proposition.Even n \Biconditional Nat0.Proposition.Even (abs n).
Proof.
  intros n.
  unfold Proposition.Even, Nat0.Proposition.Even in |- *.
  ipso (divisibility.magnitude (+ two) n).
Qed.

(* Integer.Law.parity.even.reflection *)
Theorem reflection : \forall (n : \Integer), test.even n = true \Biconditional Proposition.Even n.
Proof.
  intros n.
  unfold test.even in |- *.
  let proof facto := Biconditional.Law.transitivity
    (Nat0.Law.parity.even.reflection (abs n))
    (Biconditional.Law.symmetry (parity.even.magnitude n)).
  ipso facto.
Qed.

End even. (* Integer.Law.parity.even *)

(* Integer.Law.parity.exclusion *)
Theorem exclusion : \forall (n : \Integer), \neg (Proposition.Even n \Conjunction Proposition.Odd n).
Proof.
  intros n.
  intro h.
  match h with | he ho end.
  unfold Proposition.Even, Proposition.Divides in he.
  match he with | k ek end.
  unfold Proposition.Odd in ho.
  match ho with | j ej end.
  lemma unit : (+ two) \mul (k \add (\negate j)) = (+ Nat.One).
  {
    leibniz (multiplication.left.distributivity.over.addition
              (+ two) k (\negate j)) in |- *.
    leibniz (multiplication.right.negation (+ two) j) in |- *.
    leibniz ek in |- *.
    leibniz (symm ej) in |- *.
    leibniz (addition.commutativity ((+ two) \mul j) (+ Nat.One)) in |- *.
    leibniz (addition.associativity
              (+ Nat.One)
              ((+ two) \mul j)
              (\negate ((+ two) \mul j))) in |- *.
    match (addition.inverse ((+ two) \mul j)) with | _ cancel end.
    leibniz cancel in |- *.
    leibniz (addition.right.identity (+ Nat.One)) in |- *.
    quod idem est.
  }
  lemma m'
  : abs (+ two) \mul abs (k \add (\negate j)) = abs (+ Nat.One).
  {
    leibniz (symm (multiplication.magnitude (+ two) (k \add (\negate j)))) in |- *.
    leibniz unit in |- *.
    quod idem est.
  }
  lemma ev : Nat0.Proposition.Even (Nat0.Positive Nat.One).
  {
    unfold Nat0.Proposition.Even, Nat0.Proposition.Divides in |- *.
    exists (abs (add k (\negate j))).
    ipso m'.
  }
  lemma od : Nat0.Proposition.Odd (Nat0.Positive Nat.One).
  {
    unfold Nat0.Proposition.Odd in |- *.
    exists Nat0.Zero.
    quod idem est.
  }
  ipso (Nat0.Law.parity.exclusion (Nat0.Positive Nat.One) (ev \conj od)).
Qed.

Module odd. (* Integer.Law.parity.odd *)

Module addition. (* Integer.Law.parity.odd.addition *)

(* Integer.Law.parity.odd.addition.evenness *)
Theorem evenness
  : \forall {m : \Integer} {n : \Integer}, Proposition.Odd m -> Proposition.Odd n -> Proposition.Even (m \add n).
Proof.
  intros m n h1 h2.
  unfold Proposition.Odd in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  unfold Proposition.Even, Proposition.Divides in |- *.
  exists ((k1 \add k2) \add (+ Nat.One)).
  symm in e1, e2.
  leibniz e1 in |- *.
  leibniz e2 in |- *.
  leibniz (multiplication.left.distributivity.over.addition
            (+ two) (k1 \add k2) (+ Nat.One)) in |- *.
  leibniz (multiplication.left.distributivity.over.addition
            (+ two) k1 k2) in |- *.
  lemma facto
    : (((+ two) \mul k1) \add ((+ two) \mul k2))
        \add ((+ Nat.One) \add (+ Nat.One))
      = (((+ two) \mul k1) \add (+ Nat.One))
        \add (((+ two) \mul k2) \add (+ Nat.One)).
  {
    leibniz (addition.interchange
              ((+ two) \mul k1) (+ Nat.One)
              ((+ two) \mul k2) (+ Nat.One)) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End addition. (* Integer.Law.parity.odd.addition *)

(* Each side excludes the other's even case, so totality on the far side
 * decides it.
 *)
(* Integer.Law.parity.odd.magnitude *)
Theorem magnitude : \forall (n : \Integer), Proposition.Odd n \Biconditional Nat0.Proposition.Odd (abs n).
Proof.
  intros n.
  divide et impera.
  - intro h.
    match (Nat0.Law.parity.totality (abs n)) with | ev | od end.
    + match (parity.even.magnitude n) with | _ back end.
      ex (parity.exclusion n ((back ev) \conj h)) quodlibet.
    + ipso od.
  - intro h.
    match (parity.totality n) with | ev | od end.
    + match (parity.even.magnitude n) with | forth _ end.
      ex (Nat0.Law.parity.exclusion (abs n) ((forth ev) \conj h)) quodlibet.
    + ipso od.
Qed.

(* Integer.Law.parity.odd.reflection *)
Theorem reflection : \forall (n : \Integer), test.odd n = true \Biconditional Proposition.Odd n.
Proof.
  intros n.
  unfold test.odd in |- *.
  let proof facto := Biconditional.Law.transitivity
    (Nat0.Law.parity.odd.reflection (abs n))
    (Biconditional.Law.symmetry (parity.odd.magnitude n)).
  ipso facto.
Qed.

End odd. (* Integer.Law.parity.odd *)

End parity. (* Integer.Law.parity *)

Module coprimality. (* Integer.Law.coprimality *)

(* Integer.Law.coprimality.reflection *)
Theorem reflection
  : \forall (a : \Integer) (b : \Integer), test.coprime a b = true \Biconditional Proposition.Coprime a b.
Proof.
  intros a b.
  unfold test.coprime, Proposition.Coprime in |- *.
  ipso (Nat0.Law.coprimality.reflection (abs a) (abs b)).
Qed.

End coprimality. (* Integer.Law.coprimality *)

Module narrowing. (* Integer.Law.narrowing *)

Module nat0. (* Integer.Law.narrowing.nat0 *)

(* Integer.Law.narrowing.nat0.retraction *)
Theorem retraction
  : \forall (n : \Nat0), (n \into \Integer \into Option \Nat0) = Some n.
Proof.
  intro n.
  match n with | Zero | Positive p end; quod idem est.
Qed.

(* Integer.Law.narrowing.nat0.specification *)
Theorem specification
  : \forall (x : \Integer) (n : \Nat0),
      (x \into Option \Nat0) = Some n \Biconditional x = (n \into \Integer).
Proof.
  intros x n.
  divide et impera.
  - intro e.
    match x with | Negative p | Zero | Positive p end.
    + ex e quodlibet.
    + let proof f := Option.Law.some.injectivity e.
      leibniz (symm f) in |- *.
      quod idem est.
    + let proof f := Option.Law.some.injectivity e.
      leibniz (symm f) in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat0.retraction n).
Qed.

(* Integer.Law.narrowing.nat0.failure *)
Theorem failure
  : \forall (x : \Integer), (x \into Option \Nat0) = None \Biconditional x < 0.
Proof.
  intro x.
  divide et impera.
  - intro e.
    match x with | Negative p | Zero | Positive p end.
    + unfold ( _ < _ ) in |- *.
      exists p.
      ipso (addition.left.inverse (+ p)).
    + ex e quodlibet.
    + ex e quodlibet.
  - intro h.
    match x with | Negative p | Zero | Positive p end.
    + quod idem est.
    + ex (order.strict.irreflexivity 0 h) quodlibet.
    + lemma above : 0 < + p.
      {
        unfold ( _ < _ ) in |- *.
        exists p.
        ipso (addition.left.identity (+ p)).
      }
      ex (order.strict.irreflexivity 0 (order.strict.transitivity above h)) quodlibet.
Qed.

End nat0. (* Integer.Law.narrowing.nat0 *)

Module nat. (* Integer.Law.narrowing.nat *)

(* Integer.Law.narrowing.nat.retraction *)
Theorem retraction
  : \forall (p : \Nat), ((+ p) \into Option \Nat) = Some p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Integer.Law.narrowing.nat.specification *)
Theorem specification
  : \forall (x : \Integer) (p : \Nat), (x \into Option \Nat) = Some p \Biconditional x = + p.
Proof.
  intros x p.
  divide et impera.
  - intro e.
    match x with | Negative q | Zero | Positive q end.
    + ex e quodlibet.
    + ex e quodlibet.
    + let proof f := Option.Law.some.injectivity e.
      leibniz f in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat.retraction p).
Qed.

(* Integer.Law.narrowing.nat.failure *)
Theorem failure
  : \forall (x : \Integer), (x \into Option \Nat) = None \Biconditional x <= 0.
Proof.
  intro x.
  divide et impera.
  - intro e.
    unfold ( _ <= _ ) in |- *.
    match x with | Negative p | Zero | Positive p end.
    + lemma below : - p < 0.
      {
        unfold ( _ < _ ) in |- *.
        exists p.
        ipso (addition.left.inverse (+ p)).
      }
      ipso (Closure.Reflexive.Step below).
    + ipso (Closure.Reflexive.Same (refl 0)).
    + ex e quodlibet.
  - intro h.
    unfold ( _ <= _ ) in h.
    match h with | e | lt end.
    + leibniz e in |- *.
      quod idem est.
    + match x with | Negative p | Zero | Positive p end.
      * quod idem est.
      * quod idem est.
      * lemma above : 0 < + p.
        {
          unfold ( _ < _ ) in |- *.
          exists p.
          ipso (addition.left.identity (+ p)).
        }
        ex (order.strict.irreflexivity 0 (order.strict.transitivity above lt)) quodlibet.
Qed.

End nat. (* Integer.Law.narrowing.nat *)

End narrowing. (* Integer.Law.narrowing *)

End Law2. (* Integer.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Integer.Law *)

End Integer. (* Integer *)

#[export]
Abbreviation Integer := Integer.T.

Export (notations) Integer.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [3%z], [(-3)%z] or [0x1F%z], and a closed one prints in decimal.
 * One of 5000 or more stays the call [Integer.interpret.numeral] on its
 * digits, until something computes it.
 *)
#[global]
Number Notation Integer Integer.interpret.numeral Integer.represent.numeral
  (abstract after 5000)
  : principia_integer_scope.

#[global]
Bind Scope principia_integer_scope with Integer.

#[export]
Existing Instance Integer.Nat_into_integer.
#[export]
Existing Instance Integer.Nat0_into_integer.
#[export]
Existing Instance Integer.Integer_into_option_nat0.
#[export]
Existing Instance Integer.Integer_into_option_nat.

#[export]
Instance Integer_magnitude_well_founded
  : WF (Induced (<)%n0 Integer.abs) :=
  WF.induced.preservation (<)%n0 Integer.abs
    Nat0_less_than_well_founded.

#[export]
Existing Instance Integer.Integer_add.
#[export]
Existing Instance Integer.Integer_div.
#[export]
Existing Instance Integer.Integer_modulo.
#[export]
Existing Instance Integer.Integer_mul.
#[export]
Existing Instance Integer.Integer_negate.
#[export]
Existing Instance Integer.Integer_sub.
#[export]
Existing Instance Integer.Integer_comparable.
#[export]
Existing Instance Integer.Integer_hash.
#[export]
Existing Instance Integer.Integer_ordered.

#[export]
Instance Integer_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Integer.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance Integer_add_monoid : Monoid (\add) Integer.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Integer.Law.addition.associativity |} |}
   ; Monoid.identity := Integer.Law.addition.identity |}.

#[export]
Instance Integer_add_commutative : Commutative (A := \Integer) (\add) :=
  {| Commutative.commutativity := Integer.Law.addition.commutativity |}.

#[export]
Instance Integer_mul_monoid : Monoid (A := \Integer) (\mul) 1%z :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Integer.Law.multiplication.associativity |} |}
   ; Monoid.identity := Integer.Law.multiplication.identity |}.

#[export]
Instance Integer_mul_commutative : Commutative (A := \Integer) (\mul) :=
  {| Commutative.commutativity := Integer.Law.multiplication.commutativity |}.

#[export]
Instance Integer_add_group
  : Group (\add) Integer.Zero (\negate) :=
  {| Group.monoid  := Integer_add_monoid
   ; Group.inverse := Integer.Law.addition.inverse |}.

#[export]
Instance Integer_add_abelian_group
  : Group.Abelian (\add) Integer.Zero (\negate) :=
  {| Group.Abelian.group       := Integer_add_group
   ; Group.Abelian.commutativity := Integer_add_commutative |}.

(* [\add] distributes over [min], so that the tropical semiring on [Integer] is
 * found by its instances, and, [\add] being a group, it is a semifield.
 *)
#[export]
Instance Integer_add_min_distributive
  : Distributive (A := \Integer) (\add) (\min) :=
  {| Distributive.distributivity := Integer.Law.minimum.distributivity.addition |}.

#[export]
Instance Integer_ring
  : Ring (\add) Integer.Zero (\negate) (\mul)
      1%z :=
  {| Ring.abelian_group  := Integer_add_abelian_group
   ; Ring.monoid         := Integer_mul_monoid
   ; Ring.distributivity
      := {| Distributive.distributivity
        := Integer.Law.multiplication.distributivity.over.addition |} |}.
