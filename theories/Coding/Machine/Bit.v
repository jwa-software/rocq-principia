(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Ring.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.

Local Unset Elimination Schemes.

(* A bit is a binary digit, a datum, where a [Bool] is a truth value; the two
 * are separate types so that neither stands where the other is meant, and
 * [convert.from.bool] and [convert.into.bool] cross between them.
 *)

Module Bit. (* Bit *)

(* [Zero] first, by value; an [if] would therefore take [Zero] as its [then]
 * branch, so a branch on a bit goes through [convert.into.bool].
 *)
(* Bit.T *)
Inductive T : Type :=
  | Zero : T
  | One  : T.

Abbreviation Bit := T.

(* Bit.flip *)
(* [Bit -> Bit] *)
Definition flip := fun (b : Bit) .
  match b with
  | Zero => One
  | One  => Zero
  end.

Notation "~. b" := (flip b) (only parsing)
  : principia_bit_scope.

(* Bit.and *)
(* [Bit -> Bit -> Bit] *)
Definition and := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => Zero
  | One  => b2
  end.

Notation "b1 &. b2" := (and b1 b2) (only parsing)
  : principia_bit_scope.

(* Bit.or *)
(* [Bit -> Bit -> Bit] *)
Definition or := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => b2
  | One  => One
  end.

Notation "b1 |. b2" := (or b1 b2) (only parsing)
  : principia_bit_scope.

(* Bit.xor *)
(* [Bit -> Bit -> Bit] *)
Definition xor := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => b2
  | One  => flip b2
  end.

Notation "b1 ^. b2" := (xor b1 b2) (only parsing)
  : principia_bit_scope.

Module convert. (* Bit.convert *)

Module into. (* Bit.convert.into *)

(* Bit.convert.into.bool *)
(* [Bit -> Bool] *)
Definition bool := fun (b : Bit) .
  match b with
  | Zero => false
  | One  => true
  end.

Module nat0. (* Bit.convert.into.nat0 *)

(* Bit.convert.into.nat0.fast *)
(* [Bit -> Nat0.Fast] *)
Definition fast := fun (b : Bit) .
  match b with
  | Zero => 0%nat0_fast
  | One  => 1%nat0_fast
  end.

End nat0. (* Bit.convert.into.nat0 *)

(* Bit.convert.into.numeral *)
(* [Bit -> Literal.Unsigned] *)
Definition numeral := fun (b : Bit) .
  match b with
  | Zero => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | One  => Literal.Unsigned.DEC (Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End)
  end.

End into. (* Bit.convert.into *)

Module from. (* Bit.convert.from *)

(* Bit.convert.from.bool *)
(* [Bool -> Bit] *)
Definition bool := fun (b : Bool) .
  match b with
  | true  => One
  | false => Zero
  end.

(* The literals [0] and [1], one decimal digit each; any other is refused. *)
(* Bit.convert.from.numeral *)
(* [Literal.Unsigned -> Option Bit] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End) =>
      Some Zero
  | Literal.Unsigned.DEC (Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End) =>
      Some One
  | _ => None
  end.

End from. (* Bit.convert.from *)

End convert. (* Bit.convert *)

Module add. (* Bit.add *)

Module with'. (* Bit.add.with' *)

(* The carry out and the sum of [carried + a + b], the carry first on both
 * sides.
 *)
(* Bit.add.with'.carry *)
(* [Bit -> Bit -> Bit -> Product Bit Bit] *)
Definition carry := fun (carried : Bit) (a : Bit) (b : Bit) .
  ((or (and a b) (and carried (xor a b))) \product (xor (xor a b) carried)).

End with'. (* Bit.add.with' *)

End add. (* Bit.add *)

Module sub. (* Bit.sub *)

Module with'. (* Bit.sub.with' *)

(* The borrow out and the difference of [a - b - borrowed], the borrow first
 * on both sides, as for [add.with'.carry].
 *)
(* Bit.sub.with'.borrow *)
(* [Bit -> Bit -> Bit -> Product Bit Bit] *)
Definition borrow := fun (borrowed : Bit) (a : Bit) (b : Bit) .
  ((or (and (flip a) b) (and borrowed (flip (xor a b)))) \product (xor (xor a b) borrowed)).

End with'. (* Bit.sub.with' *)

End sub. (* Bit.sub *)

(* Bit.equal_to *)
(* [Bit -> Bit -> Bool] *)
Definition equal_to := fun (b1 : Bit) (b2 : Bit) .
  match b1, b2 with
  | Zero, Zero => true
  | One,  One  => true
  | _,    _    => false
  end.

Module hash. (* Bit.hash *)

(* [b] read into a hasher as one bit: [Zero] as [false], [One] as [true]. *)
(* Bit.hash.absorb *)
(* [forall {S : Type} {Code : Type}, Hasher S Code -> Bit -> S -> S] *)
Definition absorb := fun {S : Type} {Code : Type} {H : Hasher S Code} (b : Bit) (s : S) .
  match b with
  | Zero => Hasher.absorb false s
  | One  => Hasher.absorb true s
  end.

End hash. (* Bit.hash *)

Local Open Scope principia_bit_scope.

Module Law. (* Bit.Law *)

Module distinctness. (* Bit.Law.distinctness *)

(* Bit.Law.distinctness.forward *)
Theorem forward : ~ (Zero = One).
Proof.
  quod est absurdum.
Qed.

(* Bit.Law.distinctness.backward *)
Theorem backward : ~ (One = Zero).
Proof.
  quod est absurdum.
Qed.

End distinctness. (* Bit.Law.distinctness *)

(* Bit.Law.distinctness *)
Theorem distinctness : ~ (Zero = One) /\ ~ (One = Zero).
Proof.
  divide et impera.
  - ipso distinctness.forward.
  - ipso distinctness.backward.
Qed.

Module flipping. (* Bit.Law.flipping *)

(* Bit.Law.flipping.involution *)
Theorem involution : forall (b : Bit), ~. ~. b = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

End flipping. (* Bit.Law.flipping *)

Module conjunction. (* Bit.Law.conjunction *)

(* Bit.Law.conjunction.associativity *)
Theorem associativity
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 &. b2) &. b3 = b1 &. (b2 &. b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.conjunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bit) (b2 : Bit), b1 &. b2 = b2 &. b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.conjunction.identity *)
Theorem identity
  : forall (b : Bit), (One &. b = b) /\ (b &. One = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (conjunction.commutativity b One) in |- *.
    quod idem est.
Qed.

(* Bit.Law.conjunction.idempotence *)
Theorem idempotence : forall (b : Bit), b &. b = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

Module left. (* Bit.Law.conjunction.left *)

Module distributivity. (* Bit.Law.conjunction.left.distributivity *)

Module over. (* Bit.Law.conjunction.left.distributivity.over *)

(* Bit.Law.conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      b1 &. (b2 ^. b3) = (b1 &. b2) ^. (b1 &. b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

End over. (* Bit.Law.conjunction.left.distributivity.over *)

End distributivity. (* Bit.Law.conjunction.left.distributivity *)

End left. (* Bit.Law.conjunction.left *)

Module right. (* Bit.Law.conjunction.right *)

Module distributivity. (* Bit.Law.conjunction.right.distributivity *)

Module over. (* Bit.Law.conjunction.right.distributivity.over *)

(* Bit.Law.conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b2 ^. b3) &. b1 = (b2 &. b1) ^. (b3 &. b1).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

End over. (* Bit.Law.conjunction.right.distributivity.over *)

End distributivity. (* Bit.Law.conjunction.right.distributivity *)

End right. (* Bit.Law.conjunction.right *)

Module distributivity. (* Bit.Law.conjunction.distributivity *)

Module over. (* Bit.Law.conjunction.distributivity.over *)

(* Bit.Law.conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 &. (b2 ^. b3) = (b1 &. b2) ^. (b1 &. b3))
    /\ ((b2 ^. b3) &. b1 = (b2 &. b1) ^. (b3 &. b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.sejunction  b1 b2 b3).
  - ipso (conjunction.right.distributivity.over.sejunction b1 b2 b3).
Qed.

End over. (* Bit.Law.conjunction.distributivity.over *)

End distributivity. (* Bit.Law.conjunction.distributivity *)

End conjunction. (* Bit.Law.conjunction *)

Module disjunction. (* Bit.Law.disjunction *)

(* Bit.Law.disjunction.associativity *)
Theorem associativity
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 |. b2) |. b3 = b1 |. (b2 |. b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.disjunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bit) (b2 : Bit), b1 |. b2 = b2 |. b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.disjunction.identity *)
Theorem identity
  : forall (b : Bit), (Zero |. b = b) /\ (b |. Zero = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (disjunction.commutativity b Zero) in |- *.
    quod idem est.
Qed.

(* Bit.Law.disjunction.idempotence *)
Theorem idempotence : forall (b : Bit), b |. b = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

End disjunction. (* Bit.Law.disjunction *)

Module sejunction. (* Bit.Law.sejunction *)

(* Bit.Law.sejunction.associativity *)
Theorem associativity
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 ^. b2) ^. b3 = b1 ^. (b2 ^. b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.sejunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bit) (b2 : Bit), b1 ^. b2 = b2 ^. b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.sejunction.identity *)
Theorem identity
  : forall (b : Bit), (Zero ^. b = b) /\ (b ^. Zero = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (sejunction.commutativity b Zero) in |- *.
    quod idem est.
Qed.

(* Bit.Law.sejunction.irreflexivity *)
Theorem irreflexivity : forall (b : Bit), b ^. b = Zero.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

(* Bit.Law.sejunction.inverse *)
Theorem inverse
  : forall (b : Bit), (b ^. b = Zero) /\ (b ^. b = Zero).
Proof.
  intros b.
  divide et impera; ipso (sejunction.irreflexivity b).
Qed.

End sejunction. (* Bit.Law.sejunction *)

Module conversion. (* Bit.Law.conversion *)

(* Bit.Law.conversion.retraction *)
Theorem retraction
  : forall (b : Bool), convert.into.bool (convert.from.bool b) = b.
Proof.
  intros b.
  match b with | true | false end; quod idem est.
Qed.

(* Bit.Law.conversion.section *)
Theorem section
  : forall (b : Bit), convert.from.bool (convert.into.bool b) = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

(* The value of a bit in [Nat0.Fast], where [10] is two in binary digits. A
 * law about bits alone is computed in every case; one about numbers too is
 * read in [Nat0] by [mutatis mutandis], on variables only, so no large number
 * is built.
 *)
Module binary. (* Bit.Law.conversion.binary *)

(* Bit.Law.conversion.binary.injectivity *)
Theorem injectivity
  : forall {a : Bit} {b : Bit}, convert.into.nat0.fast a = convert.into.nat0.fast b -> a = b.
Proof.
  intros a b e.
  match &a with | Zero | One end;
    match &b with | Zero | One end;
    simpl in &e.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
Qed.

(* Bit.Law.conversion.binary.carry *)
Theorem carry
  : forall (carry : Bit) (a : Bit) (b : Bit),
      (convert.into.nat0.fast carry + convert.into.nat0.fast a + convert.into.nat0.fast b
        = 10 * convert.into.nat0.fast (\pi_1 (add.with'.carry carry a b))
          + convert.into.nat0.fast (\pi_2 (add.with'.carry carry a b)))%nat0_fast.
Proof.
  intros carry a b.
  mutatis mutandis in |- *.
  match &carry with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    quod idem est.
Qed.

Module carry. (* Bit.Law.conversion.binary.carry *)

(* An adder of [n + 1] places from one of [n]. If the carry out of [a + b]
 * plus [x] plus [y] is [m * o + s], then [carry] plus [x] and [y] with [a]
 * and [b] appended below is [(10 * m) * o] plus [s] with the sum bit
 * appended below.
 *)
(* Bit.Law.conversion.binary.carry.propagation *)
Theorem propagation
  : forall (carry : Bit) (a : Bit) (b : Bit)
      (x : Nat0.Fast) (y : Nat0.Fast) (m : Nat0.Fast) (o : Nat0.Fast)
      (s : Nat0.Fast),
      (convert.into.nat0.fast (\pi_1 (add.with'.carry carry a b)) + x + y
        = m * o + s)%nat0_fast ->
      (convert.into.nat0.fast carry + (10 * x + convert.into.nat0.fast a) + (10 * y + convert.into.nat0.fast b)
        = (10 * m) * o
          + (10 * s + convert.into.nat0.fast (\pi_2 (add.with'.carry carry a b))))%nat0_fast.
Proof.
  lemma two : Nat.append.bit Bool.false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  lemma arithmetic
    : forall (c : Nat0) (p : Nat0) (q : Nat0) (c' : Nat0) (r : Nat0)
        (x : Nat0) (y : Nat0) (m : Nat0) (o : Nat0) (s : Nat0),
        (c + p + q = 2 * c' + r)%n0 ->
        (c' + x + y = m * o + s)%n0 ->
        (c + (2 * x + p) + (2 * y + q) = (2 * m) * o + (2 * s + r))%n0.
  {
    intros c p q c' r x y m o s e h.
    leibniz
      (Nat0.Law.addition.left.commutativity &c (2 * &x)%n0 &p),
      (Nat0.Law.addition.interchange (2 * &x)%n0 (&c + &p)%n0 (2 * &y)%n0 &q),
      &e,
      <- (Nat0.Law.addition.associativity (2 * &x + 2 * &y)%n0 (2 * &c')%n0 &r),
      <- (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 &x &y),
      <- (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 (&x + &y)%n0 &c'),
      (Nat0.Law.addition.commutativity (&x + &y)%n0 &c'),
      <- (Nat0.Law.addition.associativity &c' &x &y),
      &h,
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 (&m * &o)%n0 &s),
      (Nat0.Law.addition.associativity (2 * (&m * &o))%n0 (2 * &s)%n0 &r),
      <- (Nat0.Law.multiplication.associativity 2%n0 &m &o)
      in |- *.
    quod idem est.
  }
  intros carry a b x y m o s h.
  let proof e := conversion.binary.carry &carry &a &b.
  mutatis mutandis in &e, &h |- *.
  leibniz &two in &e |- *.
  ipso (&arithmetic _ _ _ _ _ _ _ _ _ _ &e &h).
Qed.

(* [a + b] is the carry out plus the sum bit, except when [a] and [b] agree
 * and the sum bit differs from them.
 *)
(* Bit.Law.conversion.binary.carry.conservation *)
Theorem conservation
  : forall (carry : Bit) (a : Bit) (b : Bit),
      and (flip (xor a b)) (xor (\pi_2 (add.with'.carry carry a b)) a) = Zero ->
      (convert.into.nat0.fast a + convert.into.nat0.fast b
        = convert.into.nat0.fast (\pi_1 (add.with'.carry carry a b))
          + convert.into.nat0.fast (\pi_2 (add.with'.carry carry a b)))%nat0_fast.
Proof.
  intros carry a b h.
  mutatis mutandis in |- *.
  match &carry with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    simpl in &h.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - quod idem est.
  - quod idem est.
  - quod idem est.
Qed.

End carry. (* Bit.Law.conversion.binary.carry *)

(* Bit.Law.conversion.binary.borrow *)
Theorem borrow
  : forall (borrow : Bit) (a : Bit) (b : Bit),
      (convert.into.nat0.fast a + 10 * convert.into.nat0.fast (\pi_1 (sub.with'.borrow borrow a b))
        = convert.into.nat0.fast b + convert.into.nat0.fast borrow
          + convert.into.nat0.fast (\pi_2 (sub.with'.borrow borrow a b)))%nat0_fast.
Proof.
  intros borrow a b.
  mutatis mutandis in |- *.
  match &borrow with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    quod idem est.
Qed.

Module borrow. (* Bit.Law.conversion.binary.borrow *)

(* [conversion.binary.carry.propagation] for a subtractor. If [x] plus
 * [m * o] is [y] plus the borrow out of [a - b] plus [s], then [x] with [a]
 * appended below plus [(10 * m) * o] is [y] with [b] appended below plus
 * [borrow] plus [s] with the difference bit appended below.
 *)
(* Bit.Law.conversion.binary.borrow.propagation *)
Theorem propagation
  : forall (borrow : Bit) (a : Bit) (b : Bit)
      (x : Nat0.Fast) (y : Nat0.Fast) (m : Nat0.Fast) (o : Nat0.Fast)
      (s : Nat0.Fast),
      (x + m * o
        = y + convert.into.nat0.fast (\pi_1 (sub.with'.borrow borrow a b)) + s)%nat0_fast ->
      (10 * x + convert.into.nat0.fast a + (10 * m) * o
        = 10 * y + convert.into.nat0.fast b + convert.into.nat0.fast borrow
          + (10 * s
            + convert.into.nat0.fast (\pi_2 (sub.with'.borrow borrow a b))))%nat0_fast.
Proof.
  lemma two : Nat.append.bit Bool.false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  lemma arithmetic
    : forall (p : Nat0) (q : Nat0) (w : Nat0) (v : Nat0) (r : Nat0)
        (x : Nat0) (y : Nat0) (m : Nat0) (o : Nat0) (s : Nat0),
        (p + 2 * v = q + w + r)%n0 ->
        (x + m * o = y + v + s)%n0 ->
        (2 * x + p + (2 * m) * o = 2 * y + q + w + (2 * s + r))%n0.
  {
    intros p q w v r x y m o s e h.
    leibniz
      (Nat0.Law.multiplication.associativity 2%n0 &m &o),
      (Nat0.Law.addition.associativity (2 * &x)%n0 &p (2 * (&m * &o))%n0),
      (Nat0.Law.addition.commutativity &p (2 * (&m * &o))%n0),
      <- (Nat0.Law.addition.associativity (2 * &x)%n0 (2 * (&m * &o))%n0 &p),
      <- (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 &x (&m * &o)%n0),
      &h,
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 (&y + &v)%n0 &s),
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 &y &v),
      (Nat0.Law.addition.associativity (2 * &y)%n0 (2 * &v)%n0 (2 * &s)%n0),
      (Nat0.Law.addition.commutativity (2 * &v)%n0 (2 * &s)%n0),
      <- (Nat0.Law.addition.associativity (2 * &y)%n0 (2 * &s)%n0 (2 * &v)%n0),
      (Nat0.Law.addition.associativity (2 * &y + 2 * &s)%n0 (2 * &v)%n0 &p),
      (Nat0.Law.addition.commutativity (2 * &v)%n0 &p),
      &e,
      (Nat0.Law.addition.interchange (2 * &y)%n0 (2 * &s)%n0 (&q + &w)%n0 &r),
      <- (Nat0.Law.addition.associativity (2 * &y)%n0 &q &w)
      in |- *.
    quod idem est.
  }
  intros borrow a b x y m o s h.
  let proof e := conversion.binary.borrow &borrow &a &b.
  mutatis mutandis in &e, &h |- *.
  leibniz &two in &e |- *.
  ipso (&arithmetic _ _ _ _ _ _ _ _ _ _ &e &h).
Qed.

End borrow. (* Bit.Law.conversion.binary.borrow *)

(* Bit.Law.conversion.binary.boundedness *)
Theorem boundedness : forall (b : Bit), (convert.into.nat0.fast b < 10)%nat0_fast.
Proof.
  intros b.
  simpl Nat0.Fast.LessThan in |- *.
  match &b with | Zero | One end.
  - exists 10%nat_fast.
    quod idem est.
  - exists 1%nat_fast.
    quod idem est.
Qed.

Module boundedness. (* Bit.Law.conversion.binary.boundedness *)

(* A bit appended below a number less than [m] gives one less than
 * [10 * m].
 *)
(* Bit.Law.conversion.binary.boundedness.propagation *)
Theorem propagation
  : forall (h : Nat0.Fast) (m : Nat0.Fast) (b : Bit),
      (h < m -> 10 * h + convert.into.nat0.fast b < 10 * m)%nat0_fast.
Proof.
  lemma two : Nat.append.bit Bool.false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  lemma arithmetic
    : forall (g : Nat0) (n : Nat0) (c : Bit),
        (g < n -> 2 * g + Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast c) < 2 * n)%n0.
  {
    intros g n c f.
    simpl Nat0.LessThan in &f.
    match &f with | k fk end.
    lemma bound
      : (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &c) < 2 * Nat0.Positive &k)%n0.
    {
      simpl Nat0.LessThan in |- *.
      match &c with | Zero | One end.
      - exists (2 * &k)%n.
        quod idem est.
      - match &k with | One | Successor k' end.
        + exists Nat.One.
          quod idem est.
        + exists (&k' + Nat.Successor &k')%n.
          quod idem est.
    }
    leibniz
      <- &fk,
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 &g (Nat0.Positive &k))
      in |- *.
    ipso
      (Nat0.Law.addition.order.strict.monotonicity
        (2 * &g)%n0 (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &c))
        (2 * Nat0.Positive &k)%n0 &bound).
  }
  intros h m b e.
  mutatis mutandis in &e |- *.
  leibniz &two in |- *.
  ipso (&arithmetic _ _ &b &e).
Qed.

Module lower. (* Bit.Law.conversion.binary.boundedness.lower *)

(* A bit appended below a number at least [m] gives one at least [10 * m]. *)
(* Bit.Law.conversion.binary.boundedness.lower.propagation *)
Theorem propagation
  : forall (h : Nat0.Fast) (m : Nat0.Fast) (b : Bit),
      (m <= h -> 10 * m <= 10 * h + convert.into.nat0.fast b)%nat0_fast.
Proof.
  lemma two : Nat.append.bit Bool.false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  intros h m b e.
  mutatis mutandis in &e |- *.
  leibniz &two in |- *.
  lemma padded
    : (2 * Nat0.Fast.convert.into.nat0 &h
        <= 2 * Nat0.Fast.convert.into.nat0 &h
          + Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b))%n0.
  {
    leibniz
      (Nat0.Law.addition.commutativity
        (2 * Nat0.Fast.convert.into.nat0 &h)%n0
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b)))
      in |- *.
    ipso
      (Nat0.Law.addition.right.order.extensivity
        (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b))
        (2 * Nat0.Fast.convert.into.nat0 &h)%n0).
  }
  match &e with | same | smaller end.
  - leibniz &same in |- *.
    ipso &padded.
  - let proof twice
      := Nat0.Law.multiplication.left.order.strict.monotonicity
          2%n (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &h) &smaller.
    simpl Nat0.LessThanOrEqualTo in |- *.
    match &padded with | same | above end.
    + leibniz <- &same in |- *.
      disj _, &twice.
    + ipso (disjoin _, (Nat0.Law.order.strict.transitivity &twice &above)).
Qed.

End lower. (* Bit.Law.conversion.binary.boundedness.lower *)

End boundedness. (* Bit.Law.conversion.binary.boundedness *)

(* [Nat0.Fast.halve] drops the bit appended last. *)
(* Bit.Law.conversion.binary.halving *)
Theorem halving
  : forall (h : Nat0.Fast) (b : Bit),
      Nat0.Fast.halve (10 * h + convert.into.nat0.fast b)%nat0_fast = h.
Proof.
  lemma two : Nat.append.bit Bool.false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  intros h b.
  let proof bound := conversion.binary.boundedness &b.
  mutatis mutandis in &bound |- *.
  leibniz &two in &bound |- *.
  simpl Nat0.halve in |- *.
  lemma witness
    : (Nat0.Fast.convert.into.nat0 &h * 2 + Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b)
        = 2 * Nat0.Fast.convert.into.nat0 &h
          + Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b)
      /\ Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b) < 2)%n0.
  {
    divide et impera.
    - leibniz (Nat0.Law.multiplication.commutativity (Nat0.Fast.convert.into.nat0 &h) 2%n0) in |- *.
      quod idem est.
    - ipso &bound.
  }
  match (Nat0.Law.division.uniqueness
          (2 * Nat0.Fast.convert.into.nat0 &h
            + Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b))%n0
          2%n
          (Nat0.Fast.convert.into.nat0 &h)
          (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b))
          &witness)
  with | quotient _ end.
  ipso &quotient.
Qed.

Module halving. (* Bit.Law.conversion.binary.halving *)

(* Bit.Law.conversion.binary.halving.injectivity *)
Theorem injectivity
  : forall {h : Nat0.Fast} {k : Nat0.Fast} {a : Bit} {b : Bit},
      (10 * h + convert.into.nat0.fast a = 10 * k + convert.into.nat0.fast b)%nat0_fast ->
      h = k /\ a = b.
Proof.
  intros h k a b e.
  lemma same : &h = &k.
  {
    leibniz <- (conversion.binary.halving &h &a), <- (conversion.binary.halving &k &b), &e in |- *.
    quod idem est.
  }
  divide et impera.
  - ipso &same.
  - leibniz &same in &e.
    mutatis mutandis in &e.
    let proof f := Nat0.Law.addition.left.cancellation &e.
    let proof g := Nat0.Fast.Law.conversion.injectivity &f.
    ipso (conversion.binary.injectivity &g).
Qed.

End halving. (* Bit.Law.conversion.binary.halving *)

Module appending. (* Bit.Law.conversion.binary.appending *)

(* A bit [a] appended below [v], written as [c] times [p] plus [t], gives
 * [c] times [10 * p] plus [a] appended below [t]: the top part [c] keeps
 * its place while the rest grows by one bit.
 *)
(* Bit.Law.conversion.binary.appending.propagation *)
Theorem propagation
  : forall (v : Nat0.Fast) (c : Nat0.Fast) (p : Nat0.Fast) (t : Nat0.Fast) (a : Bit),
      v = (c * p + t)%nat0_fast ->
      (10 * v + convert.into.nat0.fast a = c * (10 * p) + (10 * t + convert.into.nat0.fast a))%nat0_fast.
Proof.
  intros v c p t a e.
  match (Nat0.Fast.Law.multiplication.distributivity.over.addition
          10%nat0_fast (&c * &p)%nat0_fast &t)
  with | spread _ end.
  leibniz
    &e,
    &spread,
    <- (Nat0.Fast.Law.multiplication.associativity 10%nat0_fast &c &p),
    (Nat0.Fast.Law.multiplication.commutativity 10%nat0_fast &c),
    (Nat0.Fast.Law.multiplication.associativity &c 10%nat0_fast &p),
    (Nat0.Fast.Law.addition.associativity
      (&c * (10 * &p))%nat0_fast (10 * &t)%nat0_fast (convert.into.nat0.fast &a))
    in |- *.
  quod idem est.
Qed.

End appending. (* Bit.Law.conversion.binary.appending *)

End binary. (* Bit.Law.conversion.binary *)

End conversion. (* Bit.Law.conversion *)

Module equality. (* Bit.Law.equality *)

(* Bit.Law.equality.reflection *)
Theorem reflection
  : forall (b1 : Bit) (b2 : Bit), equal_to b1 b2 = true <-> b1 = b2.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

(* Two bits [equal_to] finds different are a bit and its flip. *)
(* Bit.Law.equality.refutation *)
Theorem refutation
  : forall (b1 : Bit) (b2 : Bit), equal_to b1 b2 = false <-> b2 = ~. b1.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
Qed.

End equality. (* Bit.Law.equality *)

End Law. (* Bit.Law *)

Instance Bit_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := Bit.Law.equality.reflection |}.

Instance Bit_hash
  : Hash T :=
  {| Hash.absorb := fun (S : Type) (Code : Type) (H : Hasher S Code) . hash.absorb |}.

End Bit. (* Bit *)

Abbreviation Bit := Bit.T.

Existing Instance Bit.Bit_comparable.
Existing Instance Bit.Bit_hash.

Export (notations) Bit.

(* A bit is written [0%bit] or [1%bit], and a closed one prints the same way. *)
Number Notation Bit Bit.convert.from.numeral Bit.convert.into.numeral
  : principia_bit_scope.

Bind Scope principia_bit_scope with Bit.

Instance Bit_and_monoid
  : Monoid Bit.and 1%bit :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.conjunction.associativity |} |}
   ; Monoid.identity := Bit.Law.conjunction.identity |}.

Instance Bit_or_monoid
  : Monoid Bit.or 0%bit :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.disjunction.associativity |} |}
   ; Monoid.identity := Bit.Law.disjunction.identity |}.

Instance Bit_xor_monoid
  : Monoid Bit.xor 0%bit :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.sejunction.associativity |} |}
   ; Monoid.identity := Bit.Law.sejunction.identity |}.

Instance Bit_and_commutative
  : Commutative Bit.and :=
  {| Commutative.commutativity := Bit.Law.conjunction.commutativity |}.

Instance Bit_or_commutative
  : Commutative Bit.or :=
  {| Commutative.commutativity := Bit.Law.disjunction.commutativity |}.

Instance Bit_xor_commutative
  : Commutative Bit.xor :=
  {| Commutative.commutativity := Bit.Law.sejunction.commutativity |}.

Instance Bit_and_idempotent
  : Idempotent Bit.and :=
  {| Idempotent.idempotence := Bit.Law.conjunction.idempotence |}.

Instance Bit_or_idempotent
  : Idempotent Bit.or :=
  {| Idempotent.idempotence := Bit.Law.disjunction.idempotence |}.

Instance Bit_xor_group
  : Group Bit.xor 0%bit (fun (b : Bit) . b) :=
  {| Group.monoid := Bit_xor_monoid
   ; Group.inverse := Bit.Law.sejunction.inverse |}.

Instance Bit_xor_abelian_group
  : Group.Abelian Bit.xor 0%bit (fun (b : Bit) . b) :=
  {| Group.Abelian.group := Bit_xor_group
   ; Group.Abelian.commutativity := Bit_xor_commutative |}.

Instance Bit_ring
  : Ring Bit.xor 0%bit (fun (b : Bit) . b) Bit.and 1%bit :=
  {| Ring.abelian_group := Bit_xor_abelian_group
   ; Ring.monoid := Bit_and_monoid
   ; Ring.distributivity := {| Distributive.distributivity := Bit.Law.conjunction.distributivity.over.sejunction |} |}.
