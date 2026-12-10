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
From Principia Require Import Types.Typeclass.And.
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
Inductive T : \Universe :=
  | Zero : T
  | One  : T.

Abbreviation Bit := T.

(* Bit.bnot *)
(* [Bit -> Bit] *)
Definition bnot := fun (b : Bit) .
  match b with
  | Zero => One
  | One  => Zero
  end.

(* Bit.and *)
(* [Bit -> Bit -> Bit] *)
Definition and := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => Zero
  | One  => b2
  end.

Instance Bit_and
  : And Bit :=
  {| And.and := and |}.

(* Bit.bor *)
(* [Bit -> Bit -> Bit] *)
Definition bor := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => b2
  | One  => One
  end.

(* Bit.bxor *)
(* [Bit -> Bit -> Bit] *)
Definition bxor := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => b2
  | One  => bnot b2
  end.

(* [One] unless both are [One]. *)
(* Bit.bnand *)
(* [Bit -> Bit -> Bit] *)
Definition bnand := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => One
  | One  => bnot b2
  end.

(* [One] when both are [Zero]. *)
(* Bit.bnor *)
(* [Bit -> Bit -> Bit] *)
Definition bnor := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => bnot b2
  | One  => Zero
  end.

(* [One] when the two are the same. *)
(* Bit.bxnor *)
(* [Bit -> Bit -> Bit] *)
Definition bxnor := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => bnot b2
  | One  => b2
  end.

(* [Zero] only when [b1] is [One] and [b2] is [Zero]. *)
(* Bit.bimplies *)
(* [Bit -> Bit -> Bit] *)
Definition bimplies := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => One
  | One  => b2
  end.

(* [One] only when [b1] is [One] and [b2] is [Zero]. *)
(* Bit.bnimplies *)
(* [Bit -> Bit -> Bit] *)
Definition bnimplies := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => Zero
  | One  => bnot b2
  end.

(* The operations written as words, in the global scope, as those of [Bool]
 * are; the [b] keeps them apart from the words of [Bool]. Each takes only
 * [Bit]s and binds as the word of [Bool] does. Outside this file the
 * operations are written only so; [\and] is the class [And]'s.
 *)

(* An operation by itself, as a function: [(\bnot)] is [bnot], [(\bor)] is
 * [bor]. Each is declared before its own form, so that [bor a b] prints as
 * [a \bor b].
 *)
Notation "( \bnot )" := bnot
  : principia_type_scope.
Notation "( \bor )" := bor
  : principia_type_scope.
Notation "( \bxor )" := bxor
  : principia_type_scope.
Notation "( \bnand )" := bnand
  : principia_type_scope.
Notation "( \bnor )" := bnor
  : principia_type_scope.
Notation "( \bxnor )" := bxnor
  : principia_type_scope.
Notation "( \bimplies )" := bimplies
  : principia_type_scope.
Notation "( \bnimplies )" := bnimplies
  : principia_type_scope.

Notation "\bnot b" := (bnot b)
  : principia_type_scope.
Notation "b1 \bor b2" := (bor b1 b2)
  : principia_type_scope.
Notation "b1 \bxor b2" := (bxor b1 b2)
  : principia_type_scope.
Notation "b1 \bnand b2" := (bnand b1 b2)
  : principia_type_scope.
Notation "b1 \bnor b2" := (bnor b1 b2)
  : principia_type_scope.
Notation "b1 \bxnor b2" := (bxnor b1 b2)
  : principia_type_scope.
Notation "b1 \bimplies b2" := (bimplies b1 b2)
  : principia_type_scope.
Notation "b1 \bnimplies b2" := (bnimplies b1 b2)
  : principia_type_scope.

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
  ((bor (and a b) (and carried (bxor a b))) \product (bxor (bxor a b) carried)).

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
  ((bor (and (bnot a) b) (and borrowed (bnot (bxor a b)))) \product (bxor (bxor a b) borrowed)).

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
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Bit -> S -> S] *)
Definition absorb := fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (b : Bit) (s : S) .
  match b with
  | Zero => Hasher.absorb false s
  | One  => Hasher.absorb true s
  end.

End hash. (* Bit.hash *)

Local Open Scope principia_bit_scope.

Module Law. (* Bit.Law *)

Module distinctness. (* Bit.Law.distinctness *)

(* Bit.Law.distinctness.forward *)
Theorem forward : \neg (Zero = One).
Proof.
  quod est absurdum.
Qed.

(* Bit.Law.distinctness.backward *)
Theorem backward : \neg (One = Zero).
Proof.
  quod est absurdum.
Qed.

End distinctness. (* Bit.Law.distinctness *)

(* Bit.Law.distinctness *)
Theorem distinctness : \neg (Zero = One) \Conjunction \neg (One = Zero).
Proof.
  divide et impera.
  - ipso distinctness.forward.
  - ipso distinctness.backward.
Qed.

Module not. (* Bit.Law.not *)

(* Bit.Law.not.involution *)
Theorem involution : \forall (b : Bit), \bnot \bnot b = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

End not. (* Bit.Law.not *)

Module and. (* Bit.Law.and *)

(* Bit.Law.and.associativity *)
Theorem associativity
  : \forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 \and b2) \and b3 = b1 \and (b2 \and b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.and.commutativity *)
Theorem commutativity
  : \forall (b1 : Bit) (b2 : Bit), b1 \and b2 = b2 \and b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.and.identity *)
Theorem identity
  : \forall (b : Bit), (One \and b = b) \Conjunction (b \and One = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (and.commutativity b One) in |- *.
    quod idem est.
Qed.

(* Bit.Law.and.idempotence *)
Theorem idempotence : \forall (b : Bit), b \and b = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

Module left. (* Bit.Law.and.left *)

Module distributivity. (* Bit.Law.and.left.distributivity *)

Module over. (* Bit.Law.and.left.distributivity.over *)

(* Bit.Law.and.left.distributivity.over.xor *)
Theorem xor
  : \forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      b1 \and (b2 \bxor b3) = (b1 \and b2) \bxor (b1 \and b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

End over. (* Bit.Law.and.left.distributivity.over *)

End distributivity. (* Bit.Law.and.left.distributivity *)

End left. (* Bit.Law.and.left *)

Module right. (* Bit.Law.and.right *)

Module distributivity. (* Bit.Law.and.right.distributivity *)

Module over. (* Bit.Law.and.right.distributivity.over *)

(* Bit.Law.and.right.distributivity.over.xor *)
Theorem xor
  : \forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b2 \bxor b3) \and b1 = (b2 \and b1) \bxor (b3 \and b1).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

End over. (* Bit.Law.and.right.distributivity.over *)

End distributivity. (* Bit.Law.and.right.distributivity *)

End right. (* Bit.Law.and.right *)

Module distributivity. (* Bit.Law.and.distributivity *)

Module over. (* Bit.Law.and.distributivity.over *)

(* Bit.Law.and.distributivity.over.xor *)
Theorem xor
  : \forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 \and (b2 \bxor b3) = (b1 \and b2) \bxor (b1 \and b3))
    \Conjunction ((b2 \bxor b3) \and b1 = (b2 \and b1) \bxor (b3 \and b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (and.left.distributivity.over.xor  b1 b2 b3).
  - ipso (and.right.distributivity.over.xor b1 b2 b3).
Qed.

End over. (* Bit.Law.and.distributivity.over *)

End distributivity. (* Bit.Law.and.distributivity *)

End and. (* Bit.Law.and *)

Module or. (* Bit.Law.or *)

(* Bit.Law.or.associativity *)
Theorem associativity
  : \forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 \bor b2) \bor b3 = b1 \bor (b2 \bor b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.or.commutativity *)
Theorem commutativity
  : \forall (b1 : Bit) (b2 : Bit), b1 \bor b2 = b2 \bor b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.or.identity *)
Theorem identity
  : \forall (b : Bit), (Zero \bor b = b) \Conjunction (b \bor Zero = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (or.commutativity b Zero) in |- *.
    quod idem est.
Qed.

(* Bit.Law.or.idempotence *)
Theorem idempotence : \forall (b : Bit), b \bor b = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

End or. (* Bit.Law.or *)

Module xor. (* Bit.Law.xor *)

(* Bit.Law.xor.associativity *)
Theorem associativity
  : \forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 \bxor b2) \bxor b3 = b1 \bxor (b2 \bxor b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.xor.commutativity *)
Theorem commutativity
  : \forall (b1 : Bit) (b2 : Bit), b1 \bxor b2 = b2 \bxor b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.xor.identity *)
Theorem identity
  : \forall (b : Bit), (Zero \bxor b = b) \Conjunction (b \bxor Zero = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (xor.commutativity b Zero) in |- *.
    quod idem est.
Qed.

(* Bit.Law.xor.irreflexivity *)
Theorem irreflexivity : \forall (b : Bit), b \bxor b = Zero.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

(* Bit.Law.xor.inverse *)
Theorem inverse
  : \forall (b : Bit), (b \bxor b = Zero) \Conjunction (b \bxor b = Zero).
Proof.
  intros b.
  divide et impera; ipso (xor.irreflexivity b).
Qed.

End xor. (* Bit.Law.xor *)

Module nand. (* Bit.Law.nand *)

(* [bnand] is [and] followed by [bnot]. *)
(* Bit.Law.nand.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \bnand b2 = \bnot (b1 \and b2).
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End nand. (* Bit.Law.nand *)

Module nor. (* Bit.Law.nor *)

(* [bnor] is [bor] followed by [bnot]. *)
(* Bit.Law.nor.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \bnor b2 = \bnot (b1 \bor b2).
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End nor. (* Bit.Law.nor *)

Module xnor. (* Bit.Law.xnor *)

(* [bxnor] is [bxor] followed by [bnot]. *)
(* Bit.Law.xnor.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \bxnor b2 = \bnot (b1 \bxor b2).
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End xnor. (* Bit.Law.xnor *)

Module implies. (* Bit.Law.implies *)

(* [bimplies] is [bor] with its left side negated. *)
(* Bit.Law.implies.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \bimplies b2 = \bnot b1 \bor b2.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End implies. (* Bit.Law.implies *)

Module nimplies. (* Bit.Law.nimplies *)

(* [bnimplies] is [bimplies] followed by [bnot]. *)
(* Bit.Law.nimplies.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \bnimplies b2 = \bnot (b1 \bimplies b2).
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End nimplies. (* Bit.Law.nimplies *)

Module conversion. (* Bit.Law.conversion *)

(* Bit.Law.conversion.retraction *)
Theorem retraction
  : \forall (b : Bool), convert.into.bool (convert.from.bool b) = b.
Proof.
  intros b.
  match b with | true | false end; quod idem est.
Qed.

(* Bit.Law.conversion.section *)
Theorem section
  : \forall (b : Bit), convert.from.bool (convert.into.bool b) = b.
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
  : \forall {a : Bit} {b : Bit}, convert.into.nat0.fast a = convert.into.nat0.fast b -> a = b.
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
  : \forall (carry : Bit) (a : Bit) (b : Bit),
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
  : \forall (carry : Bit) (a : Bit) (b : Bit)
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
    : \forall (c : Nat0) (p : Nat0) (q : Nat0) (c' : Nat0) (r : Nat0)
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
  : \forall (carry : Bit) (a : Bit) (b : Bit),
      and (bnot (bxor a b)) (bxor (\pi_2 (add.with'.carry carry a b)) a) = Zero ->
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
  : \forall (borrow : Bit) (a : Bit) (b : Bit),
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
  : \forall (borrow : Bit) (a : Bit) (b : Bit)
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
    : \forall (p : Nat0) (q : Nat0) (w : Nat0) (v : Nat0) (r : Nat0)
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
Theorem boundedness : \forall (b : Bit), (convert.into.nat0.fast b < 10)%nat0_fast.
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
  : \forall (h : Nat0.Fast) (m : Nat0.Fast) (b : Bit),
      (h < m -> 10 * h + convert.into.nat0.fast b < 10 * m)%nat0_fast.
Proof.
  lemma two : Nat.append.bit Bool.false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  lemma arithmetic
    : \forall (g : Nat0) (n : Nat0) (c : Bit),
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
  : \forall (h : Nat0.Fast) (m : Nat0.Fast) (b : Bit),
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
    + ipso (_ \disj (Nat0.Law.order.strict.transitivity &twice &above)).
Qed.

End lower. (* Bit.Law.conversion.binary.boundedness.lower *)

End boundedness. (* Bit.Law.conversion.binary.boundedness *)

(* [Nat0.Fast.halve] drops the bit appended last. *)
(* Bit.Law.conversion.binary.halving *)
Theorem halving
  : \forall (h : Nat0.Fast) (b : Bit),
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
      \Conjunction Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b) < 2)%n0.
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
  : \forall {h : Nat0.Fast} {k : Nat0.Fast} {a : Bit} {b : Bit},
      (10 * h + convert.into.nat0.fast a = 10 * k + convert.into.nat0.fast b)%nat0_fast ->
      h = k \Conjunction a = b.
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
  : \forall (v : Nat0.Fast) (c : Nat0.Fast) (p : Nat0.Fast) (t : Nat0.Fast) (a : Bit),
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
  : \forall (b1 : Bit) (b2 : Bit), equal_to b1 b2 = true \Biconditional b1 = b2.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

(* Two bits [equal_to] finds different are a bit and its [bnot]. *)
(* Bit.Law.equality.refutation *)
Theorem refutation
  : \forall (b1 : Bit) (b2 : Bit), equal_to b1 b2 = false \Biconditional b2 = \bnot b1.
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
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Bit.Law.equality.reflection |}.

Instance Bit_hash
  : Hash T :=
  {| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Bit. (* Bit *)

Abbreviation Bit := Bit.T.

Existing Instance Bit.Bit_and.
Existing Instance Bit.Bit_comparable.
Existing Instance Bit.Bit_hash.

Export (notations) Bit.

(* A bit is written [0%bit] or [1%bit], and a closed one prints the same way. *)
Number Notation Bit Bit.convert.from.numeral Bit.convert.into.numeral
  : principia_bit_scope.

Bind Scope principia_bit_scope with Bit.

Instance Bit_and_monoid
  : Monoid (\and) 1%bit :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.and.associativity |} |}
   ; Monoid.identity := Bit.Law.and.identity |}.

Instance Bit_or_monoid
  : Monoid (\bor) 0%bit :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.or.associativity |} |}
   ; Monoid.identity := Bit.Law.or.identity |}.

Instance Bit_xor_monoid
  : Monoid (\bxor) 0%bit :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.xor.associativity |} |}
   ; Monoid.identity := Bit.Law.xor.identity |}.

Instance Bit_and_commutative
  : Commutative (A := Bit) (\and) :=
  {| Commutative.commutativity := Bit.Law.and.commutativity |}.

Instance Bit_or_commutative
  : Commutative (\bor) :=
  {| Commutative.commutativity := Bit.Law.or.commutativity |}.

Instance Bit_xor_commutative
  : Commutative (\bxor) :=
  {| Commutative.commutativity := Bit.Law.xor.commutativity |}.

Instance Bit_and_idempotent
  : Idempotent (A := Bit) (\and) :=
  {| Idempotent.idempotence := Bit.Law.and.idempotence |}.

Instance Bit_or_idempotent
  : Idempotent (\bor) :=
  {| Idempotent.idempotence := Bit.Law.or.idempotence |}.

Instance Bit_xor_group
  : Group (\bxor) 0%bit (fun (b : Bit) . b) :=
  {| Group.monoid := Bit_xor_monoid
   ; Group.inverse := Bit.Law.xor.inverse |}.

Instance Bit_xor_abelian_group
  : Group.Abelian (\bxor) 0%bit (fun (b : Bit) . b) :=
  {| Group.Abelian.group := Bit_xor_group
   ; Group.Abelian.commutativity := Bit_xor_commutative |}.

Instance Bit_ring
  : Ring (\bxor) 0%bit (fun (b : Bit) . b) (\and) 1%bit :=
  {| Ring.abelian_group := Bit_xor_abelian_group
   ; Ring.monoid := Bit_and_monoid
   ; Ring.distributivity := {| Distributive.distributivity := Bit.Law.and.distributivity.over.xor |} |}.
