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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Nand.
From Principia Require Import Types.Typeclass.Nimplies.
From Principia Require Import Types.Typeclass.Nor.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Xnor.
From Principia Require Import Types.Typeclass.Xor.

#[local]
Unset Elimination Schemes.

(* A bit is a binary digit, a datum, where a [Bool] is a truth value; the two
 * are separate types so that neither stands where the other is meant, and
 * [interpret.bool] and [represent.bool] cross between them.
 *)

Module Bit. (* Bit *)

(* [Zero] first, by value; an [if] would therefore take [Zero] as its [then]
 * branch, so a branch on a bit goes through [represent.bool].
 *)
(* Bit.T *)
Inductive T : \Universe :=
  | Zero : T
  | One  : T.

#[export]
Abbreviation Bit := T.

(* Bit.not *)
(* [Bit -> Bit] *)
Definition not := \fun (b : Bit) .
  match b with
  | Zero => One
  | One  => Zero
  end.

#[export]
Instance Bit_not
  : Not Bit Bit :=
  {| Not.not := not |}.

(* Bit.and *)
(* [Bit -> Bit -> Bit] *)
Definition and := \fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => Zero
  | One  => b2
  end.

#[export]
Instance Bit_and
  : And Bit Bit Bit :=
  {| And.and := and |}.

(* Bit.or *)
(* [Bit -> Bit -> Bit] *)
Definition or := \fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => b2
  | One  => One
  end.

#[export]
Instance Bit_or
  : Or Bit Bit Bit :=
  {| Or.or := or |}.

(* Bit.xor *)
(* [Bit -> Bit -> Bit] *)
Definition xor := \fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => b2
  | One  => \not b2
  end.

#[export]
Instance Bit_xor
  : Xor Bit Bit Bit :=
  {| Xor.xor := xor |}.

(* [One] unless both are [One]. *)
(* Bit.nand *)
(* [Bit -> Bit -> Bit] *)
Definition nand := \fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => One
  | One  => \not b2
  end.

#[export]
Instance Bit_nand
  : Nand Bit Bit Bit :=
  {| Nand.nand := nand |}.

(* [One] when both are [Zero]. *)
(* Bit.nor *)
(* [Bit -> Bit -> Bit] *)
Definition nor := \fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => \not b2
  | One  => Zero
  end.

#[export]
Instance Bit_nor
  : Nor Bit Bit Bit :=
  {| Nor.nor := nor |}.

(* [One] when the two are the same. *)
(* Bit.xnor *)
(* [Bit -> Bit -> Bit] *)
Definition xnor := \fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => \not b2
  | One  => b2
  end.

#[export]
Instance Bit_xnor
  : Xnor Bit Bit Bit :=
  {| Xnor.xnor := xnor |}.

(* [Zero] only when [b1] is [One] and [b2] is [Zero]. *)
(* Bit.implies *)
(* [Bit -> Bit -> Bit] *)
Definition implies := \fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => One
  | One  => b2
  end.

#[export]
Instance Bit_implies
  : Implies Bit Bit Bit :=
  {| Implies.implies := implies |}.

(* [One] only when [b1] is [One] and [b2] is [Zero]. *)
(* Bit.nimplies *)
(* [Bit -> Bit -> Bit] *)
Definition nimplies := \fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => Zero
  | One  => \not b2
  end.

#[export]
Instance Bit_nimplies
  : Nimplies Bit Bit Bit :=
  {| Nimplies.nimplies := nimplies |}.

(* The value of a bit in [\Nat0.Fast]. *)
#[export]
Instance Bit_into_nat0_fast
  : T \Into \Nat0.Fast :=
  {| Into.into :=
      \fun (b : T) .
        match b with
        | Zero => 0%nat0_fast
        | One  => 1%nat0_fast
        end |}.

Module represent. (* Bit.represent *)

(* Bit.represent.bool *)
(* [Bit -> \Bool] *)
Definition bool := \fun (b : Bit) .
  match b with
  | Zero => false
  | One  => true
  end.

(* Bit.represent.numeral *)
(* [Bit -> Literal.Unsigned] *)
Definition numeral := \fun (b : Bit) .
  match b with
  | Zero => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | One  => Literal.Unsigned.DEC (Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End)
  end.

End represent. (* Bit.represent *)

Module interpret. (* Bit.interpret *)

(* Bit.interpret.bool *)
(* [\Bool -> Bit] *)
Definition bool := \fun (b : \Bool) .
  match b with
  | true  => One
  | false => Zero
  end.

(* The literals [0] and [1], one decimal digit each; any other is refused. *)
(* Bit.interpret.numeral *)
(* [Literal.Unsigned -> Option Bit] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End) =>
      Some Zero
  | Literal.Unsigned.DEC (Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End) =>
      Some One
  | _ => None
  end.

End interpret. (* Bit.interpret *)

Module add. (* Bit.add *)

Module avec. (* Bit.add.avec *)

(* The carry out and the sum of [carried \add a \add b], the carry first on both
 * sides.
 *)
(* Bit.add.avec.carry *)
(* [Bit -> Bit -> Bit -> Bit \Product Bit] *)
Definition carry := \fun (carried : Bit) (a : Bit) (b : Bit) .
  (((a \and b) \or (carried \and (a \xor b))) \product ((a \xor b) \xor carried)).

End avec. (* Bit.add.avec *)

End add. (* Bit.add *)

Module sub. (* Bit.sub *)

Module avec. (* Bit.sub.avec *)

(* The borrow out and the difference of [a \sub b \sub borrowed], the borrow first
 * on both sides, as for [add.avec.carry].
 *)
(* Bit.sub.avec.borrow *)
(* [Bit -> Bit -> Bit -> Bit \Product Bit] *)
Definition borrow := \fun (borrowed : Bit) (a : Bit) (b : Bit) .
  ((((\not a) \and b) \or (borrowed \and (\not (a \xor b)))) \product ((a \xor b) \xor borrowed)).

End avec. (* Bit.sub.avec *)

End sub. (* Bit.sub *)

(* Bit.equal_to *)
(* [Bit -> Bit -> \Bool] *)
Definition equal_to := \fun (b1 : Bit) (b2 : Bit) .
  match b1, b2 with
  | Zero, Zero => true
  | One,  One  => true
  | _,    _    => false
  end.

Module hash. (* Bit.hash *)

(* [b] read into a hasher as one bit: [Zero] as [false], [One] as [true]. *)
(* Bit.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Bit -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (b : Bit) (s : S) .
  match b with
  | Zero => Hasher.absorb false s
  | One  => Hasher.absorb true s
  end.

End hash. (* Bit.hash *)

#[local]
Open Scope principia_bit_scope.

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
Theorem distinctness : (\neg (Zero = One)) \Conjunction (\neg (One = Zero)).
Proof.
  divide et impera.
  - ipso distinctness.forward.
  - ipso distinctness.backward.
Qed.

Module not. (* Bit.Law.not *)

(* Bit.Law.not.involution *)
Theorem involution : \forall (b : Bit), \not \not b = b.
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
      b1 \and (b2 \xor b3) = (b1 \and b2) \xor (b1 \and b3).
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
      (b2 \xor b3) \and b1 = (b2 \and b1) \xor (b3 \and b1).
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
      (b1 \and (b2 \xor b3) = (b1 \and b2) \xor (b1 \and b3))
    \Conjunction ((b2 \xor b3) \and b1 = (b2 \and b1) \xor (b3 \and b1)).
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
      (b1 \or b2) \or b3 = b1 \or (b2 \or b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.or.commutativity *)
Theorem commutativity
  : \forall (b1 : Bit) (b2 : Bit), b1 \or b2 = b2 \or b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.or.identity *)
Theorem identity
  : \forall (b : Bit), (Zero \or b = b) \Conjunction (b \or Zero = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (or.commutativity b Zero) in |- *.
    quod idem est.
Qed.

(* Bit.Law.or.idempotence *)
Theorem idempotence : \forall (b : Bit), b \or b = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

End or. (* Bit.Law.or *)

Module xor. (* Bit.Law.xor *)

(* Bit.Law.xor.associativity *)
Theorem associativity
  : \forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 \xor b2) \xor b3 = b1 \xor (b2 \xor b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.xor.commutativity *)
Theorem commutativity
  : \forall (b1 : Bit) (b2 : Bit), b1 \xor b2 = b2 \xor b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    quod idem est.
Qed.

(* Bit.Law.xor.identity *)
Theorem identity
  : \forall (b : Bit), (Zero \xor b = b) \Conjunction (b \xor Zero = b).
Proof.
  intros b.
  divide et impera.
  - quod idem est.
  - leibniz (xor.commutativity b Zero) in |- *.
    quod idem est.
Qed.

(* Bit.Law.xor.irreflexivity *)
Theorem irreflexivity : \forall (b : Bit), b \xor b = Zero.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

(* Bit.Law.xor.inverse *)
Theorem inverse
  : \forall (b : Bit), (b \xor b = Zero) \Conjunction (b \xor b = Zero).
Proof.
  intros b.
  divide et impera; ipso (xor.irreflexivity b).
Qed.

End xor. (* Bit.Law.xor *)

Module nand. (* Bit.Law.nand *)

(* [nand] is [and] followed by [not]. *)
(* Bit.Law.nand.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \nand b2 = \not (b1 \and b2).
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End nand. (* Bit.Law.nand *)

Module nor. (* Bit.Law.nor *)

(* [nor] is [or] followed by [not]. *)
(* Bit.Law.nor.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \nor b2 = \not (b1 \or b2).
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End nor. (* Bit.Law.nor *)

Module xnor. (* Bit.Law.xnor *)

(* [xnor] is [xor] followed by [not]. *)
(* Bit.Law.xnor.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \xnor b2 = \not (b1 \xor b2).
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End xnor. (* Bit.Law.xnor *)

Module implies. (* Bit.Law.implies *)

(* [implies] is [or] with its left side negated. *)
(* Bit.Law.implies.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \implies b2 = (\not b1) \or b2.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End implies. (* Bit.Law.implies *)

Module nimplies. (* Bit.Law.nimplies *)

(* [nimplies] is [implies] followed by [not]. *)
(* Bit.Law.nimplies.specification *)
Theorem specification
  : \forall (b1 : Bit) (b2 : Bit), b1 \nimplies b2 = \not (b1 \implies b2).
Proof.
  intros b1 b2.
  match b1 with | Zero | One end; match b2 with | Zero | One end; quod idem est.
Qed.

End nimplies. (* Bit.Law.nimplies *)

Module representation. (* Bit.Law.representation *)

(* Bit.Law.representation.retraction *)
Theorem retraction
  : \forall (b : \Bool), represent.bool (interpret.bool b) = b.
Proof.
  intros b.
  match b with | true | false end; quod idem est.
Qed.

End representation. (* Bit.Law.representation *)

Module interpretation. (* Bit.Law.interpretation *)

(* Bit.Law.interpretation.section *)
Theorem section
  : \forall (b : Bit), interpret.bool (represent.bool b) = b.
Proof.
  intros b.
  match b with | Zero | One end; quod idem est.
Qed.

End interpretation. (* Bit.Law.interpretation *)

Module conversion. (* Bit.Law.conversion *)

Module into. (* Bit.Law.conversion.into *)

Module nat0. (* Bit.Law.conversion.into.nat0 *)

Module fast. (* Bit.Law.conversion.into.nat0.fast *)

Module computation. (* Bit.Law.conversion.into.nat0.fast.computation *)

(* Bit.Law.conversion.into.nat0.fast.computation.zero *)
Theorem zero : Zero \into \Nat0.Fast = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* Bit.Law.conversion.into.nat0.fast.computation.one *)
Theorem one : One \into \Nat0.Fast = 1%nat0_fast.
Proof.
  quod idem est.
Qed.

End computation. (* Bit.Law.conversion.into.nat0.fast.computation *)

End fast. (* Bit.Law.conversion.into.nat0.fast *)

End nat0. (* Bit.Law.conversion.into.nat0 *)

End into. (* Bit.Law.conversion.into *)

(* The value of a bit in [Nat0.Fast], where [10] is two in binary digits. A
 * law about bits alone is computed in every case; one about numbers too is
 * read in [Nat0] by [mutatis mutandis], on variables only, so no large number
 * is built.
 *)
Module binary. (* Bit.Law.conversion.binary *)

(* Bit.Law.conversion.binary.injectivity *)
Theorem injectivity
  : \forall {a : Bit} {b : Bit}, a \into \Nat0.Fast = b \into \Nat0.Fast -> a = b.
Proof.
  intros a b e.
  match &a with | Zero | One end;
    match &b with | Zero | One end.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
Qed.

(* Bit.Law.conversion.binary.carry *)
Theorem carry
  : \forall (carry : Bit) (a : Bit) (b : Bit),
      ((carry \into \Nat0.Fast) \add (a \into \Nat0.Fast) \add (b \into \Nat0.Fast)
        = 10 \mul (\pi_1 (add.avec.carry carry a b) \into \Nat0.Fast)
          \add (\pi_2 (add.avec.carry carry a b) \into \Nat0.Fast))%nat0_fast.
Proof.
  intros carry a b.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  match &carry with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    quod idem est.
Qed.

Module carry. (* Bit.Law.conversion.binary.carry *)

(* An adder of [n \add 1] places from one of [n]. If the carry out of [a \add b]
 * plus [x] plus [y] is [m \mul o \add s], then [carry] plus [x] and [y] with [a]
 * and [b] appended below is [(10 \mul m) \mul o] plus [s] with the sum bit
 * appended below.
 *)
(* Bit.Law.conversion.binary.carry.propagation *)
Theorem propagation
  : \forall (carry : Bit) (a : Bit) (b : Bit)
      (x : \Nat0.Fast) (y : \Nat0.Fast) (m : \Nat0.Fast) (o : \Nat0.Fast)
      (s : \Nat0.Fast),
      ((\pi_1 (add.avec.carry carry a b) \into \Nat0.Fast) \add x \add y
        = m \mul o \add s) ->
      ((carry \into \Nat0.Fast) \add (10 \mul x \add (a \into \Nat0.Fast))
        \add (10 \mul y \add (b \into \Nat0.Fast))
        = (10 \mul m) \mul o
          \add (10 \mul s
            \add (\pi_2 (add.avec.carry carry a b) \into \Nat0.Fast)))%nat0_fast.
Proof.
  lemma two : Nat.append.bit false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  lemma arithmetic
    : \forall (c : \Nat0) (p : \Nat0) (q : \Nat0) (c' : \Nat0) (r : \Nat0)
        (x : \Nat0) (y : \Nat0) (m : \Nat0) (o : \Nat0) (s : \Nat0),
        (c \add p \add q = 2 \mul c' \add r)%n0 ->
        (c' \add x \add y = m \mul o \add s) ->
        (c \add (2 \mul x \add p) \add (2 \mul y \add q)
          = (2 \mul m) \mul o \add (2 \mul s \add r))%n0.
  {
    intros c p q c' r x y m o s e h.
    leibniz?
      (Nat0.Law.addition.left.commutativity &c (2 \mul &x)%n0 &p),
      (Nat0.Law.addition.interchange (2 \mul &x)%n0 (&c \add &p) (2 \mul &y)%n0 &q),
      &e,
      (Nat0.Law.addition.associativity (2 \mul &x \add 2 \mul &y)%n0 (2 \mul &c')%n0 &r),
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 &x &y),
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 (&x \add &y) &c'),
      (Nat0.Law.addition.commutativity (&x \add &y) &c'),
      (Nat0.Law.addition.associativity &c' &x &y),
      &h,
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 (&m \mul &o) &s),
      (Nat0.Law.addition.associativity (2 \mul (&m \mul &o))%n0 (2 \mul &s)%n0 &r),
      (Nat0.Law.multiplication.associativity 2%n0 &m &o)
      in |- *.
    quod idem est.
  }
  intros carry a b x y m o s h.
  let proof e := conversion.binary.carry &carry &a &b.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e, &h |- *.
  leibniz &two in &e |- *.
  ipso (&arithmetic _ _ _ _ _ _ _ _ _ _ &e &h).
Qed.

(* [a \add b] is the carry out plus the sum bit, except when [a] and [b] agree
 * and the sum bit differs from them.
 *)
(* Bit.Law.conversion.binary.carry.conservation *)
Theorem conservation
  : \forall (carry : Bit) (a : Bit) (b : Bit),
      (\not (a \xor b)) \and ((\pi_2 (add.avec.carry carry a b)) \xor a) = Zero ->
      ((a \into \Nat0.Fast) \add (b \into \Nat0.Fast)
        = (\pi_1 (add.avec.carry carry a b) \into \Nat0.Fast)
          \add (\pi_2 (add.avec.carry carry a b) \into \Nat0.Fast)).
Proof.
  intros carry a b h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  match &carry with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    simpl &h.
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
      ((a \into \Nat0.Fast) \add 10
        \mul (\pi_1 (sub.avec.borrow borrow a b) \into \Nat0.Fast)
        = (b \into \Nat0.Fast) \add (borrow \into \Nat0.Fast)
          \add (\pi_2 (sub.avec.borrow borrow a b) \into \Nat0.Fast))%nat0_fast.
Proof.
  intros borrow a b.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  match &borrow with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    quod idem est.
Qed.

Module borrow. (* Bit.Law.conversion.binary.borrow *)

(* [conversion.binary.carry.propagation] for a subtractor. If [x] plus
 * [m \mul o] is [y] plus the borrow out of [a \sub b] plus [s], then [x] with [a]
 * appended below plus [(10 \mul m) \mul o] is [y] with [b] appended below plus
 * [borrow] plus [s] with the difference bit appended below.
 *)
(* Bit.Law.conversion.binary.borrow.propagation *)
Theorem propagation
  : \forall (borrow : Bit) (a : Bit) (b : Bit)
      (x : \Nat0.Fast) (y : \Nat0.Fast) (m : \Nat0.Fast) (o : \Nat0.Fast)
      (s : \Nat0.Fast),
      (x \add m \mul o
        = y \add (\pi_1 (sub.avec.borrow borrow a b) \into \Nat0.Fast) \add s) ->
      (10 \mul x \add (a \into \Nat0.Fast) \add (10 \mul m) \mul o
        = 10 \mul y \add (b \into \Nat0.Fast) \add (borrow \into \Nat0.Fast)
          \add (10 \mul s
            \add (\pi_2 (sub.avec.borrow borrow a b) \into \Nat0.Fast)))%nat0_fast.
Proof.
  lemma two : Nat.append.bit false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  lemma arithmetic
    : \forall (p : \Nat0) (q : \Nat0) (w : \Nat0) (v : \Nat0) (r : \Nat0)
        (x : \Nat0) (y : \Nat0) (m : \Nat0) (o : \Nat0) (s : \Nat0),
        (p \add 2 \mul v = q \add w \add r)%n0 ->
        (x \add m \mul o = y \add v \add s) ->
        (2 \mul x \add p \add (2 \mul m) \mul o = 2 \mul y \add q \add w \add (2 \mul s \add r))%n0.
  {
    intros p q w v r x y m o s e h.
    leibniz?
      (Nat0.Law.multiplication.associativity 2%n0 &m &o),
      (Nat0.Law.addition.associativity (2 \mul &x)%n0 &p (2 \mul (&m \mul &o))%n0),
      (Nat0.Law.addition.commutativity &p (2 \mul (&m \mul &o))%n0),
      (Nat0.Law.addition.associativity (2 \mul &x)%n0 (2 \mul (&m \mul &o))%n0 &p),
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 &x (&m \mul &o)),
      &h,
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 (&y \add &v) &s),
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 &y &v),
      (Nat0.Law.addition.associativity (2 \mul &y)%n0 (2 \mul &v)%n0 (2 \mul &s)%n0),
      (Nat0.Law.addition.commutativity (2 \mul &v)%n0 (2 \mul &s)%n0),
      (Nat0.Law.addition.associativity (2 \mul &y)%n0 (2 \mul &s)%n0 (2 \mul &v)%n0),
      (Nat0.Law.addition.associativity (2 \mul &y \add 2 \mul &s)%n0 (2 \mul &v)%n0 &p),
      (Nat0.Law.addition.commutativity (2 \mul &v)%n0 &p),
      &e,
      (Nat0.Law.addition.interchange (2 \mul &y)%n0 (2 \mul &s)%n0 (&q \add &w) &r),
      (Nat0.Law.addition.associativity (2 \mul &y)%n0 &q &w)
      in |- *.
    quod idem est.
  }
  intros borrow a b x y m o s h.
  let proof e := conversion.binary.borrow &borrow &a &b.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e, &h |- *.
  leibniz &two in &e |- *.
  ipso (&arithmetic _ _ _ _ _ _ _ _ _ _ &e &h).
Qed.

End borrow. (* Bit.Law.conversion.binary.borrow *)

(* Bit.Law.conversion.binary.boundedness *)
Theorem boundedness : \forall (b : Bit), ((b \into \Nat0.Fast) < 10)%nat0_fast.
Proof.
  intros b.
  unfold Nat0.Fast.LessThan in |- *.
  match &b with | Zero | One end.
  - exists 10%nat_fast.
    quod idem est.
  - exists 1%nat_fast.
    quod idem est.
Qed.

Module boundedness. (* Bit.Law.conversion.binary.boundedness *)

(* A bit appended below a number less than [m] gives one less than
 * [10 \mul m].
 *)
(* Bit.Law.conversion.binary.boundedness.propagation *)
Theorem propagation
  : \forall (h : \Nat0.Fast) (m : \Nat0.Fast) (b : Bit),
      (h < m -> 10 \mul h \add (b \into \Nat0.Fast) < 10 \mul m)%nat0_fast.
Proof.
  lemma two : Nat.append.bit false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  lemma arithmetic
    : \forall (g : \Nat0) (n : \Nat0) (c : Bit),
        (g < n -> 2 \mul g \add (c \into \Nat0.Fast \into \Nat0)
          < 2 \mul n)%n0.
  {
    intros g n c f.
    unfold Nat0.LessThan in &f.
    match &f with | k fk end.
    lemma bound
      : ((&c \into \Nat0.Fast \into \Nat0) < 2 \mul Nat0.Positive &k)%n0.
    {
      unfold Nat0.LessThan in |- *.
      match &c with | Zero | One end.
      - exists (2 \mul &k)%n.
        quod idem est.
      - match &k with | One | Successor k' end.
        + exists Nat.One.
          quod idem est.
        + exists (&k' \add Nat.Successor &k').
          quod idem est.
    }
    leibniz?
      &fk,
      (Nat0.Law.multiplication.left.distributivity.over.addition 2%n0 &g (Nat0.Positive &k))
      in |- *.
    ipso
      (Nat0.Law.addition.order.strict.monotonicity
        (2 \mul &g)%n0 (&c \into \Nat0.Fast \into \Nat0)
        (2 \mul Nat0.Positive &k)%n0 &bound).
  }
  intros h m b e.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e |- *.
  leibniz &two in |- *.
  ipso (&arithmetic _ _ &b &e).
Qed.

Module lower. (* Bit.Law.conversion.binary.boundedness.lower *)

(* A bit appended below a number at least [m] gives one at least [10 \mul m]. *)
(* Bit.Law.conversion.binary.boundedness.lower.propagation *)
Theorem propagation
  : \forall (h : \Nat0.Fast) (m : \Nat0.Fast) (b : Bit),
      (m <= h -> 10 \mul m <= 10 \mul h \add (b \into \Nat0.Fast))%nat0_fast.
Proof.
  lemma two : Nat.append.bit false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  intros h m b e.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e |- *.
  leibniz &two in |- *.
  lemma padded
    : (2 \mul (&h \into \Nat0)
        <= 2 \mul (&h \into \Nat0)
          \add (&b \into \Nat0.Fast \into \Nat0))%n0.
  {
    leibniz
      (Nat0.Law.addition.commutativity
        (2 \mul (&h \into \Nat0))%n0
        (&b \into \Nat0.Fast \into \Nat0))
      in |- *.
    ipso
      (Nat0.Law.addition.right.order.extensivity
        (&b \into \Nat0.Fast \into \Nat0)
        (2 \mul (&h \into \Nat0))%n0).
  }
  match &e with | same | smaller end.
  - leibniz &same in |- *.
    ipso &padded.
  - let proof twice
      := Nat0.Law.multiplication.left.order.strict.monotonicity
          2%n (&m \into \Nat0) (&h \into \Nat0) &smaller.
    unfold Nat0.LessThanOrEqualTo in |- *.
    match &padded with | same | above end.
    + leibniz (symm &same) in |- *.
      disj _, &twice.
    + ipso (_ \disj (Nat0.Law.order.strict.transitivity &twice &above)).
Qed.

End lower. (* Bit.Law.conversion.binary.boundedness.lower *)

End boundedness. (* Bit.Law.conversion.binary.boundedness *)

(* [Nat0.Fast.halve] drops the bit appended last. *)
(* Bit.Law.conversion.binary.halving *)
Theorem halving
  : \forall (h : \Nat0.Fast) (b : Bit),
      Nat0.Fast.halve (10 \mul h \add (b \into \Nat0.Fast))%nat0_fast = h.
Proof.
  lemma two : Nat.append.bit false 1 = Nat.Successor Nat.One.
  {
    quod idem est.
  }
  intros h b.
  let proof bound := conversion.binary.boundedness &b.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &bound |- *.
  leibniz &two in &bound |- *.
  unfold Nat0.halve in |- *.
  lemma witness
    : ((&h \into \Nat0) \mul 2
      \add (&b \into \Nat0.Fast \into \Nat0)
        = 2 \mul (&h \into \Nat0)
          \add (&b \into \Nat0.Fast \into \Nat0)
      \Conjunction (&b \into \Nat0.Fast \into \Nat0) < 2)%n0.
  {
    divide et impera.
    - leibniz (Nat0.Law.multiplication.commutativity (&h \into \Nat0) 2%n0) in |- *.
      quod idem est.
    - ipso &bound.
  }
  match (Nat0.Law.division.uniqueness
          (2 \mul (&h \into \Nat0)
            \add (&b \into \Nat0.Fast \into \Nat0))%n0
          2%n
          (&h \into \Nat0)
          (&b \into \Nat0.Fast \into \Nat0)
          &witness)
  with | quotient _ end.
  ipso &quotient.
Qed.

Module halving. (* Bit.Law.conversion.binary.halving *)

(* Bit.Law.conversion.binary.halving.injectivity *)
Theorem injectivity
  : \forall {h : \Nat0.Fast} {k : \Nat0.Fast} {a : Bit} {b : Bit},
      (10 \mul h \add (a \into \Nat0.Fast)
        = 10 \mul k \add (b \into \Nat0.Fast))%nat0_fast ->
      h = k \Conjunction a = b.
Proof.
  intros h k a b e.
  lemma same : &h = &k.
  {
    leibniz?
      (conversion.binary.halving &h &a),
      (conversion.binary.halving &k &b),
      &e
      in |- *.
    quod idem est.
  }
  divide et impera.
  - ipso &same.
  - leibniz &same in &e.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e.
    let proof f := Nat0.Law.addition.left.cancellation &e.
    let proof g := Nat0.Fast.Law.conversion.injectivity &f.
    ipso (conversion.binary.injectivity &g).
Qed.

End halving. (* Bit.Law.conversion.binary.halving *)

Module appending. (* Bit.Law.conversion.binary.appending *)

(* A bit [a] appended below [v], written as [c] times [p] plus [t], gives
 * [c] times [10 \mul p] plus [a] appended below [t]: the top part [c] keeps
 * its place while the rest grows by one bit.
 *)
(* Bit.Law.conversion.binary.appending.propagation *)
Theorem propagation
  : \forall (v : \Nat0.Fast) (c : \Nat0.Fast) (p : \Nat0.Fast) (t : \Nat0.Fast) (a : Bit),
      v = (c \mul p \add t) ->
      (10 \mul v \add (a \into \Nat0.Fast)
        = c \mul (10 \mul p) \add (10 \mul t \add (a \into \Nat0.Fast)))%nat0_fast.
Proof.
  intros v c p t a e.
  match (Nat0.Fast.Law.multiplication.distributivity.over.addition
          10%nat0_fast (&c \mul &p) &t)
  with | spread _ end.
  leibniz?
    &e,
    &spread,
    (Nat0.Fast.Law.multiplication.associativity 10%nat0_fast &c &p),
    (Nat0.Fast.Law.multiplication.commutativity 10%nat0_fast &c),
    (Nat0.Fast.Law.multiplication.associativity &c 10%nat0_fast &p),
    (Nat0.Fast.Law.addition.associativity
      (&c \mul (10 \mul &p))%nat0_fast (10 \mul &t)%nat0_fast (&a \into \Nat0.Fast))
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
  match &b1 with | | end; match &b2 with | | end; simpl.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

(* Two bits [equal_to] finds different are a bit and its [not]. *)
(* Bit.Law.equality.refutation *)
Theorem refutation
  : \forall (b1 : Bit) (b2 : Bit), equal_to b1 b2 = false \Biconditional b2 = \not b1.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
Qed.

End equality. (* Bit.Law.equality *)

End Law. (* Bit.Law *)

#[export]
Instance Bit_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Bit.Law.equality.reflection |}.

#[export]
Instance Bit_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Bit. (* Bit *)

#[export]
Abbreviation Bit := Bit.T.

#[export]
Existing Instance Bit.Bit_and.
#[export]
Existing Instance Bit.Bit_not.
#[export]
Existing Instance Bit.Bit_or.
#[export]
Existing Instance Bit.Bit_xor.
#[export]
Existing Instance Bit.Bit_implies.
#[export]
Existing Instance Bit.Bit_nand.
#[export]
Existing Instance Bit.Bit_nimplies.
#[export]
Existing Instance Bit.Bit_nor.
#[export]
Existing Instance Bit.Bit_xnor.
#[export]
Existing Instance Bit.Bit_comparable.
#[export]
Existing Instance Bit.Bit_hash.
#[export]
Existing Instance Bit.Bit_into_nat0_fast.

Export (notations) Bit.

(* A bit is written [0%bit] or [1%bit], and a closed one prints the same way. *)
#[global]
Number Notation Bit Bit.interpret.numeral Bit.represent.numeral
  : principia_bit_scope.

#[global]
Bind Scope principia_bit_scope with Bit.

#[export]
Instance Bit_and_monoid
  : Monoid (\and) 1%bit :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.and.associativity |} |}
   ; Monoid.identity := Bit.Law.and.identity |}.

#[export]
Instance Bit_or_monoid
  : Monoid (\or) 0%bit :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.or.associativity |} |}
   ; Monoid.identity := Bit.Law.or.identity |}.

#[export]
Instance Bit_xor_monoid
  : Monoid (\xor) 0%bit :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity := {| Associative.associativity := Bit.Law.xor.associativity |} |}
   ; Monoid.identity := Bit.Law.xor.identity |}.

#[export]
Instance Bit_and_commutative
  : Commutative (A := Bit) (\and) :=
  {| Commutative.commutativity := Bit.Law.and.commutativity |}.

#[export]
Instance Bit_or_commutative
  : Commutative (A := Bit) (\or) :=
  {| Commutative.commutativity := Bit.Law.or.commutativity |}.

#[export]
Instance Bit_xor_commutative
  : Commutative (A := Bit) (\xor) :=
  {| Commutative.commutativity := Bit.Law.xor.commutativity |}.

#[export]
Instance Bit_and_idempotent
  : Idempotent (A := Bit) (\and) :=
  {| Idempotent.idempotence := Bit.Law.and.idempotence |}.

#[export]
Instance Bit_or_idempotent
  : Idempotent (A := Bit) (\or) :=
  {| Idempotent.idempotence := Bit.Law.or.idempotence |}.

#[export]
Instance Bit_xor_group
  : Group (\xor) 0%bit (\fun (b : Bit) . b) :=
  {| Group.monoid := Bit_xor_monoid
   ; Group.inverse := Bit.Law.xor.inverse |}.

#[export]
Instance Bit_xor_abelian_group
  : Group.Abelian (\xor) 0%bit (\fun (b : Bit) . b) :=
  {| Group.Abelian.group := Bit_xor_group
   ; Group.Abelian.commutativity := Bit_xor_commutative |}.

#[export]
Instance Bit_ring
  : Ring (\xor) 0%bit (\fun (b : Bit) . b) (\and) 1%bit :=
  {| Ring.abelian_group := Bit_xor_abelian_group
   ; Ring.monoid := Bit_and_monoid
   ; Ring.distributivity
      := {| Distributive.distributivity := Bit.Law.and.distributivity.over.xor |} |}.
