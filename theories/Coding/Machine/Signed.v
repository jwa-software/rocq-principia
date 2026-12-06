(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Ordered.

(* What a signed fixed-width integer in two's complement provides: its
 * operations, its constants, and facts about them. Each [Parameter] is a field
 * that every width fills, not an axiom; they are [Inline], so the laws a width
 * includes are stated with its own operations, such as [I8.add], and
 * [leibniz] can rewrite with them.
 *)
Module Type Width. (* Signed.Width *)

(* Signed.Width.T *)
Parameter Inline T : Type.
(* Signed.Width.Zero *)
Parameter Inline Zero : T.
(* Signed.Width.One *)
Parameter Inline One : T.
(* Signed.Width.Min *)
Parameter Inline Min : T.
(* Signed.Width.Max *)
Parameter Inline Max : T.

Module convert. (* Signed.Width.convert *)

Module into. (* Signed.Width.convert.into *)

Module bin. (* Signed.Width.convert.into.bin *)

(* Signed.Width.convert.into.bin.signed *)
Parameter Inline signed : T -> Bin.Signed.

End bin. (* Signed.Width.convert.into.bin *)

End into. (* Signed.Width.convert.into *)

Module from. (* Signed.Width.convert.from *)

Module bin. (* Signed.Width.convert.from.bin *)

(* Signed.Width.convert.from.bin.signed *)
Parameter Inline signed : Bin.Signed -> T.

End bin. (* Signed.Width.convert.from.bin *)

Module nat0. (* Signed.Width.convert.from.nat0 *)

(* Signed.Width.convert.from.nat0.fast *)
Parameter Inline fast : Nat0.Fast -> T.

End nat0. (* Signed.Width.convert.from.nat0 *)

End from. (* Signed.Width.convert.from *)

End convert. (* Signed.Width.convert *)

Module reinterpret. (* Signed.Width.reinterpret *)

(* Signed.Width.reinterpret.unsigned *)
Parameter Inline unsigned : T -> Nat0.Fast.

End reinterpret. (* Signed.Width.reinterpret *)

Module bit. (* Signed.Width.bit *)

(* Signed.Width.bit.sign *)
Parameter Inline sign : T -> Bit.

End bit. (* Signed.Width.bit *)

(* Signed.Width.add *)
Parameter Inline add : T -> T -> T.
(* Signed.Width.sub *)
Parameter Inline sub : T -> T -> T.
(* Signed.Width.negate *)
Parameter Inline negate : T -> T.
(* Signed.Width.LessThan *)
Parameter Inline LessThan : T -> T -> Prop.
(* Signed.Width.LessThanOrEqualTo *)
Parameter Inline LessThanOrEqualTo : T -> T -> Prop.

Module add. (* Signed.Width.add *)

Module with'. (* Signed.Width.add.with' *)

(* Signed.Width.add.with'.overflow *)
Parameter Inline overflow : T -> T -> Product Bit T.

End with'. (* Signed.Width.add.with' *)

End add. (* Signed.Width.add *)

Module sub. (* Signed.Width.sub *)

Module with'. (* Signed.Width.sub.with' *)

(* Signed.Width.sub.with'.overflow *)
Parameter Inline overflow : T -> T -> Product Bit T.

End with'. (* Signed.Width.sub.with' *)

End sub. (* Signed.Width.sub *)

(* Signed.Width.compare *)
Parameter Inline compare : T -> T -> Comparison.
(* Signed.Width.mul *)
Parameter Inline mul : T -> T -> T.

Module mul. (* Signed.Width.mul *)

Module with'. (* Signed.Width.mul.with' *)

(* Signed.Width.mul.with'.overflow *)
Parameter Inline overflow : T -> T -> Product Bit T.

End with'. (* Signed.Width.mul.with' *)

End mul. (* Signed.Width.mul *)

(* Signed.Width.half *)
Parameter Inline half : Nat.Fast.
(* Signed.Width.modulus *)
Parameter Inline modulus : Nat.Fast.
(* Signed.Width.beyond *)
Parameter Inline beyond : Nat.Fast.

Module order. (* Signed.Width.order *)

Local Notation "x < y" := (LessThan x y) (only parsing).
Local Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing).

Module strict. (* Signed.Width.order.strict *)

(* Signed.Width.order.strict.specification *)
Parameter specification
  : forall (x : T) (y : T),
      LessThan x y <-> Bin.Signed.LessThan (convert.into.bin.signed x) (convert.into.bin.signed y).

End strict. (* Signed.Width.order.strict *)

(* Signed.Width.order.specification *)
Parameter specification
  : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.

End order. (* Signed.Width.order *)

Module conversion. (* Signed.Width.conversion *)

(* Signed.Width.conversion.section *)
Parameter section
  : forall (x : T), convert.from.bin.signed (convert.into.bin.signed x) = x.
(* Signed.Width.conversion.comparison *)
Parameter comparison
  : forall (x : T) (y : T), compare x y = Bin.Signed.compare (convert.into.bin.signed x) (convert.into.bin.signed y).
(* Signed.Width.conversion.addition *)
Parameter addition
  : forall (x : T) (y : T),
      (pi_1 (add.with'.overflow x y))%prod = 0%bit
      -> convert.into.bin.signed (add x y) = (convert.into.bin.signed x + convert.into.bin.signed y)%b.
(* Signed.Width.conversion.difference *)
Parameter difference
  : forall (a : Nat0.Fast) (b : Nat0.Fast),
      convert.from.bin.signed (Bin.Signed.sub.nat0.fast a b)
      = add (convert.from.nat0.fast a) (negate (convert.from.nat0.fast b)).

Module forward. (* Signed.Width.conversion.forward *)

(* Signed.Width.conversion.forward.specification *)
Parameter specification
  : forall (x : T),
      convert.into.bin.signed x
      = Bin.Signed.sub.nat0.fast (reinterpret.unsigned x)
          (Nat0.Fast.Positive modulus * Bit.convert.into.nat0.fast (bit.sign x))%nat0_fast.

End forward. (* Signed.Width.conversion.forward *)

Module backward. (* Signed.Width.conversion.backward *)

(* Signed.Width.conversion.backward.specification *)
Parameter specification
  : forall (z : Bin.Signed),
      convert.from.bin.signed z
      = add (convert.from.nat0.fast (Bin.Signed.ramp z))
          (negate (convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate z)))).

End backward. (* Signed.Width.conversion.backward *)

Module boundedness. (* Signed.Width.conversion.boundedness *)

(* Signed.Width.conversion.boundedness.positive *)
Parameter positive
  : forall (x : T) (p : Nat.Fast),
      convert.into.bin.signed x = Bin.Signed.Positive p
      -> (Nat0.Fast.Positive p < Nat0.Fast.Positive half)%nat0_fast.
(* Signed.Width.conversion.boundedness.negative *)
Parameter negative
  : forall (x : T) (p : Nat.Fast),
      convert.into.bin.signed x = Bin.Signed.Negative p
      -> (Nat0.Fast.Positive p <= Nat0.Fast.Positive half)%nat0_fast.

End boundedness. (* Signed.Width.conversion.boundedness *)

Module retraction. (* Signed.Width.conversion.retraction *)

(* Signed.Width.conversion.retraction.nonnegative *)
Parameter nonnegative
  : forall (n : Nat0.Fast),
      (n < Nat0.Fast.Positive half)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n)) = Bin.Signed.convert.from.nat0.fast n.
(* Signed.Width.conversion.retraction.negative *)
Parameter negative
  : forall (p : Nat.Fast),
      (Nat0.Fast.Positive p <= Nat0.Fast.Positive half)%nat0_fast
      -> convert.into.bin.signed (convert.from.bin.signed (Bin.Signed.Negative p)) = Bin.Signed.Negative p.

End retraction. (* Signed.Width.conversion.retraction *)

End conversion. (* Signed.Width.conversion *)

Module reinterpretation. (* Signed.Width.reinterpretation *)

(* Signed.Width.reinterpretation.boundedness *)
Parameter boundedness
  : forall (x : T), (reinterpret.unsigned x < Nat0.Fast.Positive modulus)%nat0_fast.
(* Signed.Width.reinterpretation.injectivity *)
Parameter injectivity
  : forall {x : T} {y : T}, reinterpret.unsigned x = reinterpret.unsigned y -> x = y.
(* Signed.Width.reinterpretation.multiplication *)
Parameter multiplication
  : forall (x : T) (y : T),
      (reinterpret.unsigned (mul x y)
        = (reinterpret.unsigned x * reinterpret.unsigned y) %. modulus)%nat0_fast.
(* Signed.Width.reinterpretation.reduction *)
Parameter reduction
  : forall (n : Nat0.Fast),
      (reinterpret.unsigned (convert.from.nat0.fast n) = n %. modulus)%nat0_fast.

Module reduction. (* Signed.Width.reinterpretation.reduction *)

(* Signed.Width.reinterpretation.reduction.additivity *)
Parameter additivity
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      convert.from.nat0.fast (m + n)%nat0_fast
      = add (convert.from.nat0.fast m) (convert.from.nat0.fast n).
(* Signed.Width.reinterpretation.reduction.zero *)
Parameter zero
  : convert.from.nat0.fast Nat0.Fast.Zero = Zero.

End reduction. (* Signed.Width.reinterpretation.reduction *)

End reinterpretation. (* Signed.Width.reinterpretation *)

Module addition. (* Signed.Width.addition *)

(* Signed.Width.addition.associativity *)
Parameter associativity
  : forall (x : T) (y : T) (z : T), add (add x y) z = add x (add y z).
(* Signed.Width.addition.commutativity *)
Parameter commutativity
  : forall (x : T) (y : T), add x y = add y x.
(* Signed.Width.addition.identity *)
Parameter identity
  : forall (x : T), (add Zero x = x) /\ (add x Zero = x).
(* Signed.Width.addition.inverse *)
Parameter inverse
  : forall (x : T), (add (negate x) x = Zero) /\ (add x (negate x) = Zero).

End addition. (* Signed.Width.addition *)

Module multiplication. (* Signed.Width.multiplication *)

(* Signed.Width.multiplication.annihilation *)
Parameter annihilation
  : forall (x : T), (mul Zero x = Zero) /\ (mul x Zero = Zero).

Module left. (* Signed.Width.multiplication.left *)

(* Signed.Width.multiplication.left.negation *)
Parameter negation
  : forall (x : T) (y : T), mul (negate x) y = negate (mul x y).

End left. (* Signed.Width.multiplication.left *)

Module right. (* Signed.Width.multiplication.right *)

(* Signed.Width.multiplication.right.negation *)
Parameter negation
  : forall (x : T) (y : T), mul x (negate y) = negate (mul x y).

End right. (* Signed.Width.multiplication.right *)

End multiplication. (* Signed.Width.multiplication *)

Module subtraction. (* Signed.Width.subtraction *)

(* Signed.Width.subtraction.specification *)
Parameter specification
  : forall (x : T) (y : T), sub x y = add x (negate y).

End subtraction. (* Signed.Width.subtraction *)

Module flag. (* Signed.Width.flag *)

Module addition. (* Signed.Width.flag.addition *)

(* Signed.Width.flag.addition.specification *)
Parameter specification
  : forall (x : T) (y : T),
      (pi_1 (add.with'.overflow x y))%prod
      = Bit.and (Bit.flip (Bit.xor (bit.sign x) (bit.sign y)))
          (Bit.xor (bit.sign (add x y)) (bit.sign x)).

End addition. (* Signed.Width.flag.addition *)

Module subtraction. (* Signed.Width.flag.subtraction *)

(* Signed.Width.flag.subtraction.specification *)
Parameter specification
  : forall (x : T) (y : T),
      (pi_1 (sub.with'.overflow x y))%prod
      = Bit.and (Bit.xor (bit.sign x) (bit.sign y)) (Bit.xor (bit.sign (sub x y)) (bit.sign x)).

End subtraction. (* Signed.Width.flag.subtraction *)

Module multiplication. (* Signed.Width.flag.multiplication *)

(* Signed.Width.flag.multiplication.specification *)
Parameter specification
  : forall (x : T) (y : T),
      mul.with'.overflow x y
      = (match Bin.Signed.compare (convert.into.bin.signed x * convert.into.bin.signed y)%b (convert.into.bin.signed Min) with
        | Comparison.Less    => 1%bit
        | Comparison.Equal   => 0%bit
        | Comparison.Greater =>
            match Bin.Signed.compare (convert.into.bin.signed x * convert.into.bin.signed y)%b (convert.into.bin.signed Max) with
            | Comparison.Less    => 0%bit
            | Comparison.Equal   => 0%bit
            | Comparison.Greater => 1%bit
            end
        end,
        mul x y)%prod.

End multiplication. (* Signed.Width.flag.multiplication *)

End flag. (* Signed.Width.flag *)

Module minimum. (* Signed.Width.minimum *)

(* Signed.Width.minimum.specification *)
Parameter specification
  : convert.into.bin.signed Min = Bin.Signed.Negative half.
(* Signed.Width.minimum.negation *)
Parameter negation
  : negate Min = Min.

End minimum. (* Signed.Width.minimum *)

Module maximum. (* Signed.Width.maximum *)

(* Signed.Width.maximum.specification *)
Parameter specification
  : (convert.into.bin.signed Max + 1 = Bin.Signed.Positive half)%b.
(* Signed.Width.maximum.positivity *)
Parameter positivity
  : (0 < convert.into.bin.signed Max)%b.

End maximum. (* Signed.Width.maximum *)

Module one. (* Signed.Width.one *)

(* Signed.Width.one.specification *)
Parameter specification
  : convert.into.bin.signed One = 1%b.

End one. (* Signed.Width.one *)

Module modulus. (* Signed.Width.modulus *)

(* Signed.Width.modulus.specification *)
Parameter specification
  : (Bin.Signed.Positive modulus = Bin.Signed.Positive half + Bin.Signed.Positive half)%b.
(* Signed.Width.modulus.wrapping *)
Parameter wrapping
  : convert.from.bin.signed (Bin.Signed.Positive modulus) = Zero.

End modulus. (* Signed.Width.modulus *)

Module beyond. (* Signed.Width.beyond *)

(* Signed.Width.beyond.specification *)
Parameter specification
  : (Bin.Signed.Positive beyond = Bin.Signed.Positive modulus + Bin.Signed.Positive half)%b.

End beyond. (* Signed.Width.beyond *)

End Width. (* Signed.Width *)

(* The laws of the bounds, of overflow, of negation, of the successor, of the
 * order and of the comparison, for every width.
 *)
Module Laws (W : Width). (* Signed.Laws *)

Local Notation "x + y" := (W.add x y) (only parsing)
  : principia_signed_scope.
Local Notation "x - y" := (W.sub x y) (only parsing)
  : principia_signed_scope.
Local Notation "x * y" := (W.mul x y) (only parsing)
  : principia_signed_scope.
Local Notation "- x" := (W.negate x)
  (at level 35, right associativity, only parsing)
  : principia_signed_scope.
Local Notation "x < y" := (W.LessThan x y) (only parsing)
  : principia_signed_scope.
Local Notation "x <= y" := (W.LessThanOrEqualTo x y) (only parsing)
  : principia_signed_scope.
#[local] Bind Scope principia_signed_scope with W.T.
Local Open Scope principia_signed_scope.

(* A value is fixed by its [Bin.Signed] reading. *)
(* Signed.Laws.injectivity *)
Lemma injectivity : forall {x : W.T} {y : W.T}, W.convert.into.bin.signed x = W.convert.into.bin.signed y -> x = y.
Proof.
  intros x y e.
  leibniz <- (W.conversion.section &x), <- (W.conversion.section &y), &e in |- *.
  quod idem est.
Qed.

(* The least value is at most the greatest. *)
(* Signed.Laws.ordered *)
Lemma ordered : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed W.Max)%b.
Proof.
  let proof positive := W.maximum.positivity.
  mutatis mutandis in &positive |- *.
  ipso (disjoin _, (Integer.order.strict.transitivity (Integer.order.sign.negativity _) &positive)).
Qed.

(* [- (- x)] is [- (- x) + (- x + x)], and the first two add up to zero. *)
(* Signed.Laws.involution *)
Lemma involution : forall (x : W.T), (- (- x)) = x.
Proof.
  intro x.
  match (W.addition.identity (- (- &x))) with | _ i end.
  leibniz <- &i in |- *.
  match (W.addition.inverse &x) with | l _ end.
  leibniz <- &l in |- *.
  leibniz <- (W.addition.associativity (- (- &x)) (- &x) &x) in |- *.
  match (W.addition.inverse (- &x)) with | cancel _ end.
  leibniz &cancel in |- *.
  match (W.addition.identity &x) with | z _ end.
  ipso &z.
Qed.

(* Both sides have the unsigned reading [(m * n) %. W.modulus]. *)
(* Signed.Laws.multiplicativity *)
Lemma multiplicativity
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      W.convert.from.nat0.fast (m * n)%nat0_fast
      = W.convert.from.nat0.fast m * W.convert.from.nat0.fast n.
Proof.
  intros m n.
  lemma facto
    : W.reinterpret.unsigned (W.convert.from.nat0.fast (m * n)%nat0_fast)
      = W.reinterpret.unsigned (W.convert.from.nat0.fast m * W.convert.from.nat0.fast n).
  {
    leibniz
      (W.reinterpretation.reduction (&m * &n)%nat0_fast),
      (W.reinterpretation.multiplication (W.convert.from.nat0.fast &m) (W.convert.from.nat0.fast &n)),
      (W.reinterpretation.reduction &m),
      (W.reinterpretation.reduction &n)
      in |- *.
    mutatis mutandis in |- *.
    leibniz
      (Nat0.modulo.product.left.absorption
        (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &n %. Nat.Fast.convert.into.nat W.modulus)%n0
        (Nat.Fast.convert.into.nat W.modulus)),
      (Nat0.modulo.product.right.absorption
        (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n)
        (Nat.Fast.convert.into.nat W.modulus))
      in |- *.
    quod idem est.
  }
  ipso (W.reinterpretation.injectivity &facto).
Qed.

Module bound. (* Signed.Laws.bound *)

(* The bounds of [W.conversion.boundedness.positive] and
 * [W.conversion.boundedness.negative], read in [Bin.Signed]'s order.
 *)
(* Signed.Laws.bound.range *)
Theorem range
  : forall (x : W.T), (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x /\ W.convert.into.bin.signed x <= W.convert.into.bin.signed W.Max)%b.
Proof.
  intro x.
  match (W.convert.into.bin.signed &x) with | p | | p end |- e.
  - let proof b := W.conversion.boundedness.negative &x &p &e.
    divide et impera.
    + match &b with | same | smaller end.
      * lemma facto : W.half = p.
        {
          let proof facto := congru (fun (n : Nat0.Fast) .
            match n with
            | Nat0.Fast.Zero       => &p
            | Nat0.Fast.Positive q => q
            end), &same.
          ipso facto.
        }
        leibniz &facto in |- *.
        ipso (disjoin (refl (Bin.Signed.Negative &p)), _).
      * lemma facto : (Bin.Signed.Negative W.half < Bin.Signed.Negative p)%b.
        {
          mutatis mutandis in &smaller |- *.
          let proof lifted := modus aequans (Integer.order.embedding.preservation _ _), &smaller.
          ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &lifted).
        }
        ipso (disjoin _, &facto).
    + let proof positive := W.maximum.positivity.
      mutatis mutandis in &positive |- *.
      ipso (disjoin _,
            (Integer.order.strict.transitivity (Integer.order.sign.negativity _) &positive)).
  - divide et impera.
    + mutatis mutandis in |- *.
      ipso (disjoin _, (Integer.order.sign.negativity _)).
    + ipso (disjoin _, W.maximum.positivity).
  - let proof b := W.conversion.boundedness.positive &x &p &e.
    divide et impera.
    + mutatis mutandis in |- *.
      ipso (disjoin _,
            (Integer.order.strict.transitivity
              (Integer.order.sign.negativity _) (Integer.order.sign.positivity _))).
    + lemma facto : (Bin.Signed.Positive p < W.convert.into.bin.signed W.Max + 1)%b.
      {
        leibniz W.maximum.specification in |- *.
        mutatis mutandis in &b |- *.
        ipso (modus aequans (Integer.order.embedding.preservation _ _), &b).
      }
      mutatis mutandis in &facto |- *.
      ipso (modus aequans (Integer.order.discreteness _ _), &facto).
Qed.

(* Signed.Laws.bound.lower *)
Theorem lower : forall (x : W.T), W.Min <= x.
Proof.
  intro x.
  match (bound.range &x) with | low _ end.
  match &low with | same | smaller end.
  - lemma facto : W.convert.into.bin.signed W.Min = W.convert.into.bin.signed x.
    {
      leibniz W.minimum.specification in |- *.
      ipso &same.
    }
    ipso (modus aequans (W.order.specification W.Min &x), (disjoin (injectivity &facto), _)).
  - lemma facto : W.Min < x.
    {
      leibniz <- W.minimum.specification in &smaller.
      ipso (modus aequans (W.order.strict.specification W.Min &x), &smaller).
    }
    ipso (modus aequans (W.order.specification W.Min &x), (disjoin _, &facto)).
Qed.

(* Signed.Laws.bound.upper *)
Theorem upper : forall (x : W.T), x <= W.Max.
Proof.
  intro x.
  match (bound.range &x) with | _ high end.
  match &high with | same | smaller end.
  - ipso (modus aequans (W.order.specification &x W.Max), (disjoin (injectivity &same), _)).
  - let proof facto := modus aequans (W.order.specification &x W.Max),
      (disjoin _, (modus aequans (W.order.strict.specification &x W.Max), &smaller)).
    ipso facto.
Qed.

End bound. (* Signed.Laws.bound *)

Module sign. (* Signed.Laws.sign *)

(* A clear sign bit leaves the reading the unsigned value itself. *)
(* Signed.Laws.sign.clear *)
Theorem clear : forall (x : W.T), W.bit.sign x = 0%bit -> (0 <= W.convert.into.bin.signed x)%b.
Proof.
  intros x s.
  leibniz (W.conversion.forward.specification &x), &s in |- *.
  lemma scaled : (Nat0.Fast.Positive W.modulus * Bit.convert.into.nat0.fast 0 = 0)%nat0_fast.
  {
    quod idem est.
  }
  leibniz &scaled in |- *.
  lemma facto
    : Bin.Signed.sub.nat0.fast (W.reinterpret.unsigned x) 0%nat0_fast
      = Bin.Signed.convert.from.nat0.fast (W.reinterpret.unsigned x).
  {
    match (W.reinterpret.unsigned &x) with | | p end; quod idem est.
  }
  leibniz &facto in |- *.
  mutatis mutandis in |- *.
  ipso (Integer.order.embedding.nonnegativity _).
Qed.

(* A set sign bit takes the modulus from an unsigned value below it. *)
(* Signed.Laws.sign.set *)
Theorem set : forall (x : W.T), W.bit.sign x = 1%bit -> (W.convert.into.bin.signed x < 0)%b.
Proof.
  intros x s.
  leibniz (W.conversion.forward.specification &x), &s in |- *.
  lemma whole
    : (Nat0.Fast.Positive W.modulus * Bit.convert.into.nat0.fast 1
      = Nat0.Fast.Positive W.modulus)%nat0_fast.
  {
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive W.modulus)) with | _ r end.
    ipso &r.
  }
  leibniz &whole in |- *.
  lemma split
    : forall (a : Nat0.Fast) (b : Nat0.Fast),
        Bin.Signed.sub.nat0.fast a b
        = (Bin.Signed.convert.from.nat0.fast a + Bin.Signed.negate (Bin.Signed.convert.from.nat0.fast b))%b.
  {
    intros a b.
    match &a with | | p end; match &b with | | q end;
      quod idem est.
  }
  leibniz (&split (W.reinterpret.unsigned &x) (Nat0.Fast.Positive W.modulus)) in |- *.
  let proof bound := W.reinterpretation.boundedness &x.
  mutatis mutandis in &bound |- *.
  let proof lifted := modus aequans (Integer.order.embedding.preservation _ _), &bound.
  let proof shifted :=
    Integer.order.subtraction.left.monotonicity
      (Integer.convert.from.nat0 (Nat0.Positive (Nat.Fast.convert.into.nat W.modulus))) _ _ &lifted.
  (* Stated for every [n], so that no step compares two closed numbers of the
   * size of the modulus.
   *)
  lemma vanishing : forall (n : Integer), (n - n)%z = Integer.Zero.
  {
    intro n.
    simpl Integer.sub in |- *.
    ipso (Integer.addition.right.inverse &n).
  }
  leibniz
    (&vanishing (Integer.convert.from.nat0 (Nat0.Positive (Nat.Fast.convert.into.nat W.modulus))))
    in &shifted.
  ipso &shifted.
Qed.

End sign. (* Signed.Laws.sign *)

Module wrapping. (* Signed.Laws.wrapping *)

(* [Bin.Signed.add] is the difference of the summed positive parts and the
 * summed negative parts, and [convert.from.bin.signed] carries a difference and
 * a sum over; what is left is regrouping the four parts.
 *)
(* Signed.Laws.wrapping.additivity *)
Theorem additivity
  : forall (a : Bin.Signed) (b : Bin.Signed), W.convert.from.bin.signed (a + b)%b = W.convert.from.bin.signed a + W.convert.from.bin.signed b.
Proof.
  intros a b.
  lemma inverted : forall (c : W.T) (d : W.T), (- (c + d)) = - c + - d.
  {
    intros c d.
    lemma undone : (c + d) + (- c + - d) = W.Zero.
    {
      leibniz
        (W.addition.commutativity (- &c) (- &d)),
        (W.addition.associativity &c &d (- &d + - &c)),
        <- (W.addition.associativity &d (- &d) (- &c))
        in |- *.
      match (W.addition.inverse &d) with | _ right_d end.
      match (W.addition.identity (- &c)) with | left_c _ end.
      match (W.addition.inverse &c) with | _ right_c end.
      leibniz &right_d, &left_c, &right_c in |- *.
      quod idem est.
    }
    match (W.addition.identity (- (&c + &d))) with | _ plus_zero end.
    leibniz <- &plus_zero, <- &undone in |- *.
    leibniz <- (W.addition.associativity (- (&c + &d)) (&c + &d) (- &c + - &d)) in |- *.
    match (W.addition.inverse (&c + &d)) with | left_inverse _ end.
    match (W.addition.identity (- &c + - &d)) with | left_identity _ end.
    leibniz &left_inverse, &left_identity in |- *.
    quod idem est.
  }
  simpl Bin.Signed.add in |- *.
  leibniz
    (W.conversion.difference
      (Bin.Signed.ramp &a + Bin.Signed.ramp &b)%nat0_fast
      (Bin.Signed.ramp (Bin.Signed.negate &a) + Bin.Signed.ramp (Bin.Signed.negate &b))%nat0_fast),
    (W.reinterpretation.reduction.additivity (Bin.Signed.ramp &a) (Bin.Signed.ramp &b)),
    (W.reinterpretation.reduction.additivity (Bin.Signed.ramp (Bin.Signed.negate &a)) (Bin.Signed.ramp (Bin.Signed.negate &b)))
    in |- *.
  leibniz
    (&inverted
      (W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate &a)))
      (W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate &b))))
    in |- *.
  leibniz
    (W.conversion.backward.specification &a),
    (W.conversion.backward.specification &b)
    in |- *.
  let pa := W.convert.from.nat0.fast (Bin.Signed.ramp &a) in |- *.
  let pb := W.convert.from.nat0.fast (Bin.Signed.ramp &b) in |- *.
  let na := (- W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate &a))) in |- *.
  let nb := (- W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate &b))) in |- *.
  leibniz
    (W.addition.associativity &pa &pb (&na + &nb)),
    <- (W.addition.associativity &pb &na &nb),
    (W.addition.commutativity &pb &na),
    (W.addition.associativity &na &pb &nb),
    <- (W.addition.associativity &pa &na (&pb + &nb))
    in |- *.
  quod idem est.
Qed.

(* [convert.from.bin.signed a] plus [convert.from.bin.signed (- a)] is
 * [convert.from.bin.signed 0], so the second is the inverse of the first.
 *)
(* Signed.Laws.wrapping.negation *)
Theorem negation : forall (a : Bin.Signed), W.convert.from.bin.signed (Bin.Signed.negate a) = - W.convert.from.bin.signed a.
Proof.
  intro a.
  lemma zero : W.convert.from.bin.signed a + W.convert.from.bin.signed (Bin.Signed.negate a) = W.Zero.
  {
    match (Bin.Signed.addition.inverse &a) with | _ cancel end.
    leibniz
      <- (wrapping.additivity &a (Bin.Signed.negate &a)),
      &cancel,
      (W.conversion.backward.specification 0%b)
      in |- *.
    lemma origin : W.convert.from.nat0.fast (Bin.Signed.ramp 0%b) = W.Zero.
    {
      ipso W.reinterpretation.reduction.zero.
    }
    lemma negated_origin : W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate 0%b)) = W.Zero.
    {
      ipso W.reinterpretation.reduction.zero.
    }
    leibniz &origin, &negated_origin in |- *.
    match (W.addition.inverse W.Zero) with | _ right_inverse end.
    ipso &right_inverse.
  }
  match (W.addition.identity (W.convert.from.bin.signed (Bin.Signed.negate &a))) with | left_identity _ end.
  match (W.addition.inverse (W.convert.from.bin.signed &a)) with | left_inverse _ end.
  leibniz <- &left_identity, <- &left_inverse in |- *.
  leibniz
    (W.addition.associativity (- W.convert.from.bin.signed &a) (W.convert.from.bin.signed &a) (W.convert.from.bin.signed (Bin.Signed.negate &a))),
    &zero
    in |- *.
  match (W.addition.identity (- W.convert.from.bin.signed &a)) with | _ right_identity end.
  ipso &right_identity.
Qed.

(* Signed.Laws.wrapping.summation *)
Theorem summation
  : forall (x : W.T) (y : W.T), x + y = W.convert.from.bin.signed (W.convert.into.bin.signed x + W.convert.into.bin.signed y)%b.
Proof.
  intros x y.
  leibniz
    (wrapping.additivity (W.convert.into.bin.signed &x) (W.convert.into.bin.signed &y)),
    (W.conversion.section &x),
    (W.conversion.section &y)
    in |- *.
  quod idem est.
Qed.

(* Signed.Laws.wrapping.difference *)
Theorem difference
  : forall (x : W.T) (y : W.T), x - y = W.convert.from.bin.signed (W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
Proof.
  intros x y.
  leibniz (W.subtraction.specification &x &y) in |- *.
  simpl Bin.Signed.sub in |- *.
  leibniz
    (wrapping.additivity (W.convert.into.bin.signed &x) (Bin.Signed.negate (W.convert.into.bin.signed &y))),
    (wrapping.negation (W.convert.into.bin.signed &y)),
    (W.conversion.section &x),
    (W.conversion.section &y)
    in |- *.
  quod idem est.
Qed.

(* By the signs of [a] and [b]: [W.convert.from.bin.signed] of a positive [p] is
 * [W.convert.from.nat0.fast p] and of a negative one its negation, [W.mul] takes
 * the signs out as [Bin.Signed.mul] does, and [W.convert.from.nat0.fast] is
 * multiplicative.
 *)
(* Signed.Laws.wrapping.multiplicativity *)
Theorem multiplicativity
  : forall (a : Bin.Signed) (b : Bin.Signed), W.convert.from.bin.signed (a * b)%b = W.convert.from.bin.signed a * W.convert.from.bin.signed b.
Proof.
  intros a b.
  lemma negated : - W.Zero = W.Zero.
  {
    match (W.addition.identity (- W.Zero)) with | left_identity _ end.
    match (W.addition.inverse W.Zero) with | _ right_inverse end.
    leibniz <- &left_identity in |- *.
    ipso &right_inverse.
  }
  lemma positive
    : forall (p : Nat.Fast),
        W.convert.from.bin.signed (Bin.Signed.Positive p) = W.convert.from.nat0.fast (Nat0.Fast.Positive p).
  {
    intro p.
    leibniz (W.conversion.backward.specification (Bin.Signed.Positive &p)) in |- *.
    lemma vanishing : W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate (Bin.Signed.Positive &p))) = W.Zero.
    {
      ipso W.reinterpretation.reduction.zero.
    }
    leibniz &vanishing, &negated in |- *.
    match (W.addition.identity (W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.Positive &p)))) with | _ i end.
    leibniz &i in |- *.
    quod idem est.
  }
  lemma negative
    : forall (p : Nat.Fast),
        W.convert.from.bin.signed (Bin.Signed.Negative p) = - W.convert.from.nat0.fast (Nat0.Fast.Positive p).
  {
    intro p.
    leibniz (W.conversion.backward.specification (Bin.Signed.Negative &p)) in |- *.
    lemma vanishing : W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.Negative &p)) = W.Zero.
    {
      ipso W.reinterpretation.reduction.zero.
    }
    leibniz &vanishing in |- *.
    match (W.addition.identity (- W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate (Bin.Signed.Negative &p)))))
      with | i _ end.
    leibniz &i in |- *.
    quod idem est.
  }
  lemma zero : W.convert.from.bin.signed 0%b = W.Zero.
  {
    leibniz (W.conversion.backward.specification 0%b) in |- *.
    lemma vanishing : W.convert.from.nat0.fast (Bin.Signed.ramp 0%b) = W.Zero.
    {
      ipso W.reinterpretation.reduction.zero.
    }
    lemma vanished : W.convert.from.nat0.fast (Bin.Signed.ramp (Bin.Signed.negate 0%b)) = W.Zero.
    {
      ipso W.reinterpretation.reduction.zero.
    }
    leibniz &vanishing, &vanished, &negated in |- *.
    match (W.addition.identity W.Zero) with | i _ end.
    ipso &i.
  }
  lemma product
    : forall (p : Nat.Fast) (q : Nat.Fast),
        W.convert.from.nat0.fast (Nat0.Fast.Positive (p * q)%nat_fast)
        = W.convert.from.nat0.fast (Nat0.Fast.Positive p)
          * W.convert.from.nat0.fast (Nat0.Fast.Positive q).
  {
    intros p q.
    ipso (multiplicativity (Nat0.Fast.Positive &p) (Nat0.Fast.Positive &q)).
  }
  match &a with | p | | p end.
  - match &b with | q | | q end.
    + let proof e
        : W.convert.from.bin.signed (Bin.Signed.Negative &p * Bin.Signed.Negative &q)%b
          = W.convert.from.nat0.fast (Nat0.Fast.Positive (&p * &q)%nat_fast)
        := &positive (&p * &q)%nat_fast.
      leibniz
        &e,
        (&negative &p),
        (&negative &q),
        (W.multiplication.left.negation
          (W.convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (- W.convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (W.multiplication.right.negation
          (W.convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (W.convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (involution
          (W.convert.from.nat0.fast (Nat0.Fast.Positive &p)
            * W.convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (&product &p &q)
        in |- *.
      quod idem est.
    + let proof e : W.convert.from.bin.signed (Bin.Signed.Negative &p * 0)%b = W.Zero := &zero.
      match (W.multiplication.annihilation (- W.convert.from.nat0.fast (Nat0.Fast.Positive &p)))
        with | _ r end.
      leibniz &e, (&negative &p), &zero, &r in |- *.
      quod idem est.
    + let proof e
        : W.convert.from.bin.signed (Bin.Signed.Negative &p * Bin.Signed.Positive &q)%b
          = - W.convert.from.nat0.fast (Nat0.Fast.Positive (&p * &q)%nat_fast)
        := &negative (&p * &q)%nat_fast.
      leibniz
        &e,
        (&negative &p),
        (&positive &q),
        (W.multiplication.left.negation
          (W.convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (W.convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (&product &p &q)
        in |- *.
      quod idem est.
  - let proof e : W.convert.from.bin.signed (0 * &b)%b = W.Zero := &zero.
    match (W.multiplication.annihilation (W.convert.from.bin.signed &b)) with | l _ end.
    leibniz &e, &zero, &l in |- *.
    quod idem est.
  - match &b with | q | | q end.
    + let proof e
        : W.convert.from.bin.signed (Bin.Signed.Positive &p * Bin.Signed.Negative &q)%b
          = - W.convert.from.nat0.fast (Nat0.Fast.Positive (&p * &q)%nat_fast)
        := &negative (&p * &q)%nat_fast.
      leibniz
        &e,
        (&positive &p),
        (&negative &q),
        (W.multiplication.right.negation
          (W.convert.from.nat0.fast (Nat0.Fast.Positive &p))
          (W.convert.from.nat0.fast (Nat0.Fast.Positive &q))),
        (&product &p &q)
        in |- *.
      quod idem est.
    + let proof e : W.convert.from.bin.signed (Bin.Signed.Positive &p * 0)%b = W.Zero := &zero.
      match (W.multiplication.annihilation (W.convert.from.nat0.fast (Nat0.Fast.Positive &p)))
        with | _ r end.
      leibniz &e, (&positive &p), &zero, &r in |- *.
      quod idem est.
    + let proof e
        : W.convert.from.bin.signed (Bin.Signed.Positive &p * Bin.Signed.Positive &q)%b
          = W.convert.from.nat0.fast (Nat0.Fast.Positive (&p * &q)%nat_fast)
        := &positive (&p * &q)%nat_fast.
      leibniz &e, (&positive &p), (&positive &q), (&product &p &q) in |- *.
      quod idem est.
Qed.

(* [W.conversion.retraction.nonnegative] and [W.conversion.retraction.negative]
 * together, their bounds read in [Bin.Signed]'s order.
 *)
(* Signed.Laws.wrapping.retraction *)
Theorem retraction
  : forall (z : Bin.Signed),
      (Bin.Signed.Negative W.half <= z /\ z <= W.convert.into.bin.signed W.Max)%b -> W.convert.into.bin.signed (W.convert.from.bin.signed z) = z.
Proof.
  intros z h.
  match &h with | low high end.
  match &z with | p | | p end.
  - lemma b : (Nat0.Fast.Positive p <= Nat0.Fast.Positive W.half)%nat0_fast.
    {
      match &low with | same | smaller end.
      + lemma facto : W.half = p.
        {
          let proof facto := congru (fun (v : Bin.Signed) .
            match v with
            | Bin.Signed.Negative q => q
            | Bin.Signed.Zero       => &p
            | Bin.Signed.Positive q => q
            end), &same.
          ipso facto.
        }
        leibniz &facto in |- *.
        ipso (disjoin (refl (Nat0.Fast.Positive &p)), _).
      + mutatis mutandis in &smaller |- *.
        let proof reversed := modus aequans (Integer.order.negation.strict.reversal _ _), &smaller.
        ipso (disjoin _,
                (modus aequans
                  (Integer.order.embedding.preservation
                    (Nat0.Positive (Nat.Fast.convert.into.nat &p))
                    (Nat0.Positive (Nat.Fast.convert.into.nat W.half))),
                  &reversed)).
    }
    ipso (W.conversion.retraction.negative &p &b).
  - lemma small : (0 < Nat0.Fast.Positive W.half)%nat0_fast.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists W.half.
      quod idem est.
    }
    ipso (W.conversion.retraction.nonnegative 0%nat0_fast &small).
  - lemma small : (Nat0.Fast.Positive p < Nat0.Fast.Positive W.half)%nat0_fast.
    {
      lemma lifted : (Bin.Signed.Positive p < Bin.Signed.Positive W.half)%b.
      {
        leibniz <- W.maximum.specification in |- *.
        mutatis mutandis in &high |- *.
        ipso (modus aequans (Integer.order.discreteness _ _), &high).
      }
      mutatis mutandis in &lifted |- *.
      let proof facto := modus aequans
        (Integer.order.embedding.preservation
          (Nat0.Positive (Nat.Fast.convert.into.nat &p))
          (Nat0.Positive (Nat.Fast.convert.into.nat W.half))),
        &lifted.
      ipso facto.
    }
    ipso (W.conversion.retraction.nonnegative (Nat0.Fast.Positive &p) &small).
Qed.

(* [convert.from.bin.signed] of the modulus is [Zero], so shifting by the
 * modulus changes nothing that [convert.from.bin.signed] gives, and moves a
 * value just past either end back into range.
 *)
(* Signed.Laws.wrapping.upper *)
Theorem upper
  : forall (s : Bin.Signed),
      (W.convert.into.bin.signed W.Max < s /\ s < Bin.Signed.Positive W.beyond)%b
      -> W.convert.into.bin.signed (W.convert.from.bin.signed s) = (s - Bin.Signed.Positive W.modulus)%b.
Proof.
  intros s h.
  match &h with | above below end.
  lemma shifted : W.convert.from.bin.signed s = W.convert.from.bin.signed (s - Bin.Signed.Positive W.modulus)%b.
  {
    simpl Bin.Signed.sub in |- *.
    leibniz
      (wrapping.additivity &s (Bin.Signed.negate (Bin.Signed.Positive W.modulus))),
      (wrapping.negation (Bin.Signed.Positive W.modulus)),
      W.modulus.wrapping
      in |- *.
    lemma negated : - W.Zero = W.Zero.
    {
      match (W.addition.identity (- W.Zero)) with | left_identity _ end.
      match (W.addition.inverse W.Zero) with | _ right_inverse end.
      leibniz <- &left_identity in |- *.
      ipso &right_inverse.
    }
    leibniz &negated in |- *.
    match (W.addition.identity (W.convert.from.bin.signed &s)) with | _ right_identity end.
    ipso &right_identity.
  }
  (* [half - (half + half)] regrouped. *)
  lemma folded : (Bin.Signed.Positive W.half - Bin.Signed.Positive W.modulus = Bin.Signed.Negative W.half)%b.
  {
    leibniz W.modulus.specification in |- *.
    mutatis mutandis in |- *.
    let h := Integer.Positive (Nat.Fast.convert.into.nat W.half) in |- *.
    leibniz
      (Integer.subtraction.specification &h (&h + &h)%z),
      (Integer.negation.additivity &h &h),
      <- (Integer.addition.associativity &h (Integer.negate &h) (Integer.negate &h)),
      (Integer.addition.right.inverse &h),
      (Integer.addition.left.identity (Integer.negate &h))
      in |- *.
    quod idem est.
  }
  lemma low : (Bin.Signed.Negative W.half <= s - Bin.Signed.Positive W.modulus)%b.
  {
    lemma least : (W.convert.into.bin.signed W.Max + 1 <= s)%b.
    {
      mutatis mutandis in &above |- *.
      ipso (modus aequans (Integer.order.incrementation.specification _ _), &above).
    }
    leibniz W.maximum.specification in &least.
    match &least with | same | smaller end.
    + leibniz <- &same, &folded in |- *.
      ipso (disjoin (refl (Bin.Signed.Negative W.half)), _).
    + lemma lowered
        : (Bin.Signed.Positive W.half - Bin.Signed.Positive W.modulus
          < s - Bin.Signed.Positive W.modulus)%b.
      {
        mutatis mutandis in &smaller |- *.
        ipso (Integer.order.subtraction.left.monotonicity _ _ _ &smaller).
      }
      leibniz &folded in &lowered.
      ipso (disjoin _, &lowered).
  }
  (* [(modulus + half) - modulus] is [half]. *)
  lemma restored : (Bin.Signed.Positive W.beyond - Bin.Signed.Positive W.modulus = Bin.Signed.Positive W.half)%b.
  {
    leibniz
      W.beyond.specification,
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive W.modulus) (Bin.Signed.Positive W.half))
      in |- *.
    mutatis mutandis in |- *.
    ipso (Integer.subtraction.inversion.addition _ _).
  }
  lemma high : (s - Bin.Signed.Positive W.modulus <= W.convert.into.bin.signed W.Max)%b.
  {
    lemma lowered
      : (s - Bin.Signed.Positive W.modulus
        < Bin.Signed.Positive W.beyond - Bin.Signed.Positive W.modulus)%b.
    {
      mutatis mutandis in &below |- *.
      ipso (Integer.order.subtraction.left.monotonicity _ _ _ &below).
    }
    leibniz &restored, <- W.maximum.specification in &lowered.
    mutatis mutandis in &lowered |- *.
    ipso (modus aequans (Integer.order.discreteness _ _), &lowered).
  }
  leibniz &shifted in |- *.
  ipso (wrapping.retraction (&s - Bin.Signed.Positive W.modulus)%b (conjoin &low, &high)).
Qed.

(* Signed.Laws.wrapping.lower *)
Theorem lower
  : forall (s : Bin.Signed),
      (s < Bin.Signed.Negative W.half /\ Bin.Signed.Negative W.beyond < s)%b
      -> W.convert.into.bin.signed (W.convert.from.bin.signed s) = (s + Bin.Signed.Positive W.modulus)%b.
Proof.
  intros s h.
  match &h with | below above end.
  lemma shifted : W.convert.from.bin.signed s = W.convert.from.bin.signed (s + Bin.Signed.Positive W.modulus)%b.
  {
    leibniz (wrapping.additivity &s (Bin.Signed.Positive W.modulus)), W.modulus.wrapping in |- *.
    match (W.addition.identity (W.convert.from.bin.signed &s)) with | _ right_identity end.
    ipso &right_identity.
  }
  (* [- (modulus + half) + modulus] regrouped. *)
  lemma folded
    : (Bin.Signed.negate (Bin.Signed.Positive W.beyond) + Bin.Signed.Positive W.modulus = Bin.Signed.Negative W.half)%b.
  {
    leibniz W.beyond.specification in |- *.
    mutatis mutandis in |- *.
    let m := Integer.Positive (Nat.Fast.convert.into.nat W.modulus) in |- *.
    let h := Integer.Positive (Nat.Fast.convert.into.nat W.half) in |- *.
    leibniz
      (Integer.negation.additivity &m &h),
      (Integer.addition.commutativity (Integer.negate &m) (Integer.negate &h)),
      (Integer.addition.associativity (Integer.negate &h) (Integer.negate &m) &m),
      (Integer.addition.left.inverse &m),
      (Integer.addition.right.identity (Integer.negate &h))
      in |- *.
    quod idem est.
  }
  lemma low : (Bin.Signed.Negative W.half <= s + Bin.Signed.Positive W.modulus)%b.
  {
    lemma raised
      : (Bin.Signed.Positive W.modulus + Bin.Signed.negate (Bin.Signed.Positive W.beyond)
        < Bin.Signed.Positive W.modulus + s)%b.
    {
      mutatis mutandis in &above |- *.
      ipso (Integer.addition.order.strict.monotonicity _ _ _ &above).
    }
    leibniz
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive W.modulus) (Bin.Signed.negate (Bin.Signed.Positive W.beyond))),
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive W.modulus) &s),
      &folded
      in &raised.
    ipso (disjoin _, &raised).
  }
  (* [- half + (half + half)] regrouped. *)
  lemma unfolded
    : (Bin.Signed.negate (Bin.Signed.Positive W.half) + Bin.Signed.Positive W.modulus = Bin.Signed.Positive W.half)%b.
  {
    match (Bin.Signed.addition.inverse (Bin.Signed.Positive W.half)) with | cancel _ end.
    match (Bin.Signed.addition.identity (Bin.Signed.Positive W.half)) with | vanishing _ end.
    leibniz
      W.modulus.specification,
      <- (Bin.Signed.addition.associativity (Bin.Signed.negate (Bin.Signed.Positive W.half)) (Bin.Signed.Positive W.half)
            (Bin.Signed.Positive W.half)),
      &cancel,
      &vanishing
      in |- *.
    quod idem est.
  }
  lemma high : (s + Bin.Signed.Positive W.modulus <= W.convert.into.bin.signed W.Max)%b.
  {
    lemma raised
      : (Bin.Signed.Positive W.modulus + s
        < Bin.Signed.Positive W.modulus + Bin.Signed.negate (Bin.Signed.Positive W.half))%b.
    {
      mutatis mutandis in &below |- *.
      ipso (Integer.addition.order.strict.monotonicity _ _ _ &below).
    }
    leibniz
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive W.modulus) &s),
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive W.modulus) (Bin.Signed.negate (Bin.Signed.Positive W.half))),
      &unfolded,
      <- W.maximum.specification
      in &raised.
    mutatis mutandis in &raised |- *.
    ipso (modus aequans (Integer.order.discreteness _ _), &raised).
  }
  leibniz &shifted in |- *.
  ipso (wrapping.retraction (&s + Bin.Signed.Positive W.modulus)%b (conjoin &low, &high)).
Qed.

End wrapping. (* Signed.Laws.wrapping *)

Module overflow. (* Signed.Laws.overflow *)

Module addition. (* Signed.Laws.overflow.addition *)

(* Clear flag: the sum is [W.convert.into.bin.signed (W.add x y)], which is in
 * range. Sum in range: [W.add x y] is [W.convert.from.bin.signed] of the
 * [Bin.Signed] sum, so its reading is that sum; a set flag would mean two
 * operands of one sign and a result of the other, which that equation rules
 * out.
 *)
(* Signed.Laws.overflow.addition.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.add.with'.overflow x y))%prod = 0%bit
      <-> (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x + W.convert.into.bin.signed y
          /\ W.convert.into.bin.signed x + W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
Proof.
  intros x y.
  divide et impera.
  - intro f.
    leibniz <- (W.conversion.addition &x &y &f) in |- *.
    ipso (bound.range (&x + &y)).
  - intro r.
    lemma same : W.convert.into.bin.signed (x + y) = (W.convert.into.bin.signed x + W.convert.into.bin.signed y)%b.
    {
      leibniz (wrapping.summation &x &y) in |- *.
      ipso (wrapping.retraction (W.convert.into.bin.signed &x + W.convert.into.bin.signed &y)%b &r).
    }
    match ((pi_1 (W.add.with'.overflow &x &y))%prod) with | Zero | One end |- f.
    + quod idem est.
    + leibniz (W.flag.addition.specification &x &y) in &f.
      match (W.bit.sign &x) with | Zero | One end |- sx;
        match (W.bit.sign &y) with | Zero | One end |- sy;
        match (W.bit.sign (&x + &y)) with | Zero | One end |- sxy.
      * ex &f quodlibet.
      * (* Two operands of sign 0 and a negative sum. *)
        let proof cx := sign.clear &x &sx.
        let proof cy := sign.clear &y &sy.
        let proof negative := sign.set (&x + &y) &sxy.
        leibniz &same in &negative.
        mutatis mutandis in &cx, &cy, &negative.
        let proof nonnegative := Integer.addition.order.accumulation _ _ _ _ &cx &cy.
        ex (Integer.order.strict.irreflexivity Integer.Zero
              (Closure.Reflexive.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * (* Two negative operands and a sum of sign 0. *)
        let proof nx := sign.set &x &sx.
        let proof ny := sign.set &y &sy.
        let proof nonnegative := sign.clear (&x + &y) &sxy.
        leibniz &same in &nonnegative.
        mutatis mutandis in &nx, &ny, &nonnegative.
        let proof negative :=
          Integer.addition.order.mixed.monotonicity _ _ Integer.Zero Integer.Zero
            (Closure.Reflexive.inclusion _ Integer.Zero &nx) &ny.
        ex (Integer.order.strict.irreflexivity Integer.Zero
              (Closure.Reflexive.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
Qed.

(* A set flag puts the [Bin.Signed] sum out of range, and the sum of two
 * readings lies between twice the least and twice the greatest, so it is past
 * one end by less than the modulus and [wrapping.upper] or [wrapping.lower]
 * brings it back.
 *)
(* Signed.Laws.overflow.addition.wrapping *)
Theorem wrapping
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.add.with'.overflow x y))%prod = 1%bit
      -> W.convert.into.bin.signed (x + y) = (W.convert.into.bin.signed x + W.convert.into.bin.signed y - Bin.Signed.Positive W.modulus)%b
        \/ W.convert.into.bin.signed (x + y) = (W.convert.into.bin.signed x + W.convert.into.bin.signed y + Bin.Signed.Positive W.modulus)%b.
Proof.
  intros x y f.
  lemma outside
    : ~ ((Bin.Signed.Negative W.half <= W.convert.into.bin.signed x + W.convert.into.bin.signed y
          /\ W.convert.into.bin.signed x + W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b).
  {
    simpl (~ _) in |- *.
    intro r.
    let proof c := modus aequans (overflow.addition.specification &x &y), &r.
    leibniz &f in &c.
    ex &c quodlibet.
  }
  match (bound.range &x) with | low_x high_x end.
  match (bound.range &y) with | low_y high_y end.
  lemma top
    : (W.convert.into.bin.signed x + W.convert.into.bin.signed y
      <= W.convert.into.bin.signed W.Max + W.convert.into.bin.signed W.Max)%b.
  {
    mutatis mutandis in &high_x, &high_y |- *.
    ipso (Integer.addition.order.accumulation _ _ _ _ &high_x &high_y).
  }
  lemma bottom
    : (Bin.Signed.Negative W.half + Bin.Signed.Negative W.half
      <= W.convert.into.bin.signed x + W.convert.into.bin.signed y)%b.
  {
    mutatis mutandis in &low_x, &low_y |- *.
    ipso (Integer.addition.order.accumulation _ _ _ _ &low_x &low_y).
  }
  leibniz (wrapping.summation &x &y) in |- *.
  (* [convert.into.bin.signed Max] is below [half], so twice it is below
   * [modulus], which is below [beyond].
   *)
  lemma max_below
    : (W.convert.into.bin.signed W.Max < W.convert.into.bin.signed W.Max + 1)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.order.incrementation.extensivity _).
  }
  leibniz W.maximum.specification in &max_below.
  lemma max_at_most : (W.convert.into.bin.signed W.Max <= Bin.Signed.Positive W.half)%b.
  {
    ipso (disjoin _, &max_below).
  }
  lemma modulus_below : (Bin.Signed.Positive W.modulus < Bin.Signed.Positive W.beyond)%b.
  {
    simpl Bin.Signed.LessThan in |- *.
    exists W.half.
    ipso W.beyond.specification.
  }
  lemma sum_below : (W.convert.into.bin.signed W.Max + W.convert.into.bin.signed W.Max < Bin.Signed.Positive W.beyond)%b.
  {
    lemma doubled
      : (W.convert.into.bin.signed W.Max + W.convert.into.bin.signed W.Max
        < Bin.Signed.Positive W.half + Bin.Signed.Positive W.half)%b.
    {
      mutatis mutandis in &max_at_most, &max_below |- *.
      ipso (Integer.addition.order.mixed.monotonicity _ _ _ _ &max_at_most &max_below).
    }
    leibniz <- W.modulus.specification in &doubled.
    ipso (Bin.Signed.order.strict.transitivity &doubled &modulus_below).
  }
  lemma sum_above : (Bin.Signed.Negative W.beyond < Bin.Signed.Negative W.half + Bin.Signed.Negative W.half)%b.
  {
    let proof spec := W.modulus.specification.
    mutatis mutandis in &spec, &modulus_below |- *.
    let proof reversed :=
      modus aequans (Integer.order.negation.strict.reversal _ _), &modulus_below.
    leibniz
      &spec,
      (Integer.negation.additivity
        (Integer.Positive (Nat.Fast.convert.into.nat W.half))
        (Integer.Positive (Nat.Fast.convert.into.nat W.half)))
      in &reversed.
    ipso &reversed.
  }
  match (Ordered.order.strict.trichotomy (W.convert.into.bin.signed W.Max) (W.convert.into.bin.signed &x + W.convert.into.bin.signed &y)%b)
    with | above | rest end.
  - let proof below := Closure.Reflexive.left.absorption &top &sum_below.
    ipso (disjoin (wrapping.upper (W.convert.into.bin.signed &x + W.convert.into.bin.signed &y)%b (conjoin &above, &below)), _).
  - match &rest with | same | under end.
    + lemma inside
        : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x + W.convert.into.bin.signed y
          /\ W.convert.into.bin.signed x + W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
      {
        leibniz <- &same in |- *.
        ipso (conjoin ordered, (disjoin (refl (W.convert.into.bin.signed W.Max)), _)).
      }
      ex (&outside &inside) quodlibet.
    + match (Ordered.order.strict.trichotomy (W.convert.into.bin.signed &x + W.convert.into.bin.signed &y)%b (Bin.Signed.Negative W.half))
        with | beneath | remainder end.
      * let proof above := Closure.Reflexive.right.absorption &sum_above &bottom.
        ipso (disjoin _, (wrapping.lower (W.convert.into.bin.signed &x + W.convert.into.bin.signed &y)%b (conjoin &beneath, &above))).
      * lemma inside
          : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x + W.convert.into.bin.signed y
            /\ W.convert.into.bin.signed x + W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
        {
          lemma low : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x + W.convert.into.bin.signed y)%b.
          {
            match &remainder with | same | over end.
            - leibniz &same in |- *.
              ipso (disjoin (refl (Bin.Signed.Negative W.half)), _).
            - ipso (disjoin _, &over).
          }
          ipso (conjoin &low, (disjoin _, &under)).
        }
        ex (&outside &inside) quodlibet.
Qed.

(* Two clear flags make both sums exact, and [Bin.Signed]'s addition keeps the
 * order.
 *)
(* Signed.Laws.overflow.addition.monotonicity *)
Theorem monotonicity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (pi_1 (W.add.with'.overflow x y))%prod = 0%bit
      -> (pi_1 (W.add.with'.overflow x z))%prod = 0%bit
      -> y < z -> x + y < x + z.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (W.order.strict.specification &y &z), &h.
  lemma s
    : (W.convert.into.bin.signed x + W.convert.into.bin.signed y
      < W.convert.into.bin.signed x + W.convert.into.bin.signed z)%b.
  {
    mutatis mutandis in &g |- *.
    ipso (Integer.addition.order.strict.monotonicity _ _ _ &g).
  }
  leibniz <- (W.conversion.addition &x &y &fy), <- (W.conversion.addition &x &z &fz) in &s.
  ipso (modus aequans (W.order.strict.specification (&x + &y) (&x + &z)), &s).
Qed.

End addition. (* Signed.Laws.overflow.addition *)

Module subtraction. (* Signed.Laws.overflow.subtraction *)

(* Difference in range: [W.sub x y] is [W.convert.from.bin.signed] of the
 * [Bin.Signed] difference, so it is exact, and a set flag, which needs
 * operands of different signs and a result with the sign of [y], is ruled out
 * by the signs. Difference out of range: it is past one end by less than the
 * modulus, the result wraps to the other sign, and the operands' signs are
 * forced, which sets the flag.
 *)
(* Signed.Laws.overflow.subtraction.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.sub.with'.overflow x y))%prod = 0%bit
      <-> (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x - W.convert.into.bin.signed y
          /\ W.convert.into.bin.signed x - W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
Proof.
  intros x y.
  match (bound.range &x) with | low_x high_x end.
  match (bound.range &y) with | low_y high_y end.
  lemma below_y : (Bin.Signed.negate (W.convert.into.bin.signed y) <= Bin.Signed.Positive W.half)%b.
  {
    mutatis mutandis in &low_y |- *.
    ipso (Integer.order.negation.reversal _ _ &low_y).
  }
  lemma above_y
    : (Bin.Signed.negate (W.convert.into.bin.signed W.Max)
      <= Bin.Signed.negate (W.convert.into.bin.signed y))%b.
  {
    mutatis mutandis in &high_y |- *.
    ipso (Integer.order.negation.reversal _ _ &high_y).
  }
  (* The ends of the range against [half], [modulus] and [beyond], from
   * [convert.into.bin.signed Max < half], [modulus = half + half] and
   * [beyond = modulus + half].
   *)
  lemma max_below
    : (W.convert.into.bin.signed W.Max < W.convert.into.bin.signed W.Max + 1)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.order.incrementation.extensivity _).
  }
  leibniz W.maximum.specification in &max_below.
  lemma modulus_below : (Bin.Signed.Positive W.modulus < Bin.Signed.Positive W.beyond)%b.
  {
    simpl Bin.Signed.LessThan in |- *.
    exists W.half.
    ipso W.beyond.specification.
  }
  lemma negated_below : (Bin.Signed.Negative W.half < Bin.Signed.negate (W.convert.into.bin.signed W.Max))%b.
  {
    mutatis mutandis in &max_below |- *.
    ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &max_below).
  }
  lemma sum_below : (W.convert.into.bin.signed W.Max + Bin.Signed.Positive W.half < Bin.Signed.Positive W.beyond)%b.
  {
    lemma raised
      : (Bin.Signed.Positive W.half + W.convert.into.bin.signed W.Max
        < Bin.Signed.Positive W.half + Bin.Signed.Positive W.half)%b.
    {
      mutatis mutandis in &max_below |- *.
      ipso (Integer.addition.order.strict.monotonicity _ _ _ &max_below).
    }
    leibniz
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive W.half) (W.convert.into.bin.signed W.Max)),
      <- W.modulus.specification
      in &raised.
    ipso (Bin.Signed.order.strict.transitivity &raised &modulus_below).
  }
  lemma sum_successor
    : ((W.convert.into.bin.signed W.Max + Bin.Signed.Positive W.half) + 1 = Bin.Signed.Positive W.modulus)%b.
  {
    leibniz
      (Bin.Signed.addition.associativity (W.convert.into.bin.signed W.Max) (Bin.Signed.Positive W.half) 1%b),
      (Bin.Signed.addition.commutativity (Bin.Signed.Positive W.half) 1%b),
      <- (Bin.Signed.addition.associativity (W.convert.into.bin.signed W.Max) 1%b (Bin.Signed.Positive W.half)),
      W.maximum.specification,
      <- W.modulus.specification
      in |- *.
    quod idem est.
  }
  lemma halves_above
    : (Bin.Signed.negate (Bin.Signed.Positive W.modulus) < Bin.Signed.Negative W.half + Bin.Signed.negate (W.convert.into.bin.signed W.Max))%b.
  {
    leibniz W.modulus.specification in |- *.
    mutatis mutandis in &negated_below |- *.
    leibniz
      (Integer.negation.additivity
        (Integer.Positive (Nat.Fast.convert.into.nat W.half))
        (Integer.Positive (Nat.Fast.convert.into.nat W.half)))
      in |- *.
    ipso (Integer.addition.order.strict.monotonicity _ _ _ &negated_below).
  }
  lemma beyond_above
    : (Bin.Signed.Negative W.beyond < Bin.Signed.Negative W.half + Bin.Signed.negate (W.convert.into.bin.signed W.Max))%b.
  {
    lemma reversed
      : (Bin.Signed.negate (Bin.Signed.Positive W.beyond)
        < Bin.Signed.negate (Bin.Signed.Positive W.modulus))%b.
    {
      mutatis mutandis in &modulus_below |- *.
      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &modulus_below).
    }
    ipso (Bin.Signed.order.strict.transitivity &reversed &halves_above).
  }
  divide et impera.
  - intro f.
    lemma top : (W.convert.into.bin.signed x - W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max + Bin.Signed.Positive W.half)%b.
    {
      mutatis mutandis in &high_x, &below_y |- *.
      ipso (Integer.addition.order.accumulation _ _ _ _ &high_x &below_y).
    }
    lemma bottom
      : (Bin.Signed.Negative W.half + Bin.Signed.negate (W.convert.into.bin.signed W.Max) <= W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
    {
      mutatis mutandis in &low_x, &above_y |- *.
      ipso (Integer.addition.order.accumulation _ _ _ _ &low_x &above_y).
    }
    match (Ordered.order.strict.trichotomy (W.convert.into.bin.signed W.Max) (W.convert.into.bin.signed &x - W.convert.into.bin.signed &y)%b)
      with | above | rest end.
    + (* Past the greatest: the result wraps below 0, [x] is nonnegative, [y]
       * negative.
       *)
      let proof below := Closure.Reflexive.left.absorption &top &sum_below.
      lemma wrapped
        : W.convert.into.bin.signed (x - y) = (W.convert.into.bin.signed x - W.convert.into.bin.signed y - Bin.Signed.Positive W.modulus)%b.
      {
        leibniz (wrapping.difference &x &y) in |- *.
        ipso (wrapping.upper (W.convert.into.bin.signed &x - W.convert.into.bin.signed &y)%b (conjoin &above, &below)).
      }
      lemma negative : (W.convert.into.bin.signed (x - y) < 0)%b.
      {
        lemma under
          : (W.convert.into.bin.signed x - W.convert.into.bin.signed y
            < (W.convert.into.bin.signed W.Max + Bin.Signed.Positive W.half) + 1)%b.
        {
          mutatis mutandis in &top |- *.
          ipso (modus aequans (Integer.order.discreteness _ _), &top).
        }
        leibniz &sum_successor in &under.
        leibniz &wrapped in |- *.
        mutatis mutandis in &under |- *.
        let proof lowered :=
          Integer.order.subtraction.left.monotonicity
            (Integer.Positive (Nat.Fast.convert.into.nat W.modulus)) _ _ &under.
        (* Stated for every [n], so that no step compares two closed numbers of
         * the size of the modulus.
         *)
        lemma vanishing : forall (n : Integer), (n - n)%z = Integer.Zero.
        {
          intro n.
          simpl Integer.sub in |- *.
          ipso (Integer.addition.right.inverse &n).
        }
        leibniz (&vanishing (Integer.Positive (Nat.Fast.convert.into.nat W.modulus))) in &lowered.
        ipso &lowered.
      }
      match (W.bit.sign (&x - &y)) with | Zero | One end |- sr.
      * ex (Ordered.order.strict.irreflexivity 0%b
              (Closure.Reflexive.left.absorption
                (sign.clear (&x - &y) &sr) &negative))
          quodlibet.
      * match (W.bit.sign &x) with | Zero | One end |- sx.
        -- match (W.bit.sign &y) with | Zero | One end |- sy.
          ++ lemma small : (W.convert.into.bin.signed x - W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
              {
                let proof clear := sign.clear &y &sy.
                mutatis mutandis in &clear, &high_x |- *.
                lemma nonpositive
                  : (Integer.negate (Bin.Signed.convert.into.integer (W.convert.into.bin.signed y))
                    <= Integer.Zero)%z.
                {
                  ipso (Integer.order.negation.reversal _ _ &clear).
                }
                let proof sum := Integer.addition.order.accumulation _ _ _ _ &high_x &nonpositive.
                leibniz
                  (Integer.addition.right.identity
                    (Bin.Signed.convert.into.integer (W.convert.into.bin.signed W.Max)))
                  in &sum.
                ipso &sum.
              }
              ex (Ordered.order.strict.irreflexivity (W.convert.into.bin.signed W.Max)
                    (Closure.Reflexive.right.absorption &above &small))
                quodlibet.
          ++ leibniz (W.flag.subtraction.specification &x &y), &sx, &sy, &sr in &f.
              ex &f quodlibet.
        -- lemma small : (W.convert.into.bin.signed x - W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
          {
            let proof negative := sign.set &x &sx.
            let proof spec := W.maximum.specification.
            mutatis mutandis in &below_y, &negative, &spec |- *.
            let proof shrunk :=
              Integer.addition.order.mixed.monotonicity _ _ _ _ &below_y &negative.
            leibniz
              (Integer.addition.commutativity
                (Integer.negate (Bin.Signed.convert.into.integer (W.convert.into.bin.signed &y)))
                (Bin.Signed.convert.into.integer (W.convert.into.bin.signed &x))),
              (Integer.addition.right.identity
                (Integer.Positive (Nat.Fast.convert.into.nat W.half))),
              <- &spec
              in &shrunk.
            ipso (modus aequans (Integer.order.discreteness _ _), &shrunk).
          }
          ex (Ordered.order.strict.irreflexivity (W.convert.into.bin.signed W.Max)
                (Closure.Reflexive.right.absorption &above &small))
            quodlibet.
    + match &rest with | same | under end.
      * lemma inside
          : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x - W.convert.into.bin.signed y
            /\ W.convert.into.bin.signed x - W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
        {
          leibniz <- &same in |- *.
          ipso (conjoin ordered, (disjoin (refl (W.convert.into.bin.signed W.Max)), _)).
        }
        ipso &inside.
      * match (Ordered.order.strict.trichotomy (W.convert.into.bin.signed &x - W.convert.into.bin.signed &y)%b
                (Bin.Signed.Negative W.half))
          with | beneath | remainder end.
        -- (* Below the least: the result wraps above 0, [x] is negative, [y]
            * nonnegative.
            *)
          let proof above := Closure.Reflexive.right.absorption &beyond_above &bottom.
          lemma wrapped
            : W.convert.into.bin.signed (x - y) = (W.convert.into.bin.signed x - W.convert.into.bin.signed y + Bin.Signed.Positive W.modulus)%b.
          {
            leibniz (wrapping.difference &x &y) in |- *.
            ipso (wrapping.lower (W.convert.into.bin.signed &x - W.convert.into.bin.signed &y)%b (conjoin &beneath, &above)).
          }
          lemma nonnegative : (0 <= W.convert.into.bin.signed (x - y))%b.
          {
            let proof over := Closure.Reflexive.right.absorption &halves_above &bottom.
            leibniz &wrapped in |- *.
            lemma raised
              : (Bin.Signed.Positive W.modulus + Bin.Signed.negate (Bin.Signed.Positive W.modulus)
                < Bin.Signed.Positive W.modulus
                  + (W.convert.into.bin.signed x - W.convert.into.bin.signed y))%b.
            {
              mutatis mutandis in &over |- *.
              ipso (Integer.addition.order.strict.monotonicity _ _ _ &over).
            }
            match (Bin.Signed.addition.inverse (Bin.Signed.Positive W.modulus)) with | _ cancel end.
            leibniz
              &cancel,
              (Bin.Signed.addition.commutativity (Bin.Signed.Positive W.modulus) (W.convert.into.bin.signed &x - W.convert.into.bin.signed &y)%b)
              in &raised.
            ipso (disjoin _, &raised).
          }
          match (W.bit.sign (&x - &y)) with | Zero | One end |- sr.
          ++ match (W.bit.sign &x) with | Zero | One end |- sx.
              ** lemma large : (Bin.Signed.negate (W.convert.into.bin.signed W.Max) <= W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
                {
                  let proof clear := sign.clear &x &sx.
                  mutatis mutandis in &clear, &above_y |- *.
                  let proof grown := Integer.addition.order.accumulation _ _ _ _ &clear &above_y.
                  leibniz
                    (Integer.addition.left.identity
                      (Integer.negate
                        (Bin.Signed.convert.into.integer (W.convert.into.bin.signed W.Max))))
                    in &grown.
                  ipso &grown.
                }
                ex (Ordered.order.strict.irreflexivity (Bin.Signed.Negative W.half)
                      (Bin.Signed.order.strict.transitivity &negated_below
                          (Closure.Reflexive.left.absorption &large &beneath)))
                  quodlibet.
              ** match (W.bit.sign &y) with | Zero | One end |- sy.
                --- leibniz (W.flag.subtraction.specification &x &y), &sx, &sy, &sr in &f.
                    ex &f quodlibet.
                --- lemma positive : (0 < Bin.Signed.negate (W.convert.into.bin.signed y))%b.
                    {
                      let proof negative := sign.set &y &sy.
                      mutatis mutandis in &negative |- *.
                      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &negative).
                    }
                    lemma grown
                      : (W.convert.into.bin.signed x + 0
                        < W.convert.into.bin.signed x
                          + Bin.Signed.negate (W.convert.into.bin.signed y))%b.
                    {
                      mutatis mutandis in &positive |- *.
                      ipso (Integer.addition.order.strict.monotonicity _ _ _ &positive).
                    }
                    match (Bin.Signed.addition.identity (W.convert.into.bin.signed &x))
                      with | _ vanishing end.
                    leibniz &vanishing in &grown.
                    lemma large : (Bin.Signed.Negative W.half < W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
                    {
                      ipso (Closure.Reflexive.left.absorption &low_x &grown).
                    }
                    ex (Ordered.order.strict.irreflexivity (Bin.Signed.Negative W.half)
                          (Bin.Signed.order.strict.transitivity &large &beneath))
                      quodlibet.
          ++ ex (Ordered.order.strict.irreflexivity 0%b
                  (Closure.Reflexive.left.absorption &nonnegative
                      (sign.set (&x - &y) &sr)))
                quodlibet.
        -- lemma inside
            : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x - W.convert.into.bin.signed y
                /\ W.convert.into.bin.signed x - W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
          {
            lemma low : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
            {
              match &remainder with | same | over end.
              ++ leibniz &same in |- *.
                  ipso (disjoin (refl (Bin.Signed.Negative W.half)), _).
              ++ ipso (disjoin _, &over).
            }
            ipso (conjoin &low, (disjoin _, &under)).
          }
          ipso &inside.
  - intro r.
    lemma same : W.convert.into.bin.signed (x - y) = (W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
    {
      leibniz (wrapping.difference &x &y) in |- *.
      ipso (wrapping.retraction (W.convert.into.bin.signed &x - W.convert.into.bin.signed &y)%b &r).
    }
    match ((pi_1 (W.sub.with'.overflow &x &y))%prod) with | Zero | One end |- f.
    + quod idem est.
    + leibniz (W.flag.subtraction.specification &x &y) in &f.
      match (W.bit.sign &x) with | Zero | One end |- sx;
        match (W.bit.sign &y) with | Zero | One end |- sy;
        match (W.bit.sign (&x - &y)) with | Zero | One end |- sr.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * (* [x] nonnegative, [y] negative, a negative difference. *)
        let proof negative := sign.set (&x - &y) &sr.
        leibniz &same in &negative.
        lemma positive : (0 < Bin.Signed.negate (W.convert.into.bin.signed y))%b.
        {
          let proof negative := sign.set &y &sy.
          mutatis mutandis in &negative |- *.
          ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &negative).
        }
        lemma grown : (0 < W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
        {
          let proof clear := sign.clear &x &sx.
          mutatis mutandis in &clear, &positive |- *.
          ipso (Integer.addition.order.mixed.monotonicity _ _ _ _ &clear &positive).
        }
        ex (Ordered.order.strict.irreflexivity 0%b (Bin.Signed.order.strict.transitivity &grown &negative))
          quodlibet.
      * (* [x] negative, [y] nonnegative, a nonnegative difference. *)
        let proof nonnegative := sign.clear (&x - &y) &sr.
        leibniz &same in &nonnegative.
        lemma negative : (W.convert.into.bin.signed x - W.convert.into.bin.signed y < 0)%b.
        {
          let proof clear := sign.clear &y &sy.
          let proof below := sign.set &x &sx.
          mutatis mutandis in &clear, &below |- *.
          lemma nonpositive
            : (Integer.negate (Bin.Signed.convert.into.integer (W.convert.into.bin.signed y))
              <= Integer.Zero)%z.
          {
            ipso (Integer.order.negation.reversal _ _ &clear).
          }
          let proof shrunk := Integer.addition.order.mixed.monotonicity _ _ _ _ &nonpositive &below.
          leibniz
            (Integer.addition.commutativity
              (Integer.negate (Bin.Signed.convert.into.integer (W.convert.into.bin.signed &y)))
              (Bin.Signed.convert.into.integer (W.convert.into.bin.signed &x)))
            in &shrunk.
          ipso &shrunk.
        }
        ex (Ordered.order.strict.irreflexivity 0%b
              (Closure.Reflexive.left.absorption &nonnegative &negative))
          quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
      * ex &f quodlibet.
Qed.

(* A clear flag puts the difference in range, where it is exact. *)
(* Signed.Laws.overflow.subtraction.exactness *)
Theorem exactness
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.sub.with'.overflow x y))%prod = 0%bit
      -> W.convert.into.bin.signed (x - y) = (W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
Proof.
  intros x y f.
  leibniz (wrapping.difference &x &y) in |- *.
  let proof facto :=
    wrapping.retraction (W.convert.into.bin.signed &x - W.convert.into.bin.signed &y)%b
      (modus aequans (overflow.subtraction.specification &x &y), &f).
  ipso facto.
Qed.

Module left. (* Signed.Laws.overflow.subtraction.left *)

(* Signed.Laws.overflow.subtraction.left.monotonicity *)
Theorem monotonicity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (pi_1 (W.sub.with'.overflow y x))%prod = 0%bit
      -> (pi_1 (W.sub.with'.overflow z x))%prod = 0%bit
      -> y < z -> y - x < z - x.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (W.order.strict.specification &y &z), &h.
  lemma s
    : (W.convert.into.bin.signed y - W.convert.into.bin.signed x
      < W.convert.into.bin.signed z - W.convert.into.bin.signed x)%b.
  {
    mutatis mutandis in &g |- *.
    ipso (Integer.order.subtraction.left.monotonicity _ _ _ &g).
  }
  leibniz
    <- (overflow.subtraction.exactness &y &x &fy),
    <- (overflow.subtraction.exactness &z &x &fz)
    in &s.
  ipso (modus aequans (W.order.strict.specification (&y - &x) (&z - &x)), &s).
Qed.

End left. (* Signed.Laws.overflow.subtraction.left *)

Module right. (* Signed.Laws.overflow.subtraction.right *)

(* Signed.Laws.overflow.subtraction.right.antitonicity *)
Theorem antitonicity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (pi_1 (W.sub.with'.overflow x z))%prod = 0%bit
      -> (pi_1 (W.sub.with'.overflow x y))%prod = 0%bit
      -> y < z -> x - z < x - y.
Proof.
  intros x y z fz fy h.
  let proof g := modus aequans (W.order.strict.specification &y &z), &h.
  lemma s
    : (W.convert.into.bin.signed x - W.convert.into.bin.signed z
      < W.convert.into.bin.signed x - W.convert.into.bin.signed y)%b.
  {
    mutatis mutandis in &g |- *.
    ipso (Integer.order.subtraction.right.antitonicity _ _ _ &g).
  }
  leibniz
    <- (overflow.subtraction.exactness &x &z &fz),
    <- (overflow.subtraction.exactness &x &y &fy)
    in &s.
  ipso (modus aequans (W.order.strict.specification (&x - &z) (&x - &y)), &s).
Qed.

End right. (* Signed.Laws.overflow.subtraction.right *)

End subtraction. (* Signed.Laws.overflow.subtraction *)

Module multiplication. (* Signed.Laws.overflow.multiplication *)

(* The flag reads [Bin.Signed.compare] of the product against both ends of the
 * range: below the least or above the greatest sets it, anything between
 * clears it.
 *)
(* Signed.Laws.overflow.multiplication.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.mul.with'.overflow x y))%prod = 0%bit
      <-> (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x * W.convert.into.bin.signed y
          /\ W.convert.into.bin.signed x * W.convert.into.bin.signed y <= W.convert.into.bin.signed W.Max)%b.
Proof.
  intros x y.
  leibniz (W.flag.multiplication.specification &x &y), W.minimum.specification in |- *.
  let proof low :=
    Bin.Signed.comparison.specification (W.convert.into.bin.signed &x * W.convert.into.bin.signed &y)%b (Bin.Signed.Negative W.half).
  match &low with | below equal end.
  let proof above :=
    Ordered.comparison.strict.transposition.specification
      (W.convert.into.bin.signed &x * W.convert.into.bin.signed &y)%b (Bin.Signed.Negative W.half).
  let proof high := Bin.Signed.comparison.specification (W.convert.into.bin.signed &x * W.convert.into.bin.signed &y)%b (W.convert.into.bin.signed W.Max).
  match &high with | under top end.
  let proof past :=
    Ordered.comparison.strict.transposition.specification
      (W.convert.into.bin.signed &x * W.convert.into.bin.signed &y)%b (W.convert.into.bin.signed W.Max).
  match (Bin.Signed.compare (W.convert.into.bin.signed &x * W.convert.into.bin.signed &y)%b (Bin.Signed.Negative W.half))
    with | Less | Equal | Greater end |- c.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro r.
      match &r with | l _ end.
      let proof s := modus aequans &below, (refl Comparison.Less).
      ex (Ordered.order.strict.irreflexivity (Bin.Signed.Negative W.half)
            (Closure.Reflexive.left.absorption &l &s))
        quodlibet.
  - divide et impera.
    + intro e.
      let proof q := modus aequans &equal, (refl Comparison.Equal).
      leibniz &q in |- *.
      ipso (conjoin (disjoin (refl (Bin.Signed.Negative W.half)), _), ordered).
    + intro r.
      quod idem est.
  - let proof g := modus aequans &above, (refl Comparison.Greater).
    match (Bin.Signed.compare (W.convert.into.bin.signed &x * W.convert.into.bin.signed &y)%b (W.convert.into.bin.signed W.Max))
      with | Less | Equal | Greater end |- d.
    + divide et impera.
      * intro e.
        ipso (conjoin (disjoin _, &g), (disjoin _, (modus aequans &under, (refl Comparison.Less)))).
      * intro r.
        quod idem est.
    + divide et impera.
      * intro e.
        ipso (conjoin (disjoin _, &g), (disjoin (modus aequans &top, (refl Comparison.Equal)), _)).
      * intro r.
        quod idem est.
    + divide et impera.
      * intro e.
        ex &e quodlibet.
      * intro r.
        match &r with | _ h end.
        let proof m := modus aequans &past, (refl Comparison.Greater).
        ex (Ordered.order.strict.irreflexivity (W.convert.into.bin.signed W.Max)
              (Closure.Reflexive.right.absorption &m &h))
          quodlibet.
Qed.

(* A clear flag puts the product in range, where [W.convert.from.bin.signed]
 * keeps it.
 *)
(* Signed.Laws.overflow.multiplication.exactness *)
Theorem exactness
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.mul.with'.overflow x y))%prod = 0%bit
      -> W.convert.into.bin.signed (x * y) = (W.convert.into.bin.signed x * W.convert.into.bin.signed y)%b.
Proof.
  intros x y f.
  let proof r := modus aequans (overflow.multiplication.specification &x &y), &f.
  lemma lifted : &x * &y = W.convert.from.bin.signed (W.convert.into.bin.signed &x * W.convert.into.bin.signed &y)%b.
  {
    leibniz
      (wrapping.multiplicativity (W.convert.into.bin.signed &x) (W.convert.into.bin.signed &y)),
      (W.conversion.section &x),
      (W.conversion.section &y)
      in |- *.
    quod idem est.
  }
  leibniz &lifted in |- *.
  ipso (wrapping.retraction (W.convert.into.bin.signed &x * W.convert.into.bin.signed &y)%b &r).
Qed.

(* Two clear flags make both products exact, and a positive factor keeps
 * [Bin.Signed]'s order.
 *)
(* Signed.Laws.overflow.multiplication.monotonicity *)
Theorem monotonicity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (pi_1 (W.mul.with'.overflow x y))%prod = 0%bit
      -> (pi_1 (W.mul.with'.overflow x z))%prod = 0%bit
      -> (0 < W.convert.into.bin.signed x)%b -> y < z -> x * y < x * z.
Proof.
  intros x y z fy fz hx h.
  let proof g := modus aequans (W.order.strict.specification &y &z), &h.
  lemma s
    : (W.convert.into.bin.signed x * W.convert.into.bin.signed y
      < W.convert.into.bin.signed x * W.convert.into.bin.signed z)%b.
  {
    mutatis mutandis in &hx, &g |- *.
    ipso (Integer.multiplication.left.order.strict.monotonicity _ _ _ &hx &g).
  }
  leibniz
    <- (overflow.multiplication.exactness &x &y &fy),
    <- (overflow.multiplication.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (W.order.strict.specification (&x * &y) (&x * &z)), &s).
Qed.

End multiplication. (* Signed.Laws.overflow.multiplication *)

End overflow. (* Signed.Laws.overflow *)

Module negation. (* Signed.Laws.negation *)

(* [W.add (W.negate x) (W.negate y)] undoes [W.add x y], so it is the
 * inverse of [W.add x y].
 *)
(* Signed.Laws.negation.additivity *)
Theorem additivity
  : forall (x : W.T) (y : W.T), (- (x + y)) = - x + - y.
Proof.
  intros x y.
  lemma undone : (x + y) + (- x + - y) = W.Zero.
  {
    leibniz
      (W.addition.commutativity (- &x) (- &y)),
      (W.addition.associativity &x &y (- &y + - &x)),
      <- (W.addition.associativity &y (- &y) (- &x))
      in |- *.
    match (W.addition.inverse &y) with | _ right_y end.
    match (W.addition.identity (- &x)) with | left_x _ end.
    match (W.addition.inverse &x) with | _ right_x end.
    leibniz &right_y, &left_x, &right_x in |- *.
    quod idem est.
  }
  match (W.addition.identity (- (&x + &y))) with | _ plus_zero end.
  leibniz <- &plus_zero, <- &undone in |- *.
  leibniz <- (W.addition.associativity (- (&x + &y)) (&x + &y) (- &x + - &y)) in |- *.
  match (W.addition.inverse (&x + &y)) with | left_inverse _ end.
  match (W.addition.identity (- &x + - &y)) with | left_identity _ end.
  leibniz &left_inverse, &left_identity in |- *.
  quod idem est.
Qed.

(* The least value has no positive counterpart, so its negation wraps to it. *)
(* Signed.Laws.negation.minimum *)
Theorem minimum : - W.Min = W.Min.
Proof.
  ipso W.minimum.negation.
Qed.

(* Away from [W.Min], the reading lies above the least, so its negation is in
 * range.
 *)
(* Signed.Laws.negation.exactness *)
Theorem exactness
  : forall (x : W.T), ~ (x = W.Min) -> W.convert.into.bin.signed (- x) = Bin.Signed.negate (W.convert.into.bin.signed x).
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma above : (Bin.Signed.Negative W.half < W.convert.into.bin.signed x)%b.
  {
    match &low with | same | larger end.
    - lemma e : W.convert.into.bin.signed W.Min = W.convert.into.bin.signed x.
      {
        leibniz W.minimum.specification in |- *.
        ipso &same.
      }
      ex (&h (symm (injectivity &e))) quodlibet.
    - ipso &larger.
  }
  lemma lifted : - x = W.convert.from.bin.signed (Bin.Signed.negate (W.convert.into.bin.signed x)).
  {
    leibniz (wrapping.negation (W.convert.into.bin.signed &x)), (W.conversion.section &x) in |- *.
    quod idem est.
  }
  leibniz &lifted in |- *.
  lemma negated_low : (Bin.Signed.Negative W.half <= Bin.Signed.negate (W.convert.into.bin.signed x))%b.
  {
    lemma max_below
      : (W.convert.into.bin.signed W.Max < W.convert.into.bin.signed W.Max + 1)%b.
    {
      mutatis mutandis in |- *.
      ipso (Integer.order.incrementation.extensivity _).
    }
    leibniz W.maximum.specification in &max_below.
    lemma negated_below : (Bin.Signed.Negative W.half < Bin.Signed.negate (W.convert.into.bin.signed W.Max))%b.
    {
      mutatis mutandis in &max_below |- *.
      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &max_below).
    }
    lemma reversed
      : (Bin.Signed.negate (W.convert.into.bin.signed W.Max)
        <= Bin.Signed.negate (W.convert.into.bin.signed x))%b.
    {
      mutatis mutandis in &high |- *.
      ipso (Integer.order.negation.reversal _ _ &high).
    }
    ipso (disjoin _, (Closure.Reflexive.right.absorption &negated_below &reversed)).
  }
  lemma negated_high : (Bin.Signed.negate (W.convert.into.bin.signed x) <= W.convert.into.bin.signed W.Max)%b.
  {
    lemma reversed : (Bin.Signed.negate (W.convert.into.bin.signed x) < Bin.Signed.Positive W.half)%b.
    {
      mutatis mutandis in &above |- *.
      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &above).
    }
    leibniz <- W.maximum.specification in &reversed.
    mutatis mutandis in &reversed |- *.
    ipso (modus aequans (Integer.order.discreteness _ _), &reversed).
  }
  ipso (wrapping.retraction (Bin.Signed.negate (W.convert.into.bin.signed &x)) (conjoin &negated_low, &negated_high)).
Qed.

(* Signed.Laws.negation.reversal *)
Theorem reversal
  : forall (x : W.T) (y : W.T),
      ~ (x = W.Min) -> ~ (y = W.Min)
      -> (x < y <-> - y < - x).
Proof.
  intros x y hx hy.
  divide et impera.
  - intro h.
    let proof g := modus aequans (W.order.strict.specification &x &y), &h.
    lemma r
      : (Bin.Signed.negate (W.convert.into.bin.signed y)
        < Bin.Signed.negate (W.convert.into.bin.signed x))%b.
    {
      mutatis mutandis in &g |- *.
      ipso (modus aequans (Integer.order.negation.strict.reversal _ _), &g).
    }
    leibniz <- (negation.exactness &x &hx), <- (negation.exactness &y &hy) in &r.
    ipso (modus aequans (W.order.strict.specification (- &y) (- &x)), &r).
  - intro h.
    let proof g := modus aequans (W.order.strict.specification (- &y) (- &x)), &h.
    leibniz (negation.exactness &x &hx), (negation.exactness &y &hy) in &g.
    lemma back : (W.convert.into.bin.signed x < W.convert.into.bin.signed y)%b.
    {
      mutatis mutandis in &g |- *.
      let proof facto := modus aequans
        (Integer.order.negation.strict.reversal
          (Bin.Signed.convert.into.integer (W.convert.into.bin.signed &x))
          (Bin.Signed.convert.into.integer (W.convert.into.bin.signed &y))),
        &g.
      ipso facto.
    }
    ipso (modus aequans (W.order.strict.specification &x &y), &back).
Qed.

End negation. (* Signed.Laws.negation *)

Module incrementation. (* Signed.Laws.incrementation *)

(* Away from [W.Max], the reading is below the greatest, so one more is in
 * range.
 *)
(* Signed.Laws.incrementation.exactness *)
Theorem exactness
  : forall (x : W.T), ~ (x = W.Max) -> W.convert.into.bin.signed (x + W.One) = (W.convert.into.bin.signed x + 1)%b.
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma below : (W.convert.into.bin.signed x < W.convert.into.bin.signed W.Max)%b.
  {
    match &high with | same | smaller end.
    - ex (&h (injectivity &same)) quodlibet.
    - ipso &smaller.
  }
  lemma summed : x + W.One = W.convert.from.bin.signed (W.convert.into.bin.signed x + 1)%b.
  {
    leibniz (wrapping.summation &x W.One), W.one.specification in |- *.
    quod idem est.
  }
  leibniz &summed in |- *.
  lemma raised_low : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x + 1)%b.
  {
    lemma raised : (W.convert.into.bin.signed x < W.convert.into.bin.signed x + 1)%b.
    {
      mutatis mutandis in |- *.
      ipso (Integer.order.incrementation.extensivity _).
    }
    ipso (disjoin _, (Closure.Reflexive.left.absorption &low &raised)).
  }
  lemma raised_high : (W.convert.into.bin.signed x + 1 <= W.convert.into.bin.signed W.Max)%b.
  {
    mutatis mutandis in &below |- *.
    ipso (modus aequans (Integer.order.incrementation.specification _ _), &below).
  }
  ipso (wrapping.retraction (W.convert.into.bin.signed &x + 1)%b (conjoin &raised_low, &raised_high)).
Qed.

(* Signed.Laws.incrementation.extensivity *)
Theorem extensivity : forall (x : W.T), ~ (x = W.Max) -> x < x + W.One.
Proof.
  intros x h.
  lemma g : (W.convert.into.bin.signed x < W.convert.into.bin.signed x + 1)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.order.incrementation.extensivity _).
  }
  leibniz <- (incrementation.exactness &x &h) in &g.
  ipso (modus aequans (W.order.strict.specification &x (&x + W.One)), &g).
Qed.

(* [x < y] keeps [x] below [W.Max], so [x + 1] is exact and at most [y]. *)
(* Signed.Laws.incrementation.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T), x < y -> x + W.One <= y.
Proof.
  intros x y h.
  let proof g := modus aequans (W.order.strict.specification &x &y), &h.
  lemma below : ~ (x = W.Max).
  {
    simpl (~ _) in |- *.
    intro e.
    leibniz &e in &g.
    match (bound.range &y) with | _ high end.
    ex (Ordered.order.strict.irreflexivity (W.convert.into.bin.signed W.Max)
          (Closure.Reflexive.right.absorption &g &high))
      quodlibet.
  }
  lemma step : (W.convert.into.bin.signed x + 1 <= W.convert.into.bin.signed y)%b.
  {
    mutatis mutandis in &g |- *.
    ipso (modus aequans (Integer.order.incrementation.specification _ _), &g).
  }
  match &step with | same | smaller end.
  - lemma e : W.convert.into.bin.signed (x + W.One) = W.convert.into.bin.signed y.
    {
      leibniz (incrementation.exactness &x &below) in |- *.
      ipso &same.
    }
    ipso (modus aequans (W.order.specification (&x + W.One) &y), (disjoin (injectivity &e), _)).
  - leibniz <- (incrementation.exactness &x &below) in &smaller.
    let proof facto := modus aequans (W.order.specification (&x + W.One) &y),
      (disjoin _, (modus aequans (W.order.strict.specification (&x + W.One) &y), &smaller)).
    ipso facto.
Qed.

(* Signed.Laws.incrementation.sufficiency *)
Theorem sufficiency
  : forall (x : W.T) (y : W.T),
      ~ (x = W.Max) -> x + W.One <= y -> x < y.
Proof.
  intros x y h k.
  let proof first := incrementation.extensivity &x &h.
  match (modus aequans (W.order.specification (&x + W.One) &y), &k) with | e | smaller end.
  - leibniz <- &e in |- *.
    ipso &first.
  - let proof g := modus aequans (W.order.strict.specification &x (&x + W.One)), &first.
    let proof l := modus aequans (W.order.strict.specification (&x + W.One) &y), &smaller.
    let proof facto := modus aequans (W.order.strict.specification &x &y),
      (Bin.Signed.order.strict.transitivity &g &l).
    ipso facto.
Qed.

End incrementation. (* Signed.Laws.incrementation *)

Module decrementation. (* Signed.Laws.decrementation *)

(* Away from [W.Min], the reading is above the least, so one less is in range. *)
(* Signed.Laws.decrementation.exactness *)
Theorem exactness
  : forall (x : W.T), ~ (x = W.Min) -> W.convert.into.bin.signed (x - W.One) = (W.convert.into.bin.signed x - 1)%b.
Proof.
  intros x h.
  match (bound.range &x) with | low high end.
  lemma above : (Bin.Signed.Negative W.half < W.convert.into.bin.signed x)%b.
  {
    match &low with | same | larger end.
    - lemma e : W.convert.into.bin.signed W.Min = W.convert.into.bin.signed x.
      {
        leibniz W.minimum.specification in |- *.
        ipso &same.
      }
      ex (&h (symm (injectivity &e))) quodlibet.
    - ipso &larger.
  }
  lemma differenced : x - W.One = W.convert.from.bin.signed (W.convert.into.bin.signed x - 1)%b.
  {
    leibniz (wrapping.difference &x W.One), W.one.specification in |- *.
    quod idem est.
  }
  leibniz &differenced in |- *.
  lemma lowered_low : (Bin.Signed.Negative W.half <= W.convert.into.bin.signed x - 1)%b.
  {
    lemma least : (Bin.Signed.Negative W.half + 1 <= W.convert.into.bin.signed x)%b.
    {
      mutatis mutandis in &above |- *.
      ipso (modus aequans (Integer.order.incrementation.specification _ _), &above).
    }
    lemma restored : (Bin.Signed.Negative W.half + 1 - 1 = Bin.Signed.Negative W.half)%b.
    {
      mutatis mutandis in |- *.
      ipso (Integer.subtraction.inversion.addition _ _).
    }
    match &least with | same | smaller end.
    - leibniz <- &same, &restored in |- *.
      ipso (disjoin (refl (Bin.Signed.Negative W.half)), _).
    - lemma lowered
        : (Bin.Signed.Negative W.half + 1 - 1 < W.convert.into.bin.signed x - 1)%b.
      {
        mutatis mutandis in &smaller |- *.
        ipso (Integer.order.subtraction.left.monotonicity _ _ _ &smaller).
      }
      leibniz &restored in &lowered.
      ipso (disjoin _, &lowered).
  }
  lemma lowered_high : (W.convert.into.bin.signed x - 1 <= W.convert.into.bin.signed W.Max)%b.
  {
    lemma lowered : (W.convert.into.bin.signed x - 1 < W.convert.into.bin.signed x)%b.
    {
      mutatis mutandis in |- *.
      ipso (Integer.order.decrementation.extensivity _).
    }
    ipso (disjoin _, (Closure.Reflexive.right.absorption &lowered &high)).
  }
  ipso (wrapping.retraction (W.convert.into.bin.signed &x - 1)%b (conjoin &lowered_low, &lowered_high)).
Qed.

(* Signed.Laws.decrementation.extensivity *)
Theorem extensivity : forall (x : W.T), ~ (x = W.Min) -> x - W.One < x.
Proof.
  intros x h.
  lemma g : (W.convert.into.bin.signed x - 1 < W.convert.into.bin.signed x)%b.
  {
    mutatis mutandis in |- *.
    ipso (Integer.order.decrementation.extensivity _).
  }
  leibniz <- (decrementation.exactness &x &h) in &g.
  ipso (modus aequans (W.order.strict.specification (&x - W.One) &x), &g).
Qed.

End decrementation. (* Signed.Laws.decrementation *)

Module order. (* Signed.Laws.order *)

Module strict. (* Signed.Laws.order.strict *)

(* Signed.Laws.order.strict.transitivity *)
Theorem transitivity
  : forall {x : W.T} {y : W.T} {z : W.T}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  let proof g1 := modus aequans (W.order.strict.specification &x &y), &h1.
  let proof g2 := modus aequans (W.order.strict.specification &y &z), &h2.
  let proof facto := modus aequans (W.order.strict.specification &x &z),
    (Bin.Signed.order.strict.transitivity &g1 &g2).
  ipso facto.
Qed.

End strict. (* Signed.Laws.order.strict *)

End order. (* Signed.Laws.order *)

Module comparison. (* Signed.Laws.comparison *)

(* Signed.Laws.comparison.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T),
      (W.compare x y = Comparison.Less <-> x < y) /\ (W.compare x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.
  leibniz (W.conversion.comparison &x &y) in |- *.
  let proof s := Bin.Signed.comparison.specification (W.convert.into.bin.signed &x) (W.convert.into.bin.signed &y).
  match &s with | strict equality end.
  divide et impera.
  - divide et impera.
    + intro c.
      ipso (modus aequans (W.order.strict.specification &x &y), (modus aequans &strict, &c)).
    + intro h.
      ipso (modus aequans &strict, (modus aequans (W.order.strict.specification &x &y), &h)).
  - divide et impera.
    + intro c.
      ipso (injectivity (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru W.convert.into.bin.signed, &e)).
Qed.

(* Signed.Laws.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : W.T) (y : W.T), W.compare x y = Comparison.transpose (W.compare y x).
Proof.
  intros x y.
  leibniz (W.conversion.comparison &x &y), (W.conversion.comparison &y &x) in |- *.
  ipso (Bin.Signed.comparison.antisymmetry (W.convert.into.bin.signed &x) (W.convert.into.bin.signed &y)).
Qed.

End comparison. (* Signed.Laws.comparison *)

End Laws. (* Signed.Laws *)
