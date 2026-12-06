(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Ordered.

(* What an unsigned fixed-width integer provides: its operations, its
 * constants, and facts about them. Each [Parameter] is a field that every
 * width fills, not an axiom; they are [Inline], so the laws a width includes
 * are stated with its own operations, such as [U8.add], and [leibniz] can
 * rewrite with them.
 *)
Module Type Width. (* Unsigned.Width *)

(* Unsigned.Width.T *)
Parameter Inline T : Type.
(* Unsigned.Width.Zero *)
Parameter Inline Zero : T.
(* Unsigned.Width.One *)
Parameter Inline One : T.
(* Unsigned.Width.Max *)
Parameter Inline Max : T.

Module convert. (* Unsigned.Width.convert *)

Module into. (* Unsigned.Width.convert.into *)

Module nat0. (* Unsigned.Width.convert.into.nat0 *)

(* Unsigned.Width.convert.into.nat0.fast *)
Parameter Inline fast : T -> Nat0.Fast.

End nat0. (* Unsigned.Width.convert.into.nat0 *)

End into. (* Unsigned.Width.convert.into *)

End convert. (* Unsigned.Width.convert *)

(* Unsigned.Width.add *)
Parameter Inline add : T -> T -> T.
(* Unsigned.Width.sub *)
Parameter Inline sub : T -> T -> T.
(* Unsigned.Width.LessThan *)
Parameter Inline LessThan : T -> T -> Prop.
(* Unsigned.Width.LessThanOrEqualTo *)
Parameter Inline LessThanOrEqualTo : T -> T -> Prop.

Module add. (* Unsigned.Width.add *)

Module with'. (* Unsigned.Width.add.with' *)

(* Unsigned.Width.add.with'.carry *)
Parameter Inline carry : Bit -> T -> T -> Product Bit T.

End with'. (* Unsigned.Width.add.with' *)

End add. (* Unsigned.Width.add *)

Module sub. (* Unsigned.Width.sub *)

Module with'. (* Unsigned.Width.sub.with' *)

(* Unsigned.Width.sub.with'.borrow *)
Parameter Inline borrow : Bit -> T -> T -> Product Bit T.

End with'. (* Unsigned.Width.sub.with' *)

End sub. (* Unsigned.Width.sub *)

(* Unsigned.Width.compare *)
Parameter Inline compare : T -> T -> Comparison.
(* Unsigned.Width.mul *)
Parameter Inline mul : T -> T -> T.

Module mul. (* Unsigned.Width.mul *)

Module with'. (* Unsigned.Width.mul.with' *)

(* Unsigned.Width.mul.with'.overflow *)
Parameter Inline overflow : T -> T -> Product Bit T.

End with'. (* Unsigned.Width.mul.with' *)

End mul. (* Unsigned.Width.mul *)

(* Unsigned.Width.modulus *)
Parameter Inline modulus : Nat.Fast.

Module order. (* Unsigned.Width.order *)

Local Notation "x < y" := (LessThan x y) (only parsing).
Local Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing).

Module strict. (* Unsigned.Width.order.strict *)

(* Unsigned.Width.order.strict.specification *)
Parameter specification
  : forall (x : T) (y : T),
      LessThan x y <-> Nat0.Fast.LessThan (convert.into.nat0.fast x) (convert.into.nat0.fast y).

End strict. (* Unsigned.Width.order.strict *)

(* Unsigned.Width.order.specification *)
Parameter specification
  : forall (x : T) (y : T), x <= y <-> x = y \/ x < y.

End order. (* Unsigned.Width.order *)

Module conversion. (* Unsigned.Width.conversion *)

(* Unsigned.Width.conversion.zero *)
Parameter zero
  : convert.into.nat0.fast Zero = 0%nat0_fast.
(* Unsigned.Width.conversion.one *)
Parameter one
  : convert.into.nat0.fast One = 1%nat0_fast.
(* Unsigned.Width.conversion.boundedness *)
Parameter boundedness
  : forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
(* Unsigned.Width.conversion.injectivity *)
Parameter injectivity
  : forall {x : T} {y : T}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
(* Unsigned.Width.conversion.comparison *)
Parameter comparison
  : forall (x : T) (y : T),
      compare x y = Nat0.Fast.compare (convert.into.nat0.fast x) (convert.into.nat0.fast y).
(* Unsigned.Width.conversion.multiplication *)
Parameter multiplication
  : forall (x : T) (y : T),
      (convert.into.nat0.fast (mul x y)
        = (convert.into.nat0.fast x * convert.into.nat0.fast y) %. modulus)%nat0_fast.

End conversion. (* Unsigned.Width.conversion *)

Module flag. (* Unsigned.Width.flag *)

Module addition. (* Unsigned.Width.flag.addition *)

(* Unsigned.Width.flag.addition.specification *)
Parameter specification
  : forall (x : T) (y : T),
      (convert.into.nat0.fast x + convert.into.nat0.fast y
        = Nat0.Fast.Positive modulus
          * Bit.convert.into.nat0.fast (pi_1 (add.with'.carry 0 x y))%prod
          + convert.into.nat0.fast (add x y))%nat0_fast.

End addition. (* Unsigned.Width.flag.addition *)

Module subtraction. (* Unsigned.Width.flag.subtraction *)

(* Unsigned.Width.flag.subtraction.specification *)
Parameter specification
  : forall (x : T) (y : T),
      (convert.into.nat0.fast x
        + Nat0.Fast.Positive modulus
            * Bit.convert.into.nat0.fast (pi_1 (sub.with'.borrow 0 x y))%prod
        = convert.into.nat0.fast y + convert.into.nat0.fast (sub x y))%nat0_fast.

End subtraction. (* Unsigned.Width.flag.subtraction *)

Module multiplication. (* Unsigned.Width.flag.multiplication *)

(* Unsigned.Width.flag.multiplication.specification *)
Parameter specification
  : forall (x : T) (y : T),
      mul.with'.overflow x y
      = (match Nat0.Fast.compare (convert.into.nat0.fast x * convert.into.nat0.fast y)%nat0_fast
                (Nat0.Fast.Positive modulus) with
        | Comparison.Less    => 0%bit
        | Comparison.Equal   => 1%bit
        | Comparison.Greater => 1%bit
        end,
        mul x y)%prod.

End multiplication. (* Unsigned.Width.flag.multiplication *)

End flag. (* Unsigned.Width.flag *)

Module maximum. (* Unsigned.Width.maximum *)

(* Unsigned.Width.maximum.specification *)
Parameter specification
  : (convert.into.nat0.fast Max + 1 = Nat0.Fast.Positive modulus)%nat0_fast.

End maximum. (* Unsigned.Width.maximum *)

End Width. (* Unsigned.Width *)

(* The laws of the bounds, of the carry and the borrow, of the successor, of
 * the order and of the comparison, for every width.
 *)
Module Laws (W : Width). (* Unsigned.Laws *)

Local Notation "x + y" := (W.add x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x - y" := (W.sub x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x * y" := (W.mul x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x < y" := (W.LessThan x y) (only parsing)
  : principia_unsigned_scope.
Local Notation "x <= y" := (W.LessThanOrEqualTo x y) (only parsing)
  : principia_unsigned_scope.
#[local] Bind Scope principia_unsigned_scope with W.T.
Local Open Scope principia_unsigned_scope.

(* The value keeps the order. *)
(* Unsigned.Laws.preservation *)
Lemma preservation
  : forall (x : W.T) (y : W.T),
      W.LessThanOrEqualTo x y
      -> Nat0.Fast.LessThanOrEqualTo (W.convert.into.nat0.fast x) (W.convert.into.nat0.fast y).
Proof.
  intros x y h.
  match (modus aequans (W.order.specification &x &y), &h) with | e | smaller end.
  - leibniz &e in |- *.
    ipso (disjoin (refl (W.convert.into.nat0.fast &y)), _).
  - ipso (disjoin _, (modus aequans (W.order.strict.specification &x &y), &smaller)).
Qed.

(* The order of the values is the order of the type. *)
(* Unsigned.Laws.reflection *)
Lemma reflection
  : forall (x : W.T) (y : W.T),
      Nat0.Fast.LessThanOrEqualTo (W.convert.into.nat0.fast x) (W.convert.into.nat0.fast y)
      -> W.LessThanOrEqualTo x y.
Proof.
  intros x y h.
  match &h with | e | smaller end.
  - let proof facto := modus aequans (W.order.specification &x &y),
      (disjoin (W.conversion.injectivity &e), _).
    ipso facto.
  - let proof facto := modus aequans (W.order.specification &x &y),
      (disjoin _, (modus aequans (W.order.strict.specification &x &y), &smaller)).
    ipso facto.
Qed.

Module bound. (* Unsigned.Laws.bound *)

(* A value above [W.Max] would be at least [W.Max + 1], the modulus. *)
(* Unsigned.Laws.bound.range *)
Theorem range
  : forall (x : W.T), (W.convert.into.nat0.fast x <= W.convert.into.nat0.fast W.Max)%nat0_fast.
Proof.
  intro x.
  lemma above : ~ (W.convert.into.nat0.fast W.Max < W.convert.into.nat0.fast x)%nat0_fast.
  {
    simpl (~ _) in |- *.
    intro g.
    let proof spec := W.maximum.specification.
    let proof bound := W.conversion.boundedness &x.
    mutatis mutandis in &g, &spec, &bound.
    let proof s :=
      Nat0.order.succession
        (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast W.Max))
        (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x)) &g.
    leibniz &spec in &s.
    ex (Nat0.order.strict.irreflexivity (Nat0.Positive (Nat.Fast.convert.into.nat W.modulus))
          (Closure.Reflexive.left.absorption &s &bound))
      quodlibet.
  }
  let proof facto := modus aequans
    (Closure.Reflexive.negation
      (W.convert.into.nat0.fast W.Max) (W.convert.into.nat0.fast &x)),
    &above.
  ipso facto.
Qed.

(* Unsigned.Laws.bound.lower *)
Theorem lower : forall (x : W.T), W.Zero <= x.
Proof.
  intro x.
  lemma low : (W.convert.into.nat0.fast W.Zero <= W.convert.into.nat0.fast x)%nat0_fast.
  {
    leibniz W.conversion.zero in |- *.
    match (W.convert.into.nat0.fast &x) with | | p end.
    - ipso (disjoin (refl 0%nat0_fast), _).
    - lemma facto : (0 < Nat0.Fast.Positive p)%nat0_fast.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &p.
        quod idem est.
      }
      ipso (disjoin _, &facto).
  }
  ipso (reflection W.Zero &x &low).
Qed.

(* Unsigned.Laws.bound.upper *)
Theorem upper : forall (x : W.T), x <= W.Max.
Proof.
  intro x.
  ipso (reflection &x W.Max (bound.range &x)).
Qed.

End bound. (* Unsigned.Laws.bound *)

Module overflow. (* Unsigned.Laws.overflow *)

Module addition. (* Unsigned.Laws.overflow.addition *)

(* A clear carry leaves the sum as it is, below the modulus; a set one takes
 * the modulus away, so the sum was at least the modulus.
 *)
(* Unsigned.Laws.overflow.addition.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.add.with'.carry 0 x y))%prod = 0%bit
      <-> (W.convert.into.nat0.fast x + W.convert.into.nat0.fast y
          < Nat0.Fast.Positive W.modulus)%nat0_fast.
Proof.
  intros x y.
  let proof s := W.flag.addition.specification &x &y.
  match ((pi_1 (W.add.with'.carry 0 &x &y))%prod) with | Zero | One end |- f.
  - let proof t
      : (W.convert.into.nat0.fast x + W.convert.into.nat0.fast y = W.convert.into.nat0.fast (x + y))%nat0_fast
      := &s.
    divide et impera.
    + intro e.
      leibniz &t in |- *.
      ipso (W.conversion.boundedness (&x + &y)).
    + intro h.
      quod idem est.
  - let proof t
      : (W.convert.into.nat0.fast x + W.convert.into.nat0.fast y
        = Nat0.Fast.Positive W.modulus * Nat0.Fast.Positive Nat.Fast.Unity
          + W.convert.into.nat0.fast (x + y))%nat0_fast
      := &s.
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive W.modulus)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      mutatis mutandis in &t, &h.
      let proof at_least :=
        Nat0.addition.right.order.extensivity
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast (&x + &y)))
          (Nat0.Positive (Nat.Fast.convert.into.nat W.modulus)).
      leibniz
        (Nat0.addition.commutativity
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast (&x + &y)))
          (Nat0.Positive (Nat.Fast.convert.into.nat W.modulus))),
        <- &t
        in &at_least.
      ex (Nat0.order.strict.irreflexivity (Nat0.Positive (Nat.Fast.convert.into.nat W.modulus))
            (Closure.Reflexive.left.absorption &at_least &h))
        quodlibet.
Qed.

(* Unsigned.Laws.overflow.addition.exactness *)
Theorem exactness
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.add.with'.carry 0 x y))%prod = 0%bit
      -> (W.convert.into.nat0.fast (x + y) = W.convert.into.nat0.fast x + W.convert.into.nat0.fast y)%nat0_fast.
Proof.
  intros x y f.
  let proof s := W.flag.addition.specification &x &y.
  leibniz &f in &s.
  let proof t
    : (W.convert.into.nat0.fast x + W.convert.into.nat0.fast y = W.convert.into.nat0.fast (x + y))%nat0_fast
    := &s.
  ipso &t.
Qed.

(* Two clear carries make both sums exact, and [Nat0.Fast]'s addition keeps
 * the order.
 *)
(* Unsigned.Laws.overflow.addition.monotonicity *)
Theorem monotonicity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (pi_1 (W.add.with'.carry 0 x y))%prod = 0%bit
      -> (pi_1 (W.add.with'.carry 0 x z))%prod = 0%bit
      -> y < z -> x + y < x + z.
Proof.
  intros x y z fy fz h.
  let proof g := modus aequans (W.order.strict.specification &y &z), &h.
  lemma s
    : (W.convert.into.nat0.fast x + W.convert.into.nat0.fast y
      < W.convert.into.nat0.fast x + W.convert.into.nat0.fast z)%nat0_fast.
  {
    mutatis mutandis in &g |- *.
    let proof facto := Nat0.addition.order.strict.monotonicity
      (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
      (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y))
      (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z)) &g.
    ipso facto.
  }
  leibniz <- (overflow.addition.exactness &x &y &fy), <- (overflow.addition.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (W.order.strict.specification (&x + &y) (&x + &z)), &s).
Qed.

End addition. (* Unsigned.Laws.overflow.addition *)

Module subtraction. (* Unsigned.Laws.overflow.subtraction *)

(* A clear borrow leaves [x] as [y] plus the difference, so [y <= x]; a set
 * one adds the modulus to [x], which [y] and a difference below the modulus
 * cannot reach when [y <= x].
 *)
(* Unsigned.Laws.overflow.subtraction.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.sub.with'.borrow 0 x y))%prod = 0%bit <-> y <= x.
Proof.
  intros x y.
  let proof s := W.flag.subtraction.specification &x &y.
  match ((pi_1 (W.sub.with'.borrow 0 &x &y))%prod) with | Zero | One end |- f.
  - let proof t
      : (W.convert.into.nat0.fast x + 0 = W.convert.into.nat0.fast y + W.convert.into.nat0.fast (x - y))%nat0_fast
      := &s.
    match (Nat0.Fast.addition.identity (W.convert.into.nat0.fast &x)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + intro e.
      lemma g : (W.convert.into.nat0.fast y <= W.convert.into.nat0.fast x)%nat0_fast.
      {
        leibniz &t in |- *.
        mutatis mutandis in |- *.
        leibniz
          (Nat0.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y))
            (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast (&x - &y))))
          in |- *.
        let proof facto := Nat0.addition.right.order.extensivity
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast (&x - &y)))
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y)).
        ipso facto.
      }
      ipso (reflection &y &x &g).
    + intro h.
      quod idem est.
  - let proof t
      : (W.convert.into.nat0.fast x + Nat0.Fast.Positive W.modulus * Nat0.Fast.Positive Nat.Fast.Unity
        = W.convert.into.nat0.fast y + W.convert.into.nat0.fast (x - y))%nat0_fast
      := &s.
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive W.modulus)) with | _ r end.
    leibniz &r in &t.
    divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof le := preservation &y &x &h.
      let proof lt := W.conversion.boundedness (&x - &y).
      mutatis mutandis in &t, &le, &lt.
      let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in *.
      let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in *.
      let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast (&x - &y)) in *.
      let m := Nat0.Positive (Nat.Fast.convert.into.nat W.modulus) in *.
      lemma g : (&b + &c < &a + &m)%n0.
      {
        let proof first := Nat0.addition.order.strict.monotonicity &b &c &m &lt.
        let proof second := Nat0.addition.order.monotonicity &m &b &a &le.
        leibniz (Nat0.addition.commutativity &m &b), (Nat0.addition.commutativity &m &a)
          in &second.
        ipso (Closure.Reflexive.right.absorption &first &second).
      }
      leibniz <- &t in &g.
      ex (Nat0.order.strict.irreflexivity (&a + &m)%n0 &g) quodlibet.
Qed.

(* Unsigned.Laws.overflow.subtraction.exactness *)
Theorem exactness
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.sub.with'.borrow 0 x y))%prod = 0%bit
      -> (W.convert.into.nat0.fast y + W.convert.into.nat0.fast (x - y) = W.convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x y f.
  let proof s := W.flag.subtraction.specification &x &y.
  leibniz &f in &s.
  let proof t
    : (W.convert.into.nat0.fast x + 0 = W.convert.into.nat0.fast y + W.convert.into.nat0.fast (x - y))%nat0_fast
    := &s.
  match (Nat0.Fast.addition.identity (W.convert.into.nat0.fast &x)) with | _ r end.
  leibniz &r in &t.
  ipso &t.
Qed.

End subtraction. (* Unsigned.Laws.overflow.subtraction *)

Module multiplication. (* Unsigned.Laws.overflow.multiplication *)

(* The flag is clear exactly when [Nat0.Fast.compare] puts the product of the
 * values below the modulus.
 *)
(* Unsigned.Laws.overflow.multiplication.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.mul.with'.overflow x y))%prod = 0%bit
      <-> (W.convert.into.nat0.fast x * W.convert.into.nat0.fast y
          < Nat0.Fast.Positive W.modulus)%nat0_fast.
Proof.
  intros x y.
  leibniz (W.flag.multiplication.specification &x &y) in |- *.
  let proof s :=
    Nat0.Fast.comparison.specification
      (W.convert.into.nat0.fast &x * W.convert.into.nat0.fast &y)%nat0_fast
      (Nat0.Fast.Positive W.modulus).
  match &s with | strict _ end.
  match (Nat0.Fast.compare (W.convert.into.nat0.fast &x * W.convert.into.nat0.fast &y)%nat0_fast
          (Nat0.Fast.Positive W.modulus))
    with | Less | Equal | Greater end |- c.
  - divide et impera.
    + intro e.
      ipso (modus aequans &strict, (refl Comparison.Less)).
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof l := modus aequans &strict, &h.
      ex &l quodlibet.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      let proof l := modus aequans &strict, &h.
      ex &l quodlibet.
Qed.

(* A clear flag puts the product below the modulus, where the remainder leaves
 * it as it is.
 *)
(* Unsigned.Laws.overflow.multiplication.exactness *)
Theorem exactness
  : forall (x : W.T) (y : W.T),
      (pi_1 (W.mul.with'.overflow x y))%prod = 0%bit
      -> (W.convert.into.nat0.fast (x * y)
          = W.convert.into.nat0.fast x * W.convert.into.nat0.fast y)%nat0_fast.
Proof.
  intros x y f.
  let proof h := modus aequans (overflow.multiplication.specification &x &y), &f.
  leibniz (W.conversion.multiplication &x &y) in |- *.
  mutatis mutandis in &h |- *.
  let proof facto := Nat0.modulo.identity
    (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x)
      * Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y))%n0
    (Nat.Fast.convert.into.nat W.modulus) &h.
  ipso facto.
Qed.

(* Two clear flags make both products exact, and a positive factor keeps the
 * order of [Nat0.Fast].
 *)
(* Unsigned.Laws.overflow.multiplication.monotonicity *)
Theorem monotonicity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (pi_1 (W.mul.with'.overflow x y))%prod = 0%bit
      -> (pi_1 (W.mul.with'.overflow x z))%prod = 0%bit
      -> W.Zero < x -> y < z -> x * y < x * z.
Proof.
  intros x y z fy fz hx h.
  let proof g := modus aequans (W.order.strict.specification &y &z), &h.
  let proof k := modus aequans (W.order.strict.specification W.Zero &x), &hx.
  leibniz W.conversion.zero in &k.
  lemma s
    : (W.convert.into.nat0.fast x * W.convert.into.nat0.fast y
      < W.convert.into.nat0.fast x * W.convert.into.nat0.fast z)%nat0_fast.
  {
    mutatis mutandis in &k, &g |- *.
    match (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x)) with | | p end.
    - ex (Nat0.order.strict.irreflexivity 0%n0 &k) quodlibet.
    - let proof facto := Nat0.multiplication.left.order.strict.monotonicity &p
        (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y))
        (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z)) &g.
      ipso facto.
  }
  leibniz
    <- (overflow.multiplication.exactness &x &y &fy),
    <- (overflow.multiplication.exactness &x &z &fz)
    in &s.
  ipso (modus aequans (W.order.strict.specification (&x * &y) (&x * &z)), &s).
Qed.

End multiplication. (* Unsigned.Laws.overflow.multiplication *)

End overflow. (* Unsigned.Laws.overflow *)

Module incrementation. (* Unsigned.Laws.incrementation *)

(* Away from [W.Max], the value is below the greatest, so one more is below
 * the modulus and the carry is clear.
 *)
(* Unsigned.Laws.incrementation.exactness *)
Theorem exactness
  : forall (x : W.T),
      ~ (x = W.Max) -> (W.convert.into.nat0.fast (x + W.One) = W.convert.into.nat0.fast x + 1)%nat0_fast.
Proof.
  intros x h.
  match (bound.range &x) with | same | smaller end.
  - ex (&h (W.conversion.injectivity &same)) quodlibet.
  - lemma below
      : (W.convert.into.nat0.fast x + W.convert.into.nat0.fast W.One
        < Nat0.Fast.Positive W.modulus)%nat0_fast.
    {
      leibniz W.conversion.one, <- W.maximum.specification in |- *.
      mutatis mutandis in &smaller |- *.
      leibniz
        (Nat0.addition.commutativity (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
          (Nat0.Positive Nat.One)),
        (Nat0.addition.commutativity (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast W.Max))
          (Nat0.Positive Nat.One))
        in |- *.
      let proof facto := Nat0.addition.order.strict.monotonicity (Nat0.Positive Nat.One)
        (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
        (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast W.Max)) &smaller.
      ipso facto.
    }
    let proof clear := modus aequans (overflow.addition.specification &x W.One), &below.
    let proof e := overflow.addition.exactness &x W.One &clear.
    leibniz W.conversion.one in &e.
    ipso &e.
Qed.

(* Unsigned.Laws.incrementation.extensivity *)
Theorem extensivity : forall (x : W.T), ~ (x = W.Max) -> x < x + W.One.
Proof.
  intros x h.
  lemma g : (W.convert.into.nat0.fast x < W.convert.into.nat0.fast x + 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  leibniz <- (incrementation.exactness &x &h) in &g.
  ipso (modus aequans (W.order.strict.specification &x (&x + W.One)), &g).
Qed.

(* [x < y] keeps [x] below [W.Max], so [x + 1] is exact and at most [y]. *)
(* Unsigned.Laws.incrementation.specification *)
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
    let proof r := Closure.Reflexive.right.absorption &g (bound.range &y).
    mutatis mutandis in &r.
    ex (Nat0.order.strict.irreflexivity
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast W.Max)) &r)
      quodlibet.
  }
  lemma s : (W.convert.into.nat0.fast x + 1 <= W.convert.into.nat0.fast y)%nat0_fast.
  {
    mutatis mutandis in &g |- *.
    let proof facto := Nat0.order.succession
      (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
      (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y)) &g.
    ipso facto.
  }
  lemma raised : (W.convert.into.nat0.fast (x + W.One) <= W.convert.into.nat0.fast y)%nat0_fast.
  {
    leibniz (incrementation.exactness &x &below) in |- *.
    ipso &s.
  }
  ipso (reflection (&x + W.One) &y &raised).
Qed.

(* Unsigned.Laws.incrementation.sufficiency *)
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
      (Nat0.Fast.order.strict.transitivity &g &l).
    ipso facto.
Qed.

End incrementation. (* Unsigned.Laws.incrementation *)

Module decrementation. (* Unsigned.Laws.decrementation *)

(* Away from [W.Zero], the value is at least one, so the borrow is clear and
 * one less, plus one, gives the value back.
 *)
(* Unsigned.Laws.decrementation.exactness *)
Theorem exactness
  : forall (x : W.T),
      ~ (x = W.Zero)
      -> (W.convert.into.nat0.fast (x - W.One) + 1 = W.convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  let proof low := preservation W.Zero &x (bound.lower &x).
  lemma above : (0 < W.convert.into.nat0.fast x)%nat0_fast.
  {
    match &low with | same | larger end.
    - ex (&h (symm (W.conversion.injectivity &same))) quodlibet.
    - leibniz W.conversion.zero in &larger.
      ipso &larger.
  }
  lemma at_least : (W.convert.into.nat0.fast W.One <= W.convert.into.nat0.fast x)%nat0_fast.
  {
    leibniz W.conversion.one in |- *.
    mutatis mutandis in &above |- *.
    let proof facto :=
      Nat0.order.succession 0%n0 (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
        &above.
    ipso facto.
  }
  let proof clear :=
    modus aequans (overflow.subtraction.specification &x W.One), (reflection W.One &x &at_least).
  let proof e := overflow.subtraction.exactness &x W.One &clear.
  leibniz
    W.conversion.one,
    (Nat0.Fast.addition.commutativity 1%nat0_fast (W.convert.into.nat0.fast (&x - W.One)))
    in &e.
  ipso &e.
Qed.

(* Unsigned.Laws.decrementation.extensivity *)
Theorem extensivity : forall (x : W.T), ~ (x = W.Zero) -> x - W.One < x.
Proof.
  intros x h.
  lemma g
    : (W.convert.into.nat0.fast (x - W.One) < W.convert.into.nat0.fast (x - W.One) + 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  leibniz (decrementation.exactness &x &h) in &g.
  ipso (modus aequans (W.order.strict.specification (&x - W.One) &x), &g).
Qed.

End decrementation. (* Unsigned.Laws.decrementation *)

Module order. (* Unsigned.Laws.order *)

Module strict. (* Unsigned.Laws.order.strict *)

(* Unsigned.Laws.order.strict.transitivity *)
Theorem transitivity
  : forall {x : W.T} {y : W.T} {z : W.T}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  let proof g1 := modus aequans (W.order.strict.specification &x &y), &h1.
  let proof g2 := modus aequans (W.order.strict.specification &y &z), &h2.
  let proof facto := modus aequans (W.order.strict.specification &x &z),
    (Nat0.Fast.order.strict.transitivity &g1 &g2).
  ipso facto.
Qed.

End strict. (* Unsigned.Laws.order.strict *)

End order. (* Unsigned.Laws.order *)

Module comparison. (* Unsigned.Laws.comparison *)

(* Unsigned.Laws.comparison.specification *)
Theorem specification
  : forall (x : W.T) (y : W.T),
      (W.compare x y = Comparison.Less <-> x < y) /\ (W.compare x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.
  leibniz (W.conversion.comparison &x &y) in |- *.
  let proof s :=
    Nat0.Fast.comparison.specification (W.convert.into.nat0.fast &x) (W.convert.into.nat0.fast &y).
  match &s with | strict equality end.
  divide et impera.
  - divide et impera.
    + intro c.
      ipso (modus aequans (W.order.strict.specification &x &y), (modus aequans &strict, &c)).
    + intro h.
      ipso (modus aequans &strict, (modus aequans (W.order.strict.specification &x &y), &h)).
  - divide et impera.
    + intro c.
      ipso (W.conversion.injectivity (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru W.convert.into.nat0.fast, &e)).
Qed.

(* Unsigned.Laws.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : W.T) (y : W.T), W.compare x y = Comparison.transpose (W.compare y x).
Proof.
  intros x y.
  leibniz (W.conversion.comparison &x &y), (W.conversion.comparison &y &x) in |- *.
  ipso (Nat0.Fast.comparison.antisymmetry (W.convert.into.nat0.fast &x) (W.convert.into.nat0.fast &y)).
Qed.

End comparison. (* Unsigned.Laws.comparison *)

End Laws. (* Unsigned.Laws *)
