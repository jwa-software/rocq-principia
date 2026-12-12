(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sub.

(* A fixed-width integer whose arithmetic wraps modulo [modulus], read as a
 * value below it through [convert.into.nat0.fast]. Each [Parameter] is a field that
 * every width fills, not an axiom; they are [Inline], so the laws a width
 * includes are stated with its own operations and instances, such as [U8.add]
 * and [U8.T_add], and [leibniz] can rewrite with them.
 *)
Module Type Width. (* Modular.Width *)

(* Modular.Width.T *)
Parameter Inline T : \Universe.
(* Modular.Width.Zero *)
Parameter Inline Zero : T.
(* Modular.Width.One *)
Parameter Inline One : T.

Module convert. (* Modular.Width.convert *)

Module into. (* Modular.Width.convert.into *)

Module nat0. (* Modular.Width.convert.into.nat0 *)

(* Modular.Width.convert.into.nat0.fast *)
Parameter Inline fast : T -> \Nat0.Fast.

End nat0. (* Modular.Width.convert.into.nat0 *)

End into. (* Modular.Width.convert.into *)

End convert. (* Modular.Width.convert *)

(* Modular.Width.add *)
Parameter Inline add : T -> T -> T.
(* Modular.Width.Add_instance *)
Parameter Inline Add_instance : Add T T T.
#[local]
Existing Instance Add_instance.
(* Modular.Width.sub *)
Parameter Inline sub : T -> T -> T.
(* Modular.Width.Sub_instance *)
Parameter Inline Sub_instance : Sub T T T.
#[local]
Existing Instance Sub_instance.
(* Modular.Width.negate *)
Parameter Inline negate : T -> T.
(* Modular.Width.Negate_instance *)
Parameter Inline Negate_instance : Negate T T.
#[local]
Existing Instance Negate_instance.
(* Modular.Width.mul *)
Parameter Inline mul : T -> T -> T.
(* Modular.Width.Mul_instance *)
Parameter Inline Mul_instance : Mul T T T.
#[local]
Existing Instance Mul_instance.
(* Modular.Width.modulus *)
Parameter Inline modulus : \Nat.Fast.

Module Law. (* Modular.Width.Law *)

(* Each word of the arithmetic is the width's operation. *)
Module addition. (* Modular.Width.Law.addition *)

(* Modular.Width.Law.addition.specification *)
Parameter specification : \forall (x : T) (y : T), x \add y = add x y.

End addition. (* Modular.Width.Law.addition *)

Module subtraction. (* Modular.Width.Law.subtraction *)

(* Modular.Width.Law.subtraction.specification *)
Parameter specification : \forall (x : T) (y : T), x \sub y = sub x y.

End subtraction. (* Modular.Width.Law.subtraction *)

Module negation. (* Modular.Width.Law.negation *)

(* Modular.Width.Law.negation.specification *)
Parameter specification : \forall (x : T), \negate x = negate x.

End negation. (* Modular.Width.Law.negation *)

Module multiplication. (* Modular.Width.Law.multiplication *)

(* Modular.Width.Law.multiplication.specification *)
Parameter specification : \forall (x : T) (y : T), x \mul y = mul x y.


End multiplication. (* Modular.Width.Law.multiplication *)

Module conversion. (* Modular.Width.Law.conversion *)

(* Modular.Width.Law.conversion.zero *)
Parameter zero
  : convert.into.nat0.fast Zero = 0%nat0_fast.
(* Modular.Width.Law.conversion.one *)
Parameter one
  : convert.into.nat0.fast One = 1%nat0_fast.
(* Modular.Width.Law.conversion.boundedness *)
Parameter boundedness
  : \forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
(* Modular.Width.Law.conversion.injectivity *)
Parameter injectivity
  : \forall {x : T} {y : T}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
(* Modular.Width.Law.conversion.addition *)
Parameter addition
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (add x y)
        = (convert.into.nat0.fast x \add convert.into.nat0.fast y) \modulo modulus).
(* Modular.Width.Law.conversion.subtraction *)
Parameter subtraction
  : \forall (x : T) (y : T),
      ((convert.into.nat0.fast (sub x y) \add convert.into.nat0.fast y) \modulo modulus
        = convert.into.nat0.fast x).
(* Modular.Width.Law.conversion.negation *)
Parameter negation
  : \forall (x : T),
      ((convert.into.nat0.fast (negate x) \add convert.into.nat0.fast x) \modulo modulus
        = 0)%nat0_fast.
(* Modular.Width.Law.conversion.multiplication *)
Parameter multiplication
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (mul x y)
        = (convert.into.nat0.fast x \mul convert.into.nat0.fast y) \modulo modulus).

End conversion. (* Modular.Width.Law.conversion *)

End Law. (* Modular.Width.Law *)

End Width. (* Modular.Width *)

Module Law. (* Modular.Law *)

Module remainder. (* Modular.Law.remainder *)

(* A number below [d] is its own remainder by [d]. *)
(* Modular.Law.remainder.identity *)
Theorem identity
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast),
      (n < Nat0.Fast.Positive d)%nat0_fast -> (n \modulo d) = n.
Proof.
  intros n d h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &h |- *.
  ipso (Nat0.Law.modulo.identity _ _ &h).
Qed.

End remainder. (* Modular.Law.remainder *)

Module divisor. (* Modular.Law.divisor *)

(* Modular.Law.divisor.positivity *)
Theorem positivity : \forall (d : \Nat.Fast), (0 < Nat0.Fast.Positive d)%nat0_fast.
Proof.
  intro d.
  unfold Nat0.Fast.LessThan in |- *.
  exists &d.
  quod idem est.
Qed.

End divisor. (* Modular.Law.divisor *)

Module sum. (* Modular.Law.sum *)

(* A sum below twice [d] is its remainder by [d], plus [d] when the sum is
 * not below [d].
 *)
(* Modular.Law.sum.wrapping *)
Theorem wrapping
  : \forall (s : \Nat0.Fast) (d : \Nat.Fast),
      (s < Nat0.Fast.Positive d \add Nat0.Fast.Positive d)%nat0_fast ->
      s
      = (Bit.convert.into.nat0.fast
          match (s <=> (Nat0.Fast.Positive d)) with
          | Comparison.Less    => 0%bit
          | Comparison.Equal   => 1%bit
          | Comparison.Greater => 1%bit
          end
        \mul Nat0.Fast.Positive d
        \add s \modulo d)%nat0_fast.
Proof.
  intros s d h.
  lemma unary
    : \forall (n : \Nat0) (k : \Nat),
        (n < Nat0.Positive k \add Nat0.Positive k)%n0 ->
        \neg (n < Nat0.Positive k)%n0 ->
        (n = Nat0.Positive k \add (n \modulo k)).
  {
    intros n k below above.
    let proof least := modus aequans (Closure.Reflexive.Law.negation &n (Nat0.Positive &k)), &above.
    let proof split := Nat0.Law.subtraction.saturating.specification &least.
    lemma small : (Nat0.sub.saturating &n (Nat0.Positive &k) < Nat0.Positive &k)%n0.
    {
      lemma wide
        : (Nat0.Positive &k \add Nat0.sub.saturating &n (Nat0.Positive &k)
            < Nat0.Positive &k \add Nat0.Positive &k)%n0.
      {
        leibniz &split in |- *.
        ipso &below.
      }
      ipso (Nat0.Law.addition.order.strict.cancellation _ _ _ &wide).
    }
    lemma sum
      : ((Nat0.Positive Nat.One \mul Nat0.Positive &k)
          \add Nat0.sub.saturating &n (Nat0.Positive &k) = &n).
    {
      leibniz (Nat0.Law.multiplication.left.identity (Nat0.Positive &k)) in |- *.
      ipso &split.
    }
    match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &small)) with | _ rest end.
    leibniz &rest in |- *.
    ipso &split.
  }
  lemma wrapped
    : \neg (s < Nat0.Fast.Positive d)%nat0_fast -> (s = Nat0.Fast.Positive d \add s \modulo d).
  {
    intro above.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &h, &above |- *.
    ipso (&unary _ _ &h &above).
  }
  let proof spec := Ordered.Law.comparison.specification &s (Nat0.Fast.Positive &d).
  match &spec with | strict _ end.
  match (&s <=> (Nat0.Fast.Positive &d)) with | Less | Equal | Greater end |- c.
  - let proof less := modus aequans &strict, (refl Comparison.Less).
    leibniz (remainder.identity &s &d &less) in |- *.
    quod idem est.
  - lemma above : \neg (s < Nat0.Fast.Positive d)%nat0_fast.
    {
      unfold (\neg _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&wrapped &above).
  - lemma above : \neg (s < Nat0.Fast.Positive d)%nat0_fast.
    {
      unfold (\neg _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&wrapped &above).
Qed.

End sum. (* Modular.Law.sum *)

Module difference. (* Modular.Law.difference *)

(* A difference taken with [d] lent: where [x] is below [t] the loan stays,
 * and elsewhere the remainder by [d] gives it back.
 *)
(* Modular.Law.difference.wrapping *)
Theorem wrapping
  : \forall (x : \Nat0.Fast) (t : \Nat0.Fast) (d : \Nat.Fast),
      (x < Nat0.Fast.Positive d)%nat0_fast ->
      (t <= Nat0.Fast.Positive d)%nat0_fast ->
      (x
        \add Bit.convert.into.nat0.fast
            match (x <=> t) with
            | Comparison.Less    => 1%bit
            | Comparison.Equal   => 0%bit
            | Comparison.Greater => 0%bit
            end
          \mul Nat0.Fast.Positive d
        = t \add Nat0.Fast.sub.saturating (x \add Nat0.Fast.Positive d) t \modulo d)%nat0_fast.
Proof.
  intros x t d small bound.
  lemma reach
    : \forall (a : \Nat0) (b : \Nat0) (k : \Nat),
        (b <= Nat0.Positive k)%n0 -> (b <= a \add Nat0.Positive k)%n0.
  {
    intros a b k le.
    ipso
      (Closure.Reflexive.Law.transitivity _ _ _ &le
        (Nat0.Law.addition.right.order.extensivity &a (Nat0.Positive &k))).
  }
  lemma lent
    : \forall (a : \Nat0) (b : \Nat0) (k : \Nat),
        (b <= Nat0.Positive k)%n0 ->
        (a < b)%n0 ->
        (a \add Nat0.Positive k
          = b \add (Nat0.sub.saturating (a \add Nat0.Positive k) b \modulo k)).
  {
    intros a b k le less.
    let proof split := Nat0.Law.subtraction.saturating.specification (&reach &a &b &k &le).
    lemma rest : (Nat0.sub.saturating (&a \add Nat0.Positive &k) &b < Nat0.Positive &k)%n0.
    {
      lemma wide
        : (&b \add Nat0.sub.saturating (&a \add Nat0.Positive &k) &b < &b \add Nat0.Positive &k)%n0.
      {
        leibniz
          -> &split,
          -> (Nat0.Law.addition.commutativity &a (Nat0.Positive &k)),
          -> (Nat0.Law.addition.commutativity &b (Nat0.Positive &k))
          in |- *.
        ipso (Nat0.Law.addition.order.strict.monotonicity (Nat0.Positive &k) &a &b &less).
      }
      ipso (Nat0.Law.addition.order.strict.cancellation _ _ _ &wide).
    }
    leibniz (Nat0.Law.modulo.identity _ _ &rest) in |- *.
    ipso &split.
  }
  lemma kept
    : \forall (a : \Nat0) (b : \Nat0) (k : \Nat),
        (a < Nat0.Positive k)%n0 ->
        (b <= Nat0.Positive k)%n0 ->
        \neg (a < b)%n0 ->
        (a = b \add (Nat0.sub.saturating (a \add Nat0.Positive k) b \modulo k)).
  {
    intros a b k low le above.
    let proof least := modus aequans (Closure.Reflexive.Law.negation &a &b), &above.
    let proof near := Nat0.Law.subtraction.saturating.specification &least.
    let proof far := Nat0.Law.subtraction.saturating.specification (&reach &a &b &k &le).
    lemma rest : (Nat0.sub.saturating &a &b < Nat0.Positive &k)%n0.
    {
      lemma under : (Nat0.sub.saturating &a &b <= &a)%n0.
      {
        let proof wide
          := Nat0.Law.addition.right.order.extensivity &b (Nat0.sub.saturating &a &b).
        leibniz &near in &wide.
        ipso &wide.
      }
      ipso (Closure.Reflexive.Law.left.absorption &under &low).
    }
    lemma whole
      : (&b \add Nat0.sub.saturating (&a \add Nat0.Positive &k) &b
          = &b \add (Nat0.Positive &k \add Nat0.sub.saturating &a &b)).
    {
      leibniz?
        &far,
        (Nat0.Law.addition.commutativity (Nat0.Positive &k) (Nat0.sub.saturating &a &b)),
        (Nat0.Law.addition.associativity &b (Nat0.sub.saturating &a &b) (Nat0.Positive &k)),
        &near
        in |- *.
      quod idem est.
    }
    lemma sum
      : ((Nat0.Positive Nat.One \mul Nat0.Positive &k) \add Nat0.sub.saturating &a &b
          = Nat0.sub.saturating (&a \add Nat0.Positive &k) &b).
    {
      leibniz (Nat0.Law.multiplication.left.identity (Nat0.Positive &k)) in |- *.
      ipso (Nat0.Law.addition.left.cancellation &whole).
    }
    match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &rest)) with | _ remainder end.
    leibniz &remainder in |- *.
    ipso &near.
  }
  lemma returned
    : \neg (x < t)%nat0_fast ->
      (x \add Bit.convert.into.nat0.fast 0%bit \mul Nat0.Fast.Positive d
        = t \add Nat0.Fast.sub.saturating (x \add Nat0.Fast.Positive d) t \modulo d)%nat0_fast.
  {
    intro above.
    lemma facto
      : (x = t \add Nat0.Fast.sub.saturating (x \add Nat0.Fast.Positive d) t \modulo d).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &small, &bound, &above |- *.
      ipso (&kept _ _ _ &small &bound &above).
    }
    match (Nat0.Fast.Law.addition.identity &x) with | _ right end.
    lemma shape
      : (x \add Bit.convert.into.nat0.fast 0%bit \mul Nat0.Fast.Positive d = x)%nat0_fast.
    {
      ipso &right.
    }
    leibniz &shape in |- *.
    ipso facto.
  }
  let proof spec := Ordered.Law.comparison.specification &x &t.
  match &spec with | strict _ end.
  match (&x <=> &t) with | Less | Equal | Greater end |- c.
  - let proof less := modus aequans &strict, (refl Comparison.Less).
    lemma facto
      : (x \add Nat0.Fast.Positive d
          = t \add Nat0.Fast.sub.saturating (x \add Nat0.Fast.Positive d) t \modulo d).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound, &less |- *.
      ipso (&lent _ _ _ &bound &less).
    }
    ipso facto.
  - lemma above : \neg (x < t)%nat0_fast.
    {
      unfold (\neg _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&returned &above).
  - lemma above : \neg (x < t)%nat0_fast.
    {
      unfold (\neg _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&returned &above).
Qed.

End difference. (* Modular.Law.difference *)

Module predecessor. (* Modular.Law.predecessor *)

(* One below a positive number is below it, and one more gives it back. *)
(* Modular.Law.predecessor.specification *)
Theorem specification
  : \forall (d : \Nat.Fast),
      (Nat0.Fast.sub.saturating (Nat0.Fast.Positive d) 1 < Nat0.Fast.Positive d
      \Conjunction Nat0.Fast.sub.saturating (Nat0.Fast.Positive d) 1 \add 1
        = Nat0.Fast.Positive d)%nat0_fast.
Proof.
  intro d.
  lemma unary
    : \forall (k : \Nat),
        (Nat0.sub.saturating (Nat0.Positive k) (Nat0.Positive Nat.One) < Nat0.Positive k
        \Conjunction Nat0.sub.saturating (Nat0.Positive k) (Nat0.Positive Nat.One)
                      \add Nat0.Positive Nat.One
                      = Nat0.Positive k)%n0.
  {
    intro k.
    let proof least
      : (Nat0.Positive Nat.One <= Nat0.Positive &k)%n0
      :=
        Nat0.Law.order.succession Nat0.Zero (Nat0.Positive &k)
          (Nat0.Law.positive.order.positivity &k).
    let proof split := Nat0.Law.subtraction.saturating.specification &least.
    leibniz
      (Nat0.Law.addition.commutativity
        (Nat0.Positive Nat.One)
        (Nat0.sub.saturating (Nat0.Positive &k) (Nat0.Positive Nat.One)))
      in &split.
    divide et impera.
    - let proof next
        := modus aequans
            (Nat0.Law.order.discreteness
              (Nat0.sub.saturating (Nat0.Positive &k) (Nat0.Positive Nat.One))
              (Nat0.sub.saturating (Nat0.Positive &k) (Nat0.Positive Nat.One))),
            (Closure.Reflexive.Law.reflexivity
              (Nat0.sub.saturating (Nat0.Positive &k) (Nat0.Positive Nat.One))).
      leibniz &split in &next.
      ipso &next.
    - ipso &split.
  }
  divide et impera.
  - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    match (&unary (Nat.Fast.convert.into.nat &d)) with | below _ end.
    ipso &below.
  - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    match (&unary (Nat.Fast.convert.into.nat &d)) with | _ sum end.
    ipso &sum.
Qed.

End predecessor. (* Modular.Law.predecessor *)

(* The laws of addition, subtraction and multiplication, each read through
 * [convert.into.nat0.fast] modulo [modulus].
 *)
Module arithmetic (W : Width). (* Modular.Law.arithmetic *)

(* The arithmetic that [W] gives. *)
#[local]
Existing Instance W.Add_instance.
#[local]
Existing Instance W.Sub_instance.
#[local]
Existing Instance W.Negate_instance.
#[local]
Existing Instance W.Mul_instance.

Module addition. (* Modular.Law.arithmetic.addition *)

(* Modular.Law.arithmetic.addition.associativity *)
Theorem associativity
  : \forall (x : W.T) (y : W.T) (z : W.T), (x \add y) \add z = x \add (y \add z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast ((&x \add &y) \add &z)
    = W.convert.into.nat0.fast (&x \add (&y \add &z)).
  {
    leibniz
      -> (W.Law.addition.specification &x &y),
      -> (W.Law.addition.specification (W.add &x &y) &z),
      -> (W.Law.addition.specification &y &z),
      -> (W.Law.addition.specification &x (W.add &y &z)),
      -> (W.Law.conversion.addition (W.add &x &y) &z),
      -> (W.Law.conversion.addition &x &y),
      -> (W.Law.conversion.addition &x (W.add &y &z)),
      -> (W.Law.conversion.addition &y &z)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    leibniz
      -> (Nat0.Law.modulo.sum.left.absorption (&a \add &b) &c &d),
      -> (Nat0.Law.modulo.sum.right.absorption &a (&b \add &c) &d),
      -> (Nat0.Law.addition.associativity &a &b &c)
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

(* Modular.Law.arithmetic.addition.commutativity *)
Theorem commutativity : \forall (x : W.T) (y : W.T), x \add y = y \add x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast (&x \add &y) = W.convert.into.nat0.fast (&y \add &x).
  {
    leibniz
      -> (W.Law.addition.specification &x &y),
      -> (W.Law.addition.specification &y &x),
      -> (W.Law.conversion.addition &x &y),
      -> (W.Law.conversion.addition &y &x),
      ->
        (Nat0.Fast.Law.addition.commutativity (W.convert.into.nat0.fast &x)
          (W.convert.into.nat0.fast &y))
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

(* Modular.Law.arithmetic.addition.identity *)
Theorem identity : \forall (x : W.T), (W.Zero \add x = x) \Conjunction (x \add W.Zero = x).
Proof.
  intros x.
  lemma left : W.Zero \add &x = &x.
  {
    lemma facto : W.convert.into.nat0.fast (W.Zero \add &x) = W.convert.into.nat0.fast &x.
    {
      match (Nat0.Fast.Law.addition.identity (W.convert.into.nat0.fast &x)) with | left _ end.
      leibniz
        -> (W.Law.addition.specification W.Zero &x),
        -> (W.Law.conversion.addition W.Zero &x),
        -> W.Law.conversion.zero,
        -> &left
        in |- *.
      let proof bound := W.Law.conversion.boundedness &x.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
      ipso
        (Nat0.Law.modulo.identity
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
          (Nat.Fast.convert.into.nat W.modulus) &bound).
    }
    ipso (W.Law.conversion.injectivity &facto).
  }
  divide et impera.
  - ipso &left.
  - leibniz (addition.commutativity &x W.Zero) in |- *.
    ipso &left.
Qed.

(* Modular.Law.arithmetic.addition.inverse *)
Theorem inverse : \forall (x : W.T),
  ((\negate x) \add x = W.Zero) \Conjunction (x \add (\negate x) = W.Zero).
Proof.
  intros x.
  lemma left : (\negate &x) \add &x = W.Zero.
  {
    lemma facto : W.convert.into.nat0.fast ((\negate &x) \add &x) = W.convert.into.nat0.fast W.Zero.
    {
      leibniz
        -> (W.Law.negation.specification &x),
        -> (W.Law.addition.specification (W.negate &x) &x),
        -> (W.Law.conversion.addition (W.negate &x) &x),
        -> W.Law.conversion.zero
        in |- *.
      ipso (W.Law.conversion.negation &x).
    }
    ipso (W.Law.conversion.injectivity &facto).
  }
  divide et impera.
  - ipso &left.
  - leibniz (addition.commutativity &x (\negate &x)) in |- *.
    ipso &left.
Qed.

Module inversion. (* Modular.Law.arithmetic.addition.inversion *)

(* The subtraction ripples a borrow, so this is read through the values
 * modulo [W.modulus], as the other laws are.
 *)
(* Modular.Law.arithmetic.addition.inversion.subtraction *)
Theorem subtraction : \forall (x : W.T) (y : W.T), (x \sub y) \add y = x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast ((&x \sub &y) \add &y) = W.convert.into.nat0.fast &x.
  {
    leibniz
      -> (W.Law.subtraction.specification &x &y),
      -> (W.Law.addition.specification (W.sub &x &y) &y),
      -> (W.Law.conversion.addition (W.sub &x &y) &y)
      in |- *.
    ipso (W.Law.conversion.subtraction &x &y).
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

End inversion. (* Modular.Law.arithmetic.addition.inversion *)

End addition. (* Modular.Law.arithmetic.addition *)

Module subtraction. (* Modular.Law.arithmetic.subtraction *)

(* Adding [\negate y] to both sides of [addition.inversion.subtraction]. *)
(* Modular.Law.arithmetic.subtraction.specification *)
Theorem specification : \forall (x : W.T) (y : W.T), x \sub y = x \add (\negate y).
Proof.
  intros x y.
  let proof shifted
    : ((&x \sub &y) \add &y) \add (\negate &y) = &x \add (\negate &y)
    := congru (\fun (z : W.T) . z \add (\negate &y)), (addition.inversion.subtraction &x &y).
  match (addition.inverse &y) with | _ r end.
  match (addition.identity (&x \sub &y)) with | _ i end.
  leibniz
    -> (addition.associativity (&x \sub &y) &y (\negate &y)),
    -> &r,
    -> &i
    in &shifted.
  ipso &shifted.
Qed.

Module inversion. (* Modular.Law.arithmetic.subtraction.inversion *)

(* Modular.Law.arithmetic.subtraction.inversion.addition *)
Theorem addition : \forall (x : W.T) (y : W.T), (x \add y) \sub y = x.
Proof.
  intros x y.
  match (addition.inverse &y) with | _ r end.
  match (addition.identity &x) with | _ i end.
  leibniz
    -> (subtraction.specification (&x \add &y) &y),
    -> (addition.associativity &x &y (\negate &y)),
    -> &r,
    -> &i
    in |- *.
  quod idem est.
Qed.

End inversion. (* Modular.Law.arithmetic.subtraction.inversion *)

Module right. (* Modular.Law.arithmetic.subtraction.right *)

(* Modular.Law.arithmetic.subtraction.right.identity *)
Theorem identity : \forall (x : W.T), x \sub W.Zero = x.
Proof.
  intros x.
  match (addition.identity (&x \sub W.Zero)) with | _ i end.
  leibniz (symm &i) in |- *.
  ipso (addition.inversion.subtraction &x W.Zero).
Qed.

End right. (* Modular.Law.arithmetic.subtraction.right *)

End subtraction. (* Modular.Law.arithmetic.subtraction *)

Module multiplication. (* Modular.Law.arithmetic.multiplication *)

(* Modular.Law.arithmetic.multiplication.associativity *)
Theorem associativity
  : \forall (x : W.T) (y : W.T) (z : W.T), (x \mul y) \mul z = x \mul (y \mul z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast ((&x \mul &y) \mul &z)
    = W.convert.into.nat0.fast (&x \mul (&y \mul &z)).
  {
    leibniz
      -> (W.Law.multiplication.specification &x &y),
      -> (W.Law.multiplication.specification (W.mul &x &y) &z),
      -> (W.Law.multiplication.specification &y &z),
      -> (W.Law.multiplication.specification &x (W.mul &y &z)),
      -> (W.Law.conversion.multiplication (W.mul &x &y) &z),
      -> (W.Law.conversion.multiplication &x &y),
      -> (W.Law.conversion.multiplication &x (W.mul &y &z)),
      -> (W.Law.conversion.multiplication &y &z)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    leibniz
      -> (Nat0.Law.modulo.product.left.absorption (&a \mul &b) &c &d),
      -> (Nat0.Law.modulo.product.right.absorption &a (&b \mul &c) &d),
      -> (Nat0.Law.multiplication.associativity &a &b &c)
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

(* Modular.Law.arithmetic.multiplication.commutativity *)
Theorem commutativity : \forall (x : W.T) (y : W.T), x \mul y = y \mul x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast (&x \mul &y) = W.convert.into.nat0.fast (&y \mul &x).
  {
    leibniz
      -> (W.Law.multiplication.specification &x &y),
      -> (W.Law.multiplication.specification &y &x),
      -> (W.Law.conversion.multiplication &x &y),
      -> (W.Law.conversion.multiplication &y &x),
      ->
        (Nat0.Fast.Law.multiplication.commutativity (W.convert.into.nat0.fast &x)
          (W.convert.into.nat0.fast &y))
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

(* Modular.Law.arithmetic.multiplication.identity *)
Theorem identity : \forall (x : W.T), (W.One \mul x = x) \Conjunction (x \mul W.One = x).
Proof.
  intros x.
  lemma left : W.One \mul &x = &x.
  {
    lemma facto : W.convert.into.nat0.fast (W.One \mul &x) = W.convert.into.nat0.fast &x.
    {
      match (Nat0.Fast.Law.multiplication.identity (W.convert.into.nat0.fast &x)) with | left _ end.
      leibniz
        -> (W.Law.multiplication.specification W.One &x),
        -> (W.Law.conversion.multiplication W.One &x),
        -> W.Law.conversion.one,
        -> &left
        in |- *.
      let proof bound := W.Law.conversion.boundedness &x.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &bound |- *.
      ipso
        (Nat0.Law.modulo.identity
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
          (Nat.Fast.convert.into.nat W.modulus) &bound).
    }
    ipso (W.Law.conversion.injectivity &facto).
  }
  divide et impera.
  - ipso &left.
  - leibniz (multiplication.commutativity &x W.One) in |- *.
    ipso &left.
Qed.

(* Modular.Law.arithmetic.multiplication.annihilativity *)
Theorem annihilativity : \forall (x : W.T),
  (W.Zero \mul x = W.Zero) \Conjunction (x \mul W.Zero = W.Zero).
Proof.
  intros x.
  lemma right : &x \mul W.Zero = W.Zero.
  {
    lemma facto : W.convert.into.nat0.fast (&x \mul W.Zero) = W.convert.into.nat0.fast W.Zero.
    {
      match (Nat0.Fast.Law.multiplication.annihilativity (W.convert.into.nat0.fast &x)) with | _ r
        end.
      lemma positive : (0 < Nat0.Fast.Positive W.modulus)%nat0_fast.
      {
        unfold Nat0.Fast.LessThan in |- *.
        exists W.modulus.
        quod idem est.
      }
      leibniz
        -> (W.Law.multiplication.specification &x W.Zero),
        -> (W.Law.conversion.multiplication &x W.Zero),
        -> W.Law.conversion.zero,
        -> &r
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &positive |- *.
      ipso (Nat0.Law.modulo.identity Nat0.Zero (Nat.Fast.convert.into.nat W.modulus) &positive).
    }
    ipso (W.Law.conversion.injectivity &facto).
  }
  divide et impera.
  - leibniz (multiplication.commutativity W.Zero &x) in |- *.
    ipso &right.
  - ipso &right.
Qed.

Module left. (* Modular.Law.arithmetic.multiplication.left *)

Module distributivity. (* Modular.Law.arithmetic.multiplication.left.distributivity *)

Module over. (* Modular.Law.arithmetic.multiplication.left.distributivity.over *)

(* Modular.Law.arithmetic.multiplication.left.distributivity.over.addition *)
Theorem addition
  : \forall (x : W.T) (y : W.T) (z : W.T), x \mul (y \add z) = (x \mul y) \add (x \mul z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast (&x \mul (&y \add &z))
    = W.convert.into.nat0.fast ((&x \mul &y) \add (&x \mul &z)).
  {
    leibniz
      -> (W.Law.addition.specification &y &z),
      -> (W.Law.multiplication.specification &x (W.add &y &z)),
      -> (W.Law.multiplication.specification &x &y),
      -> (W.Law.multiplication.specification &x &z),
      -> (W.Law.addition.specification (W.mul &x &y) (W.mul &x &z)),
      -> (W.Law.conversion.multiplication &x (W.add &y &z)),
      -> (W.Law.conversion.addition &y &z),
      -> (W.Law.conversion.addition (W.mul &x &y) (W.mul &x &z)),
      -> (W.Law.conversion.multiplication &x &y),
      -> (W.Law.conversion.multiplication &x &z)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    match (Nat0.Law.multiplication.distributivity.over.addition &a &b &c) with | spread _ end.
    leibniz
      -> (Nat0.Law.modulo.product.right.absorption &a (&b \add &c) &d),
      -> &spread,
      -> (Nat0.Law.modulo.sum.left.absorption (&a \mul &b) ((&a \mul &c) \modulo &d) &d),
      -> (Nat0.Law.modulo.sum.right.absorption (&a \mul &b) (&a \mul &c) &d)
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

End over. (* Modular.Law.arithmetic.multiplication.left.distributivity.over *)

End distributivity. (* Modular.Law.arithmetic.multiplication.left.distributivity *)

(* [(\negate x) \mul y \add x \mul y] is [y \mul ((\negate x) \add x)], which is zero, so
 * [(\negate x) \mul y] is the inverse of [x \mul y].
 *)
(* Modular.Law.arithmetic.multiplication.left.negation *)
Theorem negation : \forall (x : W.T) (y : W.T), (\negate x) \mul y = \negate (x \mul y).
Proof.
  intros x y.
  lemma sum : (\negate &x) \mul &y \add &x \mul &y = W.Zero.
  {
    leibniz?
      (multiplication.commutativity (\negate &x) &y),
      (multiplication.commutativity &x &y),
      (multiplication.left.distributivity.over.addition &y (\negate &x) &x)
      in |- *.
    match (addition.inverse &x) with | l _ end.
    leibniz &l in |- *.
    match (multiplication.annihilativity &y) with | _ r end.
    ipso &r.
  }
  match (addition.identity ((\negate &x) \mul &y)) with | _ i end.
  leibniz (symm &i) in |- *.
  match (addition.inverse (&x \mul &y)) with | _ r end.
  leibniz (symm &r) in |- *.
  leibniz?
    (addition.associativity ((\negate &x) \mul &y) (&x \mul &y) (\negate (&x \mul &y))),
    &sum
    in |- *.
  match (addition.identity (\negate (&x \mul &y))) with | l _ end.
  ipso &l.
Qed.

End left. (* Modular.Law.arithmetic.multiplication.left *)

Module right. (* Modular.Law.arithmetic.multiplication.right *)

Module distributivity. (* Modular.Law.arithmetic.multiplication.right.distributivity *)

Module over. (* Modular.Law.arithmetic.multiplication.right.distributivity.over *)

(* Modular.Law.arithmetic.multiplication.right.distributivity.over.addition *)
Theorem addition
  : \forall (x : W.T) (y : W.T) (z : W.T), (y \add z) \mul x = (y \mul x) \add (z \mul x).
Proof.
  intros x y z.
  leibniz
    -> (multiplication.commutativity (&y \add &z) &x),
    -> (multiplication.commutativity &y &x),
    -> (multiplication.commutativity &z &x)
    in |- *.
  ipso (multiplication.left.distributivity.over.addition &x &y &z).
Qed.

End over. (* Modular.Law.arithmetic.multiplication.right.distributivity.over *)

End distributivity. (* Modular.Law.arithmetic.multiplication.right.distributivity *)

(* Modular.Law.arithmetic.multiplication.right.negation *)
Theorem negation : \forall (x : W.T) (y : W.T), x \mul (\negate y) = \negate (x \mul y).
Proof.
  intros x y.
  leibniz
    -> (multiplication.commutativity &x (\negate &y)),
    -> (multiplication.left.negation &y &x),
    -> (multiplication.commutativity &y &x)
    in |- *.
  quod idem est.
Qed.

End right. (* Modular.Law.arithmetic.multiplication.right *)

Module distributivity. (* Modular.Law.arithmetic.multiplication.distributivity *)

Module over. (* Modular.Law.arithmetic.multiplication.distributivity.over *)

(* Modular.Law.arithmetic.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : W.T) (y : W.T) (z : W.T),
      (x \mul (y \add z) = (x \mul y) \add (x \mul z))
        \Conjunction ((y \add z) \mul x = (y \mul x) \add (z \mul x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (multiplication.left.distributivity.over.addition  &x &y &z).
  - ipso (multiplication.right.distributivity.over.addition &x &y &z).
Qed.

End over. (* Modular.Law.arithmetic.multiplication.distributivity.over *)

End distributivity. (* Modular.Law.arithmetic.multiplication.distributivity *)

End multiplication. (* Modular.Law.arithmetic.multiplication *)

End arithmetic. (* Modular.Law.arithmetic *)

End Law. (* Modular.Law *)
