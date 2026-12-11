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
From Principia Require Import Types.Typeclass.Ordered.

(* A fixed-width integer whose arithmetic wraps modulo [modulus], read as a
 * value below it through [convert.into.nat0.fast]. Each [Parameter] is a field that
 * every width fills, not an axiom; they are [Inline], so the laws a width
 * includes are stated with its own operations, such as [U8.add], and
 * [leibniz] can rewrite with them.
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
Parameter Inline fast : T -> Nat0.Fast.

End nat0. (* Modular.Width.convert.into.nat0 *)

End into. (* Modular.Width.convert.into *)

End convert. (* Modular.Width.convert *)

(* Modular.Width.add *)
Parameter Inline add : T -> T -> T.
(* Modular.Width.sub *)
Parameter Inline sub : T -> T -> T.
(* Modular.Width.negate *)
Parameter Inline negate : T -> T.
(* Modular.Width.mul *)
Parameter Inline mul : T -> T -> T.
(* Modular.Width.modulus *)
Parameter Inline modulus : Nat.Fast.

Module Law. (* Modular.Width.Law *)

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
        = (convert.into.nat0.fast x + convert.into.nat0.fast y) %. modulus)%nat0_fast.
(* Modular.Width.Law.conversion.subtraction *)
Parameter subtraction
  : \forall (x : T) (y : T),
      ((convert.into.nat0.fast (sub x y) + convert.into.nat0.fast y) %. modulus
        = convert.into.nat0.fast x)%nat0_fast.
(* Modular.Width.Law.conversion.negation *)
Parameter negation
  : \forall (x : T),
      ((convert.into.nat0.fast (negate x) + convert.into.nat0.fast x) %. modulus = 0)%nat0_fast.
(* Modular.Width.Law.conversion.multiplication *)
Parameter multiplication
  : \forall (x : T) (y : T),
      (convert.into.nat0.fast (mul x y)
        = (convert.into.nat0.fast x * convert.into.nat0.fast y) %. modulus)%nat0_fast.

End conversion. (* Modular.Width.Law.conversion *)

End Law. (* Modular.Width.Law *)

End Width. (* Modular.Width *)

Module Law. (* Modular.Law *)

Module remainder. (* Modular.Law.remainder *)

(* A number below [d] is its own remainder by [d]. *)
(* Modular.Law.remainder.identity *)
Theorem identity
  : \forall (n : Nat0.Fast) (d : Nat.Fast),
      (n < Nat0.Fast.Positive d)%nat0_fast -> (n %. d)%nat0_fast = n.
Proof.
  intros n d h.
  mutatis mutandis in &h |- *.
  ipso (Nat0.Law.modulo.identity _ _ &h).
Qed.

End remainder. (* Modular.Law.remainder *)

Module divisor. (* Modular.Law.divisor *)

(* Modular.Law.divisor.positivity *)
Theorem positivity : \forall (d : Nat.Fast), (0 < Nat0.Fast.Positive d)%nat0_fast.
Proof.
  intro d.
  simpl Nat0.Fast.LessThan in |- *.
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
  : \forall (s : Nat0.Fast) (d : Nat.Fast),
      (s < Nat0.Fast.Positive d + Nat0.Fast.Positive d)%nat0_fast ->
      s
      = (Bit.convert.into.nat0.fast
          match (s <=> (Nat0.Fast.Positive d)) with
          | Comparison.Less    => 0%bit
          | Comparison.Equal   => 1%bit
          | Comparison.Greater => 1%bit
          end
        * Nat0.Fast.Positive d
        + s %. d)%nat0_fast.
Proof.
  intros s d h.
  lemma unary
    : \forall (n : Nat0) (k : Nat),
        (n < Nat0.Positive k + Nat0.Positive k)%n0 ->
        \neg (n < Nat0.Positive k)%n0 ->
        (n = Nat0.Positive k + (n %. k))%n0.
  {
    intros n k below above.
    let proof least := modus aequans (Closure.Reflexive.Law.negation &n (Nat0.Positive &k)), &above.
    let proof split := Nat0.Law.subtraction.saturating.specification &least.
    lemma small : (Nat0.sub.saturating &n (Nat0.Positive &k) < Nat0.Positive &k)%n0.
    {
      lemma wide
        : (Nat0.Positive &k + Nat0.sub.saturating &n (Nat0.Positive &k)
            < Nat0.Positive &k + Nat0.Positive &k)%n0.
      {
        leibniz &split in |- *.
        ipso &below.
      }
      ipso (Nat0.Law.addition.order.strict.cancellation _ _ _ &wide).
    }
    lemma sum
      : ((Nat0.Positive Nat.One * Nat0.Positive &k)
          + Nat0.sub.saturating &n (Nat0.Positive &k) = &n)%n0.
    {
      leibniz (Nat0.Law.multiplication.left.identity (Nat0.Positive &k)) in |- *.
      ipso &split.
    }
    match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &small)) with | _ rest end.
    leibniz &rest in |- *.
    ipso &split.
  }
  lemma wrapped
    : \neg (s < Nat0.Fast.Positive d)%nat0_fast -> (s = Nat0.Fast.Positive d + s %. d)%nat0_fast.
  {
    intro above.
    mutatis mutandis in &h, &above |- *.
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
      simpl (\neg _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&wrapped &above).
  - lemma above : \neg (s < Nat0.Fast.Positive d)%nat0_fast.
    {
      simpl (\neg _) in |- *.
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
  : \forall (x : Nat0.Fast) (t : Nat0.Fast) (d : Nat.Fast),
      (x < Nat0.Fast.Positive d)%nat0_fast ->
      (t <= Nat0.Fast.Positive d)%nat0_fast ->
      (x
        + Bit.convert.into.nat0.fast
            match (x <=> t) with
            | Comparison.Less    => 1%bit
            | Comparison.Equal   => 0%bit
            | Comparison.Greater => 0%bit
            end
          * Nat0.Fast.Positive d
        = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast.
Proof.
  intros x t d small bound.
  lemma reach
    : \forall (a : Nat0) (b : Nat0) (k : Nat),
        (b <= Nat0.Positive k)%n0 -> (b <= a + Nat0.Positive k)%n0.
  {
    intros a b k le.
    ipso
      (Closure.Reflexive.Law.transitivity _ _ _ &le
        (Nat0.Law.addition.right.order.extensivity &a (Nat0.Positive &k))).
  }
  lemma lent
    : \forall (a : Nat0) (b : Nat0) (k : Nat),
        (b <= Nat0.Positive k)%n0 ->
        (a < b)%n0 ->
        (a + Nat0.Positive k
          = b + (Nat0.sub.saturating (a + Nat0.Positive k) b %. k))%n0.
  {
    intros a b k le less.
    let proof split := Nat0.Law.subtraction.saturating.specification (&reach &a &b &k &le).
    lemma rest : (Nat0.sub.saturating (&a + Nat0.Positive &k) &b < Nat0.Positive &k)%n0.
    {
      lemma wide
        : (&b + Nat0.sub.saturating (&a + Nat0.Positive &k) &b < &b + Nat0.Positive &k)%n0.
      {
        leibniz
          &split,
          (Nat0.Law.addition.commutativity &a (Nat0.Positive &k)),
          (Nat0.Law.addition.commutativity &b (Nat0.Positive &k))
          in |- *.
        ipso (Nat0.Law.addition.order.strict.monotonicity (Nat0.Positive &k) &a &b &less).
      }
      ipso (Nat0.Law.addition.order.strict.cancellation _ _ _ &wide).
    }
    leibniz (Nat0.Law.modulo.identity _ _ &rest) in |- *.
    ipso &split.
  }
  lemma kept
    : \forall (a : Nat0) (b : Nat0) (k : Nat),
        (a < Nat0.Positive k)%n0 ->
        (b <= Nat0.Positive k)%n0 ->
        \neg (a < b)%n0 ->
        (a = b + (Nat0.sub.saturating (a + Nat0.Positive k) b %. k))%n0.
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
      : (&b + Nat0.sub.saturating (&a + Nat0.Positive &k) &b
          = &b + (Nat0.Positive &k + Nat0.sub.saturating &a &b))%n0.
    {
      leibniz
        &far,
        (Nat0.Law.addition.commutativity (Nat0.Positive &k) (Nat0.sub.saturating &a &b)),
        <- (Nat0.Law.addition.associativity &b (Nat0.sub.saturating &a &b) (Nat0.Positive &k)),
        &near
        in |- *.
      quod idem est.
    }
    lemma sum
      : ((Nat0.Positive Nat.One * Nat0.Positive &k) + Nat0.sub.saturating &a &b
          = Nat0.sub.saturating (&a + Nat0.Positive &k) &b)%n0.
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
      (x + Bit.convert.into.nat0.fast 0%bit * Nat0.Fast.Positive d
        = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast.
  {
    intro above.
    lemma facto
      : (x = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast.
    {
      mutatis mutandis in &small, &bound, &above |- *.
      ipso (&kept _ _ _ &small &bound &above).
    }
    match (Nat0.Fast.Law.addition.identity &x) with | _ right end.
    lemma shape
      : (x + Bit.convert.into.nat0.fast 0%bit * Nat0.Fast.Positive d = x)%nat0_fast.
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
      : (x + Nat0.Fast.Positive d
          = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast.
    {
      mutatis mutandis in &bound, &less |- *.
      ipso (&lent _ _ _ &bound &less).
    }
    ipso facto.
  - lemma above : \neg (x < t)%nat0_fast.
    {
      simpl (\neg _) in |- *.
      intro l.
      let proof e := modus aequans &strict, &l.
      ex &e quodlibet.
    }
    ipso (&returned &above).
  - lemma above : \neg (x < t)%nat0_fast.
    {
      simpl (\neg _) in |- *.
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
  : \forall (d : Nat.Fast),
      (Nat0.Fast.sub.saturating (Nat0.Fast.Positive d) 1 < Nat0.Fast.Positive d
      \Conjunction Nat0.Fast.sub.saturating (Nat0.Fast.Positive d) 1 + 1 = Nat0.Fast.Positive d)%nat0_fast.
Proof.
  intro d.
  lemma unary
    : \forall (k : Nat),
        (Nat0.sub.saturating (Nat0.Positive k) (Nat0.Positive Nat.One) < Nat0.Positive k
        \Conjunction Nat0.sub.saturating (Nat0.Positive k) (Nat0.Positive Nat.One)
                      + Nat0.Positive Nat.One
                      = Nat0.Positive k)%n0.
  {
    intro k.
    let proof least
      : (Nat0.Positive Nat.One <= Nat0.Positive &k)%n0
      := Nat0.Law.order.succession Nat0.Zero (Nat0.Positive &k) (Nat0.Law.positive.order.positivity &k).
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
  - mutatis mutandis in |- *.
    match (&unary (Nat.Fast.convert.into.nat &d)) with | below _ end.
    ipso &below.
  - mutatis mutandis in |- *.
    match (&unary (Nat.Fast.convert.into.nat &d)) with | _ sum end.
    ipso &sum.
Qed.

End predecessor. (* Modular.Law.predecessor *)

(* The laws of addition, subtraction and multiplication, each read through
 * [convert.into.nat0.fast] modulo [modulus].
 *)
Module arithmetic (W : Width). (* Modular.Law.arithmetic *)

Local Notation "x + y" := (W.add x y) (only parsing)
  : principia_modular_scope.
Local Notation "x - y" := (W.sub x y) (only parsing)
  : principia_modular_scope.
Local Notation "- x" := (W.negate x)
  (at level 35, right associativity, only parsing)
  : principia_modular_scope.
Local Notation "x * y" := (W.mul x y) (only parsing)
  : principia_modular_scope.
#[local] Bind Scope principia_modular_scope with W.T.
Local Open Scope principia_modular_scope.

Module addition. (* Modular.Law.arithmetic.addition *)

(* Modular.Law.arithmetic.addition.associativity *)
Theorem associativity
  : \forall (x : W.T) (y : W.T) (z : W.T), (x + y) + z = x + (y + z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast ((&x + &y) + &z) = W.convert.into.nat0.fast (&x + (&y + &z)).
  {
    leibniz
      (W.Law.conversion.addition (&x + &y) &z),
      (W.Law.conversion.addition &x &y),
      (W.Law.conversion.addition &x (&y + &z)),
      (W.Law.conversion.addition &y &z)
      in |- *.
    mutatis mutandis in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    leibniz
      (Nat0.Law.modulo.sum.left.absorption (&a + &b)%n0 &c &d),
      (Nat0.Law.modulo.sum.right.absorption &a (&b + &c)%n0 &d),
      (Nat0.Law.addition.associativity &a &b &c)
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

(* Modular.Law.arithmetic.addition.commutativity *)
Theorem commutativity : \forall (x : W.T) (y : W.T), x + y = y + x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast (&x + &y) = W.convert.into.nat0.fast (&y + &x).
  {
    leibniz
      (W.Law.conversion.addition &x &y),
      (W.Law.conversion.addition &y &x),
      (Nat0.Fast.Law.addition.commutativity (W.convert.into.nat0.fast &x) (W.convert.into.nat0.fast &y))
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

(* Modular.Law.arithmetic.addition.identity *)
Theorem identity : \forall (x : W.T), (W.Zero + x = x) \Conjunction (x + W.Zero = x).
Proof.
  intros x.
  lemma left : W.Zero + &x = &x.
  {
    lemma facto : W.convert.into.nat0.fast (W.Zero + &x) = W.convert.into.nat0.fast &x.
    {
      match (Nat0.Fast.Law.addition.identity (W.convert.into.nat0.fast &x)) with | left _ end.
      leibniz (W.Law.conversion.addition W.Zero &x), W.Law.conversion.zero, &left in |- *.
      let proof bound := W.Law.conversion.boundedness &x.
      mutatis mutandis in &bound |- *.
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
Theorem inverse : \forall (x : W.T), ((- x) + x = W.Zero) \Conjunction (x + (- x) = W.Zero).
Proof.
  intros x.
  lemma left : - &x + &x = W.Zero.
  {
    lemma facto : W.convert.into.nat0.fast ((- &x) + &x) = W.convert.into.nat0.fast W.Zero.
    {
      leibniz
        (W.Law.conversion.addition (- &x) &x),
        (W.Law.conversion.negation &x),
        W.Law.conversion.zero
        in |- *.
      quod idem est.
    }
    ipso (W.Law.conversion.injectivity &facto).
  }
  divide et impera.
  - ipso &left.
  - leibniz (addition.commutativity &x (- &x)) in |- *.
    ipso &left.
Qed.

Module inversion. (* Modular.Law.arithmetic.addition.inversion *)

(* The subtraction ripples a borrow, so this is read through the values
 * modulo [W.modulus], as the other laws are.
 *)
(* Modular.Law.arithmetic.addition.inversion.subtraction *)
Theorem subtraction : \forall (x : W.T) (y : W.T), (x - y) + y = x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast ((&x - &y) + &y) = W.convert.into.nat0.fast &x.
  {
    leibniz (W.Law.conversion.addition (&x - &y) &y) in |- *.
    ipso (W.Law.conversion.subtraction &x &y).
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

End inversion. (* Modular.Law.arithmetic.addition.inversion *)

End addition. (* Modular.Law.arithmetic.addition *)

Module subtraction. (* Modular.Law.arithmetic.subtraction *)

(* Adding [- y] to both sides of [addition.inversion.subtraction]. *)
(* Modular.Law.arithmetic.subtraction.specification *)
Theorem specification : \forall (x : W.T) (y : W.T), x - y = x + (- y).
Proof.
  intros x y.
  let proof shifted
    : ((&x - &y) + &y) + (- &y) = &x + (- &y)
    := congru (fun (z : W.T) . z + (- &y)), (addition.inversion.subtraction &x &y).
  match (addition.inverse &y) with | _ r end.
  match (addition.identity (&x - &y)) with | _ i end.
  leibniz (addition.associativity (&x - &y) &y (- &y)), &r, &i in &shifted.
  ipso &shifted.
Qed.

Module inversion. (* Modular.Law.arithmetic.subtraction.inversion *)

(* Modular.Law.arithmetic.subtraction.inversion.addition *)
Theorem addition : \forall (x : W.T) (y : W.T), (x + y) - y = x.
Proof.
  intros x y.
  match (addition.inverse &y) with | _ r end.
  match (addition.identity &x) with | _ i end.
  leibniz
    (subtraction.specification (&x + &y) &y),
    (addition.associativity &x &y (- &y)),
    &r,
    &i
    in |- *.
  quod idem est.
Qed.

End inversion. (* Modular.Law.arithmetic.subtraction.inversion *)

Module right. (* Modular.Law.arithmetic.subtraction.right *)

(* Modular.Law.arithmetic.subtraction.right.identity *)
Theorem identity : \forall (x : W.T), x - W.Zero = x.
Proof.
  intros x.
  match (addition.identity (&x - W.Zero)) with | _ i end.
  leibniz <- &i in |- *.
  ipso (addition.inversion.subtraction &x W.Zero).
Qed.

End right. (* Modular.Law.arithmetic.subtraction.right *)

End subtraction. (* Modular.Law.arithmetic.subtraction *)

Module multiplication. (* Modular.Law.arithmetic.multiplication *)

(* Modular.Law.arithmetic.multiplication.associativity *)
Theorem associativity
  : \forall (x : W.T) (y : W.T) (z : W.T), (x * y) * z = x * (y * z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast ((&x * &y) * &z) = W.convert.into.nat0.fast (&x * (&y * &z)).
  {
    leibniz
      (W.Law.conversion.multiplication (&x * &y) &z),
      (W.Law.conversion.multiplication &x &y),
      (W.Law.conversion.multiplication &x (&y * &z)),
      (W.Law.conversion.multiplication &y &z)
      in |- *.
    mutatis mutandis in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    leibniz
      (Nat0.Law.modulo.product.left.absorption (&a * &b)%n0 &c &d),
      (Nat0.Law.modulo.product.right.absorption &a (&b * &c)%n0 &d),
      (Nat0.Law.multiplication.associativity &a &b &c)
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

(* Modular.Law.arithmetic.multiplication.commutativity *)
Theorem commutativity : \forall (x : W.T) (y : W.T), x * y = y * x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast (&x * &y) = W.convert.into.nat0.fast (&y * &x).
  {
    leibniz
      (W.Law.conversion.multiplication &x &y),
      (W.Law.conversion.multiplication &y &x),
      (Nat0.Fast.Law.multiplication.commutativity (W.convert.into.nat0.fast &x) (W.convert.into.nat0.fast &y))
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

(* Modular.Law.arithmetic.multiplication.identity *)
Theorem identity : \forall (x : W.T), (W.One * x = x) \Conjunction (x * W.One = x).
Proof.
  intros x.
  lemma left : W.One * &x = &x.
  {
    lemma facto : W.convert.into.nat0.fast (W.One * &x) = W.convert.into.nat0.fast &x.
    {
      match (Nat0.Fast.Law.multiplication.identity (W.convert.into.nat0.fast &x)) with | left _ end.
      leibniz (W.Law.conversion.multiplication W.One &x), W.Law.conversion.one, &left in |- *.
      let proof bound := W.Law.conversion.boundedness &x.
      mutatis mutandis in &bound |- *.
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
Theorem annihilativity : \forall (x : W.T), (W.Zero * x = W.Zero) \Conjunction (x * W.Zero = W.Zero).
Proof.
  intros x.
  lemma right : &x * W.Zero = W.Zero.
  {
    lemma facto : W.convert.into.nat0.fast (&x * W.Zero) = W.convert.into.nat0.fast W.Zero.
    {
      match (Nat0.Fast.Law.multiplication.annihilativity (W.convert.into.nat0.fast &x)) with | _ r end.
      lemma positive : (0 < Nat0.Fast.Positive W.modulus)%nat0_fast.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists W.modulus.
        quod idem est.
      }
      leibniz (W.Law.conversion.multiplication &x W.Zero), W.Law.conversion.zero, &r in |- *.
      mutatis mutandis in &positive |- *.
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
  : \forall (x : W.T) (y : W.T) (z : W.T), x * (y + z) = (x * y) + (x * z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast (&x * (&y + &z)) = W.convert.into.nat0.fast ((&x * &y) + (&x * &z)).
  {
    leibniz
      (W.Law.conversion.multiplication &x (&y + &z)),
      (W.Law.conversion.addition &y &z),
      (W.Law.conversion.addition (&x * &y) (&x * &z)),
      (W.Law.conversion.multiplication &x &y),
      (W.Law.conversion.multiplication &x &z)
      in |- *.
    mutatis mutandis in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    match (Nat0.Law.multiplication.distributivity.over.addition &a &b &c) with | spread _ end.
    leibniz
      (Nat0.Law.modulo.product.right.absorption &a (&b + &c)%n0 &d),
      &spread,
      (Nat0.Law.modulo.sum.left.absorption (&a * &b)%n0 ((&a * &c) %. &d)%n0 &d),
      (Nat0.Law.modulo.sum.right.absorption (&a * &b)%n0 (&a * &c)%n0 &d)
      in |- *.
    quod idem est.
  }
  ipso (W.Law.conversion.injectivity &facto).
Qed.

End over. (* Modular.Law.arithmetic.multiplication.left.distributivity.over *)

End distributivity. (* Modular.Law.arithmetic.multiplication.left.distributivity *)

(* [(- x) * y + x * y] is [y * ((- x) + x)], which is zero, so [(- x) * y] is
 * the inverse of [x * y].
 *)
(* Modular.Law.arithmetic.multiplication.left.negation *)
Theorem negation : \forall (x : W.T) (y : W.T), (- x) * y = - (x * y).
Proof.
  intros x y.
  lemma sum : (- &x) * &y + &x * &y = W.Zero.
  {
    leibniz
      (multiplication.commutativity (- &x) &y),
      (multiplication.commutativity &x &y),
      <- (multiplication.left.distributivity.over.addition &y (- &x) &x)
      in |- *.
    match (addition.inverse &x) with | l _ end.
    leibniz &l in |- *.
    match (multiplication.annihilativity &y) with | _ r end.
    ipso &r.
  }
  match (addition.identity ((- &x) * &y)) with | _ i end.
  leibniz <- &i in |- *.
  match (addition.inverse (&x * &y)) with | _ r end.
  leibniz <- &r in |- *.
  leibniz <- (addition.associativity ((- &x) * &y) (&x * &y) (- (&x * &y))), &sum in |- *.
  match (addition.identity (- (&x * &y))) with | l _ end.
  ipso &l.
Qed.

End left. (* Modular.Law.arithmetic.multiplication.left *)

Module right. (* Modular.Law.arithmetic.multiplication.right *)

Module distributivity. (* Modular.Law.arithmetic.multiplication.right.distributivity *)

Module over. (* Modular.Law.arithmetic.multiplication.right.distributivity.over *)

(* Modular.Law.arithmetic.multiplication.right.distributivity.over.addition *)
Theorem addition
  : \forall (x : W.T) (y : W.T) (z : W.T), (y + z) * x = (y * x) + (z * x).
Proof.
  intros x y z.
  leibniz
    (multiplication.commutativity (&y + &z) &x),
    (multiplication.commutativity &y &x),
    (multiplication.commutativity &z &x)
    in |- *.
  ipso (multiplication.left.distributivity.over.addition &x &y &z).
Qed.

End over. (* Modular.Law.arithmetic.multiplication.right.distributivity.over *)

End distributivity. (* Modular.Law.arithmetic.multiplication.right.distributivity *)

(* Modular.Law.arithmetic.multiplication.right.negation *)
Theorem negation : \forall (x : W.T) (y : W.T), x * (- y) = - (x * y).
Proof.
  intros x y.
  leibniz
    (multiplication.commutativity &x (- &y)),
    (multiplication.left.negation &y &x),
    (multiplication.commutativity &y &x)
    in |- *.
  quod idem est.
Qed.

End right. (* Modular.Law.arithmetic.multiplication.right *)

Module distributivity. (* Modular.Law.arithmetic.multiplication.distributivity *)

Module over. (* Modular.Law.arithmetic.multiplication.distributivity.over *)

(* Modular.Law.arithmetic.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : W.T) (y : W.T) (z : W.T),
      (x * (y + z) = (x * y) + (x * z)) \Conjunction ((y + z) * x = (y * x) + (z * x)).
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
