(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

(* The seven days of the week, numbered as ISO 8601 does. *)
Module Weekday. (* Weekday *)

(* The constructors in the order of the week, [Monday] first. *)
(* Weekday.T *)
Inductive T : Type :=
  | Monday    : T
  | Tuesday   : T
  | Wednesday : T
  | Thursday  : T
  | Friday    : T
  | Saturday  : T
  | Sunday    : T.

Abbreviation Weekday := T.

(* A weekday's place is written in decimal. *)
Local Open Scope principia_nat_fast_decimal_scope.

Module days. (* Weekday.days *)

Module in'. (* Weekday.days.in' *)

(* Weekday.days.in'.week *)
(* [Nat.Fast] *)
Definition week : Nat.Fast := 7.

End in'. (* Weekday.days.in' *)

End days. (* Weekday.days *)

Module convert. (* Weekday.convert *)

Module into. (* Weekday.convert.into *)

Module nat. (* Weekday.convert.into.nat *)

(* The weekday's place in the week, [Monday] being 1. *)
(* Weekday.convert.into.nat.fast *)
(* [Weekday -> Nat.Fast] *)
Definition fast := fun (w : Weekday) .
  match w with
  | Monday    => 1
  | Tuesday   => 2
  | Wednesday => 3
  | Thursday  => 4
  | Friday    => 5
  | Saturday  => 6
  | Sunday    => 7
  end.

End nat. (* Weekday.convert.into.nat *)

Module nat0. (* Weekday.convert.into.nat0 *)

(* The weekday's place in the week counted from 0, [Monday] being 0. *)
(* Weekday.convert.into.nat0.fast *)
(* [Weekday -> Nat0.Fast] *)
Definition fast := fun (w : Weekday) .
  match w with
  | Monday    => Nat0.Fast.Zero
  | Tuesday   => Nat0.Fast.Positive 1
  | Wednesday => Nat0.Fast.Positive 2
  | Thursday  => Nat0.Fast.Positive 3
  | Friday    => Nat0.Fast.Positive 4
  | Saturday  => Nat0.Fast.Positive 5
  | Sunday    => Nat0.Fast.Positive 6
  end.

End nat0. (* Weekday.convert.into.nat0 *)

End into. (* Weekday.convert.into *)

Module from. (* Weekday.convert.from *)

Module nat. (* Weekday.convert.from.nat *)

(* The weekday at a place in the week, [None] past 7. *)
(* Weekday.convert.from.nat.fast *)
(* [Nat.Fast -> Option Weekday] *)
Definition fast := fun (n : Nat.Fast) .
  match n with
  | 1 => Some Monday
  | 2 => Some Tuesday
  | 3 => Some Wednesday
  | 4 => Some Thursday
  | 5 => Some Friday
  | 6 => Some Saturday
  | 7 => Some Sunday
  | _ => None
  end.

End nat. (* Weekday.convert.from.nat *)

Module nat0. (* Weekday.convert.from.nat0 *)

(* The weekday at a place in the week counted from 0, [None] past 6. *)
(* Weekday.convert.from.nat0.fast *)
(* [Nat0.Fast -> Option Weekday] *)
Definition fast := fun (k : Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => Some Monday
  | Nat0.Fast.Positive 1 => Some Tuesday
  | Nat0.Fast.Positive 2 => Some Wednesday
  | Nat0.Fast.Positive 3 => Some Thursday
  | Nat0.Fast.Positive 4 => Some Friday
  | Nat0.Fast.Positive 5 => Some Saturday
  | Nat0.Fast.Positive 6 => Some Sunday
  | Nat0.Fast.Positive _ => None
  end.

End nat0. (* Weekday.convert.from.nat0 *)

End from. (* Weekday.convert.from *)

End convert. (* Weekday.convert *)

(* The weekday after, [Monday] after [Sunday]. *)
(* Weekday.next *)
(* [Weekday -> Weekday] *)
Definition next := fun (w : Weekday) .
  match w with
  | Monday    => Tuesday
  | Tuesday   => Wednesday
  | Wednesday => Thursday
  | Thursday  => Friday
  | Friday    => Saturday
  | Saturday  => Sunday
  | Sunday    => Monday
  end.

(* The weekday before, [Sunday] before [Monday]. *)
(* Weekday.prev *)
(* [Weekday -> Weekday] *)
Definition prev := fun (w : Weekday) .
  match w with
  | Monday    => Sunday
  | Tuesday   => Monday
  | Wednesday => Tuesday
  | Thursday  => Wednesday
  | Friday    => Thursday
  | Saturday  => Friday
  | Sunday    => Saturday
  end.

(* The order of the week, [Monday] first, read off the weekdays' places. *)
(* Weekday.compare *)
(* [Weekday -> Weekday -> Comparison] *)
Definition compare := fun (w1 : Weekday) (w2 : Weekday) .
  Nat.Fast.compare (convert.into.nat.fast w1) (convert.into.nat.fast w2).

(* [Weekday -> Weekday -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Weekday -> Weekday -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Weekday -> Weekday -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Weekday -> Weekday -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Weekday -> Weekday -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Weekday -> Weekday -> Weekday] *)
Abbreviation min := (Ordered.min compare).

(* [Weekday -> Weekday -> Weekday] *)
Abbreviation max := (Ordered.max compare).

(* Weekday.LessThan *)
(* [Weekday -> Weekday -> Prop] *)
Definition LessThan := fun (w1 : Weekday) (w2 : Weekday) .
  (convert.into.nat.fast w1 < convert.into.nat.fast w2)%nat_fast.

Module Law. (* Weekday.Law *)

Module conversion. (* Weekday.Law.conversion *)

Module nat. (* Weekday.Law.conversion.nat *)

Module fast. (* Weekday.Law.conversion.nat.fast *)

(* Weekday.Law.conversion.nat.fast.retraction *)
Theorem retraction : forall (w : Weekday), convert.from.nat.fast (convert.into.nat.fast w) = Some w.
Proof.
  intro w.
  match &w with
  | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
  end; quod idem est.
Qed.

(* Every [n] that [convert.from.nat.fast] does not map to a weekday is refused within
 * three bits, so the case analysis on [n] ends there.
 *)
(* Weekday.Law.conversion.nat.fast.specification *)
Theorem specification
  : forall (n : Nat.Fast) (w : Weekday), convert.from.nat.fast n = Some w <-> convert.into.nat.fast w = n.
Proof.
  intros n w.
  divide et impera.
  - intro e.
    match &n with | Unity | AppendZero n1 | AppendOne n1 end.
    + simpl in &e.
      leibniz <- (Option.Law.some.injectivity &e) in |- *.
      quod idem est.
    + match &n1 with | Unity | AppendZero n2 | AppendOne n2 end.
      * simpl in &e.
        leibniz <- (Option.Law.some.injectivity &e) in |- *.
        quod idem est.
      * match &n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl in &e.
          leibniz <- (Option.Law.some.injectivity &e) in |- *.
          quod idem est.
        -- ex &e quodlibet.
        -- ex &e quodlibet.
      * match &n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl in &e.
          leibniz <- (Option.Law.some.injectivity &e) in |- *.
          quod idem est.
        -- ex &e quodlibet.
        -- ex &e quodlibet.
    + match &n1 with | Unity | AppendZero n2 | AppendOne n2 end.
      * simpl in &e.
        leibniz <- (Option.Law.some.injectivity &e) in |- *.
        quod idem est.
      * match &n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl in &e.
          leibniz <- (Option.Law.some.injectivity &e) in |- *.
          quod idem est.
        -- ex &e quodlibet.
        -- ex &e quodlibet.
      * match &n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl in &e.
          leibniz <- (Option.Law.some.injectivity &e) in |- *.
          quod idem est.
        -- ex &e quodlibet.
        -- ex &e quodlibet.
  - intro e.
    leibniz <- &e in |- *.
    ipso (conversion.nat.fast.retraction &w).
Qed.

(* Weekday.Law.conversion.nat.fast.injectivity *)
Theorem injectivity
  : forall {w1 : Weekday} {w2 : Weekday}, convert.into.nat.fast w1 = convert.into.nat.fast w2 -> w1 = w2.
Proof.
  intros w1 w2 e.
  congru convert.from.nat.fast, &e |- f.
  leibniz (conversion.nat.fast.retraction &w1), (conversion.nat.fast.retraction &w2) in &f.
  ipso (Option.Law.some.injectivity &f).
Qed.

End fast. (* Weekday.Law.conversion.nat.fast *)

End nat. (* Weekday.Law.conversion.nat *)

Module nat0. (* Weekday.Law.conversion.nat0 *)

Module fast. (* Weekday.Law.conversion.nat0.fast *)

(* Weekday.Law.conversion.nat0.fast.retraction *)
Theorem retraction : forall (w : Weekday), convert.from.nat0.fast (convert.into.nat0.fast w) = Some w.
Proof.
  intro w.
  match &w with
  | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
  end; quod idem est.
Qed.

(* Every [k] that [convert.from.nat0.fast] does not map to a weekday is refused within
 * three bits, so the case analysis on [k] ends there.
 *)
(* Weekday.Law.conversion.nat0.fast.specification *)
Theorem specification
  : forall (k : Nat0.Fast) (w : Weekday), convert.from.nat0.fast k = Some w <-> convert.into.nat0.fast w = k.
Proof.
  intros k w.
  divide et impera.
  - intro e.
    match &k with | | p end.
    + simpl in &e.
      leibniz <- (Option.Law.some.injectivity &e) in |- *.
      quod idem est.
    + match &p with | Unity | AppendZero p1 | AppendOne p1 end.
      * simpl in &e.
        leibniz <- (Option.Law.some.injectivity &e) in |- *.
        quod idem est.
      * match &p1 with | Unity | AppendZero p2 | AppendOne p2 end.
        --
          simpl in &e.
          leibniz <- (Option.Law.some.injectivity &e) in |- *.
          quod idem est.
        --
          match &p2 with | Unity | AppendZero p3 | AppendOne p3 end.
          ++
            simpl in &e.
            leibniz <- (Option.Law.some.injectivity &e) in |- *.
            quod idem est.
          ++ ex &e quodlibet.
          ++ ex &e quodlibet.
        --
          match &p2 with | Unity | AppendZero p3 | AppendOne p3 end.
          ++
            simpl in &e.
            leibniz <- (Option.Law.some.injectivity &e) in |- *.
            quod idem est.
          ++ ex &e quodlibet.
          ++ ex &e quodlibet.
      * match &p1 with | Unity | AppendZero p2 | AppendOne p2 end.
        --
          simpl in &e.
          leibniz <- (Option.Law.some.injectivity &e) in |- *.
          quod idem est.
        --
          match &p2 with | Unity | AppendZero p3 | AppendOne p3 end.
          ++
            simpl in &e.
            leibniz <- (Option.Law.some.injectivity &e) in |- *.
            quod idem est.
          ++ ex &e quodlibet.
          ++ ex &e quodlibet.
        -- ex &e quodlibet.
  - intro e.
    leibniz <- &e in |- *.
    ipso (conversion.nat0.fast.retraction &w).
Qed.

(* Weekday.Law.conversion.nat0.fast.injectivity *)
Theorem injectivity
  : forall {w1 : Weekday} {w2 : Weekday}, convert.into.nat0.fast w1 = convert.into.nat0.fast w2 -> w1 = w2.
Proof.
  intros w1 w2 e.
  congru convert.from.nat0.fast, &e |- f.
  leibniz (conversion.nat0.fast.retraction &w1), (conversion.nat0.fast.retraction &w2) in &f.
  ipso (Option.Law.some.injectivity &f).
Qed.

End fast. (* Weekday.Law.conversion.nat0.fast *)

End nat0. (* Weekday.Law.conversion.nat0 *)

End conversion. (* Weekday.Law.conversion *)

Module succession. (* Weekday.Law.succession *)

Module forward. (* Weekday.Law.succession.forward *)

(* Weekday.Law.succession.forward.inverse *)
Theorem inverse : forall (w : Weekday), prev (next w) = w.
Proof.
  intro w.
  match &w with
  | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
  end; quod idem est.
Qed.

End forward. (* Weekday.Law.succession.forward *)

Module backward. (* Weekday.Law.succession.backward *)

(* Weekday.Law.succession.backward.inverse *)
Theorem inverse : forall (w : Weekday), next (prev w) = w.
Proof.
  intro w.
  match &w with
  | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
  end; quod idem est.
Qed.

End backward. (* Weekday.Law.succession.backward *)

End succession. (* Weekday.Law.succession *)

Module order. (* Weekday.Law.order *)

Module strict. (* Weekday.Law.order.strict *)

(* Weekday.Law.order.strict.transitivity *)
Theorem transitivity
  : forall {w1 : Weekday} {w2 : Weekday} {w3 : Weekday},
      LessThan w1 w2 -> LessThan w2 w3 -> LessThan w1 w3.
Proof.
  intros w1 w2 w3 h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  ipso (Nat.Fast.Law.order.strict.transitivity &h1 &h2).
Qed.

End strict. (* Weekday.Law.order.strict *)

End order. (* Weekday.Law.order *)

Module comparison. (* Weekday.Law.comparison *)

(* Weekday.Law.comparison.specification *)
Theorem specification
  : forall (w1 : Weekday) (w2 : Weekday),
      (compare w1 w2 = Comparison.Less <-> LessThan w1 w2)
      /\ (compare w1 w2 = Comparison.Equal <-> w1 = w2).
Proof.
  intros w1 w2.
  simpl compare, LessThan in |- *.
  let proof s := Nat.Fast.Law.comparison.specification (convert.into.nat.fast &w1) (convert.into.nat.fast &w2).
  match &s with | strict equality end.
  divide et impera.
  - ipso &strict.
  - divide et impera.
    + intro c.
      ipso (conversion.nat.fast.injectivity (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru convert.into.nat.fast, &e)).
Qed.

(* Weekday.Law.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (w1 : Weekday) (w2 : Weekday), compare w1 w2 = Comparison.transpose (compare w2 w1).
Proof.
  intros w1 w2.
  simpl compare in |- *.
  ipso (Nat.Fast.Law.comparison.antisymmetry (convert.into.nat.fast &w1) (convert.into.nat.fast &w2)).
Qed.

End comparison. (* Weekday.Law.comparison *)

End Law. (* Weekday.Law *)

Instance Weekday_ordered
  : Ordered compare LessThan :=
  {| Ordered.transitivity := @Weekday.Law.order.strict.transitivity
   ; Ordered.specification := Weekday.Law.comparison.specification
   ; Ordered.antisymmetry := Weekday.Law.comparison.antisymmetry |}.

End Weekday. (* Weekday *)

Abbreviation Weekday := Weekday.T.

Existing Instance Weekday.Weekday_ordered.
