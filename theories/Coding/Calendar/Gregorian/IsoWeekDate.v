(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Calendar.Gregorian.Date.
From Principia Require Import Coding.Calendar.Month.
From Principia Require Import Coding.Calendar.Weekday.
From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

(* A date of the ISO 8601 week calendar: an ISO year, a week of it and a day
 * of that week. Week 1 is the week, Monday first, that holds January 4.
 *)
Module IsoWeekDate. (* IsoWeekDate *)

(* Numbers are written in decimal, as in [Date]: a bare literal is a [Nat.Fast], and a
 * [Nat0.Fast] literal carries its key ([0%nat0_fast], [1%nat0_fast_decimal]).
 *)
#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_nat_fast_decimal_scope.

#[export]
Abbreviation Year := \Nat.Fast (only parsing).
#[export]
Abbreviation Week := \Nat.Fast (only parsing).
#[export]
Abbreviation Days := \Nat0.Fast (only parsing).

(* The constructor takes only a week that its year has, so the checks it
 * asserts come first.
 *)

Module year's. (* IsoWeekDate.year's *)

Module january. (* IsoWeekDate.year's.january *)

(* January 4 of [y]: every month has a day 4, so its proof is [\verum]. *)
(* IsoWeekDate.year's.january.fourth *)
(* [Year -> Date] *)
Definition fourth := \fun (y : Year) . Date.introduction y Month.January 4 \verum.

End january. (* IsoWeekDate.year's.january *)

(* The day number of the Monday of week 1 of ISO year [y]: January 4 less its
 * place in its week.
 *)
(* IsoWeekDate.year's.start *)
(* [Year -> Days] *)
Definition start := \fun (y : Year) .
  let n := Date.day.number (year's.january.fourth y) in
  Nat0.Fast.sub.saturating n (Weekday.represent.nat0.fast (Date.day's.weekday.number n)).

(* The weeks from the start of week 1 of [y] to that of [y \add 1]. *)
(* IsoWeekDate.year's.weeks *)
(* [Year -> \Nat0.Fast] *)
Definition weeks := \fun (y : Year) .
  Nat0.Fast.sub.saturating (year's.start (y \add 1)%nat_fast) (year's.start y)
    \div Weekday.week's.days.

End year's. (* IsoWeekDate.year's *)

Module test. (* IsoWeekDate.test *)

(* A week is a [Nat.Fast], never 0, so the only check is the number of weeks of
 * its year.
 *)
(* IsoWeekDate.test.valid *)
(* [Year -> Week -> \Bool] *)
Definition valid
  := \fun (y : Year) (w : Week) . ((w \into \Nat0.Fast) \precedes_or_equal_to (year's.weeks y)).

End test. (* IsoWeekDate.test *)

(* The ISO year, the week of that year and the day of that week, with the
 * proof that the year has that week.
 *)
(* IsoWeekDate.T *)
Inductive T : \Universe :=
  | introduction
    : \forall (y : Year) (w : Week) (d : Weekday), Assert (test.valid y w) -> T.

#[export]
Abbreviation IsoWeekDate := T.

(* IsoWeekDate.year *)
(* [IsoWeekDate -> Year] *)
Definition year := \fun (x : IsoWeekDate) .
  match x with
  | IsoWeekDate.introduction y _ _ _ => y
  end.

(* IsoWeekDate.week *)
(* [IsoWeekDate -> Week] *)
Definition week := \fun (x : IsoWeekDate) .
  match x with
  | IsoWeekDate.introduction _ w _ _ => w
  end.

(* IsoWeekDate.weekday *)
(* [IsoWeekDate -> Weekday] *)
Definition weekday := \fun (x : IsoWeekDate) .
  match x with
  | IsoWeekDate.introduction _ _ d _ => d
  end.

Module Law1. (* IsoWeekDate.Law *)

(* Two proofs of one validity are equal, so an ISO week date is its year,
 * week and weekday.
 *)
(* IsoWeekDate.Law.extensionality *)
Theorem extensionality
  : \forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      year x1 = year x2 -> week x1 = week x2 -> weekday x1 = weekday x2 -> x1 = x2.
Proof.
  intros x1 x2.
  match &x1 with | introduction y1 w1 d1 a1 end.
  match &x2 with | introduction y2 w2 d2 a2 end.
  unfold year, week, weekday in |- *.
  intros ey ew ed.
  extro &a2.
  match &ey with | end.
  match &ew with | end.
  match &ed with | end.
  intro a2.
  leibniz (Assert.Law.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

Module january. (* IsoWeekDate.Law.january *)

(* IsoWeekDate.Law.january.decomposition *)
Theorem decomposition
  : \forall (y : Year),
      Date.day.number (year's.january.fourth y)
      = Date.days.before.year y \add 3%nat0_fast_decimal.
Proof.
  intro y.
  lemma facto
    : Date.days.before.year y \add Date.days.before.month y Month.January
        \add Nat0.Fast.sub.saturating 4%nat0_fast_decimal 1%nat0_fast_decimal
      = Date.days.before.year y \add 3%nat0_fast_decimal.
  {
    lemma start : Date.days.before.month y Month.January = 0%nat0_fast.
    {
      quod idem est.
    }
    leibniz &start in |- *.
    match (Nat0.Fast.Law.addition.identity (Date.days.before.year &y)) with | _ vanishing end.
    leibniz &vanishing in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* January 4 of the next year is a year's length later. *)
(* IsoWeekDate.Law.january.succession *)
Theorem succession
  : \forall (y : Year),
      Date.day.number (year's.january.fourth (y \add 1)%nat_fast)
      = Date.day.number (year's.january.fourth y) \add (Date.year's.days y \into \Nat0.Fast).
Proof.
  intro y.
  leibniz
    -> (january.decomposition (y \add 1)%nat_fast),
    -> (january.decomposition &y),
    -> (Date.Law.year.succession &y)
    in |- *.
  euclid (Date.days.before.year &y \add (Date.year's.days &y \into \Nat0.Fast))
      \add 3%nat0_fast_decimal
    = Date.days.before.year &y
        \add ((Date.year's.days &y \into \Nat0.Fast) \add 3%nat0_fast_decimal)
        per Nat0.Fast.Law.addition.associativity (Date.days.before.year &y)
          (Date.year's.days &y \into \Nat0.Fast) 3%nat0_fast_decimal
    = Date.days.before.year &y
        \add (3%nat0_fast_decimal \add (Date.year's.days &y \into \Nat0.Fast))
        per Nat0.Fast.Law.addition.commutativity (Date.year's.days &y \into \Nat0.Fast)
          3%nat0_fast_decimal
    = (Date.days.before.year &y \add 3%nat0_fast_decimal)
        \add (Date.year's.days &y \into \Nat0.Fast)
        per Nat0.Fast.Law.addition.associativity (Date.days.before.year &y) 3%nat0_fast_decimal
          (Date.year's.days &y \into \Nat0.Fast).
Qed.

(* January 4 is three days after January 1, so its place in its week is that
 * of January 1 moved on three times.
 *)
(* IsoWeekDate.Law.january.weekday *)
Theorem weekday
  : \forall (y : Year),
      Date.day.number (year's.january.fourth y) \modulo Weekday.week's.days
      = Weekday.represent.nat0.fast
          (Weekday.next (Weekday.next (Weekday.next
            (Date.day's.weekday.number (Date.days.before.year y))))).
Proof.
  intro y.
  lemma steps
    : Date.day.number (year's.january.fourth y)
      = Date.days.before.year y
        \add 1%nat0_fast_decimal \add 1%nat0_fast_decimal \add 1%nat0_fast_decimal.
  {
    leibniz (january.decomposition &y) in |- *.
    leibniz
      -> (Nat0.Fast.Law.addition.associativity
        (Date.days.before.year &y \add 1%nat0_fast_decimal) 1%nat0_fast_decimal
        1%nat0_fast_decimal),
      -> (Nat0.Fast.Law.addition.associativity (Date.days.before.year &y) 1%nat0_fast_decimal
        (1%nat0_fast_decimal \add 1%nat0_fast_decimal))
      in |- *.
    quod idem est.
  }
  leibniz
    (symm (Date.Law.weekdays.specification (Date.day.number (year's.january.fourth &y))))
    in |- *.
  leibniz &steps in |- *.
  euclid Weekday.represent.nat0.fast
          (Date.day's.weekday.number
            (Date.days.before.year &y
              \add 1%nat0_fast_decimal
              \add 1%nat0_fast_decimal
              \add 1%nat0_fast_decimal))
    = Weekday.represent.nat0.fast (Weekday.next
          (Date.day's.weekday.number
            (Date.days.before.year &y \add 1%nat0_fast_decimal \add 1%nat0_fast_decimal)))
        per Date.Law.weekdays.succession
          (Date.days.before.year &y \add 1%nat0_fast_decimal \add 1%nat0_fast_decimal)
    = Weekday.represent.nat0.fast (Weekday.next (Weekday.next
          (Date.day's.weekday.number (Date.days.before.year &y \add 1%nat0_fast_decimal))))
        per Date.Law.weekdays.succession (Date.days.before.year &y \add 1%nat0_fast_decimal)
    = Weekday.represent.nat0.fast (Weekday.next (Weekday.next (Weekday.next
          (Date.day's.weekday.number (Date.days.before.year &y)))))
        per Date.Law.weekdays.succession (Date.days.before.year &y).
Qed.

End january. (* IsoWeekDate.Law.january *)

Module start. (* IsoWeekDate.Law.start *)

(* The start of week 1 is January 4 with its remainder by 7 taken away, so it
 * is the whole weeks of January 4.
 *)
(* IsoWeekDate.Law.start.decomposition *)
Theorem decomposition
  : \forall (y : Year),
      year's.start y
      = (Date.day.number (year's.january.fourth y) \div Weekday.week's.days)
        \mul (Weekday.week's.days \into \Nat0.Fast).
Proof.
  intro y.
  lemma facto
    : Nat0.Fast.sub.saturating (Date.day.number (year's.january.fourth y))
        (Weekday.represent.nat0.fast
          (Date.day's.weekday.number (Date.day.number (year's.january.fourth y))))
      = (Date.day.number (year's.january.fourth y) \div Weekday.week's.days)
        \mul (Weekday.week's.days \into \Nat0.Fast).
  {
    leibniz (Date.Law.weekdays.specification (Date.day.number (year's.january.fourth &y))) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let n := (Date.day.number (year's.january.fourth &y) \into \Nat0) in |- *.
    let w := (Weekday.week's.days \into \Nat) in |- *.
    match (Nat0.Law.division.specification &n &w) with | e _ end.
    let proof f
      := Nat0.Law.subtraction.saturating.inversion.addition
        ((&n \div &w) \mul (&w \into \Nat0)) (&n \modulo &w).
    leibniz (Nat0.Law.conversion.from.nat.computation &w) in &f.
    leibniz &e in &f.
    ipso &f.
  }
  ipso facto.
Qed.

(* IsoWeekDate.Law.start.weekday *)
Theorem weekday : \forall (y : Year), Date.day's.weekday.number (year's.start y) = Weekday.Monday.
Proof.
  intro y.
  leibniz (start.decomposition &y) in |- *.
  let q := Date.day.number (year's.january.fourth y) \div Weekday.week's.days in |- *.
  lemma positive : 0%nat0_fast < (Weekday.week's.days \into \Nat0.Fast).
  {
    match
      (Ordered.Law.comparison.specification 0%nat0_fast (Weekday.week's.days \into \Nat0.Fast))
    with
    | strict _
    end.
    ipso (modus aequans &strict, (Identity.reflexivity Comparison.Less)).
  }
  match (Nat0.Fast.Law.addition.identity (&q \mul (Weekday.week's.days \into \Nat0.Fast))) with
  | _ vanishing
  end.
  lemma remainder
    : (&q \mul (Weekday.week's.days \into \Nat0.Fast)) \modulo Weekday.week's.days = 0%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &vanishing, &positive |- *.
    match (Nat0.Law.division.uniqueness _ _ _ _ (&vanishing \conj &positive)) with | _ facto end.
    ipso &facto.
  }
  unfold Date.day's.weekday.number in |- *.
  leibniz &remainder in |- *.
  quod idem est.
Qed.

(* January 4 lies in the week that week 1 starts. *)
(* IsoWeekDate.Law.start.boundedness *)
Theorem boundedness
  : \forall (y : Year),
      year's.start y <= Date.day.number (year's.january.fourth y)
      \Conjunction Date.day.number (year's.january.fourth y)
        < year's.start y \add (Weekday.week's.days \into \Nat0.Fast).
Proof.
  intro y.
  leibniz (start.decomposition &y) in |- *.
  lemma recombined
    : \forall (m : \Nat0.Fast) (d : \Nat.Fast),
      (((m \div d) \mul (d \into \Nat0.Fast)) \add (m \modulo d) = m).
  {
    intros m d.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match
      (Nat0.Law.division.specification (&m \into \Nat0)
        (&d \into \Nat))
    with | facto _ end.
    ipso &facto.
  }
  lemma bound
    : \forall (m : \Nat0.Fast) (d : \Nat.Fast), (m \modulo d < (d \into \Nat0.Fast))%nat0_fast.
  {
    intros m d.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match
      (Nat0.Law.division.specification (&m \into \Nat0)
        (&d \into \Nat))
    with | _ facto end.
    ipso &facto.
  }
  let proof e := &recombined (Date.day.number (year's.january.fourth &y)) Weekday.week's.days.
  let proof below := &bound (Date.day.number (year's.january.fourth &y)) Weekday.week's.days.
  let q := Date.day.number (year's.january.fourth y) \div Weekday.week's.days in &e |- *.
  let r := Date.day.number (year's.january.fourth y) \modulo Weekday.week's.days in &e, &below.
  leibniz (symm &e) in |- *.
  divide et impera.
  - leibniz
      (Nat0.Fast.Law.addition.commutativity (&q \mul (Weekday.week's.days \into \Nat0.Fast)) &r)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.addition.right.order.extensivity _ _).
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in &below |- *.
    ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &below).
Qed.

End start. (* IsoWeekDate.Law.start *)

Module year. (* IsoWeekDate.Law.year *)

(* A fact of the length of a week that the proofs below share. *)
(* IsoWeekDate.Law.year.week_comparison_less *)
#[local]
Lemma week_comparison_less
  : \forall (s : \Nat0.Fast),
      (s <=> (Weekday.week's.days \into \Nat0.Fast)) = Comparison.Less
      -> s < (Weekday.week's.days \into \Nat0.Fast).
Proof.
  intros s c.
  match (Ordered.Law.comparison.specification &s (Weekday.week's.days \into \Nat0.Fast))
  with | strict _ end.
  ipso (modus aequans &strict, &c).
Qed.

Module length. (* IsoWeekDate.Law.year.length *)

(* January 4 of the next year is a year's length later; a remainder [r] of
 * January 4 by 7 and a length [l] whose sum is [w] weeks and [s] days, [s]
 * under 7, put the next January 4 [w] whole weeks further.
 *)
(* IsoWeekDate.Law.year.length.quotient *)
Lemma quotient
  : \forall (y : Year) (w : \Nat0.Fast) (s : \Nat0.Fast) {r : \Nat0.Fast} {l : \Nat.Fast},
      Date.day.number (year's.january.fourth y) \modulo Weekday.week's.days = r
      -> Date.year's.days y = l
      -> w \mul (Weekday.week's.days \into \Nat0.Fast) \add s = r \add (l \into \Nat0.Fast)
      -> s < (Weekday.week's.days \into \Nat0.Fast)
      -> Date.day.number (year's.january.fourth (y \add 1)%nat_fast) \div Weekday.week's.days
        = Date.day.number (year's.january.fourth y) \div Weekday.week's.days \add w.
Proof.
  intros y w s r l remainder length counted below.
  lemma e
    : (Date.day.number (year's.january.fourth y) \div Weekday.week's.days)
      \mul (Weekday.week's.days \into \Nat0.Fast)
      \add Date.day.number (year's.january.fourth y) \modulo Weekday.week's.days
      = Date.day.number (year's.january.fourth y).
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Nat0.Law.division.specification
            (Date.day.number (year's.january.fourth &y) \into \Nat0)
            (Weekday.week's.days \into \Nat))
    with | facto _ end.
    ipso &facto.
  }
  leibniz &remainder in &e.
  let q := Date.day.number (year's.january.fourth y) \div Weekday.week's.days in &e |- *.
  lemma whole
    : (&q \add w) \mul (Weekday.week's.days \into \Nat0.Fast) \add s
      = Date.day.number (year's.january.fourth (y \add 1)%nat_fast).
  {
    leibniz
      -> (january.succession &y),
      -> &length
      in |- *.
    leibniz (symm &e) in |- *.
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            (Weekday.week's.days \into \Nat0.Fast) &q &w)
      with | _ distributed end.
    leibniz &distributed in |- *.
    leibniz
      -> (Nat0.Fast.Law.addition.associativity (&q \mul (Weekday.week's.days \into \Nat0.Fast))
        (&w \mul (Weekday.week's.days \into \Nat0.Fast)) &s),
      -> (Nat0.Fast.Law.addition.associativity (&q \mul (Weekday.week's.days \into \Nat0.Fast))
        &r (l \into \Nat0.Fast))
      in |- *.
    leibniz &counted in |- *.
    quod idem est.
  }
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &whole, &below |- *.
  match (Nat0.Law.division.uniqueness _ _ _ _ (&whole \conj &below)) with | facto _ end.
  ipso &facto.
Qed.

(* The starts of week 1 are the whole weeks of the two January 4ths, so
 * their distance is the difference of those weeks.
 *)
(* IsoWeekDate.Law.year.length.count *)
Lemma count
  : \forall (y : Year) (w : \Nat0.Fast),
      Date.day.number (year's.january.fourth (y \add 1)%nat_fast) \div Weekday.week's.days
      = Date.day.number (year's.january.fourth y) \div Weekday.week's.days \add w
      -> year's.weeks y = w.
Proof.
  intros y w h.
  lemma positive : 0%nat0_fast < (Weekday.week's.days \into \Nat0.Fast).
  {
    match
      (Ordered.Law.comparison.specification 0%nat0_fast (Weekday.week's.days \into \Nat0.Fast))
    with
    | strict _
    end.
    ipso (modus aequans &strict, (Identity.reflexivity Comparison.Less)).
  }
  unfold year's.weeks in |- *.
  leibniz
    -> (start.decomposition (&y \add 1)%nat_fast),
    -> (start.decomposition &y),
    -> &h
    in |- *.
  let q := Date.day.number (year's.january.fourth y) \div Weekday.week's.days in |- *.
  match (Nat0.Fast.Law.multiplication.distributivity.over.addition
          (Weekday.week's.days \into \Nat0.Fast) &q &w)
    with | _ distributed end.
  lemma inverted
    : Nat0.Fast.sub.saturating
        ((&w \mul (Weekday.week's.days \into \Nat0.Fast))
          \add (&q \mul (Weekday.week's.days \into \Nat0.Fast)))
          (&q \mul (Weekday.week's.days \into \Nat0.Fast))
      = &w \mul (Weekday.week's.days \into \Nat0.Fast).
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
  }
  leibniz
    -> &distributed,
    -> (Nat0.Fast.Law.addition.commutativity (&q \mul (Weekday.week's.days \into \Nat0.Fast))
      (&w \mul (Weekday.week's.days \into \Nat0.Fast))),
    -> &inverted
    in |- *.
  match (Nat0.Fast.Law.addition.identity (&w \mul (Weekday.week's.days \into \Nat0.Fast))) with
  | _ vanishing
  end.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &vanishing, &positive |- *.
  match (Nat0.Law.division.uniqueness _ _ _ _ (&vanishing \conj &positive)) with | facto _ end.
  ipso &facto.
Qed.

(* January 1 has one of seven weekdays and the year one of two lengths;
 * each of the fourteen cases puts the next January 4 52 or 53 whole weeks
 * further.
 *)
(* IsoWeekDate.Law.year.length.tabulation *)
Lemma tabulation
  : \forall (y : Year),
      Date.day.number (year's.january.fourth (y \add 1)%nat_fast) \div Weekday.week's.days
      = Date.day.number (year's.january.fourth y) \div Weekday.week's.days \add 52%nat0_fast_decimal
      \Disjunction Date.day.number (year's.january.fourth (y \add 1)%nat_fast)
        \div Weekday.week's.days
                    = Date.day.number (year's.january.fourth y) \div Weekday.week's.days
                      \add 53%nat0_fast_decimal.
Proof.
  intro y.
  let proof weekday := january.weekday &y.
  extro &weekday.
  match (Date.Law.year.length.dichotomy &y) with | common | leap end.
  -
    match (Date.day's.weekday.number (Date.days.before.year &y)) with
    | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
    end; intro weekday.
    + ipso ((quotient &y 52%nat0_fast_decimal 4%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                      (week_comparison_less 4%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso ((quotient &y 52%nat0_fast_decimal 5%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                      (week_comparison_less 5%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso ((quotient &y 52%nat0_fast_decimal 6%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                      (week_comparison_less 6%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso (_ \disj (quotient &y 53%nat0_fast_decimal 0%nat0_fast&weekday &common (Identity.reflexivity _)
                          (week_comparison_less 0%nat0_fast (Identity.reflexivity _)))).
    + ipso ((quotient &y 52%nat0_fast_decimal 1%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                      (week_comparison_less 1%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso ((quotient &y 52%nat0_fast_decimal 2%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                      (week_comparison_less 2%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso ((quotient &y 52%nat0_fast_decimal 3%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                      (week_comparison_less 3%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
  -
    match (Date.day's.weekday.number (Date.days.before.year &y)) with
    | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
    end; intro weekday.
    + ipso ((quotient &y 52%nat0_fast_decimal 5%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                      (week_comparison_less 5%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso ((quotient &y 52%nat0_fast_decimal 6%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                      (week_comparison_less 6%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso (_ \disj (quotient &y 53%nat0_fast_decimal 0%nat0_fast&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 0%nat0_fast (Identity.reflexivity _)))).
    + ipso (_ \disj (quotient &y 53%nat0_fast_decimal 1%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 1%nat0_fast_decimal (Identity.reflexivity _)))).
    + ipso ((quotient &y 52%nat0_fast_decimal 2%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                      (week_comparison_less 2%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso ((quotient &y 52%nat0_fast_decimal 3%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                      (week_comparison_less 3%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
    + ipso ((quotient &y 52%nat0_fast_decimal 4%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                      (week_comparison_less 4%nat0_fast_decimal (Identity.reflexivity _))) \disj _).
Qed.

(* IsoWeekDate.Law.year.length.dichotomy *)
Theorem dichotomy
  : \forall (y : Year),
      year's.weeks y = 52%nat0_fast_decimal \Disjunction year's.weeks y = 53%nat0_fast_decimal.
Proof.
  intro y.
  match (year.length.tabulation &y) with | short | long end.
  - ipso ((year.length.count &y 52%nat0_fast_decimal &short) \disj _).
  - ipso (_ \disj (year.length.count &y 53%nat0_fast_decimal &long)).
Qed.

(* A year of 53 weeks is one whose January 1 is a Thursday, or a leap year
 * whose January 1 is a Wednesday: each of the fourteen cases of
 * [tabulation] is checked.
 *)
(* IsoWeekDate.Law.year.length.specification *)
Theorem specification
  : \forall (y : Year),
      year's.weeks y = 53%nat0_fast_decimal
      \Biconditional (Date.day's.weekday.number (Date.days.before.year y) = Weekday.Thursday
          \Disjunction (Date.test.leap y = true
                        \Conjunction Date.day's.weekday.number (Date.days.before.year y)
                          = Weekday.Wednesday)).
Proof.
  intro y.
  lemma distinct : \neg (52%nat0_fast_decimal = 53%nat0_fast_decimal).
  {
    intro e.
    let proof f := Option.Law.some.injectivity (congru (\into Option \Nat.Fast), &e).
    ex &f quodlibet.
  }
  let proof weekday := january.weekday &y.
  extro &weekday.
  match (Date.Law.year.length.dichotomy &y) with | common | leap end.
  -
    lemma ordinary : \neg (Date.test.leap y = true).
    {
      intro l.
      let proof f := modus aequans (Date.Law.year.length.specification &y), &l.
      leibniz &common in &f.
      ex &f quodlibet.
    }
    match (Date.day's.weekday.number (Date.days.before.year &y)) with
    | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
    end; intro weekday.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 4%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                          (week_comparison_less 4%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 5%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                          (week_comparison_less 5%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 6%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                          (week_comparison_less 6%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | l _ end.
          ex (&ordinary &l) quodlibet.
    + let proof c := year.length.count &y 53%nat0_fast_decimal
                      (quotient &y 53%nat0_fast_decimal 0%nat0_fast&weekday &common (Identity.reflexivity _)
                          (week_comparison_less 0%nat0_fast (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        ipso ((Identity.reflexivity Weekday.Thursday) \disj _).
      * intro h.
        ipso &c.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 1%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                          (week_comparison_less 1%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 2%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                          (week_comparison_less 2%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 3%nat0_fast_decimal&weekday &common (Identity.reflexivity _)
                          (week_comparison_less 3%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
  -
    lemma leap_year : Date.test.leap y = true.
    {
      ipso (modus aequans (Date.Law.year.length.specification &y), &leap).
    }
    match (Date.day's.weekday.number (Date.days.before.year &y)) with
    | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
    end; intro weekday.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 5%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 5%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 6%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 6%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 53%nat0_fast_decimal
                      (quotient &y 53%nat0_fast_decimal 0%nat0_fast&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 0%nat0_fast (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        ipso (_ \disj (&leap_year \conj (Identity.reflexivity Weekday.Wednesday))).
      * intro h.
        ipso &c.
    + let proof c := year.length.count &y 53%nat0_fast_decimal
                      (quotient &y 53%nat0_fast_decimal 1%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 1%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        ipso ((Identity.reflexivity Weekday.Thursday) \disj _).
      * intro h.
        ipso &c.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 2%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 2%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 3%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 3%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52%nat0_fast_decimal
                      (quotient &y 52%nat0_fast_decimal 4%nat0_fast_decimal&weekday &leap (Identity.reflexivity _)
                          (week_comparison_less 4%nat0_fast_decimal (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        --
          match &wednesday with | _ e end.
          ex &e quodlibet.
Qed.

(* The whole weeks before January 4 grow by the weeks of the year. *)
(* IsoWeekDate.Law.year.length.carry *)
Theorem carry
  : \forall (y : Year),
      Date.day.number (year's.january.fourth (y \add 1)%nat_fast) \div Weekday.week's.days
      = Date.day.number (year's.january.fourth y) \div Weekday.week's.days \add year's.weeks y.
Proof.
  intro y.
  match (year.length.tabulation &y) with | short | long end.
  - leibniz (year.length.count &y 52%nat0_fast_decimal &short) in |- *.
    ipso &short.
  - leibniz (year.length.count &y 53%nat0_fast_decimal &long) in |- *.
    ipso &long.
Qed.

End length. (* IsoWeekDate.Law.year.length *)

(* The next ISO year starts its weeks later by the number of weeks of this
 * one.
 *)
(* IsoWeekDate.Law.year.succession *)
Theorem succession
  : \forall (y : Year),
      year's.start (y \add 1)%nat_fast
      = year's.start y \add year's.weeks y \mul (Weekday.week's.days \into \Nat0.Fast).
Proof.
  intro y.
  leibniz
    -> (start.decomposition (&y \add 1)%nat_fast),
    -> (start.decomposition &y),
    -> (year.length.carry &y)
    in |- *.
  match (Nat0.Fast.Law.multiplication.distributivity.over.addition
          (Weekday.week's.days \into \Nat0.Fast)
          (Date.day.number (year's.january.fourth &y) \div Weekday.week's.days)
            (year's.weeks &y))
    with | _ distributed end.
  ipso &distributed.
Qed.

End year. (* IsoWeekDate.Law.year *)

(* A fact of the length of a week that the proofs below share. *)
(* IsoWeekDate.Law.week_multiplication_succession *)
#[local]
Lemma week_multiplication_succession
  : \forall (m : \Nat0.Fast),
      (m \add 1%nat0_fast_decimal) \mul (Weekday.week's.days \into \Nat0.Fast)
      = m \mul (Weekday.week's.days \into \Nat0.Fast) \add (Weekday.week's.days \into \Nat0.Fast).
Proof.
  intro m.
  match (Nat0.Fast.Law.multiplication.distributivity.over.addition
          (Weekday.week's.days \into \Nat0.Fast) &m 1%nat0_fast_decimal)
    with | _ distributed end.
  match (Nat0.Fast.Law.multiplication.identity (Weekday.week's.days \into \Nat0.Fast))
    with | one _ end.
  leibniz
    -> &distributed,
    -> &one
    in |- *.
  quod idem est.
Qed.

Module week. (* IsoWeekDate.Law.week *)

(* Week [k], counted from the week of 0001-01-01, belongs to the ISO year of
 * its Thursday: the Thursday lies in that year, so January 4 of the year is
 * no later than the week, and January 4 of the next year is after it.
 *)
(* IsoWeekDate.Law.week.boundedness *)
Theorem boundedness
  : \forall (k : \Nat0.Fast),
      let y :=
        Date.year
          (Date.interpret.days
            (k \mul (Weekday.week's.days \into \Nat0.Fast)
              \add Weekday.represent.nat0.fast Weekday.Thursday))
            in
      Date.day.number (year's.january.fourth y) \div Weekday.week's.days <= k
      \Conjunction k
        < Date.day.number (year's.january.fourth (y \add 1)%nat_fast) \div Weekday.week's.days.
Proof.
  intros k y.
  lemma thursday : Weekday.represent.nat0.fast Weekday.Thursday = 3%nat0_fast_decimal.
  {
    quod idem est.
  }
  match (Date.Law.number.boundedness
          (Date.interpret.days
            (&k \mul (Weekday.week's.days \into \Nat0.Fast)
              \add Weekday.represent.nat0.fast Weekday.Thursday)))
    with | low high end.
  let &y in &low, &high.
  leibniz
    -> (Date.Law.number.retraction
      (&k \mul (Weekday.week's.days \into \Nat0.Fast)
        \add Weekday.represent.nat0.fast Weekday.Thursday)),
    -> &thursday
    in &low, &high.
  divide et impera.
  -
    match (Ordered.trichotomy
            &k (Date.day.number (year's.january.fourth &y) \div Weekday.week's.days))
      with | smaller | rest end.
    +
      lemma t
        : (&k \add 1%nat0_fast_decimal) \mul (Weekday.week's.days \into \Nat0.Fast)
          <= Date.day.number (year's.january.fourth y).
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &smaller |- *.
        ipso
          (modus aequans (Nat0.Law.division.characterization _ _ _),
            (Nat0.Law.order.succession _ _ &smaller)).
      }
      leibniz
        -> (january.decomposition &y),
        -> (week_multiplication_succession &k)
        in &t.
      lemma u
        : 3%nat0_fast_decimal \add Date.days.before.year y
          <= 3%nat0_fast_decimal
            \add (&k \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal).
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &low |- *.
        ipso (Nat0.Law.addition.order.monotonicity _ _ _ &low).
      }
      leibniz
        -> (Nat0.Fast.Law.addition.commutativity 3%nat0_fast_decimal
          (Date.days.before.year &y)),
        -> (Nat0.Fast.Law.addition.commutativity 3%nat0_fast_decimal
          (&k \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal))
        in &u.
      lemma short
        : &k \mul (Weekday.week's.days \into \Nat0.Fast)
            \add 3%nat0_fast_decimal \add 3%nat0_fast_decimal
          < &k \mul (Weekday.week's.days \into \Nat0.Fast) \add (Weekday.week's.days \into \Nat0.Fast).
      {
        unfold Nat0.Fast.LessThan in |- *.
        exists 1.
        leibniz
          -> (Nat0.Fast.Law.addition.associativity
            (&k \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal)
            3%nat0_fast_decimal 1%nat0_fast_decimal),
          -> (Nat0.Fast.Law.addition.associativity (&k \mul (Weekday.week's.days \into \Nat0.Fast))
            3%nat0_fast_decimal (3%nat0_fast_decimal \add 1%nat0_fast_decimal))
          in |- *.
        quod idem est.
      }
      euclid &k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add (Weekday.week's.days \into \Nat0.Fast)
        <= Date.days.before.year &y
          \add 3%nat0_fast_decimal                                          per &t
        <= &k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal
          \add 3%nat0_fast_decimal  per &u
        <  &k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add (Weekday.week's.days \into \Nat0.Fast)   per &short
        |- g.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &g.
      ex (Nat0.Law.order.strict.irreflexivity _ &g) quodlibet.
    +
      match &rest with | same | greater end.
      * ipso ((symm &same) \disj _).
      * disj _, &greater.
  -
    lemma s
      : &k \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal \add 1%nat0_fast_decimal
        <= Date.days.before.year (y \add 1)%nat_fast.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &high |- *.
      ipso (Nat0.Law.order.succession _ _ &high).
    }
    lemma u
      : 3%nat0_fast_decimal
        \add (&k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal
          \add 1%nat0_fast_decimal)
        <= 3%nat0_fast_decimal \add Date.days.before.year (y \add 1)%nat_fast.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &s |- *.
      ipso (Nat0.Law.addition.order.monotonicity _ _ _ &s).
    }
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity 3%nat0_fast_decimal
        (&k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal \add 1%nat0_fast_decimal)),
      -> (Nat0.Fast.Law.addition.commutativity 3%nat0_fast_decimal
        (Date.days.before.year (&y \add 1)%nat_fast))
      in &u.
    lemma level
      : &k \mul (Weekday.week's.days \into \Nat0.Fast)
        \add 3%nat0_fast_decimal
        \add 1%nat0_fast_decimal
        \add 3%nat0_fast_decimal
        = (&k \add 1%nat0_fast_decimal) \mul (Weekday.week's.days \into \Nat0.Fast).
    {
      leibniz (week_multiplication_succession &k) in |- *.
      leibniz
        -> (Nat0.Fast.Law.addition.associativity
          (&k \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal)
          1%nat0_fast_decimal 3%nat0_fast_decimal),
        -> (Nat0.Fast.Law.addition.associativity (&k \mul (Weekday.week's.days \into \Nat0.Fast))
          3%nat0_fast_decimal (1%nat0_fast_decimal \add 3%nat0_fast_decimal))
        in |- *.
      quod idem est.
    }
    leibniz?
      &level,
      (january.decomposition (&y \add 1)%nat_fast)
      in &u.
    lemma q
      : &k \add 1%nat0_fast_decimal
        <= Date.day.number (year's.january.fourth (y \add 1)%nat_fast) \div Weekday.week's.days.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &u |- *.
      ipso (modus aequans (Nat0.Law.division.characterization _ _ _), &u).
    }
    lemma step : &k < &k \add 1%nat0_fast_decimal.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists 1.
      quod idem est.
    }
    ipso (Closure.Reflexive.Law.right.absorption &step &q).
Qed.

(* The converse of [boundedness]: a week between the whole weeks of
 * January 4 of [y] and of [y \add 1] has its Thursday in [y].
 *)
(* IsoWeekDate.Law.week.location *)
Theorem location
  : \forall (y : Year) (k : \Nat0.Fast),
      Date.day.number (year's.january.fourth y) \div Weekday.week's.days <= k
      -> k < Date.day.number (year's.january.fourth (y \add 1)%nat_fast) \div Weekday.week's.days
      -> Date.days.before.year y
        <= k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add Weekday.represent.nat0.fast Weekday.Thursday
        \Conjunction k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add Weekday.represent.nat0.fast Weekday.Thursday
                      < Date.days.before.year (y \add 1)%nat_fast.
Proof.
  intros y k lower upper.
  lemma thursday : Weekday.represent.nat0.fast Weekday.Thursday = 3%nat0_fast_decimal.
  {
    quod idem est.
  }
  leibniz &thursday in |- *.
  divide et impera.
  -
    lemma e
      : (Date.day.number (year's.january.fourth y) \div Weekday.week's.days)
        \mul (Weekday.week's.days \into \Nat0.Fast)
        \add Date.day.number (year's.january.fourth y) \modulo Weekday.week's.days
        = Date.day.number (year's.january.fourth y).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      match (Nat0.Law.division.specification
              (Date.day.number (year's.january.fourth &y) \into \Nat0)
              (Weekday.week's.days \into \Nat))
      with | facto _ end.
      ipso &facto.
    }
    lemma below
      : Date.day.number (year's.january.fourth y) \modulo Weekday.week's.days
        < (Weekday.week's.days \into \Nat0.Fast).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      match (Nat0.Law.division.specification
              (Date.day.number (year's.january.fourth &y) \into \Nat0)
              (Weekday.week's.days \into \Nat))
      with | _ facto end.
      ipso &facto.
    }
    let a := Date.day.number (year's.january.fourth y) \div Weekday.week's.days in &e, &lower.
    let r := Date.day.number (year's.january.fourth y) \modulo Weekday.week's.days in &e, &below.
    leibniz (january.decomposition &y) in &e.
    lemma inside
      : Date.days.before.year y \add 3%nat0_fast_decimal
        < &a \mul (Weekday.week's.days \into \Nat0.Fast) \add (Weekday.week's.days \into \Nat0.Fast).
    {
      leibniz (symm &e) in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &below |- *.
      ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &below).
    }
    lemma s
      : Date.days.before.year y \add 3%nat0_fast_decimal \add 1%nat0_fast_decimal
        <= &a \mul (Weekday.week's.days \into \Nat0.Fast) \add (Weekday.week's.days \into \Nat0.Fast).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &inside |- *.
      ipso (Nat0.Law.order.succession _ _ &inside).
    }
    lemma wide
      : &a \mul (Weekday.week's.days \into \Nat0.Fast) \add (Weekday.week's.days \into \Nat0.Fast)
        = &a \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal
          \add 3%nat0_fast_decimal
          \add 1%nat0_fast_decimal.
    {
      leibniz
        -> (Nat0.Fast.Law.addition.associativity
          (&a \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal)
          3%nat0_fast_decimal 1%nat0_fast_decimal),
        -> (Nat0.Fast.Law.addition.associativity (&a \mul (Weekday.week's.days \into \Nat0.Fast))
          3%nat0_fast_decimal (3%nat0_fast_decimal \add 1%nat0_fast_decimal))
        in |- *.
      quod idem est.
    }
    leibniz &wide in &s.
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity
        (Date.days.before.year &y \add 3%nat0_fast_decimal) 1%nat0_fast_decimal),
      -> (Nat0.Fast.Law.addition.commutativity
        (&a \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal \add 3%nat0_fast_decimal)
        1%nat0_fast_decimal)
      in &s.
    lemma c1
      : Date.days.before.year y \add 3%nat0_fast_decimal
        <= &a \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal \add 3%nat0_fast_decimal.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &s |- *.
      ipso (Nat0.Law.addition.order.cancellation _ _ _ &s).
    }
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity (Date.days.before.year &y) 3%nat0_fast_decimal),
      -> (Nat0.Fast.Law.addition.commutativity
        (&a \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal)
        3%nat0_fast_decimal)
      in &c1.
    lemma c2
      : Date.days.before.year y
        <= &a \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &c1 |- *.
      ipso (Nat0.Law.addition.order.cancellation _ _ _ &c1).
    }
    lemma multiple
      : &a \mul (Weekday.week's.days \into \Nat0.Fast)
        <= &k \mul (Weekday.week's.days \into \Nat0.Fast).
    {
      match &lower with | same | smaller end.
      - leibniz &same in |- *.
        ipso ((Identity.reflexivity (&k \mul (Weekday.week's.days \into \Nat0.Fast))) \disj _).
      - leibniz
          -> (Nat0.Fast.Law.multiplication.commutativity &a
            (Weekday.week's.days \into \Nat0.Fast)),
          -> (Nat0.Fast.Law.multiplication.commutativity &k
            (Weekday.week's.days \into \Nat0.Fast))
          in |- *.
        lemma strict
          : (Weekday.week's.days \into \Nat0.Fast) \mul &a
            < (Weekday.week's.days \into \Nat0.Fast) \mul &k.
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &smaller |- *.
          ipso (Nat0.Law.multiplication.left.order.strict.monotonicity _ _ _ &smaller).
        }
        disj _, &strict.
    }
    lemma m3
      : 3%nat0_fast_decimal \add &a \mul (Weekday.week's.days \into \Nat0.Fast)
        <= 3%nat0_fast_decimal \add &k \mul (Weekday.week's.days \into \Nat0.Fast).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &multiple |- *.
      ipso (Nat0.Law.addition.order.monotonicity _ _ _ &multiple).
    }
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity 3%nat0_fast_decimal
        (&a \mul (Weekday.week's.days \into \Nat0.Fast))),
      -> (Nat0.Fast.Law.addition.commutativity 3%nat0_fast_decimal
        (&k \mul (Weekday.week's.days \into \Nat0.Fast)))
      in &m3.
    ipso (Closure.Reflexive.Law.transitivity _ _ _ &c2 &m3).
  -
    lemma t
      : (&k \add 1%nat0_fast_decimal) \mul (Weekday.week's.days \into \Nat0.Fast)
        <= Date.day.number (year's.january.fourth (y \add 1)%nat_fast).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &upper |- *.
      ipso
        (modus aequans (Nat0.Law.division.characterization _ _ _),
          (Nat0.Law.order.succession _ _ &upper)).
    }
    leibniz
      -> (january.decomposition (&y \add 1)%nat_fast),
      -> (week_multiplication_succession &k)
      in &t.
    lemma level
      : &k \mul (Weekday.week's.days \into \Nat0.Fast) \add (Weekday.week's.days \into \Nat0.Fast)
        = &k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal
          \add 1%nat0_fast_decimal
          \add 3%nat0_fast_decimal.
    {
      leibniz
        -> (Nat0.Fast.Law.addition.associativity
          (&k \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal)
          1%nat0_fast_decimal 3%nat0_fast_decimal),
        -> (Nat0.Fast.Law.addition.associativity (&k \mul (Weekday.week's.days \into \Nat0.Fast))
          3%nat0_fast_decimal (1%nat0_fast_decimal \add 3%nat0_fast_decimal))
        in |- *.
      quod idem est.
    }
    leibniz &level in &t.
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity
        (&k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal \add 1%nat0_fast_decimal)
        3%nat0_fast_decimal),
      -> (Nat0.Fast.Law.addition.commutativity (Date.days.before.year (&y \add 1)%nat_fast)
        3%nat0_fast_decimal)
      in &t.
    lemma c
      : &k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal \add 1%nat0_fast_decimal
        <= Date.days.before.year (y \add 1)%nat_fast.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &t |- *.
      ipso (Nat0.Law.addition.order.cancellation _ _ _ &t).
    }
    lemma step
      : &k \mul (Weekday.week's.days \into \Nat0.Fast) \add 3%nat0_fast_decimal
        < &k \mul (Weekday.week's.days \into \Nat0.Fast)
          \add 3%nat0_fast_decimal \add 1%nat0_fast_decimal.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists 1.
      quod idem est.
    }
    ipso (Closure.Reflexive.Law.right.absorption &step &c).
Qed.

(* The week's place in its ISO year is at most the weeks of that year, by
 * [boundedness] and [year.length.carry].
 *)
(* IsoWeekDate.Law.week.validity *)
Theorem validity
  : \forall (k : \Nat0.Fast),
      let y :=
        Date.year
          (Date.interpret.days
            (k \mul (Weekday.week's.days \into \Nat0.Fast)
              \add Weekday.represent.nat0.fast Weekday.Thursday))
            in
      Assert
        (test.valid y
          (Nat0.Fast.successor
              (Nat0.Fast.sub.saturating k
                (Date.day.number (year's.january.fourth y) \div Weekday.week's.days)))).
Proof.
  intros k y.
  match (week.boundedness &k) with | lower upper end.
  let &y in &lower, &upper.
  leibniz (year.length.carry &y) in &upper.
  let a
    := Date.day.number (year's.january.fourth y) \div Weekday.week's.days in &lower, &upper |- *.
  lemma restored : &a \add Nat0.Fast.sub.saturating &k &a = &k.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &lower |- *.
    ipso (Nat0.Law.subtraction.saturating.specification &lower).
  }
  leibniz (symm &restored) in &upper.
  lemma inner : Nat0.Fast.sub.saturating &k &a < year's.weeks &y.
  {
    unfold Nat0.Fast.LessThan in &upper |- *.
    match &upper with | j e end.
    leibniz (symm (Nat0.Fast.Law.conversion.from.nat.fast.computation &j)) in &e.
    leibniz
      (Nat0.Fast.Law.addition.associativity &a (Nat0.Fast.sub.saturating &k &a)
        (&j \into \Nat0.Fast))
      in &e.
    match (Nat0.Fast.Law.addition.cancellativity
            &a (Nat0.Fast.sub.saturating &k &a \add (&j \into \Nat0.Fast)) (year's.weeks &y))
      with | cancel _ end.
    exists &j.
    ipso (&cancel &e).
  }
  lemma fits
    : (Nat0.Fast.successor (Nat0.Fast.sub.saturating &k &a)) \into \Nat0.Fast
      <= year's.weeks &y.
  {
    leibniz
      (Nat0.Fast.Law.conversion.from.nat.fast.computation
        (Nat0.Fast.successor (Nat0.Fast.sub.saturating &k &a)))
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &inner |- *.
    leibniz
      (Nat0.Law.successor.specification
        (Nat0.sub.saturating (&k \into \Nat0) (&a \into \Nat0)))
      in |- *.
    ipso (Nat0.Law.order.succession _ _ &inner).
  }
  unfold test.valid in |- *.
  let proof checked
    := modus aequans
      (Ordered.Law.order.reflection
        ((Nat0.Fast.successor (Nat0.Fast.sub.saturating &k &a)) \into \Nat0.Fast)
          (year's.weeks &y)),
      &fits.
  ipso (modus aequans (Assert.Law.specification _), &checked).
Qed.

End week. (* IsoWeekDate.Law.week *)

End Law1. (* IsoWeekDate.Law *)
Import Law1.

(* The date of the day: the start of week 1, the whole weeks before the
 * week, and the day's place in its week.
 *)
#[export]
Instance IsoWeekDate_into_date
  : IsoWeekDate \Into Date :=
  {| Into.into :=
      \fun (x : IsoWeekDate) .
        Date.interpret.days
          (year's.start (year x)
            \add Nat0.Fast.sub.saturating (week x \into \Nat0.Fast) 1%nat0_fast_decimal
              \mul (Weekday.week's.days \into \Nat0.Fast)
            \add Weekday.represent.nat0.fast (weekday x)) |}.

(* The ISO week date of [d]: its week has [k] whole weeks before it, counted
 * from the week of 0001-01-01, and its ISO year is the year of that week's
 * Thursday. It stands below [week.validity] because its constructor takes
 * that proof.
 *)
#[export]
Instance Date_into_iso_week_date
  : Date \Into IsoWeekDate :=
  {| Into.into :=
      \fun (d : Date) .
        let k := Date.day.number d \div Weekday.week's.days in
        let y :=
          Date.year
            (Date.interpret.days
              (k \mul (Weekday.week's.days \into \Nat0.Fast)
                \add Weekday.represent.nat0.fast Weekday.Thursday))
            in
        IsoWeekDate.introduction y
          (Nat0.Fast.successor
            (Nat0.Fast.sub.saturating k
              (Date.day.number (year's.january.fourth y) \div Weekday.week's.days)))
          (Date.weekday d) (week.validity k) |}.

(* IsoWeekDate.equal_to *)
(* [IsoWeekDate -> IsoWeekDate -> \Bool] *)
Definition equal_to := \fun (x1 : IsoWeekDate) (x2 : IsoWeekDate) .
  ((x1 \into Date) == (x2 \into Date)).

Module hash. (* IsoWeekDate.hash *)

(* [x] read into a hasher as the date it stands for, by [Date.hash.absorb]. *)
(* IsoWeekDate.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> IsoWeekDate -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (Date.hash.absorb \compose (\into Date) : IsoWeekDate -> S -> S).

End hash. (* IsoWeekDate.hash *)

(* The order of the dates the two stand for. *)
(* IsoWeekDate.precedes *)
(* [IsoWeekDate -> IsoWeekDate -> \Bool] *)
Definition precedes := \fun (x1 : IsoWeekDate) (x2 : IsoWeekDate) .
  ((x1 \into Date) \precedes (x2 \into Date)).


(* IsoWeekDate.Precedes *)
(* [IsoWeekDate -> IsoWeekDate -> \Prop] *)
Definition Precedes := \fun (x1 : IsoWeekDate) (x2 : IsoWeekDate) .
  ((x1 \into Date) < (x2 \into Date))%date.

Module Law2. (* IsoWeekDate.Law *)

Module conversion. (* IsoWeekDate.Law.conversion *)

Module date. (* IsoWeekDate.Law.conversion.date *)

(* The start of the ISO year and the whole weeks after it give back the whole
 * weeks of the day number, and the weekday its remainder by 7.
 *)
(* IsoWeekDate.Law.conversion.date.retraction *)
Theorem retraction : \forall (d : Date), d \into IsoWeekDate \into Date = d.
Proof.
  intro d.
  lemma facto
    : let k := Date.day.number d \div Weekday.week's.days in
      let y :=
        Date.year
          (Date.interpret.days
            (k \mul (Weekday.week's.days \into \Nat0.Fast)
              \add Weekday.represent.nat0.fast Weekday.Thursday))
            in
      Date.interpret.days
        (year's.start y
          \add Nat0.Fast.sub.saturating
            ((Nat0.Fast.successor
                (Nat0.Fast.sub.saturating k
                  (Date.day.number (year's.january.fourth y) \div Weekday.week's.days)))
              \into \Nat0.Fast)
            1%nat0_fast_decimal
            \mul (Weekday.week's.days \into \Nat0.Fast)
          \add Weekday.represent.nat0.fast (Date.weekday d))
      = d.
  {
    intros k y.
    match (week.boundedness &k) with | lower _ end.
    let &y in &lower.
    leibniz (start.decomposition &y) in |- *.
    let a := Date.day.number (year's.january.fourth y) \div Weekday.week's.days in &lower |- *.
    lemma back
      : Nat0.Fast.sub.saturating
          ((Nat0.Fast.successor (Nat0.Fast.sub.saturating &k &a)) \into \Nat0.Fast)
          1%nat0_fast_decimal
        = Nat0.Fast.sub.saturating &k &a.
    {
      leibniz
        (Nat0.Fast.Law.conversion.from.nat.fast.computation
          (Nat0.Fast.successor (Nat0.Fast.sub.saturating &k &a)))
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      leibniz
        (Nat0.Law.successor.specification
          (Nat0.sub.saturating (&k \into \Nat0) (&a \into \Nat0)))
        in |- *.
      ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
    }
    leibniz &back in |- *.
    unfold Date.weekday, (_ \compose _) in |- *.
    leibniz (Date.Law.weekdays.specification (Date.day.number &d)) in |- *.
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            (Weekday.week's.days \into \Nat0.Fast) &a (Nat0.Fast.sub.saturating &k &a))
      with | _ distributed end.
    leibniz (symm &distributed) in |- *.
    lemma restored : &a \add Nat0.Fast.sub.saturating &k &a = &k.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &lower |- *.
      ipso (Nat0.Law.subtraction.saturating.specification &lower).
    }
    leibniz &restored in |- *.
    lemma e
      : (Date.day.number d \div Weekday.week's.days) \mul (Weekday.week's.days \into \Nat0.Fast)
        \add Date.day.number d \modulo Weekday.week's.days
        = Date.day.number d.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      match (Nat0.Law.division.specification
              (Date.day.number &d \into \Nat0)
              (Weekday.week's.days \into \Nat))
      with | facto _ end.
      ipso &facto.
    }
    let &k in &e.
    leibniz &e in |- *.
    ipso (Date.Law.number.section &d).
  }
  ipso facto.
Qed.

(* The day number of [x \into Date] is the whole weeks before the week
 * of [x] and the day's place, so its quotient by 7 lies between the whole
 * weeks of the two January 4ths around [x], its Thursday lies in the year of
 * [x], and every part of [x] comes back.
 *)
(* IsoWeekDate.Law.conversion.date.section *)
Theorem section : \forall (x : IsoWeekDate), x \into Date \into IsoWeekDate = x.
Proof.
  intro x.
  match &x with | introduction y w d p end.
  lemma place : Weekday.represent.nat0.fast d < (Weekday.week's.days \into \Nat0.Fast).
  {
    match
      (Ordered.Law.comparison.specification (Weekday.represent.nat0.fast &d)
        (Weekday.week's.days \into \Nat0.Fast))
      with | strict _ end.
    lemma facto
      : ((Weekday.represent.nat0.fast d) <=> (Weekday.week's.days \into \Nat0.Fast))
        = Comparison.Less.
    {
      match &d with
      | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
      end; quod idem est.
    }
    ipso (modus aequans &strict, &facto).
  }
  lemma within : (w \into \Nat0.Fast) <= year's.weeks y.
  {
    let proof checked := modus aequans (Assert.Law.specification _), &p.
    unfold test.valid in &checked.
    let proof facto
      := modus aequans (Ordered.Law.order.reflection (&w \into \Nat0.Fast) (year's.weeks &y)),
        &checked.
    ipso facto.
  }
  lemma restored
    : Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal \add 1%nat0_fast_decimal
      = (w \into \Nat0.Fast).
  {
    let proof r := Date.Law.year.antecedence.restoration w.
    unfold Date.years.before in &r.
    ipso &r.
  }
  let X := IsoWeekDate.introduction y w d p in |- *.
  lemma retracted
    : Date.day.number (X \into Date)
      = year's.start y
        \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal
          \mul (Weekday.week's.days \into \Nat0.Fast)
        \add Weekday.represent.nat0.fast d.
  {
    let proof facto := Date.Law.number.retraction
      (year's.start &y
        \add Nat0.Fast.sub.saturating (&w \into \Nat0.Fast) 1%nat0_fast_decimal
          \mul (Weekday.week's.days \into \Nat0.Fast)
        \add Weekday.represent.nat0.fast &d).
    ipso facto.
  }
  lemma spread
    : year's.start y
      \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal
        \mul (Weekday.week's.days \into \Nat0.Fast)
      \add Weekday.represent.nat0.fast d
      = (Date.day.number (year's.january.fourth y) \div Weekday.week's.days
        \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal)
          \mul (Weekday.week's.days \into \Nat0.Fast)
        \add Weekday.represent.nat0.fast d.
  {
    leibniz (start.decomposition &y) in |- *.
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            (Weekday.week's.days \into \Nat0.Fast)
            (Date.day.number (year's.january.fourth &y) \div Weekday.week's.days)
              (Nat0.Fast.sub.saturating (&w \into \Nat0.Fast) 1%nat0_fast_decimal))
      with | _ distributed end.
    leibniz &distributed in |- *.
    quod idem est.
  }
  lemma unique
    : \forall (q : \Nat0.Fast) (v : \Nat.Fast) (r : \Nat0.Fast),
        (r < (v \into \Nat0.Fast))%nat0_fast
        -> ((((q \mul (v \into \Nat0.Fast)) \add r) \div v = q))
          \Conjunction ((((q \mul (v \into \Nat0.Fast)) \add r) \modulo v = r)).
  {
    intros q v r h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &h.
    match (Nat0.Law.division.uniqueness _ _ (&q \into \Nat0) _ ((refl _) \conj &h))
    with | quotient remainder end.
    divide et impera.
    - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &quotient.
    - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &remainder.
  }
  match (&unique
          (Date.day.number (year's.january.fourth &y) \div Weekday.week's.days
            \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal)
          Weekday.week's.days (Weekday.represent.nat0.fast &d) &place)
    with | quotient remainder end.
  leibniz (symm &spread) in &quotient, &remainder.
  lemma next
    : Date.day.number (year's.january.fourth y) \div Weekday.week's.days
      \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal
      \add 1%nat0_fast_decimal
      <= Date.day.number (year's.january.fourth (y \add 1)%nat_fast) \div Weekday.week's.days.
  {
    leibniz (year.length.carry &y) in |- *.
    leibniz
      -> (Nat0.Fast.Law.addition.associativity
        (Date.day.number (year's.january.fourth &y) \div Weekday.week's.days)
          (Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal)
          1%nat0_fast_decimal),
      -> &restored
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &within |- *.
    ipso (Nat0.Law.addition.order.monotonicity _ _ _ &within).
  }
  lemma step
    : Date.day.number (year's.january.fourth y) \div Weekday.week's.days
      \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal
      < Date.day.number (year's.january.fourth y) \div Weekday.week's.days
        \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal
        \add 1%nat0_fast_decimal.
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists 1.
    quod idem est.
  }
  let proof upper := Closure.Reflexive.Law.right.absorption &step &next.
  lemma lower
    : Date.day.number (year's.january.fourth y) \div Weekday.week's.days
      <= Date.day.number (year's.january.fourth y) \div Weekday.week's.days
        \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal.
  {
    leibniz
      (Nat0.Fast.Law.addition.commutativity
        (Date.day.number (year's.january.fourth &y) \div Weekday.week's.days)
          (Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal))
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    ipso (Nat0.Law.addition.right.order.extensivity _ _).
  }
  match (week.location &y
          (Date.day.number (year's.january.fourth &y) \div Weekday.week's.days
            \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal)
          &lower &upper)
    with | low high end.
  match (Date.Law.number.boundedness
          (Date.interpret.days
              ((Date.day.number (year's.january.fourth &y) \div Weekday.week's.days
                \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal)
                \mul (Weekday.week's.days \into \Nat0.Fast)
                \add Weekday.represent.nat0.fast Weekday.Thursday)))
    with | own_low own_high end.
  leibniz
    (Date.Law.number.retraction
      ((Date.day.number (year's.january.fourth &y) \div Weekday.week's.days
        \add Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal)
          \mul (Weekday.week's.days \into \Nat0.Fast)
        \add Weekday.represent.nat0.fast Weekday.Thursday))
    in &own_low, &own_high.
  let proof found := Date.Law.year.uniqueness &own_low &own_high &low &high.
  lemma same_year : year (X \into Date \into IsoWeekDate) = year X.
  {
    lemma facto
      : Date.year
          (Date.interpret.days
            ((Date.day.number (X \into Date) \div Weekday.week's.days)
              \mul (Weekday.week's.days \into \Nat0.Fast)
              \add Weekday.represent.nat0.fast Weekday.Thursday))
        = y.
    {
      leibniz
        -> &retracted,
        -> &quotient
        in |- *.
      ipso &found.
    }
    ipso facto.
  }
  lemma same_week : week (X \into Date \into IsoWeekDate) = week X.
  {
    lemma facto
      : Nat0.Fast.successor
          (Nat0.Fast.sub.saturating
            (Date.day.number (X \into Date) \div Weekday.week's.days)
            (Date.day.number
                (year's.january.fourth
                  (Date.year
                      (Date.interpret.days
                        ((Date.day.number (X \into Date) \div Weekday.week's.days)
                            \mul (Weekday.week's.days \into \Nat0.Fast)
                          \add Weekday.represent.nat0.fast Weekday.Thursday))))
              \div Weekday.week's.days))
        = w.
    {
      leibniz
        -> &retracted,
        -> &quotient,
        -> &found
        in |- *.
      lemma inverted
        : Nat0.Fast.sub.saturating
            (Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal
              \add Date.day.number (year's.january.fourth y) \div Weekday.week's.days)
            (Date.day.number (year's.january.fourth y) \div Weekday.week's.days)
          = Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
        ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
      }
      leibniz
        -> (Nat0.Fast.Law.addition.commutativity
          (Date.day.number (year's.january.fourth &y) \div Weekday.week's.days)
            (Nat0.Fast.sub.saturating (w \into \Nat0.Fast) 1%nat0_fast_decimal)),
        -> &inverted
        in |- *.
      let proof s := Date.Law.year.antecedence.section w.
      unfold Date.years.before in &s.
      ipso &s.
    }
    ipso facto.
  }
  lemma same_weekday : weekday (X \into Date \into IsoWeekDate) = weekday X.
  {
    lemma facto : Date.day's.weekday.number (Date.day.number (X \into Date)) = d.
    {
      leibniz &retracted in |- *.
      unfold Date.day's.weekday.number in |- *.
      leibniz
        -> &remainder,
        -> (Weekday.Law.interpretation.nat0.fast.retraction &d)
        in |- *.
      quod idem est.
    }
    ipso facto.
  }
  ipso
    (extensionality (&X \into Date \into IsoWeekDate) &X &same_year &same_week
      &same_weekday).
Qed.

(* IsoWeekDate.Law.conversion.date.injectivity *)
Theorem injectivity
  : \forall {x1 : IsoWeekDate} {x2 : IsoWeekDate},
      x1 \into Date = x2 \into Date
      -> x1 = x2.
Proof.
  intros x1 x2 e.
  congru (\into IsoWeekDate), &e |- f.
  leibniz
    -> (conversion.date.section &x1),
    -> (conversion.date.section &x2)
    in &f.
  ipso &f.
Qed.

End date. (* IsoWeekDate.Law.conversion.date *)

End conversion. (* IsoWeekDate.Law.conversion *)

Module weekday. (* IsoWeekDate.Law.weekday *)

Module agreement. (* IsoWeekDate.Law.weekday.agreement *)

(* The conversion of a date takes the date's weekday as it is. *)
(* IsoWeekDate.Law.weekday.agreement.forward *)
Theorem forward : \forall (d : Date), weekday (d \into IsoWeekDate) = Date.weekday d.
Proof.
  intro d.
  quod idem est.
Qed.

(* By [conversion.date.section], the weekday of [x] is that of the date
 * [x \into Date] read back.
 *)
(* IsoWeekDate.Law.weekday.agreement.backward *)
Theorem backward : \forall (x : IsoWeekDate), Date.weekday (x \into Date) = weekday x.
Proof.
  intro x.
  ipso (congru weekday, (conversion.date.section &x)).
Qed.

End agreement. (* IsoWeekDate.Law.weekday.agreement *)

End weekday. (* IsoWeekDate.Law.weekday *)

Module equality. (* IsoWeekDate.Law.equality *)

(* IsoWeekDate.Law.equality.reflection *)
Theorem reflection
  : \forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      equal_to x1 x2 = true \Biconditional x1 = x2.
Proof.
  intros x1 x2.
  unfold equal_to in |- *.
  let proof r := Setoid.Decidable.reflection (&x1 \into Date) (&x2 \into Date).
  divide et impera.
  - intro c.
    ipso (conversion.date.injectivity (modus aequans &r, &c)).
  - intro e.
    ipso (modus aequans &r, (congru (\into Date), &e)).
Qed.

End equality. (* IsoWeekDate.Law.equality *)

Module order. (* IsoWeekDate.Law.order *)

Module strict. (* IsoWeekDate.Law.order.strict *)

(* IsoWeekDate.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {x1 : IsoWeekDate} {x2 : IsoWeekDate} {x3 : IsoWeekDate},
      Precedes x1 x2 -> Precedes x2 x3 -> Precedes x1 x3.
Proof.
  intros x1 x2 x3 h1 h2.
  unfold Precedes in &h1, &h2 |- *.
  ipso (Date.Law.order.strict.transitivity &h1 &h2).
Qed.


(* IsoWeekDate.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : IsoWeekDate), \neg (Precedes x x).
Proof.
  intro x.
  unfold Precedes in |- *.
  ipso (Date.Law.order.strict.irreflexivity (&x \into Date)).
Qed.

(* IsoWeekDate.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      Precedes x1 x2
      \Disjunction x1 = x2
      \Disjunction Precedes x2 x1.
Proof.
  intros x1 x2.
  let proof t := Date.Law.order.strict.trichotomy (&x1 \into Date) (&x2 \into Date).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj &less, _.
  - match &rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.date.injectivity &equal) \disj _)).
    + ipso (_ \disj (_ \disj &greater)).
Qed.

(* IsoWeekDate.Law.order.strict.reflection *)
Theorem reflection
  : \forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      precedes x1 x2 = true \Biconditional Precedes x1 x2.
Proof.
  intros x1 x2.
  unfold precedes, Precedes in |- *.
  ipso (Ordered.reflection (&x1 \into Date) (&x2 \into Date)).
Qed.

End strict. (* IsoWeekDate.Law.order.strict *)

End order. (* IsoWeekDate.Law.order *)

End Law2. (* IsoWeekDate.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* IsoWeekDate.Law *)

#[export]
Instance IsoWeekDate_comparable
  : Comparable IsoWeekDate :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := IsoWeekDate.Law.equality.reflection |}.

#[export]
Instance IsoWeekDate_hash
  : Hash IsoWeekDate :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance IsoWeekDate_ordered
  : Ordered Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := IsoWeekDate.Law.order.strict.reflection
   ; Ordered.irreflexivity := IsoWeekDate.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @IsoWeekDate.Law.order.strict.transitivity
   ; Ordered.trichotomy    := IsoWeekDate.Law.order.strict.trichotomy |}.

End IsoWeekDate. (* IsoWeekDate *)

#[export]
Abbreviation IsoWeekDate := IsoWeekDate.T.

#[export]
Existing Instance IsoWeekDate.IsoWeekDate_into_date.
#[export]
Existing Instance IsoWeekDate.Date_into_iso_week_date.
#[export]
Existing Instance IsoWeekDate.IsoWeekDate_comparable.
#[export]
Existing Instance IsoWeekDate.IsoWeekDate_hash.
#[export]
Existing Instance IsoWeekDate.IsoWeekDate_ordered.

#[export]
Instance IsoWeekDate_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive IsoWeekDate.Precedes) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.
