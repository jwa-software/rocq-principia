(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Calendar.Month.
From Principia Require Import Coding.Calendar.Weekday.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

(* A date of the proleptic Gregorian calendar: the Gregorian leap rule holds
 * for every year, the years count from 1, and day 0 is 0001-01-01.
 *)
Module Date. (* Date *)

(* Numbers are written in decimal: a bare literal is a [Nat.Fast], which
 * stands for a [Nat0.Fast] wherever one is expected, so only zero carries
 * its key.
 *)
Local Open Scope principia_nat0_fast_scope.
Local Open Scope principia_nat_fast_decimal_scope.
Local Open Scope principia_product_scope.

Abbreviation Year := Nat.Fast (only parsing).
Abbreviation Day := Nat.Fast (only parsing).
Abbreviation Days := Nat0.Fast (only parsing).

(* The constructor takes only a day that its month has, so the checks it
 * asserts come first, with the whole of [years] and [days], whose members
 * they read: a module stands in one place.
 *)

Module years. (* Date.years *)

Module in'. (* Date.years.in' *)

(* The years of each period of the leap rule. *)
(* Date.years.in'.quadrennium *)
(* [Nat.Fast] *)
Definition quadrennium : Nat.Fast := 4.

(* Date.years.in'.century *)
(* [Nat.Fast] *)
Definition century : Nat.Fast := 100.

(* Date.years.in'.quadricentennium *)
(* [Nat.Fast] *)
Definition quadricentennium : Nat.Fast := 400.

End in'. (* Date.years.in' *)

(* The years before [y], the first year being 1. *)
(* Date.years.before *)
(* [Year -> Nat0.Fast] *)
Definition before := fun (y : Year) . Nat0.Fast.sub.saturating y 1.

End years. (* Date.years *)

(* A year divisible by 4 is a leap year, except one divisible by 100 and not
 * by 400. [days.in'.month] and [days.in'.year] read this test and
 * [test.valid] reads [days.in'.month], so it stands here and [test] takes it
 * by abbreviation.
 *)
(* Date.leap *)
(* [Year -> Bool] *)
Definition leap := fun (y : Year) .
  (Nat0.Fast.equal_to (y %. years.in'.quadrennium) 0%nat0_fast
    && (! Nat0.Fast.equal_to (y %. years.in'.century) 0%nat0_fast
          || Nat0.Fast.equal_to (y %. years.in'.quadricentennium) 0%nat0_fast))%bool.

Module days. (* Date.days *)

Module in'. (* Date.days.in' *)

(* Date.days.in'.month *)
(* [Year -> Month -> Nat.Fast] *)
Definition month := fun (y : Year) (m : Month) .
  match m with
  | Month.January   => 31
  | Month.February  =>
      match leap y with
      | true  => 29
      | false => 28
      end
  | Month.March     => 31
  | Month.April     => 30
  | Month.May       => 31
  | Month.June      => 30
  | Month.July      => 31
  | Month.August    => 31
  | Month.September => 30
  | Month.October   => 31
  | Month.November  => 30
  | Month.December  => 31
  end.

(* The lengths of the periods the leap rule repeats over. Each period's leap
 * year is its last year, so a period that is not complete has no leap day.
 * None is zero, so each is a [Nat.Fast] and can divide; it stands for [Days]
 * wherever it is added or multiplied.
 *)
Module year. (* Date.days.in'.year *)

(* Date.days.in'.year.common *)
(* [Nat.Fast] *)
Definition common : Nat.Fast := 365.

(* Date.days.in'.year.leap *)
(* [Nat.Fast] *)
Definition leap : Nat.Fast := (days.in'.year.common + 1)%nat_fast.

End year. (* Date.days.in'.year *)

(* Date.days.in'.year *)
(* [Year -> Nat.Fast] *)
Definition year := fun (y : Year) .
  match leap y with
  | true  => days.in'.year.leap
  | false => days.in'.year.common
  end.

(* A quadrennium, four years: three common years and a leap year. *)
(* Date.days.in'.quadrennium *)
(* [Nat.Fast] *)
Definition quadrennium : Nat.Fast :=
  ((3%nat_fast_decimal * days.in'.year.common) + days.in'.year.leap)%nat_fast.

(* A century, 100 years: 25 quadrennia, but the century year is not leap, so
 * the last quadrennium has four common years.
 *)
(* Date.days.in'.century *)
(* [Nat.Fast] *)
Definition century : Nat.Fast :=
  ((24%nat_fast_decimal * days.in'.quadrennium) + (years.in'.quadrennium * days.in'.year.common))%nat_fast.

(* A quadricentennium, 400 years: four centuries, and the last year of the
 * fourth is leap after all.
 *)
(* Date.days.in'.quadricentennium *)
(* [Nat.Fast] *)
Definition quadricentennium : Nat.Fast := ((4%nat_fast_decimal * days.in'.century) + 1)%nat_fast.

End in'. (* Date.days.in' *)

Module before. (* Date.days.before *)

(* The days before January 1 of [y]: the years before [y] taken apart into
 * whole quadricentennia, then whole centuries, then whole quadrennia, then
 * single years.
 *)
(* Date.days.before.year *)
(* [Year -> Days] *)
Definition year := fun (y : Year) .
  let n := years.before y in
  let in_quadricentennium := n %. years.in'.quadricentennium in
  let in_century := in_quadricentennium %. years.in'.century in
  (days.in'.quadricentennium * (n /. years.in'.quadricentennium))
    + (days.in'.century * (in_quadricentennium /. years.in'.century))
    + (days.in'.quadrennium * (in_century /. years.in'.quadrennium))
    + (days.in'.year.common * (in_century %. years.in'.quadrennium)).

(* The days of [y] before day 1 of [m], each month's count the one before it
 * plus the length of the month before it.
 *)
(* Date.days.before.month *)
(* [Year -> Month -> Days] *)
Definition month := fun (y : Year) (m : Month) .
  let january   := 0%nat0_fast in
  let february  := january + days.in'.month y Month.January in
  let march     := february + days.in'.month y Month.February in
  let april     := march + days.in'.month y Month.March in
  let may       := april + days.in'.month y Month.April in
  let june      := may + days.in'.month y Month.May in
  let july      := june + days.in'.month y Month.June in
  let august    := july + days.in'.month y Month.July in
  let september := august + days.in'.month y Month.August in
  let october   := september + days.in'.month y Month.September in
  let november  := october + days.in'.month y Month.October in
  let december  := november + days.in'.month y Month.November in
  match m with
  | Month.January   => january
  | Month.February  => february
  | Month.March     => march
  | Month.April     => april
  | Month.May       => may
  | Month.June      => june
  | Month.July      => july
  | Month.August    => august
  | Month.September => september
  | Month.October   => october
  | Month.November  => november
  | Month.December  => december
  end.

End before. (* Date.days.before *)

End days. (* Date.days *)

Module test. (* Date.test *)

(* [Year -> Bool] *)
Abbreviation leap := Date.leap.

(* A day is a [Nat.Fast], never 0, so the only check is the length of its month. *)
(* Date.test.valid *)
(* [Year -> Month -> Day -> Bool] *)
Definition valid := fun (y : Year) (m : Month) (d : Day) .
  Ordered.less_than_or_equal_to Nat.Fast.compare d (days.in'.month y m).

End test. (* Date.test *)

(* The year, the month and the day of the month, with the proof that the
 * month has that day, so no other value can be built.
 *)
(* Date.T *)
Inductive T : Type :=
  | introduction
    : forall (y : Year) (m : Month) (d : Day), Assert (test.valid y m d) -> T.

Abbreviation Date := T.

(* Date.year *)
(* [Date -> Year] *)
Definition year := fun (x : Date) .
  match x with
  | Date.introduction y _ _ _ => y
  end.

(* Date.month *)
(* [Date -> Month] *)
Definition month := fun (x : Date) .
  match x with
  | Date.introduction _ m _ _ => m
  end.

(* Date.day *)
(* [Date -> Day] *)
Definition day := fun (x : Date) .
  match x with
  | Date.introduction _ _ d _ => d
  end.

(* The date, [None] when its month has no such day. *)
(* Date.make *)
(* [Year -> Month -> Day -> Option Date] *)
Definition make := fun (y : Year) (m : Month) (d : Day) .
  Assert.guard (test.valid y m d) (Date.introduction y m d).

Module div. (* Date.div *)

Module clamped. (* Date.div.clamped *)

Module at'. (* Date.div.clamped.at' *)

(* [r] divided by [d], the quotient held at 3: a fourth period may be one day
 * longer than [d], and its last day stays in it.
 *)
(* Date.div.clamped.at'.three *)
(* [Nat0.Fast -> Nat.Fast -> Product Nat0.Fast Nat0.Fast] *)
Definition three := fun (r : Nat0.Fast) (d : Nat.Fast) .
  let quotient := Nat0.Fast.min (r /. d) 3 in
  (quotient, Nat0.Fast.sub.saturating r (quotient * d)).

End at'. (* Date.div.clamped.at' *)

End clamped. (* Date.div.clamped *)

(* The whole years before day number [n], and the days of its year before it,
 * counted through the quadricentennia, the centuries, the quadrennia and the
 * years.
 *)
(* Date.div.year *)
(* [Days -> Product Nat0.Fast Days] *)
Definition year := fun (n : Days) .
  let centuries := div.clamped.at'.three (n %. days.in'.quadricentennium) days.in'.century in
  let years := div.clamped.at'.three (pi_2 centuries %. days.in'.quadrennium) days.in'.year.common in
  ((years.in'.quadricentennium * (n /. days.in'.quadricentennium))
    + (years.in'.century * pi_1 centuries)
    + (years.in'.quadrennium * (pi_2 centuries /. days.in'.quadrennium))
    + pi_1 years,
    pi_2 years).

End div. (* Date.div *)

(* The month and the day of the month of the date which is [days] days after
 * January 1 of year [y].
 *)
(* Date.calendar *)
(* [Year -> Days -> Product Month Day] *)
Definition calendar := fun (y : Year) (days : Days) .
  let begun := fun (m : Month) . Nat0.Fast.less_than_or_equal_to (days.before.month y m) days in
  let month :=
    match begun Month.December with
    | true  => Month.December
    | false =>
        match begun Month.November with
        | true  => Month.November
        | false =>
            match begun Month.October with
            | true  => Month.October
            | false =>
                match begun Month.September with
                | true  => Month.September
                | false =>
                    match begun Month.August with
                    | true  => Month.August
                    | false =>
                        match begun Month.July with
                        | true  => Month.July
                        | false =>
                            match begun Month.June with
                            | true  => Month.June
                            | false =>
                                match begun Month.May with
                                | true  => Month.May
                                | false =>
                                    match begun Month.April with
                                    | true  => Month.April
                                    | false =>
                                        match begun Month.March with
                                        | true  => Month.March
                                        | false =>
                                            match begun Month.February with
                                            | true  => Month.February
                                            | false => Month.January
                                            end
                                        end
                                    end
                                end
                            end
                        end
                    end
                end
            end
        end
    end in
  (month, Nat0.Fast.successor (Nat0.Fast.sub.saturating days (days.before.month y month))).

Module month. (* Date.month *)

(* The months from January of year 1 to the date's month, January of year 1
 * being 0.
 *)
(* Date.month.number *)
(* [Date -> Nat0.Fast] *)
Definition number := fun (d : Date) .
  years.before (year d) * Month.months.in'.year + Month.convert.into.nat0.fast (month d).

Module after. (* Date.month.after *)

(* The month in year [y] that holds the date [days] days after January 1. *)
(* Date.month.after.days *)
(* [Year -> Days -> Month] *)
Definition days := fun (y : Year) (days : Days) .
  pi_1 (calendar y days).

End after. (* Date.month.after *)

End month. (* Date.month *)

Module day. (* Date.day *)

Module of'. (* Date.day.of' *)

(* The day's place in its year, January 1 being 1. *)
(* Date.day.of'.year *)
(* [Date -> Day] *)
Definition year := fun (x : Date) .
  match days.before.month (year x) (month x) with
  | Nat0.Fast.Zero       => day x
  | Nat0.Fast.Positive p => (p + day x)%nat_fast
  end.

End of'. (* Date.day.of' *)

(* The days from 0001-01-01 to the date, 0001-01-01 itself being 0. *)
(* Date.day.number *)
(* [Date -> Days] *)
Definition number := fun (x : Date) .
  days.before.year (year x)
    + days.before.month (year x) (month x)
    + Nat0.Fast.sub.saturating (day x) 1.

Module after. (* Date.day.after *)

(* The day of the month of the date [days] days after January 1 of year [y]. *)
(* Date.day.after.days *)
(* [Year -> Days -> Day] *)
Definition days := fun (y : Year) (days : Days) .
  pi_2 (calendar y days).

End after. (* Date.day.after *)

End day. (* Date.day *)

Module weekday. (* Date.weekday *)

Module of'. (* Date.weekday.of' *)

Module day. (* Date.weekday.of'.day *)

(* The weekday of day number [n], 0001-01-01 being a Monday. The remainder
 * by 7 is below 7, so [Weekday.convert.from.nat0.fast] never gives [None] here.
 *)
(* Date.weekday.of'.day.number *)
(* [Days -> Weekday] *)
Definition number := fun (n : Days) .
  match Weekday.convert.from.nat0.fast (n %. Weekday.days.in'.week) with
  | Some w => w
  | None   => Weekday.Monday
  end.

End day. (* Date.weekday.of'.day *)

End of'. (* Date.weekday.of' *)

End weekday. (* Date.weekday *)

(* Date.weekday *)
(* [Date -> Weekday] *)
Definition weekday := fun (x : Date) . weekday.of'.day.number (day.number x).

(* The order of time: by year, then by month, then by day. *)
(* Date.compare *)
(* [Date -> Date -> Comparison] *)
Definition compare := fun (x1 : Date) (x2 : Date) .
  match Nat.Fast.compare (year x1) (year x2) with
  | Comparison.Less    => Comparison.Less
  | Comparison.Equal   =>
      match Month.compare (month x1) (month x2) with
      | Comparison.Less    => Comparison.Less
      | Comparison.Equal   => Nat.Fast.compare (day x1) (day x2)
      | Comparison.Greater => Comparison.Greater
      end
  | Comparison.Greater => Comparison.Greater
  end.

(* [Date -> Date -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Date -> Date -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Date -> Date -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Date -> Date -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Date -> Date -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Date -> Date -> Date] *)
Abbreviation min := (Ordered.min compare).

(* [Date -> Date -> Date] *)
Abbreviation max := (Ordered.max compare).

(* [x1] comes before [x2] in the order of time. *)
(* Date.LessThan *)
(* [Date -> Date -> Prop] *)
Definition LessThan := fun (x1 : Date) (x2 : Date) . compare x1 x2 = Comparison.Less.

Notation "x1 < x2" := (LessThan x1 x2) (only parsing)
  : principia_date_scope.

(* Date.LessThanOrEqualTo *)
(* [Date -> Date -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x1 <= x2" := (LessThanOrEqualTo x1 x2) (only parsing)
  : principia_date_scope.

Notation "x1 > x2" := (LessThan x2 x1) (only parsing)
  : principia_date_scope.
Notation "x1 >= x2" := (LessThanOrEqualTo x2 x1) (only parsing)
  : principia_date_scope.

(* Date.antisymmetry *)
Theorem antisymmetry
  : forall (x1 : Date) (x2 : Date), compare x1 x2 = Comparison.transpose (compare x2 x1).
Proof.
  intros x1 x2.
  match &x1 with | introduction y1 m1 d1 a1 end.
  match &x2 with | introduction y2 m2 d2 a2 end.
  simpl compare, year, month, day in |- *.
  leibniz
    (Nat.Fast.comparison.antisymmetry &y1 &y2),
    (Month.comparison.antisymmetry &m1 &m2),
    (Nat.Fast.comparison.antisymmetry &d1 &d2)
    in |- *.
  match (Nat.Fast.compare &y2 &y1) with | | | end;
    match (Month.compare &m2 &m1) with | | | end;
    match (Nat.Fast.compare &d2 &d1) with | | | end;
    simpl in |- *; quod idem est.
Qed.

(* Equal years, months and days make the same date, the proofs of validity
 * being equal by [Assert.uniqueness].
 *)
(* Date.separation *)
Theorem separation : forall (x1 : Date) (x2 : Date), compare x1 x2 = Comparison.Equal -> x1 = x2.
Proof.
  intros x1 x2 h.
  match &x1 with | introduction y1 m1 d1 a1 end.
  match &x2 with | introduction y2 m2 d2 a2 end.
  simpl compare, year, month, day in &h.
  match (Nat.Fast.compare &y1 &y2) with | | | end |- cy; try? ex &h quodlibet.
  match (Month.compare &m1 &m2) with | | | end |- cm; try? ex &h quodlibet.
  match (Nat.Fast.comparison.specification &y1 &y2) with | _ year_equality end.
  match (Month.comparison.specification &m1 &m2) with | _ month_equality end.
  match (Nat.Fast.comparison.specification &d1 &d2) with | _ day_equality end.
  let proof ey := modus aequans &year_equality, &cy.
  let proof em := modus aequans &month_equality, &cm.
  let proof ed := modus aequans &day_equality, &h.
  match &ey with | end.
  match &em with | end.
  match &ed with | end.
  leibniz (Assert.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

(* Two proofs of one validity are equal, so a date is its year, month and
 * day.
 *)
(* Date.extensionality *)
Theorem extensionality
  : forall (x1 : Date) (x2 : Date),
      year x1 = year x2 -> month x1 = month x2 -> day x1 = day x2 -> x1 = x2.
Proof.
  intros x1 x2.
  match &x1 with | introduction y1 m1 d1 a1 end.
  match &x2 with | introduction y2 m2 d2 a2 end.
  simpl year, month, day in |- *.
  intros ey em ed.
  extro &a2.
  match &ey with | end.
  match &em with | end.
  match &ed with | end.
  intro a2.
  leibniz (Assert.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

Module leap. (* Date.leap *)

(* The statement adds years, so [+] is read as [Nat.Fast]'s. *)
Local Open Scope principia_nat_fast_scope.
Local Open Scope principia_nat_fast_decimal_scope.

(* Date.leap.periodicity *)
Theorem periodicity : forall (y : Year), test.leap (y + 400) = test.leap y.
Proof.
  intro y.
  lemma four : (y + 400) %. 4 = y %. 4.
  {
    lemma zero : 400 %. 4 = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    mutatis mutandis in &zero |- *.
    ipso (Nat0.modulo.sum.right.invariance (Nat0.Positive (Nat.Fast.convert.into.nat &y)) _ _ &zero).
  }
  lemma hundred : (y + 400) %. 100 = y %. 100.
  {
    lemma zero : 400 %. 100 = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    mutatis mutandis in &zero |- *.
    ipso (Nat0.modulo.sum.right.invariance (Nat0.Positive (Nat.Fast.convert.into.nat &y)) _ _ &zero).
  }
  lemma four_hundred : (y + 400) %. 400 = y %. 400.
  {
    lemma zero : 400 %. 400 = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    mutatis mutandis in &zero |- *.
    ipso (Nat0.modulo.sum.right.invariance (Nat0.Positive (Nat.Fast.convert.into.nat &y)) _ _ &zero).
  }
  simpl test.leap in |- *.
  simpl years.in'.quadrennium, years.in'.century, years.in'.quadricentennium in |- *.
  leibniz &four, &hundred, &four_hundred in |- *.
  quod idem est.
Qed.

End leap. (* Date.leap *)

(* The laws of the months of a year: their lengths, the days before each, the
 * days valid in each and the month of a remainder by 12, under a noun of
 * their own since [month] names the module of [month.number] and
 * [month.after.days].
 *)
Module months. (* Date.months *)

Module length. (* Date.months.length *)

(* The statement compares days of a month, so [<=] is read as [Nat.Fast]'s. *)
Local Open Scope principia_nat_fast_scope.
Local Open Scope principia_nat_fast_decimal_scope.

(* Date.months.length.boundedness *)
Theorem boundedness
  : forall (y : Year) (m : Month), 28 <= days.in'.month y m /\ days.in'.month y m <= 31.
Proof.
  intros y m.
  lemma lower : Ordered.less_than_or_equal_to Nat.Fast.compare 28 (days.in'.month y m) = true.
  {
    simpl days.in'.month, Ordered.less_than_or_equal_to, Nat.Fast.compare in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  lemma upper : Ordered.less_than_or_equal_to Nat.Fast.compare (days.in'.month y m) 31 = true.
  {
    simpl days.in'.month, Ordered.less_than_or_equal_to, Nat.Fast.compare in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  divide et impera.
  - ipso (modus aequans (Ordered.order.reflection 28 (days.in'.month &y &m)), &lower).
  - ipso (modus aequans (Ordered.order.reflection (days.in'.month &y &m) 31), &upper).
Qed.

End length. (* Date.months.length *)

(* Each month's count is defined as the one before it plus the length of the
 * month before it, so each case reduces to the same term on both sides.
 *)
(* Date.months.succession *)
Theorem succession
  : forall (y : Year) (m : Month),
      ~ (m = Month.December)
      -> days.before.month y (Month.next m) = days.before.month y m + days.in'.month y m.
Proof.
  intros y m h.
  match &m with
  | January | February | March | April | May | June
  | July | August | September | October | November | December
  end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - ex (&h (refl Month.December)) quodlibet.
Qed.

(* Date.months.completion *)
Theorem completion
  : forall (y : Year), days.before.month y Month.December + 31 = days.in'.year y.
Proof.
  intro y.
  simpl days.before.month, days.in'.month, days.in'.year in |- *.
  simpl days.in'.year.leap, days.in'.year.common in |- *.
  match (test.leap &y) with | | end;
    simpl in |- *; simpl Nat.Fast.add in |- *; simpl in |- *; quod idem est.
Qed.

(* Date.months.boundedness *)
Theorem boundedness
  : forall (y : Year) (m : Month),
      days.before.month y m + days.in'.month y m <= days.in'.year y.
Proof.
  intros y m.
  lemma facto
    : Ordered.less_than_or_equal_to Nat0.Fast.compare
        (days.before.month y m + days.in'.month y m) (days.in'.year y)
      = true.
  {
    simpl days.before.month, days.in'.month, days.in'.year, Ordered.less_than_or_equal_to, Nat0.Fast.compare
      in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  ipso (modus aequans
          (Ordered.order.reflection
            (days.before.month &y &m + days.in'.month &y &m) (days.in'.year &y)),
          &facto).
Qed.

(* The days through a month are at most the days before any later month.
 * The check is computed for every pair of months and both kinds of year;
 * a pair that is not in order checks [true].
 *)
(* Date.months.monotonicity *)
Theorem monotonicity
  : forall (y : Year) (m1 : Month) (m2 : Month),
      Month.compare m1 m2 = Comparison.Less
      -> days.before.month y m1 + days.in'.month y m1 <= days.before.month y m2.
Proof.
  intros y m1 m2 h.
  lemma facto
    : match Month.compare m1 m2 with
      | Comparison.Less    =>
          Ordered.less_than_or_equal_to Nat0.Fast.compare
            (days.before.month y m1 + days.in'.month y m1) (days.before.month y m2)
      | Comparison.Equal   => true
      | Comparison.Greater => true
      end
      = true.
  {
    simpl Month.compare in |- *.
    simpl days.before.month, days.in'.month, Nat.Fast.compare, Ordered.less_than_or_equal_to, Nat0.Fast.compare
      in |- *.
    match (test.leap &y) with | | end;
      match &m1 with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end;
      match &m2 with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  leibniz &h in &facto.
  ipso (modus aequans
          (Ordered.order.reflection
            (days.before.month &y &m1 + days.in'.month &y &m1) (days.before.month &y &m2)),
          &facto).
Qed.

Module validity. (* Date.months.validity *)

(* Date.months.validity.minimum *)
Theorem minimum : forall (y : Year) (m : Month), Assert (test.valid y m 1).
Proof.
  intros y m.
  lemma facto : test.valid y m 1 = true.
  {
    simpl test.valid, days.in'.month, Ordered.less_than_or_equal_to, Nat.Fast.compare in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  ipso (modus aequans (Assert.specification _), &facto).
Qed.

(* Date.months.validity.maximum *)
Theorem maximum : forall (y : Year) (m : Month), Assert (test.valid y m (days.in'.month y m)).
Proof.
  intros y m.
  lemma facto : test.valid y m (days.in'.month y m) = true.
  {
    simpl test.valid, days.in'.month, Ordered.less_than_or_equal_to, Nat.Fast.compare in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  ipso (modus aequans (Assert.specification _), &facto).
Qed.

(* A day held at the month's length is at most the month's length. *)
(* Date.months.validity.clamping *)
Theorem clamping
  : forall (y : Year) (m : Month) (n : Day),
      Assert (test.valid y m (Nat.Fast.min n (days.in'.month y m))).
Proof.
  intros y m n.
  let proof below :=
    @Ordered.minimum.right.projection _ Nat.Fast.compare Nat.Fast.LessThan _ &n (days.in'.month &y &m).
  let proof checked :=
    modus aequans
      (Ordered.order.reflection (Nat.Fast.min &n (days.in'.month &y &m)) (days.in'.month &y &m)),
      &below.
  simpl test.valid in |- *.
  ipso (modus aequans (Assert.specification _), &checked).
Qed.

End validity. (* Date.months.validity *)

(* The remainder by 12 is one of 0 to 11, pinned from 11 down, and each has
 * its month; so a month always answers it.
 *)
(* Date.months.totality *)
Theorem totality
  : forall (n : Nat0.Fast), ~ (Month.convert.from.nat0.fast (n %. Month.months.in'.year) = None).
Proof.
  intro n.
  lemma below
    : (n %. Month.months.in'.year < Nat0.Fast.Positive Month.months.in'.year)%nat0_fast.
  {
    mutatis mutandis in |- *.
    match (Nat0.division.specification
            (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat Month.months.in'.year))
    with | _ facto end.
    ipso &facto.
  }
  let r := n %. Month.months.in'.year in &below |- *.
  let proof r := &r.
  lemma pin : forall (k : Nat0.Fast), r < k + 1 -> r = k \/ r < k.
  {
    intros k h.
    match (Ordered.order.strict.trichotomy r k) with | smaller | rest end.
    - ipso (disjoin _, &smaller).
    - match &rest with | same | greater end.
      + ipso (disjoin &same, _).
      + mutatis mutandis in &greater, &h.
        let proof after := Nat0.order.succession _ _ &greater.
        let proof loop := Closure.Reflexive.left.absorption &after &h.
        ex (Nat0.order.strict.irreflexivity _ &loop) quodlibet.
  }
  simpl (~ _) in |- *.
  intro e.
  match (&pin 11 &below) with | eleven | below11 end.
  {
    leibniz &eleven in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 10 &below11) with | ten | below10 end.
  {
    leibniz &ten in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 9 &below10) with | nine | below9 end.
  {
    leibniz &nine in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 8 &below9) with | eight | below8 end.
  {
    leibniz &eight in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 7 &below8) with | seven | below7 end.
  {
    leibniz &seven in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 6 &below7) with | six | below6 end.
  {
    leibniz &six in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 5 &below6) with | five | below5 end.
  {
    leibniz &five in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 4 &below5) with | four | below4 end.
  {
    leibniz &four in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 3 &below4) with | three | below3 end.
  {
    leibniz &three in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 2 &below3) with | two | below2 end.
  {
    leibniz &two in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 1 &below2) with | one | below1 end.
  {
    leibniz &one in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 0%nat0_fast &below1) with | zero | below0 end.
  {
    leibniz &zero in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match &below0 with | k f end.
  match &r with | | p end.
  {
    simpl in &f.
    ex &f quodlibet.
  }
  simpl in &f.
  ex &f quodlibet.
Qed.

End months. (* Date.months *)

Module year. (* Date.year *)

Module length. (* Date.year.length *)

(* Date.year.length.dichotomy *)
Theorem dichotomy : forall (y : Year), days.in'.year y = 365 \/ days.in'.year y = 366.
Proof.
  intro y.
  simpl days.in'.year in |- *.
  match (test.leap &y) with | | end.
  - ipso (disjoin _, (refl 366)).
  - ipso (disjoin (refl 365), _).
Qed.

(* Date.year.length.specification *)
Theorem specification : forall (y : Year), days.in'.year y = 366 <-> test.leap y = true.
Proof.
  intro y.
  simpl days.in'.year in |- *.
  simpl days.in'.year.leap, days.in'.year.common in |- *.
  match (test.leap &y) with | | end.
  - divide et impera.
    + intro e.
      quod idem est.
    + intro e.
      simpl Nat.Fast.add in |- *.
      simpl in |- *.
      quod idem est.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro e.
      ex &e quodlibet.
Qed.

End length. (* Date.year.length *)

Module antecedence. (* Date.year.antecedence *)

(* Both sides are read in [Nat0], where [y] is [1] or a successor and each
 * case computes.
 *)
(* Date.year.antecedence.translation *)
Theorem translation
  : forall (y : Year) (k : Nat.Fast), years.before (y + k)%nat_fast = years.before y + k.
Proof.
  intros y k.
  lemma facto
    : Nat0.Fast.convert.into.nat0 (years.before (y + k)%nat_fast)
      = Nat0.Fast.convert.into.nat0 (years.before y + k).
  {
    simpl years.before in |- *.
    leibniz
      (Nat0.Fast.conversion.subtraction.saturating (y + k)%nat_fast 1),
      (Nat0.Fast.conversion.addition (Nat0.Fast.sub.saturating y 1) k),
      (Nat0.Fast.conversion.subtraction.saturating y 1)
      in |- *.
    simpl Nat0.Fast.convert.into.nat0 in |- *.
    leibniz (Nat.Fast.conversion.addition &y &k) in |- *.
    let a := Nat.Fast.convert.into.nat &y in |- *.
    let proof a := &a.
    extro &a.
    intro a.
    match &a with | One | Successor a' end.
    - simpl in |- *.
      quod idem est.
    - simpl in |- *.
      quod idem est.
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

(* Read in [Nat0] as [translation] is, with the [1] put first so that each
 * case computes.
 *)
(* Date.year.antecedence.restoration *)
Theorem restoration : forall (y : Year), years.before y + 1 = y.
Proof.
  intro y.
  lemma facto : Nat0.Fast.convert.into.nat0 (years.before y + 1) = Nat0.Fast.convert.into.nat0 y.
  {
    simpl years.before in |- *.
    leibniz
      (Nat0.Fast.conversion.addition (Nat0.Fast.sub.saturating y 1) 1),
      (Nat0.Fast.conversion.subtraction.saturating y 1)
      in |- *.
    simpl Nat0.Fast.convert.into.nat0 in |- *.
    leibniz
      (Nat0.addition.commutativity
        (Nat0.sub.saturating
            (Nat0.Positive (Nat.Fast.convert.into.nat &y)) (Nat0.Positive (Nat.Fast.convert.into.nat 1)))
        (Nat0.Positive (Nat.Fast.convert.into.nat 1)))
      in |- *.
    let a := Nat.Fast.convert.into.nat &y in |- *.
    let proof a := &a.
    extro &a.
    intro a.
    match &a with | One | Successor a' end.
    - simpl in |- *.
      quod idem est.
    - simpl in |- *.
      quod idem est.
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

(* Date.year.antecedence.section *)
Theorem section : forall (y : Year), Nat0.Fast.successor (years.before y) = y.
Proof.
  intro y.
  lemma specification
    : (Nat0.Fast.Positive (Nat0.Fast.successor (years.before &y)) = years.before &y + 1)%nat0_fast.
  {
    mutatis mutandis in |- *.
    ipso (Nat0.successor.specification _).
  }
  let proof e := trans &specification, (year.antecedence.restoration &y).
  ipso (Option.some.injectivity (congru Nat0.Fast.convert.into.nat.fast, &e)).
Qed.

End antecedence. (* Date.year.antecedence *)

(* 400 more years before [y] add one whole quadricentennium and leave the rest
 * of the decomposition as it was.
 *)
(* Date.year.periodicity *)
Theorem periodicity
  : forall (y : Year),
      days.before.year (y + 400%nat_fast_decimal)%nat_fast
      = days.before.year y + days.in'.quadricentennium.
Proof.
  intro y.
  simpl days.before.year in |- *.
  simpl years.in'.quadrennium, years.in'.century, years.in'.quadricentennium in |- *.
  leibniz (year.antecedence.translation &y 400) in |- *.
  let n := years.before &y in |- *.
  lemma quotient : (n + 400) /. 400 = (n /. 400) + 1.
  {
    mutatis mutandis in |- *.
    ipso (Nat0.division.translation _ _).
  }
  lemma remainder : (n + 400) %. 400 = n %. 400.
  {
    lemma zero : 400 %. 400 = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    mutatis mutandis in &zero |- *.
    ipso (Nat0.modulo.sum.right.invariance _ _ _ &zero).
  }
  leibniz &quotient, &remainder in |- *.
  match (Nat0.Fast.multiplication.distributivity.over.addition
          days.in'.quadricentennium (n /. 400) 1)
    with | left _ end.
  leibniz &left in |- *.
  match (Nat0.Fast.multiplication.identity days.in'.quadricentennium) with | _ right end.
  leibniz &right in |- *.
  lemma swap
    : forall (u : Nat0.Fast) (v : Nat0.Fast),
        (u + days.in'.quadricentennium) + v = (u + v) + days.in'.quadricentennium.
  {
    intros u v.
    euclid (&u + days.in'.quadricentennium) + &v
      = &u + (days.in'.quadricentennium + &v)
          per Nat0.Fast.addition.associativity &u days.in'.quadricentennium &v
      = &u + (&v + days.in'.quadricentennium)
          per Nat0.Fast.addition.commutativity days.in'.quadricentennium &v
      = (&u + &v) + days.in'.quadricentennium
          per Nat0.Fast.addition.associativity &u &v days.in'.quadricentennium.
  }
  let a := days.in'.quadricentennium * (n /. 400) in |- *.
  let b := days.in'.century * ((n %. 400) /. 100) in |- *.
  let c := days.in'.quadrennium * (((n %. 400) %. 100) /. 4) in |- *.
  let e := days.in'.year.common * (((n %. 400) %. 100) %. 4) in |- *.
  leibniz (&swap &a &b), (&swap (&a + &b) &c), (&swap ((&a + &b) + &c) &e) in |- *.
  quod idem est.
Qed.

(* One more year before [y] carries through the decomposition and stops at
 * one of four levels: the single years, which adds a common year; the
 * quadrennia, a leap year; the centuries, a common century year; the
 * quadricentennia, a leap year divisible by 400. Each level of the carry is
 * the one the leap rule reads for [y].
 *)
(* Date.year.succession *)
Theorem succession
  : forall (y : Year),
      days.before.year (y + 1)%nat_fast = days.before.year y + days.in'.year y.
Proof.
  intro y.
  simpl days.before.year in |- *.
  simpl years.in'.quadrennium, years.in'.century, years.in'.quadricentennium in |- *.
  leibniz (year.antecedence.translation &y 1) in |- *.
  let n := years.before &y in |- *.
  let proof restored := year.antecedence.restoration &y.
  let &n in &restored.
  lemma bound
    : forall (m : Nat0.Fast) (d : Nat.Fast), (m %. d < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros m d.
    mutatis mutandis in |- *.
    match (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &m) (Nat.Fast.convert.into.nat &d))
    with | _ facto end.
    ipso &facto.
  }
  lemma nesting
    : forall (m : Nat0.Fast) (d : Nat.Fast) (k : Nat.Fast),
        ((m %. (d * k)%nat_fast) %. d = m %. d)%nat0_fast.
  {
    intros m d k.
    mutatis mutandis in |- *.
    ipso (Nat0.modulo.nesting _ _ _).
  }
  lemma after
    : forall (m : Nat0.Fast) (k : Nat0.Fast), (m < k)%nat0_fast -> (m + 1 <= k)%nat0_fast.
  {
    intros m k h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.order.succession _ _ &h).
  }
  lemma carry
    : forall (m : Nat0.Fast) (d : Nat.Fast),
        ((m %. d) + 1 = Nat0.Fast.Positive d)%nat0_fast
        -> ((m + 1) /. d = (m /. d) + 1)%nat0_fast /\ ((m + 1) %. d = 0)%nat0_fast.
  {
    intros m d h.
    mutatis mutandis in &h.
    match (Nat0.division.succession.carry _ _ &h) with | q r end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &q.
    - mutatis mutandis in |- *.
      ipso &r.
  }
  lemma interior
    : forall (m : Nat0.Fast) (d : Nat.Fast),
        ((m %. d) + 1 < Nat0.Fast.Positive d)%nat0_fast
        -> ((m + 1) /. d = m /. d)%nat0_fast /\ ((m + 1) %. d = (m %. d) + 1)%nat0_fast.
  {
    intros m d h.
    mutatis mutandis in &h.
    match (Nat0.division.succession.interior _ _ &h) with | q r end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &q.
    - mutatis mutandis in |- *.
      ipso &r.
  }
  let proof below400 := &bound &n 400%nat_fast_decimal.
  let proof below100 := &bound (n %. 400) 100%nat_fast_decimal.
  let proof below4 := &bound ((n %. 400) %. 100) 4%nat_fast_decimal.
  lemma hundred : (n %. 400) %. 100 = n %. 100.
  {
    ipso (&nesting &n 100%nat_fast_decimal 4%nat_fast_decimal).
  }
  lemma four : ((n %. 400) %. 100) %. 4 = n %. 4.
  {
    leibniz &hundred in |- *.
    ipso (&nesting &n 4%nat_fast_decimal 25%nat_fast_decimal).
  }
  lemma hundred_y : (y %. 400) %. 100 = y %. 100.
  {
    ipso (&nesting y 100%nat_fast_decimal 4%nat_fast_decimal).
  }
  lemma four_y : (y %. 100) %. 4 = y %. 4.
  {
    ipso (&nesting y 4%nat_fast_decimal 25%nat_fast_decimal).
  }
  lemma zero_by_hundred : 0%nat0_fast /. 100 = 0%nat0_fast.
  {
    simpl Nat0.Fast.divide in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma zero_mod_hundred : 0%nat0_fast %. 100 = 0%nat0_fast.
  {
    simpl Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma zero_by_four : 0%nat0_fast /. 4 = 0%nat0_fast.
  {
    simpl Nat0.Fast.divide in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma zero_mod_four : 0%nat0_fast %. 4 = 0%nat0_fast.
  {
    simpl Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma last_by_hundred : 399 /. 100 = 3.
  {
    simpl Nat0.Fast.divide in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma last_mod_hundred : 399 %. 100 = 99.
  {
    simpl Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma last_by_four : 99 /. 4 = 24.
  {
    simpl Nat0.Fast.divide in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma last_mod_four : 99 %. 4 = 3.
  {
    simpl Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  match (Nat0.Fast.multiplication.annihilation days.in'.century) with | _ century_zero end.
  match (Nat0.Fast.multiplication.annihilation days.in'.quadrennium) with | _ quadrennium_zero end.
  match (Nat0.Fast.multiplication.annihilation days.in'.year.common) with | _ common_zero end.
  match (&after _ _ &below400) with | carry400 | interior400 end.
  - (* [y] is divisible by 400. *)
    match (&carry _ _ &carry400) with | q400 r400 end.
    lemma r1 : n %. 400 = 399.
    {
      lemma shifted : (n %. 400) + 1 = 399 + 1.
      {
        ipso &carry400.
      }
      match (Nat0.Fast.addition.cancellativity (n %. 400) 1 399) with | _ right end.
      ipso (&right &shifted).
    }
    lemma y400 : y %. 400 = 0%nat0_fast.
    {
      leibniz <- &restored in |- *.
      ipso &r400.
    }
    lemma y100 : y %. 100 = 0%nat0_fast.
    {
      leibniz <- &hundred_y, &y400 in |- *.
      ipso &zero_mod_hundred.
    }
    lemma y4 : y %. 4 = 0%nat0_fast.
    {
      leibniz <- &four_y, &y100 in |- *.
      ipso &zero_mod_four.
    }
    lemma length : days.in'.year y = 366.
    {
      simpl days.in'.year, days.in'.year.leap, days.in'.year.common, test.leap in |- *.
      simpl years.in'.quadrennium, years.in'.century, years.in'.quadricentennium in |- *.
      leibniz &y4, &y100, &y400 in |- *.
      simpl Ordered.equal_to, Nat0.Fast.compare in |- *.
      simpl in |- *.
      simpl Nat.Fast.add in |- *.
      simpl in |- *.
      quod idem est.
    }
    leibniz &q400, &r400, &length, &r1 in |- *.
    leibniz
      &zero_by_hundred, &zero_mod_hundred, &zero_by_four, &zero_mod_four,
      &last_by_hundred, &last_mod_hundred, &last_by_four, &last_mod_four
      in |- *.
    leibniz &century_zero, &quadrennium_zero, &common_zero in |- *.
    match (Nat0.Fast.addition.identity (days.in'.quadricentennium * ((n /. 400) + 1)))
      with | _ plus_zero end.
    leibniz &plus_zero, &plus_zero, &plus_zero in |- *.
    match (Nat0.Fast.multiplication.distributivity.over.addition
            days.in'.quadricentennium (n /. 400) 1)
      with | distributed _ end.
    match (Nat0.Fast.multiplication.identity days.in'.quadricentennium) with | _ times_one end.
    leibniz &distributed, &times_one in |- *.
    leibniz
      (Nat0.Fast.addition.associativity
        (((days.in'.quadricentennium * (n /. 400)) + (days.in'.century * 3))
            + (days.in'.quadrennium * 24))
        (days.in'.year.common * 3) 366),
      (Nat0.Fast.addition.associativity
        ((days.in'.quadricentennium * (n /. 400)) + (days.in'.century * 3))
        (days.in'.quadrennium * 24) ((days.in'.year.common * 3) + 366)),
      (Nat0.Fast.addition.associativity
        (days.in'.quadricentennium * (n /. 400)) (days.in'.century * 3)
        ((days.in'.quadrennium * 24) + ((days.in'.year.common * 3) + 366)))
      in |- *.
    lemma constant
      : (days.in'.century * 3) + ((days.in'.quadrennium * 24) + ((days.in'.year.common * 3) + 366))
        = days.in'.quadricentennium.
    {
      simpl days.in'.quadricentennium, days.in'.century, days.in'.quadrennium, days.in'.year.common
        in |- *.
      simpl in |- *.
      simpl Nat.Fast.add in |- *.
      simpl in |- *.
      quod idem est.
    }
    leibniz &constant in |- *.
    quod idem est.
  - (* [y] is not divisible by 400. *)
    match (&interior _ _ &interior400) with | q400 r400 end.
    lemma y400 : y %. 400 = (n %. 400) + 1.
    {
      leibniz <- &restored in |- *.
      ipso &r400.
    }
    leibniz &q400, &r400 in |- *.
    match (&after _ _ &below100) with | carry100 | interior100 end.
    + (* [y] is divisible by 100 and not by 400. *)
      match (&carry _ _ &carry100) with | q100 r100 end.
      lemma r2 : (n %. 400) %. 100 = 99.
      {
        lemma shifted : ((n %. 400) %. 100) + 1 = 99 + 1.
        {
          ipso &carry100.
        }
        match (Nat0.Fast.addition.cancellativity ((n %. 400) %. 100) 1 99) with | _ right end.
        ipso (&right &shifted).
      }
      lemma carry100n : (n %. 100) + 1 = 100.
      {
        leibniz <- &hundred in |- *.
        ipso &carry100.
      }
      match (&carry &n 100%nat_fast_decimal &carry100n) with | _ r100n end.
      lemma y100 : y %. 100 = 0%nat0_fast.
      {
        leibniz <- &restored in |- *.
        ipso &r100n.
      }
      lemma y4 : y %. 4 = 0%nat0_fast.
      {
        leibniz <- &four_y, &y100 in |- *.
        ipso &zero_mod_four.
      }
      lemma length : days.in'.year y = 365.
      {
        simpl days.in'.year, days.in'.year.leap, days.in'.year.common, test.leap in |- *.
        simpl years.in'.quadrennium, years.in'.century, years.in'.quadricentennium in |- *.
        leibniz &y4, &y100, &y400 in |- *.
        match (n %. 400) with | | p end;
          simpl Ordered.equal_to, Nat0.Fast.compare in |- *; simpl in |- *; quod idem est.
      }
      leibniz &q100, &r100, &r2, &length in |- *.
      leibniz &zero_by_four, &zero_mod_four, &last_by_four, &last_mod_four in |- *.
      leibniz &quadrennium_zero, &common_zero in |- *.
      match (Nat0.Fast.addition.identity
              ((days.in'.quadricentennium * (n /. 400))
                  + (days.in'.century * (((n %. 400) /. 100) + 1))))
        with | _ plus_zero end.
      leibniz &plus_zero, &plus_zero in |- *.
      match (Nat0.Fast.multiplication.distributivity.over.addition
              days.in'.century ((n %. 400) /. 100) 1)
        with | distributed _ end.
      match (Nat0.Fast.multiplication.identity days.in'.century) with | _ times_one end.
      leibniz &distributed, &times_one in |- *.
      leibniz
        <- (Nat0.Fast.addition.associativity
              (days.in'.quadricentennium * (n /. 400))
              (days.in'.century * ((n %. 400) /. 100)) days.in'.century),
        (Nat0.Fast.addition.associativity
          (((days.in'.quadricentennium * (n /. 400)) + (days.in'.century * ((n %. 400) /. 100)))
              + (days.in'.quadrennium * 24))
          (days.in'.year.common * 3) 365),
        (Nat0.Fast.addition.associativity
          ((days.in'.quadricentennium * (n /. 400)) + (days.in'.century * ((n %. 400) /. 100)))
          (days.in'.quadrennium * 24) ((days.in'.year.common * 3) + 365))
        in |- *.
      lemma constant
        : (days.in'.quadrennium * 24) + ((days.in'.year.common * 3) + 365) = days.in'.century.
      {
        simpl days.in'.century, days.in'.quadrennium, days.in'.year.common in |- *.
        simpl in |- *.
        simpl Nat.Fast.add in |- *.
        simpl in |- *.
        quod idem est.
      }
      leibniz &constant in |- *.
      quod idem est.
    + (* [y] is not divisible by 100. *)
      match (&interior _ _ &interior100) with | q100 r100 end.
      leibniz &q100, &r100 in |- *.
      lemma interior100n : (n %. 100) + 1 < 100.
      {
        leibniz <- &hundred in |- *.
        ipso &interior100.
      }
      match (&interior &n 100%nat_fast_decimal &interior100n) with | _ r100n end.
      lemma y100 : y %. 100 = (n %. 100) + 1.
      {
        leibniz <- &restored in |- *.
        ipso &r100n.
      }
      match (&after _ _ &below4) with | carry4 | interior4 end.
      * (* [y] is divisible by 4 and not by 100. *)
        match (&carry _ _ &carry4) with | q4 r4 end.
        lemma r3 : ((n %. 400) %. 100) %. 4 = 3.
        {
          lemma shifted : (((n %. 400) %. 100) %. 4) + 1 = 3 + 1.
          {
            ipso &carry4.
          }
          match (Nat0.Fast.addition.cancellativity (((n %. 400) %. 100) %. 4) 1 3)
            with | _ right end.
          ipso (&right &shifted).
        }
        lemma carry4n : (n %. 4) + 1 = 4.
        {
          leibniz <- &four in |- *.
          ipso &carry4.
        }
        match (&carry &n 4%nat_fast_decimal &carry4n) with | _ r4n end.
        lemma y4 : y %. 4 = 0%nat0_fast.
        {
          leibniz <- &restored in |- *.
          ipso &r4n.
        }
        lemma length : days.in'.year y = 366.
        {
          simpl days.in'.year, days.in'.year.leap, days.in'.year.common, test.leap in |- *.
          simpl years.in'.quadrennium, years.in'.century, years.in'.quadricentennium in |- *.
          leibniz &y4, &y100 in |- *.
          match (n %. 100) with | | p end;
            simpl Ordered.equal_to, Nat0.Fast.compare in |- *; simpl in |- *;
            simpl Nat.Fast.add in |- *; simpl in |- *; quod idem est.
        }
        leibniz &q4, &r4, &r3, &length in |- *.
        leibniz &common_zero in |- *.
        match (Nat0.Fast.addition.identity
                (((days.in'.quadricentennium * (n /. 400))
                    + (days.in'.century * ((n %. 400) /. 100)))
                    + (days.in'.quadrennium * ((((n %. 400) %. 100) /. 4) + 1))))
          with | _ plus_zero end.
        leibniz &plus_zero in |- *.
        match (Nat0.Fast.multiplication.distributivity.over.addition
                days.in'.quadrennium (((n %. 400) %. 100) /. 4) 1)
          with | distributed _ end.
        match (Nat0.Fast.multiplication.identity days.in'.quadrennium) with | _ times_one end.
        leibniz &distributed, &times_one in |- *.
        leibniz
          <- (Nat0.Fast.addition.associativity
                ((days.in'.quadricentennium * (n /. 400))
                  + (days.in'.century * ((n %. 400) /. 100)))
                (days.in'.quadrennium * (((n %. 400) %. 100) /. 4)) days.in'.quadrennium),
          (Nat0.Fast.addition.associativity
            (((days.in'.quadricentennium * (n /. 400))
                + (days.in'.century * ((n %. 400) /. 100)))
                + (days.in'.quadrennium * (((n %. 400) %. 100) /. 4)))
            (days.in'.year.common * 3) 366)
          in |- *.
        lemma constant : (days.in'.year.common * 3) + 366 = days.in'.quadrennium.
        {
          simpl days.in'.quadrennium, days.in'.year.common in |- *.
          simpl in |- *.
          simpl Nat.Fast.add in |- *.
          simpl in |- *.
          quod idem est.
        }
        leibniz &constant in |- *.
        quod idem est.
      * (* [y] is not divisible by 4. *)
        match (&interior _ _ &interior4) with | q4 r4 end.
        lemma interior4n : (n %. 4) + 1 < 4.
        {
          leibniz <- &four in |- *.
          ipso &interior4.
        }
        match (&interior &n 4%nat_fast_decimal &interior4n) with | _ r4n end.
        lemma y4 : y %. 4 = (n %. 4) + 1.
        {
          leibniz <- &restored in |- *.
          ipso &r4n.
        }
        lemma length : days.in'.year y = 365.
        {
          simpl days.in'.year, days.in'.year.leap, days.in'.year.common, test.leap in |- *.
          simpl years.in'.quadrennium, years.in'.century, years.in'.quadricentennium in |- *.
          leibniz &y4 in |- *.
          match (n %. 4) with | | p end;
            simpl Ordered.equal_to, Nat0.Fast.compare in |- *; simpl in |- *; quod idem est.
        }
        leibniz &q4, &r4, &length in |- *.
        match (Nat0.Fast.multiplication.distributivity.over.addition
                days.in'.year.common (((n %. 400) %. 100) %. 4) 1)
          with | distributed _ end.
        match (Nat0.Fast.multiplication.identity days.in'.year.common) with | _ times_one end.
        leibniz &distributed, &times_one in |- *.
        leibniz
          <- (Nat0.Fast.addition.associativity
                (((days.in'.quadricentennium * (n /. 400))
                    + (days.in'.century * ((n %. 400) /. 100)))
                  + (days.in'.quadrennium * (((n %. 400) %. 100) /. 4)))
                (days.in'.year.common * (((n %. 400) %. 100) %. 4)) days.in'.year.common)
          in |- *.
        simpl days.in'.year.common in |- *.
        quod idem est.
Qed.

(* The days through a year are at most the days before any later year: by
 * induction on how many years later, each one adding a year's length by
 * [year.succession].
 *)
(* Date.year.monotonicity *)
Theorem monotonicity
  : forall (y : Year) (k : Nat.Fast),
      days.before.year y + days.in'.year y <= days.before.year (y + k)%nat_fast.
Proof.
  intros y k.
  leibniz <- (Nat.Fast.conversion.section &k) in |- *.
  let n := Nat.Fast.convert.into.nat &k in |- *.
  let proof n := &n.
  extro &n.
  intro n.
  match &n with | One | Successor (n' by IH) end per Nat.induction.
  - lemma facto : days.before.year y + days.in'.year y <= days.before.year (y + 1)%nat_fast.
    {
      leibniz (year.succession &y) in |- *.
      ipso (disjoin (refl (days.before.year &y + days.in'.year &y)), _).
    }
    ipso &facto.
  - lemma shift : forall (b : Nat.Fast), (y + (++ b))%nat_fast = ((y + b) + 1)%nat_fast.
    {
      intro b.
      lemma facto : Nat.Fast.convert.into.nat (y + (++ b))%nat_fast = Nat.Fast.convert.into.nat ((y + b) + 1)%nat_fast.
      {
        leibniz
          (Nat.Fast.conversion.addition &y (++ &b)%nat_fast),
          (Nat.Fast.conversion.incrementation &b),
          (Nat.Fast.conversion.addition (&y + &b)%nat_fast 1),
          (Nat.Fast.conversion.addition &y &b)
          in |- *.
        leibniz
          (Nat.addition.right.successor (Nat.Fast.convert.into.nat &y) (Nat.Fast.convert.into.nat &b)),
          (Nat.addition.commutativity
            (Nat.Fast.convert.into.nat &y + Nat.Fast.convert.into.nat &b)%n (Nat.Fast.convert.into.nat 1))
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      ipso (Nat.Fast.conversion.injectivity &facto).
    }
    lemma extended
      : days.before.year (y + Nat.Fast.convert.from.nat n')%nat_fast
        <= days.before.year (y + Nat.Fast.convert.from.nat n')%nat_fast
          + days.in'.year (y + Nat.Fast.convert.from.nat n')%nat_fast.
    {
      leibniz
        (Nat0.Fast.addition.commutativity
          (days.before.year (&y + Nat.Fast.convert.from.nat &n')%nat_fast)
          (days.in'.year (&y + Nat.Fast.convert.from.nat &n')%nat_fast))
        in |- *.
      mutatis mutandis in |- *.
      ipso (Nat0.addition.right.order.extensivity _ _).
    }
    lemma step
      : days.before.year y + days.in'.year y
        <= days.before.year ((y + Nat.Fast.convert.from.nat n') + 1)%nat_fast.
    {
      leibniz (year.succession (&y + Nat.Fast.convert.from.nat &n')%nat_fast) in |- *.
      euclid days.before.year &y + days.in'.year &y
        <= days.before.year (&y + Nat.Fast.convert.from.nat &n')%nat_fast   per &IH
        <= days.before.year (&y + Nat.Fast.convert.from.nat &n')%nat_fast
             + days.in'.year (&y + Nat.Fast.convert.from.nat &n')%nat_fast  per &extended.
    }
    lemma facto
      : days.before.year y + days.in'.year y
        <= days.before.year (y + (++ Nat.Fast.convert.from.nat n'))%nat_fast.
    {
      leibniz (&shift (Nat.Fast.convert.from.nat &n')) in |- *.
      ipso &step.
    }
    ipso &facto.
Qed.

(* A later year begins no earlier than the earlier one ends, by
 * [monotonicity], so two years cannot both hold one day number.
 *)
(* Date.year.uniqueness *)
Theorem uniqueness
  : forall {y1 : Year} {y2 : Year} {n : Days},
      days.before.year y1 <= n -> n < days.before.year (y1 + 1)%nat_fast
      -> days.before.year y2 <= n -> n < days.before.year (y2 + 1)%nat_fast
      -> y1 = y2.
Proof.
  intros y1 y2 n l1 u1 l2 u2.
  lemma apart
    : forall (a : Year) (b : Year),
        n < days.before.year (a + 1)%nat_fast -> days.before.year b <= n -> ~ ((a < b)%nat_fast).
  {
    intros a b ua lb.
    simpl (~ _) in |- *.
    intro h.
    match &h with | k e end.
    let proof m := year.monotonicity &a &k.
    leibniz <- (year.succession &a), &e in &m.
    euclid &n
      <  days.before.year (&a + 1)%nat_fast   per &ua
      <= days.before.year &b                  per &m
      <= &n                                   per &lb
      |- g.
    mutatis mutandis in &g.
    ex (Nat0.order.strict.irreflexivity _ &g) quodlibet.
  }
  match (Ordered.order.strict.trichotomy &y1 &y2) with | smaller | rest end.
  - ex (&apart &y1 &y2 &u1 &l2 &smaller) quodlibet.
  - match &rest with | same | greater end.
    + ipso &same.
    + ex (&apart &y2 &y1 &u2 &l1 &greater) quodlibet.
Qed.

End year. (* Date.year *)

Module calendar. (* Date.calendar *)

(* The months are tried from December down, so the month found is the last
 * that has begun by the date, and the date comes before the next one begins.
 *)
(* Date.calendar.boundedness *)
Theorem boundedness
  : forall (y : Year) (days : Days),
      days < days.in'.year y
      -> days.before.month y (month.after.days y days) <= days
        /\ days
            < days.before.month y (month.after.days y days)
              + days.in'.month y (month.after.days y days).
Proof.
  intros y days h.
  lemma placed
    : forall (m : Month),
        Nat0.Fast.less_than_or_equal_to (days.before.month y m) days = true
        -> days < days.before.month y m + days.in'.month y m
        -> days.before.month y m <= days /\ days < days.before.month y m + days.in'.month y m.
  {
    intros m after before.
    ipso (conjoin
            (modus aequans (Ordered.order.reflection (days.before.month &y &m) &days), &after),
            &before).
  }
  lemma below : forall (x : Nat0.Fast), Nat0.Fast.less_than_or_equal_to x days = false -> days < x.
  {
    intros x f.
    match (Ordered.order.strict.trichotomy days x) with | smaller | rest end.
    - ipso &smaller.
    - lemma reached : x <= days.
      {
        match &rest with | same | greater end.
        - ipso (disjoin (symm &same), _).
        - ipso (disjoin _, &greater).
      }
      let proof t := modus aequans (Ordered.order.reflection &x &days), &reached.
      leibniz &f in &t.
      ex &t quodlibet.
  }
  lemma first : Nat0.Fast.less_than_or_equal_to (days.before.month y Month.January) days = true.
  {
    simpl days.before.month, Ordered.less_than_or_equal_to, Nat0.Fast.compare in |- *.
    match &days with | | p end; quod idem est.
  }
  lemma last : days < days.before.month y Month.December + days.in'.month y Month.December.
  {
    leibniz <- (months.completion &y) in &h.
    ipso &h.
  }
  simpl month.after.days, calendar in |- *.
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.December) days) with | | end |- december.
  {
    ipso (&placed Month.December &december &last).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.November) days) with | | end |- november.
  {
    ipso (&placed Month.November &november (&below _ &december)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.October) days) with | | end |- october.
  {
    ipso (&placed Month.October &october (&below _ &november)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.September) days) with | | end |- september.
  {
    ipso (&placed Month.September &september (&below _ &october)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.August) days) with | | end |- august.
  {
    ipso (&placed Month.August &august (&below _ &september)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.July) days) with | | end |- july.
  {
    ipso (&placed Month.July &july (&below _ &august)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.June) days) with | | end |- june.
  {
    ipso (&placed Month.June &june (&below _ &july)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.May) days) with | | end |- may.
  {
    ipso (&placed Month.May &may (&below _ &june)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.April) days) with | | end |- april.
  {
    ipso (&placed Month.April &april (&below _ &may)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.March) days) with | | end |- march.
  {
    ipso (&placed Month.March &march (&below _ &april)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days.before.month y Month.February) days) with | | end |- february.
  {
    ipso (&placed Month.February &february (&below _ &march)).
  }
  ipso (&placed Month.January &first (&below _ &february)).
Qed.

(* Date.calendar.validity *)
Theorem validity
  : forall (y : Year) (days : Days),
      days < days.in'.year y
      -> Assert (test.valid y (month.after.days y days) (day.after.days y days)).
Proof.
  intros y days h.
  match (calendar.boundedness &y &days &h) with | started before end.
  lemma facto
    : Assert
        (test.valid y (month.after.days y days)
          (Nat0.Fast.successor
              (Nat0.Fast.sub.saturating days (days.before.month y (month.after.days y days))))).
  {
    simpl test.valid in |- *.
    let m := month.after.days y days in &started, &before |- *.
    let proof m := &m.
    let c := days.before.month y m in &started, &before |- *.
    let proof c := &c.
    let k := days.in'.month y m in &before |- *.
    let proof k := &k.
    lemma restored : c + Nat0.Fast.sub.saturating days c = days.
    {
      mutatis mutandis in &started |- *.
      ipso (Nat0.subtraction.saturating.specification &started).
    }
    let s := Nat0.Fast.sub.saturating days c in &restored |- *.
    let proof s := &s.
    lemma inside : s < k.
    {
      leibniz <- &restored in &before.
      match &before with | j e end.
      simpl Nat0.Fast.LessThan in |- *.
      exists &j.
      leibniz (Nat0.Fast.addition.associativity &c &s (Nat0.Fast.Positive &j)) in &e.
      match (Nat0.Fast.addition.cancellativity &c (&s + Nat0.Fast.Positive &j) (Nat0.Fast.Positive &k))
        with | left _ end.
      ipso (&left &e).
    }
    lemma fits : Nat0.Fast.Positive (Nat0.Fast.successor s) <= Nat0.Fast.Positive k.
    {
      mutatis mutandis in &inside |- *.
      leibniz (Nat0.successor.specification (Nat0.Fast.convert.into.nat0 &s)) in |- *.
      ipso (Nat0.order.succession _ _ &inside).
    }
    let proof checked :=
      modus aequans
        (Ordered.order.reflection (Nat0.Fast.Positive (Nat0.Fast.successor &s)) (Nat0.Fast.Positive &k)),
        &fits.
    ipso (modus aequans (Assert.specification _), &checked).
  }
  ipso facto.
Qed.

Module ordinal. (* Date.calendar.ordinal *)

(* The day of the year [d] counts from 1, so [d - 1] days of [y] come
 * before it.
 *)
(* Date.calendar.ordinal.validity *)
Theorem validity
  : forall (y : Year) (d : Day),
      Assert (Ordered.less_than_or_equal_to Nat.Fast.compare d (days.in'.year y))
      -> Assert
          (test.valid y
              (month.after.days y (Nat0.Fast.sub.saturating d 1))
              (day.after.days y (Nat0.Fast.sub.saturating d 1))).
Proof.
  intros y d a.
  let proof t := modus aequans (Assert.specification _), &a.
  let proof b := modus aequans (Ordered.order.reflection &d (days.in'.year &y)), &t.
  lemma within : (d : Nat0.Fast) <= days.in'.year y.
  {
    match &b with | e | s end.
    - ipso (disjoin (congru Nat0.Fast.Positive, &e), _).
    - match &s with | k e end.
      lemma facto : (d : Nat0.Fast) < days.in'.year y.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru Nat0.Fast.Positive, &e).
      }
      ipso (disjoin _, &facto).
  }
  lemma earlier : Nat0.Fast.sub.saturating d 1 < d.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists 1.
    ipso (year.antecedence.restoration &d).
  }
  euclid Nat0.Fast.sub.saturating d 1
    <  Nat0.Fast.Positive &d                    per &earlier
    <= Nat0.Fast.Positive (days.in'.year &y)    per &within
    |- inside.
  ipso (calendar.validity &y (Nat0.Fast.sub.saturating d 1) &inside).
Qed.

End ordinal. (* Date.calendar.ordinal *)

(* The month search finds the month of a valid date back: no other month
 * holds the days before the date, by [months.monotonicity].
 *)
(* Date.calendar.inversion *)
Theorem inversion
  : forall (y : Year) (m : Month) (d : Day),
      Assert (test.valid y m d)
      -> calendar y (days.before.month y m + Nat0.Fast.sub.saturating d 1) = (m, d).
Proof.
  intros y m d a.
  simpl test.valid in &a.
  let proof t := modus aequans (Assert.specification _), &a.
  let proof b := modus aequans (Ordered.order.reflection &d (days.in'.month &y &m)), &t.
  lemma fits : (d : Nat0.Fast) <= days.in'.month y m.
  {
    match &b with | e | s end.
    - ipso (disjoin (congru Nat0.Fast.Positive, &e), _).
    - match &s with | k e end.
      lemma facto : (d : Nat0.Fast) < days.in'.month y m.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru Nat0.Fast.Positive, &e).
      }
      ipso (disjoin _, &facto).
  }
  lemma earlier : Nat0.Fast.sub.saturating d 1 < d.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists 1.
    ipso (year.antecedence.restoration &d).
  }
  let s := Nat0.Fast.sub.saturating d 1 in &earlier |- *.
  let proof restored : s + 1 = d := year.antecedence.restoration &d.
  let c := days.before.month y m in |- *.
  lemma lower : c <= c + s.
  {
    leibniz (Nat0.Fast.addition.commutativity &c &s) in |- *.
    mutatis mutandis in |- *.
    ipso (Nat0.addition.right.order.extensivity _ _).
  }
  lemma upper : c + s < c + days.in'.month y m.
  {
    euclid &s
      <  Nat0.Fast.Positive &d                        per &earlier
      <= Nat0.Fast.Positive (days.in'.month &y &m)    per &fits
      |- below.
    mutatis mutandis in &below |- *.
    ipso (Nat0.addition.order.strict.monotonicity _ _ _ &below).
  }
  lemma inside : c + s < days.in'.year y.
  {
    euclid &c + &s
      <  &c + days.in'.month &y &m                per &upper
      <= Nat0.Fast.Positive (days.in'.year &y)    per months.boundedness &y &m.
  }
  match (calendar.boundedness &y (&c + &s) &inside) with | started before end.
  lemma same : month.after.days y (c + s) = m.
  {
    match (Month.compare &m (month.after.days &y (&c + &s))) with | | | end |- order.
    - let proof through := months.monotonicity &y &m (month.after.days &y (&c + &s)) &order.
      euclid days.before.month &y &m + days.in'.month &y &m
        <= days.before.month &y (month.after.days &y (&c + &s))   per &through
        <= &c + &s                                                per &started
        <  &c + days.in'.month &y &m                              per &upper
        |- loop.
      mutatis mutandis in &loop.
      ex (Nat0.order.strict.irreflexivity _ &loop) quodlibet.
    - match (Month.comparison.specification &m (month.after.days &y (&c + &s)))
        with | _ equality end.
      ipso (modus aequans &equality, &order).
    - lemma reversed : Month.compare (month.after.days y (c + s)) m = Comparison.Less.
      {
        leibniz (Month.comparison.antisymmetry (month.after.days &y (&c + &s)) &m), &order
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      let proof through := months.monotonicity &y (month.after.days &y (&c + &s)) &m &reversed.
      euclid days.before.month &y (month.after.days &y (&c + &s))
               + days.in'.month &y (month.after.days &y (&c + &s))
        <= &c         per &through
        <= &c + &s    per &lower
        <  days.before.month &y (month.after.days &y (&c + &s))
             + days.in'.month &y (month.after.days &y (&c + &s))   per &before
        |- loop.
      mutatis mutandis in &loop.
      ex (Nat0.order.strict.irreflexivity _ &loop) quodlibet.
  }
  lemma day : Nat0.Fast.successor (Nat0.Fast.sub.saturating (c + s) c) = d.
  {
    leibniz (Nat0.Fast.addition.commutativity &c &s) in |- *.
    lemma inverted : Nat0.Fast.sub.saturating (s + c) c = s.
    {
      mutatis mutandis in |- *.
      ipso (Nat0.subtraction.saturating.inversion.addition _ _).
    }
    leibniz &inverted in |- *.
    lemma lifted : Nat0.Fast.Positive (Nat0.Fast.successor s) = Nat0.Fast.Positive d.
    {
      mutatis mutandis in &restored |- *.
      leibniz (Nat0.successor.specification (Nat0.Fast.convert.into.nat0 &s)) in |- *.
      ipso &restored.
    }
    let proof f :
      Nat0.Fast.successor s = d
      := congru (fun (z : Nat0.Fast) . match z with | Nat0.Fast.Zero => Nat.Fast.Unity | Nat0.Fast.Positive p => p end),
          &lifted.
    ipso &f.
  }
  lemma pair
    : calendar y (c + s)
      = (month.after.days y (c + s),
        Nat0.Fast.successor
          (Nat0.Fast.sub.saturating (c + s) (days.before.month y (month.after.days y (c + s))))).
  {
    ipso (refl (calendar &y (&c + &s))).
  }
  leibniz &pair, &same in |- *.
  let &c in |- *.
  leibniz &day in |- *.
  quod idem est.
Qed.

(* The days before the month the search finds, and the days of that month
 * before the date, are the days the search started from.
 *)
(* Date.calendar.reconstruction *)
Theorem reconstruction
  : forall (y : Year) (days : Days),
      days < days.in'.year y
      -> days.before.month y (month.after.days y days)
          + Nat0.Fast.sub.saturating (day.after.days y days) 1
        = days.
Proof.
  intros y days h.
  match (calendar.boundedness &y &days &h) with | started _ end.
  lemma facto
    : days.before.month y (month.after.days y days)
        + Nat0.Fast.sub.saturating
            (Nat0.Fast.successor
              (Nat0.Fast.sub.saturating days (days.before.month y (month.after.days y days))))
            1
      = days.
  {
    lemma restored
      : days.before.month y (month.after.days y days)
        + Nat0.Fast.sub.saturating days (days.before.month y (month.after.days y days))
        = days.
    {
      mutatis mutandis in &started |- *.
      ipso (Nat0.subtraction.saturating.specification &started).
    }
    let s := Nat0.Fast.sub.saturating days (days.before.month y (month.after.days y days))
      in &restored |- *.
    let proof s := &s.
    mutatis mutandis in &restored |- *.
    leibniz
      (Nat0.successor.specification (Nat0.Fast.convert.into.nat0 &s)),
      (Nat0.subtraction.saturating.inversion.addition
        (Nat0.Fast.convert.into.nat0 &s) (Nat0.Positive Nat.One))
      in |- *.
    ipso &restored.
  }
  ipso facto.
Qed.

End calendar. (* Date.calendar *)

Module division. (* Date.division *)

Module clamped. (* Date.division.clamped *)

Module remainder. (* Date.division.clamped.remainder *)

(* The remainder is below [d], except when [r] is [4 * d], the one case the
 * clamp changes.
 *)
(* Date.division.clamped.remainder.boundedness *)
Lemma boundedness
  : forall (r : Nat0.Fast) (d : Nat.Fast),
      r < (4 * d) + 1
      -> pi_2 (div.clamped.at'.three r d) < d
        \/ (r = 4 * d /\ pi_2 (div.clamped.at'.three r d) = d /\ pi_1 (div.clamped.at'.three r d) = 3).
Proof.
  intros r d h.
  lemma discreteness : forall (x : Nat0.Fast) (y : Nat0.Fast), x < y + 1 -> x <= y.
  {
    intros x y g.
    match (Ordered.order.strict.trichotomy x y) with | smaller | rest end.
    - ipso (disjoin _, &smaller).
    - match &rest with | same | greater end.
      + ipso (disjoin &same, _).
      + mutatis mutandis in &greater, &g.
        let proof after := Nat0.order.succession _ _ &greater.
        let proof loop := Closure.Reflexive.left.absorption &after &g.
        ex (Nat0.order.strict.irreflexivity _ &loop) quodlibet.
  }
  simpl div.clamped.at'.three in |- *.
  simpl Product.first, Product.second, Ordered.min in |- *.
  lemma reconstruction : ((r /. d) * d) + (r %. d) = r.
  {
    mutatis mutandis in |- *.
    match (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &r) (Nat.Fast.convert.into.nat &d))
    with | facto _ end.
    ipso &facto.
  }
  lemma bounded : r %. d < d.
  {
    mutatis mutandis in |- *.
    match (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &r) (Nat.Fast.convert.into.nat &d))
    with | _ facto end.
    ipso &facto.
  }
  lemma swapped : r = (r %. d) + ((r /. d) * d).
  {
    leibniz (Nat0.Fast.addition.commutativity (r %. d) ((r /. d) * d)), &reconstruction in |- *.
    quod idem est.
  }
  lemma remainder : Nat0.Fast.sub.saturating r ((r /. d) * d) < d.
  {
    lemma inverted
      : Nat0.Fast.sub.saturating ((r %. d) + ((r /. d) * d)) ((r /. d) * d) = r %. d.
    {
      mutatis mutandis in |- *.
      ipso (Nat0.subtraction.saturating.inversion.addition _ _).
    }
    leibniz <- &swapped in &inverted.
    leibniz &inverted in |- *.
    ipso &bounded.
  }
  match (Nat0.Fast.compare (r /. d) 3) with | | | end |- c; try? ipso (disjoin &remainder, _).
  lemma reversed : Nat0.Fast.compare 3 (r /. d) = Comparison.Less.
  {
    leibniz (Nat0.Fast.comparison.antisymmetry 3 (r /. d)), &c in |- *.
    simpl in |- *.
    quod idem est.
  }
  match (Nat0.Fast.comparison.specification 3 (r /. d)) with | strict _ end.
  let proof three := modus aequans &strict, &reversed.
  lemma four : 3 + 1 <= r /. d.
  {
    mutatis mutandis in &three |- *.
    ipso (Nat0.order.succession _ _ &three).
  }
  lemma scaled : 4 * d <= (r /. d) * d.
  {
    match &four with | same | smaller end.
    - leibniz <- &same in |- *.
      ipso (disjoin (refl (4 * d)), _).
    - lemma f : d * 4 < d * (r /. d).
      {
        mutatis mutandis in &smaller |- *.
        ipso (Nat0.multiplication.left.order.strict.monotonicity _ _ _ &smaller).
      }
      leibniz
        (Nat0.Fast.multiplication.commutativity d 4),
        (Nat0.Fast.multiplication.commutativity d (r /. d))
        in &f.
      ipso (disjoin _, &f).
  }
  lemma widened : (r /. d) * d <= r.
  {
    lemma f : (r /. d) * d <= (r %. d) + ((r /. d) * d).
    {
      mutatis mutandis in |- *.
      ipso (Nat0.addition.right.order.extensivity _ _).
    }
    leibniz <- &swapped in &f.
    ipso &f.
  }
  lemma equal : r = 4 * d.
  {
    euclid 4 * d
      <= (r /. d) * d   per &scaled
      <= r              per &widened
      |- above.
    ipso (@Closure.Reflexive.antisymmetry _ Nat0.Fast.LessThan _ r (4 * d)
            (&discreteness r (4 * d) &h) &above).
  }
  lemma split : 4 * d = d + (3 * d).
  {
    match (Nat0.Fast.multiplication.distributivity.over.addition d 1 3) with | _ right end.
    match (Nat0.Fast.multiplication.identity d) with | left _ end.
    leibniz &left in &right.
    ipso &right.
  }
  lemma facto : r = 4 * d /\ Nat0.Fast.sub.saturating r (3 * d) = d /\ (3 : Nat0.Fast) = 3.
  {
    divide et impera.
    - ipso &equal.
    - divide et impera.
      + leibniz &equal, &split in |- *.
        mutatis mutandis in |- *.
        ipso (Nat0.subtraction.saturating.inversion.addition _ _).
      + quod idem est.
  }
  ipso (disjoin _, &facto).
Qed.

End remainder. (* Date.division.clamped.remainder *)

Module dividend. (* Date.division.clamped.dividend *)

(* Date.division.clamped.dividend.reconstruction *)
Lemma reconstruction
  : forall (r : Nat0.Fast) (d : Nat.Fast),
      (pi_1 (div.clamped.at'.three r d) * d) + pi_2 (div.clamped.at'.three r d) = r.
Proof.
  intros r d.
  simpl div.clamped.at'.three in |- *.
  simpl Product.first, Product.second in |- *.
  let q := Nat0.Fast.min (r /. d) 3 in |- *.
  lemma below : q <= r /. d.
  {
    ipso (@Ordered.minimum.left.projection _ Nat0.Fast.compare Nat0.Fast.LessThan _ (r /. d) 3).
  }
  let proof q := &q.
  lemma scaled : q * d <= (r /. d) * d.
  {
    match &below with | same | smaller end.
    - leibniz &same in |- *.
      ipso (disjoin (refl ((r /. d) * d)), _).
    - lemma f : d * q < d * (r /. d).
      {
        mutatis mutandis in &smaller |- *.
        ipso (Nat0.multiplication.left.order.strict.monotonicity _ _ _ &smaller).
      }
      leibniz
        (Nat0.Fast.multiplication.commutativity d &q),
        (Nat0.Fast.multiplication.commutativity d (r /. d))
        in &f.
      ipso (disjoin _, &f).
  }
  lemma reconstruction : ((r /. d) * d) + (r %. d) = r.
  {
    mutatis mutandis in |- *.
    match (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &r) (Nat.Fast.convert.into.nat &d))
    with | facto _ end.
    ipso &facto.
  }
  lemma widened : (r /. d) * d <= r.
  {
    lemma f : (r /. d) * d <= (r %. d) + ((r /. d) * d).
    {
      mutatis mutandis in |- *.
      ipso (Nat0.addition.right.order.extensivity _ _).
    }
    leibniz (Nat0.Fast.addition.commutativity (r %. d) ((r /. d) * d)), &reconstruction in &f.
    ipso &f.
  }
  lemma within : q * d <= r.
  {
    euclid &q * d
      <= (r /. d) * d   per &scaled
      <= r              per &widened.
  }
  mutatis mutandis in &within |- *.
  ipso (Nat0.subtraction.saturating.specification &within).
Qed.

End dividend. (* Date.division.clamped.dividend *)

Module quotient. (* Date.division.clamped.quotient *)

(* Date.division.clamped.quotient.boundedness *)
Lemma boundedness : forall (r : Nat0.Fast) (d : Nat.Fast), pi_1 (div.clamped.at'.three r d) <= 3.
Proof.
  intros r d.
  simpl div.clamped.at'.three in |- *.
  simpl Product.first in |- *.
  ipso (@Ordered.minimum.right.projection _ Nat0.Fast.compare Nat0.Fast.LessThan _ (r /. d) 3).
Qed.

End quotient. (* Date.division.clamped.quotient *)

End clamped. (* Date.division.clamped *)

Module year. (* Date.division.year *)

(* Only the last day of a quadrennium reaches day 365 of its year, and that
 * year is leap: it ends a quadrennium, and when it also ends a century, the
 * century is the last of a quadricentennium.
 *)
(* Date.division.year.boundedness *)
Theorem boundedness
  : forall (n : Days),
      pi_2 (div.year n) < days.in'.year (Nat0.Fast.successor (pi_1 (div.year n))).
Proof.
  intro n.
  lemma absorption : forall (k : Nat.Fast) (a : Nat0.Fast) (b : Nat0.Fast), ((k * a) + b) %. k = b %. k.
  {
    intros k a b.
    lemma whole : (Nat0.Fast.Positive k) %. k = 0%nat0_fast.
    {
      lemma sum : (1 * k) + 0%nat0_fast = Nat0.Fast.Positive k.
      {
        match (Nat0.Fast.multiplication.identity k) with | left _ end.
        leibniz &left in |- *.
        match (Nat0.Fast.addition.identity k) with | _ right end.
        ipso &right.
      }
      lemma below : 0%nat0_fast < k.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &k.
        simpl in |- *.
        quod idem est.
      }
      mutatis mutandis in &sum, &below |- *.
      match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &below)) with | _ r end.
      ipso &r.
    }
    lemma empty : 0%nat0_fast %. k = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    mutatis mutandis in &whole, &empty |- *.
    let K := Nat.Fast.convert.into.nat &k in &whole, &empty |- *.
    let A := Nat0.Fast.convert.into.nat0 &a in |- *.
    let B := Nat0.Fast.convert.into.nat0 &b in |- *.
    leibniz
      <- (Nat0.modulo.sum.left.absorption (Nat0.Positive &K * &A)%n0 &B &K),
      <- (Nat0.modulo.product.left.absorption (Nat0.Positive &K) &A &K),
      &whole
      in |- *.
    match (Nat0.multiplication.annihilation &A) with | left _ end.
    leibniz &left, &empty, (Nat0.addition.left.identity &B) in |- *.
    quod idem est.
  }
  lemma recombined
    : forall (m : Nat0.Fast) (d : Nat.Fast), (((m /. d) * d) + (m %. d) = m)%nat0_fast.
  {
    intros m d.
    mutatis mutandis in |- *.
    match (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &m) (Nat.Fast.convert.into.nat &d))
    with | facto _ end.
    ipso &facto.
  }
  lemma bound
    : forall (m : Nat0.Fast) (d : Nat.Fast), (m %. d < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros m d.
    mutatis mutandis in |- *.
    match (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &m) (Nat.Fast.convert.into.nat &d))
    with | _ facto end.
    ipso &facto.
  }
  lemma nesting
    : forall (m : Nat0.Fast) (d : Nat.Fast) (k : Nat.Fast),
        ((m %. (d * k)%nat_fast) %. d = m %. d)%nat0_fast.
  {
    intros m d k.
    mutatis mutandis in |- *.
    ipso (Nat0.modulo.nesting _ _ _).
  }
  lemma facto
    : pi_2 (div.clamped.at'.three (pi_2 (div.clamped.at'.three (n %. 146097) 36524) %. 1461) 365)
      < days.in'.year
          (Nat0.Fast.successor
            ((400 * (n /. 146097))
                + (100 * pi_1 (div.clamped.at'.three (n %. 146097) 36524))
                + (4 * (pi_2 (div.clamped.at'.three (n %. 146097) 36524) /. 1461))
                + pi_1
                    (div.clamped.at'.three (pi_2 (div.clamped.at'.three (n %. 146097) 36524) %. 1461) 365))).
  {
    let proof bounded400 := &bound &n 146097%nat_fast_decimal.
    let proof clamped100 :=
      division.clamped.remainder.boundedness (n %. 146097) 36524 &bounded400.
    let q400 := n /. 146097 in |- *.
    let proof q400 := &q400.
    let r400 := n %. 146097 in &clamped100 |- *.
    let proof r400 := &r400.
    let C := div.clamped.at'.three r400 36524 in &clamped100 |- *.
    let proof C := &C.
    let r100 := pi_2 C in &clamped100 |- *.
    let proof r100 := &r100.
    let c := pi_1 C in &clamped100 |- *.
    let proof c := &c.
    let proof e4 := &recombined &r100 1461%nat_fast_decimal.
    let proof bounded4 := &bound &r100 1461%nat_fast_decimal.
    let proof clamped4 := division.clamped.remainder.boundedness (r100 %. 1461) 365 &bounded4.
    let Y := div.clamped.at'.three (r100 %. 1461) 365 in &clamped4 |- *.
    let proof Y := &Y.
    let r1 := pi_2 Y in &clamped4 |- *.
    let proof r1 := &r1.
    let c1 := pi_1 Y in &clamped4 |- *.
    let proof c1 := &c1.
    let q4 := r100 /. 1461 in &e4 |- *.
    let proof q4 := &q4.
    let r4 := r100 %. 1461 in &e4, &clamped4.
    let proof r4 := &r4.
    rm &Y &C &bounded400 &bounded4.
    lemma common_below_leap : (365 : Nat0.Fast) < 366.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists 1.
      simpl in |- *.
      simpl Nat.Fast.add in |- *.
      simpl in |- *.
      quod idem est.
    }
    match &clamped4 with | short | full end.
    - let y := Nat0.Fast.successor ((((400 * q400) + (100 * c)) + (4 * q4)) + c1) in |- *.
      let proof y := &y.
      match (year.length.dichotomy &y) with | common | leap end.
      + leibniz &common in |- *.
        ipso &short.
      + leibniz &leap in |- *.
        ipso (Nat0.Fast.order.strict.transitivity &short &common_below_leap).
    - match &full with | four_years rest end.
      match &rest with | last_day third end.
      leibniz &last_day, &third in |- *.
      lemma leap : test.leap (Nat0.Fast.successor ((((400 * q400) + (100 * c)) + (4 * q4)) + 3)) = true.
      {
        simpl test.leap in |- *.
        simpl years.in'.quadrennium, years.in'.century, years.in'.quadricentennium in |- *.
        lemma specification
          : Nat0.Fast.Positive (Nat0.Fast.successor ((((400 * q400) + (100 * c)) + (4 * q4)) + 3))
            = ((((400 * q400) + (100 * c)) + (4 * q4)) + 3) + 1.
        {
          mutatis mutandis in |- *.
          ipso (Nat0.successor.specification _).
        }
        leibniz &specification in |- *.
        lemma shape
          : ((((400 * q400) + (100 * c)) + (4 * q4)) + 3) + 1
            = (400 * q400) + ((100 * c) + ((4 * q4) + (3 + 1))).
        {
          euclid ((((400 * &q400) + (100 * &c)) + (4 * &q4)) + 3) + 1
            = (((400 * &q400) + (100 * &c)) + (4 * &q4)) + (3 + 1)
                per Nat0.Fast.addition.associativity
                      (((400 * &q400) + (100 * &c)) + (4 * &q4)) 3 1
            = ((400 * &q400) + (100 * &c)) + ((4 * &q4) + (3 + 1))
                per Nat0.Fast.addition.associativity ((400 * &q400) + (100 * &c)) (4 * &q4) (3 + 1)
            = (400 * &q400) + ((100 * &c) + ((4 * &q4) + (3 + 1)))
                per Nat0.Fast.addition.associativity (400 * &q400) (100 * &c) ((4 * &q4) + (3 + 1)).
        }
        leibniz &shape in |- *.
        let X := (100 * c) + ((4 * q4) + (3 + 1)) in |- *.
        let N := (400 * q400) + X in |- *.
        lemma y400 : N %. 400 = X %. 400.
        {
          ipso (&absorption 400 &q400 &X).
        }
        let proof y100 : (N %. 400) %. 100 = N %. 100
          := &nesting &N 100%nat_fast_decimal 4%nat_fast_decimal.
        leibniz &y400 in &y100.
        let proof outer100 : (X %. 400) %. 100 = X %. 100
          := &nesting &X 100%nat_fast_decimal 4%nat_fast_decimal.
        leibniz &outer100 in &y100.
        let proof y4 : (N %. 100) %. 4 = N %. 4
          := &nesting &N 4%nat_fast_decimal 25%nat_fast_decimal.
        leibniz <- &y100 in &y4.
        let proof outer4 : (X %. 100) %. 4 = X %. 4
          := &nesting &X 4%nat_fast_decimal 25%nat_fast_decimal.
        leibniz &outer4 in &y4.
        let V := (4 * q4) + (3 + 1) in &X.
        lemma x100 : X %. 100 = V %. 100.
        {
          ipso (&absorption 100 &c &V).
        }
        lemma v4 : V %. 4 = 0%nat0_fast.
        {
          simpl &V in |- *.
          leibniz (&absorption 4 &q4 (3 + 1)) in |- *.
          simpl Nat0.Fast.modulo in |- *.
          simpl in |- *.
          quod idem est.
        }
        lemma n4 : N %. 4 = 0%nat0_fast.
        {
          leibniz <- &y4, <- &outer4, &x100 in |- *.
          let proof nested : (V %. 100) %. 4 = V %. 4
            := &nesting &V 4%nat_fast_decimal 25%nat_fast_decimal.
          leibniz &nested, &v4 in |- *.
          quod idem est.
        }
        lemma n100 : N %. 100 = V %. 100.
        {
          leibniz <- &y100, &x100 in |- *.
          quod idem est.
        }
        leibniz &n4, &n100 in |- *.
        leibniz &four_years in &e4.
        match &clamped100 with | inside | boundary end.
        - (* The quadrennium ends inside its century, so the year is not a
           * century year.
           *)
          leibniz <- &e4 in &inside.
          lemma q4_below : q4 < 24.
          {
            match (Ordered.order.strict.trichotomy q4 24) with | smaller | rest end.
            - ipso &smaller.
            - match &rest with | same | greater end.
              + leibniz &same in &inside.
                ex (Ordered.order.strict.irreflexivity _ &inside) quodlibet.
              + lemma h : (4 * 365) + (1461 * 24) < (4 * 365) + (1461 * q4).
                {
                  mutatis mutandis in &greater |- *.
                  ipso
                    (Nat0.addition.order.strict.monotonicity _ _ _
                      (Nat0.multiplication.left.order.strict.monotonicity _ _ _ &greater)).
                }
                leibniz
                  (Nat0.Fast.addition.commutativity (4 * 365) (1461 * &q4)),
                  (Nat0.Fast.multiplication.commutativity 1461 &q4)
                  in &h.
                let proof loop := Nat0.Fast.order.strict.transitivity &h &inside.
                ex (Ordered.order.strict.irreflexivity _ &loop) quodlibet.
          }
          lemma v_below : V < 100.
          {
            lemma h : (3 + 1) + (4 * q4) < (3 + 1) + (4 * 24).
            {
              mutatis mutandis in &q4_below |- *.
              ipso
                (Nat0.addition.order.strict.monotonicity _ _ _
                  (Nat0.multiplication.left.order.strict.monotonicity _ _ _ &q4_below)).
            }
            leibniz
              (Nat0.Fast.addition.commutativity (3 + 1) (4 * &q4)),
              (Nat0.Fast.addition.commutativity (3 + 1) (4 * 24))
              in &h.
            ipso &h.
          }
          lemma v_identity : V %. 100 = V.
          {
            mutatis mutandis in &v_below |- *.
            ipso (Nat0.modulo.identity _ _ &v_below).
          }
          leibniz &v_identity in |- *.
          simpl &V in |- *.
          let proof N := &N.
          let proof X := &X.
          let proof V := &V.
          match &q4 with | | p end;
            simpl Ordered.equal_to, Nat0.Fast.compare in |- *; simpl in |- *; quod idem est.
        - (* The day is the last of a quadricentennium, so the year is
           * divisible by 400.
           *)
          match &boundary with | _ rest end.
          match &rest with | full_century third_century end.
          lemma q4_value : q4 = 24.
          {
            leibniz &full_century in &e4.
            lemma within : (4 * 365) < 1461.
            {
              simpl Nat0.Fast.LessThan in |- *.
              exists 1.
              simpl in |- *.
              simpl Nat.Fast.add in |- *.
              simpl in |- *.
              quod idem est.
            }
            lemma quotient : 36524 /. 1461 = q4.
            {
              mutatis mutandis in &e4, &within |- *.
              match (Nat0.division.uniqueness _ _ _ _ (conjoin &e4, &within)) with | facto _ end.
              ipso &facto.
            }
            leibniz <- &quotient in |- *.
            simpl Nat0.Fast.divide in |- *.
            simpl in |- *.
            quod idem est.
          }
          leibniz &y400 in |- *.
          simpl &X, &V in |- *.
          leibniz &third_century, &q4_value in |- *.
          simpl Ordered.equal_to, Nat0.Fast.compare, Nat0.Fast.modulo in |- *.
          simpl in |- *.
          quod idem est.
      }
      simpl days.in'.year in |- *.
      leibniz &leap in |- *.
      ipso &common_below_leap.
  }
  ipso facto.
Qed.

(* The year that [div.year] finds, taken apart by [days.before.year], gives
 * back the quotients it was built from, since each one is below its limit.
 *)
(* Date.division.year.reconstruction *)
Theorem reconstruction
  : forall (n : Days),
      days.before.year (Nat0.Fast.successor (pi_1 (div.year n))) + pi_2 (div.year n) = n.
Proof.
  intro n.
  lemma scaled : forall (k : Nat.Fast) (a : Nat0.Fast) (b : Nat0.Fast), a <= b -> a * k <= b * k.
  {
    intros k a b h.
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso (disjoin (refl (&b * k)), _).
    - lemma f : k * a < k * b.
      {
        mutatis mutandis in &smaller |- *.
        ipso (Nat0.multiplication.left.order.strict.monotonicity _ _ _ &smaller).
      }
      leibniz
        (Nat0.Fast.multiplication.commutativity k &a),
        (Nat0.Fast.multiplication.commutativity k &b)
        in &f.
      ipso (disjoin _, &f).
  }
  lemma next : forall (a : Nat0.Fast) (b : Nat0.Fast), a <= b -> a < b + 1.
  {
    intros a b h.
    lemma step : b < b + 1.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists 1.
      quod idem est.
    }
    euclid &a
      <= &b       per &h
      <  &b + 1   per &step.
  }
  lemma recombined
    : forall (m : Nat0.Fast) (d : Nat.Fast), (((m /. d) * d) + (m %. d) = m)%nat0_fast.
  {
    intros m d.
    mutatis mutandis in |- *.
    match (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &m) (Nat.Fast.convert.into.nat &d))
    with | facto _ end.
    ipso &facto.
  }
  lemma bound
    : forall (m : Nat0.Fast) (d : Nat.Fast), (m %. d < Nat0.Fast.Positive d)%nat0_fast.
  {
    intros m d.
    mutatis mutandis in |- *.
    match (Nat0.division.specification (Nat0.Fast.convert.into.nat0 &m) (Nat.Fast.convert.into.nat &d))
    with | _ facto end.
    ipso &facto.
  }
  lemma unique
    : forall (m : Nat0.Fast) (d : Nat.Fast) (r : Nat0.Fast),
        (r < Nat0.Fast.Positive d)%nat0_fast
        -> ((((m * d) + r) /. d = m)%nat0_fast) /\ ((((m * d) + r) %. d = r)%nat0_fast).
  {
    intros m d r h.
    mutatis mutandis in &h.
    match (Nat0.division.uniqueness _ _ (Nat0.Fast.convert.into.nat0 &m) _ (conjoin (refl _), &h))
    with | quotient remainder end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &quotient.
    - mutatis mutandis in |- *.
      ipso &remainder.
  }
  lemma facto
    : let C := div.clamped.at'.three (n %. days.in'.quadricentennium) days.in'.century in
      let Y := div.clamped.at'.three (pi_2 C %. days.in'.quadrennium) days.in'.year.common in
      days.before.year
        (Nat0.Fast.successor
          ((years.in'.quadricentennium * (n /. days.in'.quadricentennium))
              + (years.in'.century * pi_1 C)
              + (years.in'.quadrennium * (pi_2 C /. days.in'.quadrennium))
              + pi_1 Y))
        + pi_2 Y
      = n.
  {
    intros C Y.
    let proof e400 := &recombined &n days.in'.quadricentennium.
    let proof bounded400 := &bound &n days.in'.quadricentennium.
    let proof rc := division.clamped.dividend.reconstruction (n %. days.in'.quadricentennium)
                      days.in'.century.
    let proof qc := division.clamped.quotient.boundedness (n %. days.in'.quadricentennium)
                      days.in'.century.
    let proof bc := division.clamped.remainder.boundedness (n %. days.in'.quadricentennium)
                      days.in'.century &bounded400.
    let &C in &rc, &qc, &bc.
    let q400 := n /. days.in'.quadricentennium in &e400 |- *.
    let proof q400 := &q400.
    let r400 := n %. days.in'.quadricentennium in &e400, &rc, &bc.
    let proof r400 := &r400.
    let c := pi_1 C in &rc, &qc, &bc |- *.
    let proof c := &c.
    let r100 := pi_2 C in &rc, &bc, &Y |- *.
    let proof r100 := &r100.
    let proof e4 := &recombined &r100 days.in'.quadrennium.
    let proof bounded4 := &bound &r100 days.in'.quadrennium.
    let proof ry := division.clamped.dividend.reconstruction (r100 %. days.in'.quadrennium)
                      days.in'.year.common.
    let proof qy := division.clamped.quotient.boundedness (r100 %. days.in'.quadrennium)
                      days.in'.year.common.
    let &Y in &ry, &qy.
    let q4 := r100 /. days.in'.quadrennium in &e4 |- *.
    let proof q4 := &q4.
    let r4 := r100 %. days.in'.quadrennium in &e4, &ry.
    let proof r4 := &r4.
    let c1 := pi_1 Y in &ry, &qy |- *.
    let proof c1 := &c1.
    let r1 := pi_2 Y in &ry |- *.
    let proof r1 := &r1.
    rm &C &Y &bounded400 &bounded4.
    lemma century_bounded : r100 <= days.in'.century.
    {
      match &bc with | below | rest end.
      - ipso (disjoin _, &below).
      - match &rest with | _ more end.
        match &more with | full _ end.
        ipso (disjoin &full, _).
    }
    lemma quadrennia_bounded : q4 <= 24.
    {
      lemma part : q4 * days.in'.quadrennium <= r100.
      {
        lemma f : q4 * days.in'.quadrennium <= r4 + (q4 * days.in'.quadrennium).
        {
          mutatis mutandis in |- *.
          ipso (Nat0.addition.right.order.extensivity _ _).
        }
        leibniz (Nat0.Fast.addition.commutativity &r4 (&q4 * days.in'.quadrennium)), &e4 in &f.
        ipso &f.
      }
      match (Ordered.order.strict.trichotomy q4 24) with | smaller | rest end.
      - ipso (disjoin _, &smaller).
      - match &rest with | same | greater end.
        + ipso (disjoin &same, _).
        + lemma g : 24 + 1 <= q4.
          {
            mutatis mutandis in &greater |- *.
            ipso (Nat0.order.succession _ _ &greater).
          }
          let proof h := &scaled days.in'.quadrennium (24 + 1) &q4 &g.
          euclid (24 + 1) * days.in'.quadrennium
            <= &q4 * days.in'.quadrennium             per &h
            <= &r100                                  per &part
            <= Nat0.Fast.Positive days.in'.century    per &century_bounded
            |- chain.
          let proof t :=
            modus aequans
              (Ordered.order.reflection
                ((24 + 1) * days.in'.quadrennium) (Nat0.Fast.Positive days.in'.century)),
              &chain.
          simpl days.in'.century, days.in'.quadrennium, days.in'.year.leap, days.in'.year.common
            in &t.
          simpl in &t.
          simpl Nat.Fast.add in &t.
          simpl in &t.
          simpl Ordered.less_than_or_equal_to, Nat0.Fast.compare in &t.
          simpl in &t.
          ex &t quodlibet.
    }
    lemma antecedence : forall (x : Nat0.Fast), years.before (Nat0.Fast.successor x) = x.
    {
      intro x.
      simpl years.before in |- *.
      mutatis mutandis in |- *.
      leibniz (Nat0.successor.specification (Nat0.Fast.convert.into.nat0 &x)) in |- *.
      ipso (Nat0.subtraction.saturating.inversion.addition _ _).
    }
    lemma years_below : (q4 * years.in'.quadrennium) + c1 < years.in'.century.
    {
      lemma step
        : (q4 * years.in'.quadrennium) + c1 < (q4 * years.in'.quadrennium) + (3 + 1).
      {
        let proof right := &next &c1 3 &qy.
        mutatis mutandis in &right |- *.
        ipso (Nat0.addition.order.strict.monotonicity _ _ _ &right).
      }
      lemma widen
        : (q4 * years.in'.quadrennium) + (3 + 1) <= (24 * years.in'.quadrennium) + (3 + 1).
      {
        let proof left := &scaled years.in'.quadrennium &q4 24 &quadrennia_bounded.
        leibniz
          (Nat0.Fast.addition.commutativity (&q4 * years.in'.quadrennium) (3 + 1)),
          (Nat0.Fast.addition.commutativity (24 * years.in'.quadrennium) (3 + 1))
          in |- *.
        mutatis mutandis in &left |- *.
        ipso (Nat0.addition.order.monotonicity _ _ _ &left).
      }
      ipso (Closure.Reflexive.right.absorption &step &widen).
    }
    lemma centuries_below
      : (c * years.in'.century) + ((q4 * years.in'.quadrennium) + c1) < years.in'.quadricentennium.
    {
      lemma step
        : (c * years.in'.century) + ((q4 * years.in'.quadrennium) + c1)
          < (c * years.in'.century) + years.in'.century.
      {
        mutatis mutandis in &years_below |- *.
        ipso (Nat0.addition.order.strict.monotonicity _ _ _ &years_below).
      }
      lemma widen
        : (c * years.in'.century) + years.in'.century
          <= (3 * years.in'.century) + years.in'.century.
      {
        let proof left := &scaled years.in'.century &c 3 &qc.
        leibniz
          (Nat0.Fast.addition.commutativity (&c * years.in'.century) years.in'.century),
          (Nat0.Fast.addition.commutativity (3 * years.in'.century) years.in'.century)
          in |- *.
        mutatis mutandis in &left |- *.
        ipso (Nat0.addition.order.monotonicity _ _ _ &left).
      }
      ipso (Closure.Reflexive.right.absorption &step &widen).
    }
    lemma shape
      : (years.in'.quadricentennium * q400) + (years.in'.century * c)
          + (years.in'.quadrennium * q4) + c1
        = (q400 * years.in'.quadricentennium)
          + ((c * years.in'.century) + ((q4 * years.in'.quadrennium) + c1)).
    {
      euclid (years.in'.quadricentennium * &q400) + (years.in'.century * &c)
              + (years.in'.quadrennium * &q4) + &c1
        = ((years.in'.quadricentennium * &q400) + (years.in'.century * &c))
              + ((years.in'.quadrennium * &q4) + &c1)
            per Nat0.Fast.addition.associativity
                  ((years.in'.quadricentennium * &q400) + (years.in'.century * &c))
                  (years.in'.quadrennium * &q4) &c1
        = (years.in'.quadricentennium * &q400)
              + ((years.in'.century * &c) + ((years.in'.quadrennium * &q4) + &c1))
            per Nat0.Fast.addition.associativity
                  (years.in'.quadricentennium * &q400) (years.in'.century * &c)
                  ((years.in'.quadrennium * &q4) + &c1)
        = (&q400 * years.in'.quadricentennium)
              + ((&c * years.in'.century) + ((&q4 * years.in'.quadrennium) + &c1))
            per Nat0.Fast.multiplication.commutativity years.in'.quadricentennium &q400,
                Nat0.Fast.multiplication.commutativity years.in'.century &c,
                Nat0.Fast.multiplication.commutativity years.in'.quadrennium &q4.
    }
    leibniz &shape in |- *.
    simpl days.before.year in |- *.
    leibniz
      (&antecedence
        ((&q400 * years.in'.quadricentennium)
            + ((&c * years.in'.century) + ((&q4 * years.in'.quadrennium) + &c1))))
      in |- *.
    match (&unique &q400 years.in'.quadricentennium
            ((&c * years.in'.century) + ((&q4 * years.in'.quadrennium) + &c1))
            &centuries_below)
      with | quadricentennia rest400 end.
    leibniz &quadricentennia, &rest400 in |- *.
    match (&unique &c years.in'.century ((&q4 * years.in'.quadrennium) + &c1) &years_below)
      with | centuries rest100 end.
    leibniz &centuries, &rest100 in |- *.
    match (&unique &q4 years.in'.quadrennium &c1 (&next &c1 3 &qy))
      with | quadrennia rest4 end.
    leibniz &quadrennia, &rest4 in |- *.
    leibniz <- &e400, <- &rc, <- &e4, <- &ry in |- *.
    euclid (days.in'.quadricentennium * &q400) + (days.in'.century * &c)
            + (days.in'.quadrennium * &q4) + (days.in'.year.common * &c1) + &r1
      = (((days.in'.quadricentennium * &q400) + (days.in'.century * &c))
            + (days.in'.quadrennium * &q4)) + ((days.in'.year.common * &c1) + &r1)
          per Nat0.Fast.addition.associativity
                (((days.in'.quadricentennium * &q400) + (days.in'.century * &c))
                    + (days.in'.quadrennium * &q4))
                (days.in'.year.common * &c1) &r1
      = ((days.in'.quadricentennium * &q400) + (days.in'.century * &c))
            + ((days.in'.quadrennium * &q4) + ((days.in'.year.common * &c1) + &r1))
          per Nat0.Fast.addition.associativity
                ((days.in'.quadricentennium * &q400) + (days.in'.century * &c))
                (days.in'.quadrennium * &q4) ((days.in'.year.common * &c1) + &r1)
      = (days.in'.quadricentennium * &q400) + ((days.in'.century * &c)
            + ((days.in'.quadrennium * &q4) + ((days.in'.year.common * &c1) + &r1)))
          per Nat0.Fast.addition.associativity
                (days.in'.quadricentennium * &q400) (days.in'.century * &c)
                ((days.in'.quadrennium * &q4) + ((days.in'.year.common * &c1) + &r1))
      = (&q400 * days.in'.quadricentennium) + ((&c * days.in'.century)
            + ((&q4 * days.in'.quadrennium) + ((&c1 * days.in'.year.common) + &r1)))
          per Nat0.Fast.multiplication.commutativity days.in'.quadricentennium &q400,
              Nat0.Fast.multiplication.commutativity days.in'.century &c,
              Nat0.Fast.multiplication.commutativity days.in'.quadrennium &q4,
              Nat0.Fast.multiplication.commutativity days.in'.year.common &c1.
  }
  ipso facto.
Qed.

End year. (* Date.division.year *)

End division. (* Date.division *)

Module epoch. (* Date.epoch *)

(* 1970-01-01, the day the Unix day counts from. *)
(* Date.epoch.unix *)
(* [Date] *)
Definition unix : Date :=
  Date.introduction 1970 Month.January 1 (months.validity.minimum 1970 Month.January).

End epoch. (* Date.epoch *)

Module between. (* Date.between *)

(* The days from [d1] to [d2], negative when [d2] is the earlier. *)
(* Date.between.days *)
(* [Date -> Date -> Bin.Signed] *)
Definition days := fun (d1 : Date) (d2 : Date) .
  Bin.Signed.sub.nat0.fast (day.number d2) (day.number d1).

End between. (* Date.between *)

Module convert. (* Date.convert *)

Module into. (* Date.convert.into *)

Module unix. (* Date.convert.into.unix *)

(* The days from 1970-01-01 to [d], negative before it. *)
(* Date.convert.into.unix.day *)
(* [Date -> Bin.Signed] *)
Definition day := fun (d : Date) . between.days epoch.unix d.

End unix. (* Date.convert.into.unix *)

End into. (* Date.convert.into *)

Module from. (* Date.convert.from *)

(* The date of day number [n]. It stands below [calendar.validity] and
 * [division.year.boundedness] because its constructor takes their proofs.
 *)
(* Date.convert.from.days *)
(* [Days -> Date] *)
Definition days := fun (n : Days) .
  let y := Nat0.Fast.successor (pi_1 (div.year n)) in
  let days := pi_2 (div.year n) in
  Date.introduction y
    (month.after.days y days)
    (day.after.days y days)
    (calendar.validity y days
    (division.year.boundedness n)).

(* The date that is day [d] of year [y], ISO 8601's ordinal date, [None] when
 * the year has fewer than [d] days. It stands below [calendar.ordinal.validity]
 * because its constructor takes that proof.
 *)
(* Date.convert.from.ordinal *)
(* [Year -> Day -> Option Date] *)
Definition ordinal := fun (y : Year) (d : Day) .
  Assert.guard (Ordered.less_than_or_equal_to Nat.Fast.compare d (days.in'.year y))
    (fun (a : Assert (Ordered.less_than_or_equal_to Nat.Fast.compare d (days.in'.year y))) .
      let days := Nat0.Fast.sub.saturating d 1 in
      Date.introduction y (month.after.days y days) (day.after.days y days)
        (calendar.ordinal.validity y d a)).

Module unix. (* Date.convert.from.unix *)

(* The date of Unix day [u], [None] before 0001-01-01. *)
(* Date.convert.from.unix.day *)
(* [Bin.Signed -> Option Date] *)
Definition day := fun (u : Bin.Signed) .
  Option.map convert.from.days (Bin.Signed.convert.into.nat0.fast (u + day.number epoch.unix)%b).

End unix. (* Date.convert.from.unix *)

End from. (* Date.convert.from *)

End convert. (* Date.convert *)

Module add. (* Date.add *)

(* The date [k] days after [x]. *)
(* Date.add.days *)
(* [Date -> Days -> Date] *)
Definition days := fun (x : Date) (k : Days) . convert.from.days (day.number x + k).

(* The date [k] months after [d], its day held at the length of the month it
 * lands in. The remainder by 12 always has a month, so the [None] case never
 * occurs, by [months.totality].
 *)
(* Date.add.months *)
(* [Date -> Nat0.Fast -> Date] *)
Definition months := fun (d : Date) (k : Nat0.Fast) .
  let n := month.number d + k in
  let y := Nat0.Fast.successor (n /. Month.months.in'.year) in
  let m :=
    match Month.convert.from.nat0.fast (n %. Month.months.in'.year) with
    | Some m => m
    | None   => Month.January
    end in
  Date.introduction y m (Nat.Fast.min (day d) (days.in'.month y m)) (months.validity.clamping y m (day d)).

(* The date [k] years after [d], its day held at the length of its month in
 * the new year, so February 29 becomes February 28 in a common year.
 *)
(* Date.add.years *)
(* [Date -> Nat0.Fast -> Date] *)
Definition years := fun (d : Date) (k : Nat0.Fast) .
  let y := Nat0.Fast.successor (years.before (year d) + k) in
  Date.introduction y (month d) (Nat.Fast.min (day d) (days.in'.month y (month d)))
    (months.validity.clamping y (month d) (day d)).

End add. (* Date.add *)

Module sub. (* Date.sub *)

(* The date [k] days before [x], [None] when it would fall before 0001-01-01. *)
(* Date.sub.days *)
(* [Date -> Days -> Option Date] *)
Definition days := fun (x : Date) (k : Days) .
  match Nat0.Fast.less_than_or_equal_to k (day.number x) with
  | true  => Some (convert.from.days (Nat0.Fast.sub.saturating (day.number x) k))
  | false => None
  end.

End sub. (* Date.sub *)

Module next. (* Date.next *)

(* Date.next.day *)
(* [Date -> Date] *)
Definition day := fun (d : Date) . add.days d 1.

End next. (* Date.next *)

Module previous. (* Date.previous *)

(* Date.previous.day *)
(* [Date -> Option Date] *)
Definition day := fun (d : Date) . sub.days d 1.

End previous. (* Date.previous *)

Module month's. (* Date.month's *)

Module first. (* Date.month's.first *)

(* Date.month's.first.day *)
(* [Date -> Date] *)
Definition day := fun (d : Date) .
  Date.introduction (year d) (month d) 1 (months.validity.minimum (year d) (month d)).

End first. (* Date.month's.first *)

Module last. (* Date.month's.last *)

(* Date.month's.last.day *)
(* [Date -> Date] *)
Definition day := fun (d : Date) .
  Date.introduction (year d) (month d) (days.in'.month (year d) (month d))
    (months.validity.maximum (year d) (month d)).

End last. (* Date.month's.last *)

End month's. (* Date.month's *)

Module year's. (* Date.year's *)

Module first. (* Date.year's.first *)

(* Date.year's.first.day *)
(* [Date -> Date] *)
Definition day := fun (d : Date) .
  Date.introduction (year d) Month.January 1 (months.validity.minimum (year d) Month.January).

End first. (* Date.year's.first *)

Module last. (* Date.year's.last *)

(* Date.year's.last.day *)
(* [Date -> Date] *)
Definition day := fun (d : Date) .
  Date.introduction (year d) Month.December (days.in'.month (year d) Month.December)
    (months.validity.maximum (year d) Month.December).

End last. (* Date.year's.last *)

End year's. (* Date.year's *)

Module ordinal. (* Date.ordinal *)

(* Date.ordinal.decomposition *)
Theorem decomposition
  : forall (d : Date), (day.of'.year d : Nat0.Fast) = days.before.month (year d) (month d) + day d.
Proof.
  intro d.
  simpl day.of'.year in |- *.
  match (days.before.month (year &d) (month &d)) with | | p end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
Qed.

(* Date.ordinal.boundedness *)
Theorem boundedness : forall (d : Date), day.of'.year d <= days.in'.year (year d).
Proof.
  intro d.
  leibniz (ordinal.decomposition &d) in |- *.
  match &d with | introduction y m d a end.
  simpl year, month, day in |- *.
  simpl test.valid in &a.
  let proof t := modus aequans (Assert.specification _), &a.
  let proof b := modus aequans (Ordered.order.reflection &d (days.in'.month &y &m)), &t.
  lemma widened : (d : Nat0.Fast) <= days.in'.month y m.
  {
    match &b with | e | s end.
    - ipso (disjoin (congru Nat0.Fast.Positive, &e), _).
    - match &s with | k e end.
      lemma facto : (d : Nat0.Fast) < days.in'.month y m.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru Nat0.Fast.Positive, &e).
      }
      ipso (disjoin _, &facto).
  }
  lemma shifted
    : days.before.month y m + d <= days.before.month y m + days.in'.month y m.
  {
    match &widened with | e | s end.
    - leibniz &e in |- *.
      ipso (disjoin (refl (days.before.month &y &m + days.in'.month &y &m)), _).
    - lemma strict : days.before.month y m + d < days.before.month y m + days.in'.month y m.
      {
        mutatis mutandis in &s |- *.
        ipso (Nat0.addition.order.strict.monotonicity _ _ _ &s).
      }
      ipso (disjoin _, &strict).
  }
  euclid days.before.month &y &m + d
    <= days.before.month &y &m + days.in'.month &y &m   per &shifted
    <= Nat0.Fast.Positive (days.in'.year &y)            per months.boundedness &y &m.
Qed.

(* The guard of [convert.from.ordinal] holds by [ordinal.boundedness],
 * and the month search finds the date back by [calendar.inversion].
 *)
(* Date.ordinal.section *)
Theorem section : forall (d : Date), convert.from.ordinal (year d) (day.of'.year d) = Some d.
Proof.
  intro d.
  match &d with | introduction y m d a end.
  let X := introduction y m d a in |- *.
  lemma within : Assert (Ordered.less_than_or_equal_to Nat.Fast.compare (day.of'.year X) (days.in'.year y)).
  {
    let proof bounded : (day.of'.year X : Nat0.Fast) <= days.in'.year y := ordinal.boundedness &X.
    let proof checked :=
      modus aequans
        (Ordered.order.reflection
          (Nat0.Fast.Positive (day.of'.year &X)) (Nat0.Fast.Positive (days.in'.year &y))),
        &bounded.
    ipso (modus aequans (Assert.specification _), &checked).
  }
  lemma located
    : calendar y (Nat0.Fast.sub.saturating (day.of'.year X) 1) = (m, d).
  {
    lemma days
      : Nat0.Fast.sub.saturating (day.of'.year X) 1 = days.before.month y m + Nat0.Fast.sub.saturating d 1.
    {
      let proof decomposed
        : (day.of'.year X : Nat0.Fast) = days.before.month y m + d
        := ordinal.decomposition &X.
      leibniz &decomposed in |- *.
      leibniz <- (year.antecedence.restoration &d) in |- *.
      mutatis mutandis in |- *.
      let u := Nat0.Fast.convert.into.nat0 (days.before.month &y &m) in |- *.
      let v := Nat0.Fast.convert.into.nat0 (years.before &d) in |- *.
      euclid (Nat0.sub.saturating (&u + (&v + 1)) 1)%n0
        = (Nat0.sub.saturating ((&u + &v) + 1) 1)%n0
            per Nat0.addition.associativity &u &v (Nat0.Positive Nat.One)
        = (&u + &v)%n0
            per Nat0.subtraction.saturating.inversion.addition (&u + &v)%n0 (Nat0.Positive Nat.One)
        = (&u + Nat0.sub.saturating (&v + 1) 1)%n0
            per Nat0.subtraction.saturating.inversion.addition &v (Nat0.Positive Nat.One).
    }
    leibniz &days in |- *.
    ipso (calendar.inversion &y &m &d &a).
  }
  let proof month_found
    : month.after.days y (Nat0.Fast.sub.saturating (day.of'.year X) 1) = m
    := congru Product.first, &located.
  let proof day_found
    : day.after.days y (Nat0.Fast.sub.saturating (day.of'.year X) 1) = d
    := congru Product.second, &located.
  lemma same
    : Date.introduction y
        (month.after.days y (Nat0.Fast.sub.saturating (day.of'.year X) 1))
        (day.after.days y (Nat0.Fast.sub.saturating (day.of'.year X) 1))
        (calendar.ordinal.validity y (day.of'.year X) within)
      = X.
  {
    lemma equal
      : compare
          (Date.introduction y
            (month.after.days y (Nat0.Fast.sub.saturating (day.of'.year X) 1))
            (day.after.days y (Nat0.Fast.sub.saturating (day.of'.year X) 1))
            (calendar.ordinal.validity y (day.of'.year X) within))
          X
        = Comparison.Equal.
    {
      simpl compare, year, month, day in |- *.
      leibniz &month_found, &day_found in |- *.
      simpl &X in |- *.
      leibniz
        (@Ordered.comparison.reflexivity _ Nat.Fast.compare Nat.Fast.LessThan _ &y),
        (@Ordered.comparison.reflexivity _ Month.compare Month.LessThan _ &m),
        (@Ordered.comparison.reflexivity _ Nat.Fast.compare Nat.Fast.LessThan _ &d)
        in |- *.
      simpl in |- *.
      quod idem est.
    }
    ipso (separation _ _ &equal).
  }
  lemma facto : year X = y.
  {
    simpl &X in |- *.
    simpl year in |- *.
    quod idem est.
  }
  simpl convert.from.ordinal in |- *.
  leibniz &facto in |- *.
  ipso (trans (Assert.guarding.evaluation _ _ &within), (congru Some, &same)).
Qed.

End ordinal. (* Date.ordinal *)

Module validity. (* Date.validity *)

(* The constructor's proof, read as an order between numbers. *)
(* Date.validity.boundedness *)
Theorem boundedness : forall (d : Date), day d <= days.in'.month (year d) (month d).
Proof.
  intro d.
  match &d with | introduction y m d a end.
  simpl year, month, day in |- *.
  simpl test.valid in &a.
  let proof t := modus aequans (Assert.specification _), &a.
  let proof b := modus aequans (Ordered.order.reflection &d (days.in'.month &y &m)), &t.
  match &b with | e | s end.
  - ipso (disjoin (congru Nat0.Fast.Positive, &e), _).
  - match &s with | k e end.
    lemma facto : (d : Nat0.Fast) < days.in'.month y m.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists &k.
      ipso (congru Nat0.Fast.Positive, &e).
    }
    ipso (disjoin _, &facto).
Qed.

End validity. (* Date.validity *)

Module number. (* Date.number *)

(* One more than the day number counts the days before the year and the
 * days of the year up to and including the date.
 *)
(* Date.number.decomposition *)
Theorem decomposition
  : forall (d : Date), day.number d + 1 = days.before.year (year d) + day.of'.year d.
Proof.
  intro d.
  simpl day.number in |- *.
  leibniz (ordinal.decomposition &d) in |- *.
  leibniz
    (Nat0.Fast.addition.associativity
      (days.before.year (year &d) + days.before.month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d) 1) 1)
    in |- *.
  lemma restored : Nat0.Fast.sub.saturating (day d) 1 + 1 = day d.
  {
    ipso (year.antecedence.restoration (day &d)).
  }
  leibniz &restored in |- *.
  leibniz
    (Nat0.Fast.addition.associativity
      (days.before.year (year &d)) (days.before.month (year &d) (month &d)) (day &d))
    in |- *.
  quod idem est.
Qed.

(* The day number lies within its year: from the days before the year up to,
 * not including, the days before the next one.
 *)
(* Date.number.boundedness *)
Theorem boundedness
  : forall (d : Date),
      days.before.year (year d) <= day.number d
      /\ day.number d < days.before.year (year d + 1)%nat_fast.
Proof.
  intro d.
  divide et impera.
  - simpl day.number in |- *.
    leibniz
      (Nat0.Fast.addition.associativity
        (days.before.year (year &d)) (days.before.month (year &d) (month &d))
        (Nat0.Fast.sub.saturating (day &d) 1)),
      (Nat0.Fast.addition.commutativity
        (days.before.year (year &d))
        (days.before.month (year &d) (month &d) + Nat0.Fast.sub.saturating (day &d) 1))
      in |- *.
    mutatis mutandis in |- *.
    ipso (Nat0.addition.right.order.extensivity _ _).
  - leibniz (year.succession (year &d)) in |- *.
    lemma raised : day.number d + 1 <= days.before.year (year d) + days.in'.year (year d).
    {
      leibniz (number.decomposition &d) in |- *.
      let proof bounded := ordinal.boundedness &d.
      mutatis mutandis in &bounded |- *.
      ipso (Nat0.addition.order.monotonicity _ _ _ &bounded).
    }
    lemma step : day.number d < day.number d + 1.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists Nat.Fast.Unity.
      quod idem est.
    }
    ipso (Closure.Reflexive.right.absorption &step &raised).
Qed.

(* An earlier date has the smaller day number: by an earlier year, the
 * earlier date's year ends no later than the later year begins; by an
 * earlier month of the same year, its month ends no later than the later
 * month begins; by an earlier day of the same month, it is a smaller day.
 *)
(* Date.number.monotonicity *)
Theorem monotonicity
  : forall (d1 : Date) (d2 : Date), LessThan d1 d2 -> Nat0.Fast.LessThan (day.number d1) (day.number d2).
Proof.
  intros d1 d2 h.
  simpl LessThan in &h.
  lemma cancelled
    : forall (a : Nat0.Fast) (b : Nat0.Fast), a + 1 < b + 1 -> a < b.
  {
    intros a b g.
    simpl Nat0.Fast.LessThan in &g |- *.
    match &g with | k e end.
    exists &k.
    leibniz
      (Nat0.Fast.addition.associativity &a 1 k),
      (Nat0.Fast.addition.commutativity 1 k),
      <- (Nat0.Fast.addition.associativity &a k 1)
      in &e.
    match (Nat0.Fast.addition.cancellativity (&a + k) 1 &b) with | _ right end.
    ipso (&right &e).
  }
  lemma widened
    : forall (n1 : Nat.Fast) (n2 : Nat.Fast), (n1 < n2)%nat_fast -> (n1 : Nat0.Fast) < n2.
  {
    intros n1 n2 g.
    match &g with | k e end.
    simpl Nat0.Fast.LessThan in |- *.
    exists &k.
    ipso (congru Nat0.Fast.Positive, &e).
  }
  lemma ordered
    : days.before.year (year d1) + day.of'.year d1 < days.before.year (year d2) + day.of'.year d2.
  {
    match &d1 with | introduction y1 m1 d1 a1 end.
    match &d2 with | introduction y2 m2 d2 a2 end.
    simpl compare, year, month, day in &h.
    match (Nat.Fast.compare &y1 &y2) with | | | end |- cy.
    - match (Nat.Fast.comparison.specification &y1 &y2) with | year_order _ end.
      let proof earlier := modus aequans &year_order, &cy.
      match &earlier with | k e end.
      let proof through := ordinal.boundedness (introduction &y1 &m1 &d1 &a1).
      lemma first
        : days.before.year y1 + day.of'.year (introduction y1 m1 d1 a1)
          <= days.before.year y1 + days.in'.year y1.
      {
        match &through with | same | smaller end.
        - leibniz &same in |- *.
          ipso (disjoin (refl (days.before.year &y1 + days.in'.year &y1)), _).
        - lemma strict
            : days.before.year y1 + day.of'.year (introduction y1 m1 d1 a1)
              < days.before.year y1 + days.in'.year y1.
          {
            mutatis mutandis in &smaller |- *.
            ipso (Nat0.addition.order.strict.monotonicity _ _ _ &smaller).
          }
          ipso (disjoin _, &strict).
      }
      lemma second : days.before.year y1 + days.in'.year y1 <= days.before.year y2.
      {
        leibniz <- &e in |- *.
        ipso (year.monotonicity &y1 &k).
      }
      lemma third
        : days.before.year y2 < days.before.year y2 + day.of'.year (introduction y2 m2 d2 a2).
      {
        match (Nat0.Fast.addition.identity (days.before.year &y2)) with | _ plus_zero end.
        lemma positive : 0%nat0_fast < day.of'.year (introduction y2 m2 d2 a2).
        {
          simpl Nat0.Fast.LessThan in |- *.
          exists (day.of'.year (introduction &y2 &m2 &d2 &a2)).
          simpl in |- *.
          quod idem est.
        }
        lemma s
          : days.before.year y2 + 0%nat0_fast
            < days.before.year y2 + day.of'.year (introduction y2 m2 d2 a2).
        {
          mutatis mutandis in &positive |- *.
          ipso (Nat0.addition.order.strict.monotonicity _ _ _ &positive).
        }
        leibniz &plus_zero in &s.
        ipso &s.
      }
      euclid days.before.year &y1 + day.of'.year (introduction &y1 &m1 &d1 &a1)
        <= days.before.year &y1 + days.in'.year &y1                             per &first
        <= days.before.year &y2                                                 per &second
        <  days.before.year &y2 + day.of'.year (introduction &y2 &m2 &d2 &a2)   per &third.
    - match (Nat.Fast.comparison.specification &y1 &y2) with | _ year_equality end.
      let proof ey := modus aequans &year_equality, &cy.
      match &ey with | end.
      lemma inner
        : days.before.month y1 m1 + d1 < days.before.month y1 m2 + d2.
      {
        match (Month.compare &m1 &m2) with | | | end |- cm.
        + lemma valid : (d1 : Nat0.Fast) <= days.in'.month y1 m1.
          {
            ipso (validity.boundedness (introduction &y1 &m1 &d1 &a1)).
          }
          lemma first
            : days.before.month y1 m1 + d1
              <= days.before.month y1 m1 + days.in'.month y1 m1.
          {
            match &valid with | same | smaller end.
            - leibniz &same in |- *.
              ipso (disjoin (refl (days.before.month &y1 &m1 + days.in'.month &y1 &m1)), _).
            - lemma strict
                : days.before.month y1 m1 + d1 < days.before.month y1 m1 + days.in'.month y1 m1.
              {
                mutatis mutandis in &smaller |- *.
                ipso (Nat0.addition.order.strict.monotonicity _ _ _ &smaller).
              }
              ipso (disjoin _, &strict).
          }
          lemma third : days.before.month y1 m2 < days.before.month y1 m2 + d2.
          {
            match (Nat0.Fast.addition.identity (days.before.month &y1 &m2))
              with | _ plus_zero end.
            lemma positive : 0%nat0_fast < d2.
            {
              simpl Nat0.Fast.LessThan in |- *.
              exists &d2.
              simpl in |- *.
              quod idem est.
            }
            lemma s : days.before.month y1 m2 + 0%nat0_fast < days.before.month y1 m2 + d2.
            {
              mutatis mutandis in &positive |- *.
              ipso (Nat0.addition.order.strict.monotonicity _ _ _ &positive).
            }
            leibniz &plus_zero in &s.
            ipso &s.
          }
          euclid days.before.month &y1 &m1 + d1
            <= days.before.month &y1 &m1 + days.in'.month &y1 &m1   per &first
            <= days.before.month &y1 &m2            per months.monotonicity &y1 &m1 &m2 &cm
            <  days.before.month &y1 &m2 + d2                       per &third.
        + match (Month.comparison.specification &m1 &m2) with | _ month_equality end.
          let proof em := modus aequans &month_equality, &cm.
          match &em with | end.
          match (Nat.Fast.comparison.specification &d1 &d2) with | day_order _ end.
          let proof smaller := modus aequans &day_order, &h.
          let proof below := &widened &d1 &d2 &smaller.
          mutatis mutandis in &below |- *.
          ipso (Nat0.addition.order.strict.monotonicity _ _ _ &below).
        + ex &h quodlibet.
      }
      leibniz
        (ordinal.decomposition (introduction &y1 &m1 &d1 &a1)),
        (ordinal.decomposition (introduction &y1 &m2 &d2 &a2))
        in |- *.
      mutatis mutandis in &inner |- *.
      ipso (Nat0.addition.order.strict.monotonicity _ _ _ &inner).
    - ex &h quodlibet.
  }
  leibniz <- (number.decomposition &d1), <- (number.decomposition &d2) in &ordered.
  ipso (&cancelled (day.number &d1) (day.number &d2) &ordered).
Qed.

(* Spec law 9: the order of dates is the order of their day numbers. *)
(* Date.number.comparison *)
Theorem comparison
  : forall (d1 : Date) (d2 : Date),
      compare d1 d2 = Nat0.Fast.compare (day.number d1) (day.number d2).
Proof.
  intros d1 d2.
  match (compare &d1 &d2) with | | | end |- c.
  - let proof smaller := number.monotonicity &d1 &d2 &c.
    match (Nat0.Fast.comparison.specification (day.number &d1) (day.number &d2))
      with | strict _ end.
    ipso (modus aequans &strict, &smaller).
  - match (separation &d1 &d2 &c) with | end.
    ipso (@Ordered.comparison.reflexivity _ Nat0.Fast.compare Nat0.Fast.LessThan _
            (day.number &d1)).
  - lemma reversed : compare d2 d1 = Comparison.Less.
    {
      leibniz (antisymmetry &d2 &d1), &c in |- *.
      simpl in |- *.
      quod idem est.
    }
    let proof smaller := number.monotonicity &d2 &d1 &reversed.
    match (Nat0.Fast.comparison.specification (day.number &d2) (day.number &d1))
      with | strict _ end.
    let proof below := modus aequans &strict, &smaller.
    leibniz
      (Nat0.Fast.comparison.antisymmetry (day.number &d1) (day.number &d2)), &below
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* Spec law 9, as an order. *)
(* Date.number.order *)
Theorem order
  : forall (d1 : Date) (d2 : Date), LessThan d1 d2 <-> Nat0.Fast.LessThan (day.number d1) (day.number d2).
Proof.
  intros d1 d2.
  divide et impera.
  - ipso (number.monotonicity &d1 &d2).
  - intro smaller.
    simpl LessThan in |- *.
    leibniz (number.comparison &d1 &d2) in |- *.
    match (Nat0.Fast.comparison.specification (day.number &d1) (day.number &d2))
      with | strict _ end.
    ipso (modus aequans &strict, &smaller).
Qed.

(* Spec law 10. *)
(* Date.number.injectivity *)
Theorem injectivity
  : forall {d1 : Date} {d2 : Date}, day.number d1 = day.number d2 -> d1 = d2.
Proof.
  intros d1 d2 e.
  lemma same : compare d1 d2 = Comparison.Equal.
  {
    leibniz (number.comparison &d1 &d2), &e in |- *.
    ipso (@Ordered.comparison.reflexivity _ Nat0.Fast.compare Nat0.Fast.LessThan _
            (day.number &d2)).
  }
  ipso (separation &d1 &d2 &same).
Qed.

(* The days before the month and the day give back the days of the year
 * before the date, by [calendar.reconstruction]; with the days before the
 * year they give back [n], by [division.year.reconstruction].
 *)
(* Date.number.retraction *)
Theorem retraction : forall (n : Days), day.number (convert.from.days n) = n.
Proof.
  intro n.
  lemma facto
    : let y := Nat0.Fast.successor (pi_1 (div.year n)) in
      let days := pi_2 (div.year n) in
      (days.before.year y + days.before.month y (month.after.days y days))
        + Nat0.Fast.sub.saturating (day.after.days y days) 1
      = n.
  {
    intros y days.
    leibniz
      (Nat0.Fast.addition.associativity
        (days.before.year &y) (days.before.month &y (month.after.days &y &days))
        (Nat0.Fast.sub.saturating (day.after.days &y &days) 1))
      in |- *.
    leibniz (calendar.reconstruction &y &days (division.year.boundedness &n)) in |- *.
    ipso (division.year.reconstruction &n).
  }
  ipso facto.
Qed.

(* [day.number] is injective, so [retraction] decides it. *)
(* Date.number.section *)
Theorem section : forall (x : Date), convert.from.days (day.number x) = x.
Proof.
  intro x.
  ipso (number.injectivity (number.retraction (day.number &x))).
Qed.

End number. (* Date.number *)

(* The laws of [weekday.of'.day.number], under a noun of their own since
 * [weekday] names the module of that operation.
 *)
Module weekdays. (* Date.weekdays *)

(* The remainder by 7 is one of 0 to 6, pinned from 6 down, and each has its
 * weekday; so the [None] case of [weekday.of'.day.number] never occurs.
 *)
(* Date.weekdays.totality *)
Theorem totality
  : forall (n : Days), ~ (Weekday.convert.from.nat0.fast (n %. Weekday.days.in'.week) = None).
Proof.
  intro n.
  lemma below
    : (n %. Weekday.days.in'.week < Nat0.Fast.Positive Weekday.days.in'.week)%nat0_fast.
  {
    mutatis mutandis in |- *.
    match (Nat0.division.specification
            (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat Weekday.days.in'.week))
    with | _ facto end.
    ipso &facto.
  }
  let r := n %. Weekday.days.in'.week in &below |- *.
  let proof r := &r.
  lemma pin : forall (k : Nat0.Fast), r < k + 1 -> r = k \/ r < k.
  {
    intros k h.
    match (Ordered.order.strict.trichotomy r k) with | smaller | rest end.
    - ipso (disjoin _, &smaller).
    - match &rest with | same | greater end.
      + ipso (disjoin &same, _).
      + mutatis mutandis in &greater, &h.
        let proof after := Nat0.order.succession _ _ &greater.
        let proof loop := Closure.Reflexive.left.absorption &after &h.
        ex (Nat0.order.strict.irreflexivity _ &loop) quodlibet.
  }
  simpl (~ _) in |- *.
  intro e.
  match (&pin 6 &below) with | six | below6 end.
  {
    leibniz &six in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 5 &below6) with | five | below5 end.
  {
    leibniz &five in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 4 &below5) with | four | below4 end.
  {
    leibniz &four in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 3 &below4) with | three | below3 end.
  {
    leibniz &three in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 2 &below3) with | two | below2 end.
  {
    leibniz &two in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 1 &below2) with | one | below1 end.
  {
    leibniz &one in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 0%nat0_fast &below1) with | zero | below0 end.
  {
    leibniz &zero in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match &below0 with | k f end.
  match &r with | | p end.
  {
    simpl in &f.
    ex &f quodlibet.
  }
  simpl in &f.
  ex &f quodlibet.
Qed.

(* The weekday's place counted from 0 is the remainder by 7, since its
 * [None] case never occurs.
 *)
(* Date.weekdays.specification *)
Theorem specification
  : forall (n : Days),
      Weekday.convert.into.nat0.fast (weekday.of'.day.number n) = n %. Weekday.days.in'.week.
Proof.
  intro n.
  simpl weekday.of'.day.number in |- *.
  match (Weekday.convert.from.nat0.fast (&n %. Weekday.days.in'.week)) with | | w end |- e.
  - ex (weekdays.totality &n &e) quodlibet.
  - ipso (modus aequans
            (Weekday.conversion.nat0.fast.specification (&n %. Weekday.days.in'.week) &w), &e).
Qed.

(* The remainder by 7 either steps up by one or wraps from 6 to 0, and the
 * weekday follows it; every remainder from 6 on is refused by computing its
 * comparison with 7.
 *)
(* Date.weekdays.succession *)
Theorem succession
  : forall (n : Days),
      weekday.of'.day.number (n + 1) = Weekday.next (weekday.of'.day.number n).
Proof.
  intro n.
  simpl weekday.of'.day.number in |- *.
  lemma below
    : (n %. Weekday.days.in'.week < Nat0.Fast.Positive Weekday.days.in'.week)%nat0_fast.
  {
    mutatis mutandis in |- *.
    match (Nat0.division.specification
            (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat Weekday.days.in'.week))
    with | _ facto end.
    ipso &facto.
  }
  lemma after
    : ((n %. Weekday.days.in'.week) + 1 <= Nat0.Fast.Positive Weekday.days.in'.week)%nat0_fast.
  {
    mutatis mutandis in &below |- *.
    ipso (Nat0.order.succession _ _ &below).
  }
  match &after with | carry | interior end.
  - lemma wrapped : ((n + 1) %. Weekday.days.in'.week = 0)%nat0_fast.
    {
      mutatis mutandis in &carry |- *.
      match (Nat0.division.succession.carry _ _ &carry) with | _ facto end.
      ipso &facto.
    }
    leibniz &wrapped in |- *.
    lemma last : n %. Weekday.days.in'.week = 6.
    {
      lemma shifted : (n %. Weekday.days.in'.week) + 1 = 6 + 1.
      {
        ipso &carry.
      }
      match (Nat0.Fast.addition.cancellativity (n %. Weekday.days.in'.week) 1 6) with | _ right end.
      ipso (&right &shifted).
    }
    leibniz &last in |- *.
    simpl in |- *.
    quod idem est.
  - lemma stepped
      : ((n + 1) %. Weekday.days.in'.week = (n %. Weekday.days.in'.week) + 1)%nat0_fast.
    {
      mutatis mutandis in &interior |- *.
      match (Nat0.division.succession.interior _ _ &interior) with | _ facto end.
      ipso &facto.
    }
    leibniz &stepped in |- *.
    let r := n %. Weekday.days.in'.week in &interior, &below |- *.
    let proof r := &r.
    match (Nat0.Fast.comparison.specification (&r + 1) Weekday.days.in'.week) with | strict _ end.
    let proof c := modus aequans &strict, &interior.
    lemma pin : forall (k : Nat0.Fast), r < k + 1 -> r = k \/ r < k.
    {
      intros k h.
      match (Ordered.order.strict.trichotomy r k) with | smaller | rest end.
      - ipso (disjoin _, &smaller).
      - match &rest with | same | greater end.
        + ipso (disjoin &same, _).
        + mutatis mutandis in &greater, &h.
          let proof after := Nat0.order.succession _ _ &greater.
          let proof loop := Closure.Reflexive.left.absorption &after &h.
          ex (Nat0.order.strict.irreflexivity _ &loop) quodlibet.
    }
    match (&pin 6 &below) with | six | below6 end.
    {
      leibniz &six in &c.
      simpl Weekday.days.in'.week in &c.
      simpl in &c.
      simpl Nat.Fast.add in &c.
      simpl in &c.
      simpl Nat.Fast.compare in &c.
      simpl in &c.
      ex &c quodlibet.
    }
    match (&pin 5 &below6) with | five | below5 end.
    {
      leibniz &five in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 4 &below5) with | four | below4 end.
    {
      leibniz &four in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 3 &below4) with | three | below3 end.
    {
      leibniz &three in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 2 &below3) with | two | below2 end.
    {
      leibniz &two in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 1 &below2) with | one | below1 end.
    {
      leibniz &one in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 0%nat0_fast &below1) with | zero | below0 end.
    {
      leibniz &zero in |- *.
      simpl in |- *.
      quod idem est.
    }
    match &below0 with | k e end.
    match &r with | | p end.
    {
      simpl in &e.
      ex &e quodlibet.
    }
    simpl in &e.
    ex &e quodlibet.
Qed.

(* Date.weekdays.periodicity *)
Theorem periodicity
  : forall (n : Days),
      weekday.of'.day.number (n + Weekday.days.in'.week) = weekday.of'.day.number n.
Proof.
  intro n.
  lemma whole : Weekday.days.in'.week %. Weekday.days.in'.week = 0%nat0_fast.
  {
    simpl Weekday.days.in'.week, Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  simpl weekday.of'.day.number in |- *.
  lemma invariant
    : (n + Weekday.days.in'.week) %. Weekday.days.in'.week = n %. Weekday.days.in'.week.
  {
    mutatis mutandis in &whole |- *.
    ipso (Nat0.modulo.sum.right.invariance _ _ _ &whole).
  }
  leibniz &invariant in |- *.
  quod idem est.
Qed.

Module quadricentennium. (* Date.weekdays.quadricentennium *)

(* A quadricentennium is 20871 whole weeks. *)
(* Date.weekdays.quadricentennium.periodicity *)
Theorem periodicity
  : forall (n : Days),
      weekday.of'.day.number (n + days.in'.quadricentennium) = weekday.of'.day.number n.
Proof.
  intro n.
  lemma whole : days.in'.quadricentennium %. Weekday.days.in'.week = 0%nat0_fast.
  {
    simpl days.in'.quadricentennium, days.in'.century, days.in'.quadrennium, days.in'.year.leap,
      days.in'.year.common, years.in'.quadrennium, Weekday.days.in'.week, Nat0.Fast.modulo
      in |- *.
    simpl in |- *.
    quod idem est.
  }
  simpl weekday.of'.day.number in |- *.
  lemma invariant
    : (n + days.in'.quadricentennium) %. Weekday.days.in'.week = n %. Weekday.days.in'.week.
  {
    mutatis mutandis in &whole |- *.
    ipso (Nat0.modulo.sum.right.invariance _ _ _ &whole).
  }
  leibniz &invariant in |- *.
  quod idem est.
Qed.

End quadricentennium. (* Date.weekdays.quadricentennium *)

End weekdays. (* Date.weekdays *)

Module first. (* Date.first *)

Module month. (* Date.first.month *)

(* Date.first.month.specification *)
Theorem specification
  : forall (d : Date),
      year (month's.first.day d) = year d
      /\ month (month's.first.day d) = month d
      /\ day (month's.first.day d) = 1.
Proof.
  intro d.
  ipso (conjoin (refl (year &d)), (conjoin (refl (month &d)), (refl 1))).
Qed.

(* Date.first.month.decomposition *)
Theorem decomposition
  : forall (d : Date),
      day.number (month's.first.day d)
      = days.before.year (year d) + days.before.month (year d) (month d).
Proof.
  intro d.
  match (first.month.specification &d) with | year_kept rest end.
  match &rest with | month_kept day_one end.
  simpl day.number in |- *.
  leibniz &year_kept, &month_kept, &day_one in |- *.
  lemma zero : Nat0.Fast.sub.saturating 1 1 = 0%nat0_fast.
  {
    ipso (refl 0%nat0_fast).
  }
  leibniz &zero in |- *.
  match (Nat0.Fast.addition.identity
          (days.before.year (year &d) + days.before.month (year &d) (month &d)))
    with | _ vanishing end.
  ipso &vanishing.
Qed.

(* Date.first.month.order *)
Theorem order : forall (d : Date), day.number (month's.first.day d) <= day.number d.
Proof.
  intro d.
  leibniz (first.month.decomposition &d) in |- *.
  simpl day.number in |- *.
  leibniz
    (Nat0.Fast.addition.commutativity
      (days.before.year (year &d) + days.before.month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d) 1))
    in |- *.
  mutatis mutandis in |- *.
  ipso (Nat0.addition.right.order.extensivity _ _).
Qed.

End month. (* Date.first.month *)

Module year. (* Date.first.year *)

(* Date.first.year.specification *)
Theorem specification
  : forall (d : Date),
      year (year's.first.day d) = year d
      /\ month (year's.first.day d) = Month.January
      /\ day (year's.first.day d) = 1.
Proof.
  intro d.
  ipso (conjoin (refl (year &d)), (conjoin (refl Month.January), (refl 1))).
Qed.

(* Date.first.year.decomposition *)
Theorem decomposition
  : forall (d : Date), day.number (year's.first.day d) = days.before.year (year d).
Proof.
  intro d.
  match (first.year.specification &d) with | year_kept rest end.
  match &rest with | january day_one end.
  simpl day.number in |- *.
  leibniz &year_kept, &january, &day_one in |- *.
  lemma start : days.before.month (year d) Month.January = 0%nat0_fast.
  {
    ipso (refl 0%nat0_fast).
  }
  lemma zero : Nat0.Fast.sub.saturating 1 1 = 0%nat0_fast.
  {
    ipso (refl 0%nat0_fast).
  }
  leibniz &start, &zero in |- *.
  match (Nat0.Fast.addition.identity (days.before.year (year &d))) with | _ vanishing end.
  leibniz &vanishing in |- *.
  ipso &vanishing.
Qed.

(* Date.first.year.order *)
Theorem order : forall (d : Date), day.number (year's.first.day d) <= day.number d.
Proof.
  intro d.
  leibniz (first.year.decomposition &d) in |- *.
  simpl day.number in |- *.
  leibniz
    (Nat0.Fast.addition.associativity
      (days.before.year (year &d)) (days.before.month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d) 1))
    in |- *.
  leibniz
    (Nat0.Fast.addition.commutativity
      (days.before.year (year &d))
      (days.before.month (year &d) (month &d) + Nat0.Fast.sub.saturating (day &d) 1))
    in |- *.
  mutatis mutandis in |- *.
  ipso (Nat0.addition.right.order.extensivity _ _).
Qed.

End year. (* Date.first.year *)

End first. (* Date.first *)

Module last. (* Date.last *)

Module month. (* Date.last.month *)

(* Date.last.month.specification *)
Theorem specification
  : forall (d : Date),
      year (month's.last.day d) = year d
      /\ month (month's.last.day d) = month d
      /\ day (month's.last.day d) = days.in'.month (year d) (month d).
Proof.
  intro d.
  ipso (conjoin (refl (year &d)),
          (conjoin (refl (month &d)), (refl (days.in'.month (year &d) (month &d))))).
Qed.

(* One more than the day number of the month's last day counts the days
 * through the month.
 *)
(* Date.last.month.decomposition *)
Theorem decomposition
  : forall (d : Date),
      day.number (month's.last.day d) + 1
      = days.before.year (year d)
        + (days.before.month (year d) (month d) + days.in'.month (year d) (month d)).
Proof.
  intro d.
  leibniz
    (number.decomposition (month's.last.day &d)),
    (ordinal.decomposition (month's.last.day &d))
    in |- *.
  match (last.month.specification &d) with | year_kept rest end.
  match &rest with | month_kept day_last end.
  leibniz &year_kept, &month_kept, &day_last in |- *.
  quod idem est.
Qed.

(* The day is at most the month's length, so the days through it are at most
 * the days through the month.
 *)
(* Date.last.month.order *)
Theorem order : forall (d : Date), day.number d <= day.number (month's.last.day d).
Proof.
  intro d.
  lemma raised : day.number d + 1 <= day.number (month's.last.day d) + 1.
  {
    leibniz
      (number.decomposition &d),
      (ordinal.decomposition &d),
      (last.month.decomposition &d)
      in |- *.
    let proof bounded := validity.boundedness &d.
    mutatis mutandis in &bounded |- *.
    ipso
      (Nat0.addition.order.monotonicity _ _ _ (Nat0.addition.order.monotonicity _ _ _ &bounded)).
  }
  leibniz
    (Nat0.Fast.addition.commutativity (day.number &d) 1),
    (Nat0.Fast.addition.commutativity (day.number (month's.last.day &d)) 1)
    in &raised.
  mutatis mutandis in &raised |- *.
  ipso (Nat0.addition.order.cancellation _ _ _ &raised).
Qed.

End month. (* Date.last.month *)

Module year. (* Date.last.year *)

(* Date.last.year.specification *)
Theorem specification
  : forall (d : Date),
      year (year's.last.day d) = year d
      /\ month (year's.last.day d) = Month.December
      /\ day (year's.last.day d) = 31.
Proof.
  intro d.
  ipso (conjoin (refl (year &d)), (conjoin (refl Month.December), (refl 31))).
Qed.

(* One more than the day number of the year's last day counts the days
 * through the year.
 *)
(* Date.last.year.decomposition *)
Theorem decomposition
  : forall (d : Date),
      day.number (year's.last.day d) + 1 = days.before.year (year d) + days.in'.year (year d).
Proof.
  intro d.
  leibniz
    (number.decomposition (year's.last.day &d)),
    (ordinal.decomposition (year's.last.day &d))
    in |- *.
  match (last.year.specification &d) with | year_kept rest end.
  match &rest with | december day_last end.
  leibniz &year_kept, &december, &day_last in |- *.
  leibniz (months.completion (year &d)) in |- *.
  quod idem est.
Qed.

(* The day's place in its year is at most the year's length. *)
(* Date.last.year.order *)
Theorem order : forall (d : Date), day.number d <= day.number (year's.last.day d).
Proof.
  intro d.
  lemma raised : day.number d + 1 <= day.number (year's.last.day d) + 1.
  {
    leibniz (number.decomposition &d), (last.year.decomposition &d) in |- *.
    let proof bounded := ordinal.boundedness &d.
    mutatis mutandis in &bounded |- *.
    ipso (Nat0.addition.order.monotonicity _ _ _ &bounded).
  }
  leibniz
    (Nat0.Fast.addition.commutativity (day.number &d) 1),
    (Nat0.Fast.addition.commutativity (day.number (year's.last.day &d)) 1)
    in &raised.
  mutatis mutandis in &raised |- *.
  ipso (Nat0.addition.order.cancellation _ _ _ &raised).
Qed.

End year. (* Date.last.year *)

End last. (* Date.last *)

Module addition. (* Date.addition *)

Module days. (* Date.addition.days *)

(* Date.addition.days.specification *)
Theorem specification
  : forall (x : Date) (k : Days), day.number (add.days x k) = day.number x + k.
Proof.
  intros x k.
  simpl add.days in |- *.
  ipso (number.retraction (day.number &x + &k)).
Qed.

(* Date.addition.days.identity *)
Theorem identity : forall (x : Date), add.days x 0%nat0_fast = x.
Proof.
  intro x.
  lemma facto : day.number (add.days x 0%nat0_fast) = day.number x.
  {
    match (Nat0.Fast.addition.identity (day.number &x)) with | _ zero end.
    leibniz (addition.days.specification &x 0%nat0_fast), &zero in |- *.
    quod idem est.
  }
  ipso (number.injectivity &facto).
Qed.

(* Date.addition.days.associativity *)
Theorem associativity
  : forall (x : Date) (k : Days) (l : Days), add.days (add.days x k) l = add.days x (k + l).
Proof.
  intros x k l.
  lemma facto : day.number (add.days (add.days x k) l) = day.number (add.days x (k + l)).
  {
    leibniz
      (addition.days.specification (add.days &x &k) &l),
      (addition.days.specification &x &k),
      (addition.days.specification &x (&k + &l))
      in |- *.
    ipso (Nat0.Fast.addition.associativity (day.number &x) &k &l).
  }
  ipso (number.injectivity &facto).
Qed.

End days. (* Date.addition.days *)

Module months. (* Date.addition.months *)

(* The new year and month are the quotient and the remainder by 12 of the
 * month number, which [Nat0.division.specification] puts back together.
 *)
(* Date.addition.months.specification *)
Theorem specification
  : forall (d : Date) (k : Nat0.Fast),
      month.number (add.months d k) = month.number d + k
      /\ day (add.months d k)
        = Nat.Fast.min (day d) (days.in'.month (year (add.months d k)) (month (add.months d k))).
Proof.
  intros d k.
  lemma facto
    : let n := month.number d + k in
      let y := Nat0.Fast.successor (n /. Month.months.in'.year) in
      let m :=
        match Month.convert.from.nat0.fast (n %. Month.months.in'.year) with
        | Some m => m
        | None   => Month.January
        end in
      years.before y * Month.months.in'.year + Month.convert.into.nat0.fast m = n.
  {
    intros n y m.
    lemma restored : years.before y = n /. Month.months.in'.year.
    {
      simpl years.before, &y in |- *.
      mutatis mutandis in |- *.
      leibniz
        (Nat0.successor.specification
          (Nat0.divide
            (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat Month.months.in'.year)))
        in |- *.
      ipso (Nat0.subtraction.saturating.inversion.addition _ _).
    }
    lemma placed : Month.convert.into.nat0.fast m = n %. Month.months.in'.year.
    {
      simpl &m in |- *.
      match (Month.convert.from.nat0.fast (&n %. Month.months.in'.year)) with | | found end |- e.
      - ex (months.totality &n &e) quodlibet.
      - ipso (modus aequans
                (Month.conversion.nat0.fast.specification (&n %. Month.months.in'.year) &found), &e).
    }
    leibniz &restored, &placed in |- *.
    mutatis mutandis in |- *.
    match (Nat0.division.specification
            (Nat0.Fast.convert.into.nat0 &n) (Nat.Fast.convert.into.nat Month.months.in'.year))
    with | facto _ end.
    ipso &facto.
  }
  ipso (conjoin &facto, (refl (day (add.months &d &k)))).
Qed.

(* Date.addition.months.preservation *)
Theorem preservation
  : forall (d : Date) (k : Nat0.Fast),
      (day d <= days.in'.month (year (add.months d k)) (month (add.months d k)))%nat_fast
      -> day (add.months d k) = day d.
Proof.
  intros d k h.
  lemma below
    : Closure.Reflexive Nat.Fast.LessThan
        (day d) (days.in'.month (year (add.months d k)) (month (add.months d k))).
  {
    ipso &h.
  }
  lemma facto
    : Nat.Fast.min (day d) (days.in'.month (year (add.months d k)) (month (add.months d k))) = day d.
  {
    ipso (modus aequans
            (Ordered.minimum.specification
              (day &d) (days.in'.month (year (add.months &d &k)) (month (add.months &d &k)))),
            &below).
  }
  ipso facto.
Qed.

(* The month number of [d] divides by 12 into the years before it and its
 * month's place, below 12, so every part comes back.
 *)
(* Date.addition.months.identity *)
Theorem identity : forall (d : Date), add.months d 0%nat0_fast = d.
Proof.
  intro d.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  lemma bounded : Month.convert.into.nat0.fast m < Month.months.in'.year.
  {
    lemma facto : Nat0.Fast.compare (Month.convert.into.nat0.fast m) Month.months.in'.year = Comparison.Less.
    {
      simpl Month.months.in'.year, Nat0.Fast.compare, Nat.Fast.compare in |- *.
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
    }
    match (Nat0.Fast.comparison.specification (Month.convert.into.nat0.fast &m) Month.months.in'.year)
      with | strict _ end.
    ipso (modus aequans &strict, &facto).
  }
  lemma unique
    : forall (q : Nat0.Fast) (d : Nat.Fast) (r : Nat0.Fast),
        (r < Nat0.Fast.Positive d)%nat0_fast
        -> ((((q * d) + r) /. d = q)%nat0_fast) /\ ((((q * d) + r) %. d = r)%nat0_fast).
  {
    intros q d r h.
    mutatis mutandis in &h.
    match (Nat0.division.uniqueness _ _ (Nat0.Fast.convert.into.nat0 &q) _ (conjoin (refl _), &h))
    with | quotient remainder end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &quotient.
    - mutatis mutandis in |- *.
      ipso &remainder.
  }
  match (&unique (years.before &y) Month.months.in'.year (Month.convert.into.nat0.fast &m) &bounded)
    with | quotient remainder end.
  match (Nat0.Fast.addition.identity (years.before &y * Month.months.in'.year + Month.convert.into.nat0.fast &m))
    with | _ vanishing end.
  lemma same_year : year (add.months X 0%nat0_fast) = year X.
  {
    lemma facto
      : Nat0.Fast.successor
          ((years.before y * Month.months.in'.year + Month.convert.into.nat0.fast m + 0%nat0_fast) /. Month.months.in'.year)
        = y.
    {
      leibniz &vanishing, &quotient in |- *.
      ipso (year.antecedence.section &y).
    }
    ipso facto.
  }
  lemma same_month : month (add.months X 0%nat0_fast) = month X.
  {
    lemma facto
      : match
          Month.convert.from.nat0.fast
            ((years.before y * Month.months.in'.year + Month.convert.into.nat0.fast m + 0%nat0_fast) %. Month.months.in'.year)
        with
        | Some m' => m'
        | None    => Month.January
        end
        = m.
    {
      leibniz &vanishing, &remainder, (Month.conversion.nat0.fast.retraction &m) in |- *.
      ipso (refl &m).
    }
    ipso facto.
  }
  lemma same_day : day (add.months X 0%nat0_fast) = day X.
  {
    lemma below : Closure.Reflexive Nat.Fast.LessThan n (days.in'.month y m).
    {
      ipso (modus aequans (Ordered.order.reflection &n (days.in'.month &y &m)),
              (modus aequans (Assert.specification _), &a)).
    }
    lemma facto
      : Nat.Fast.min n (days.in'.month (year (add.months X 0%nat0_fast)) (month (add.months X 0%nat0_fast))) = n.
    {
      leibniz &same_year, &same_month in |- *.
      ipso (modus aequans (Ordered.minimum.specification &n (days.in'.month &y &m)), &below).
    }
    ipso facto.
  }
  ipso (extensionality (add.months &X 0%nat0_fast) &X &same_year &same_month &same_day).
Qed.

End months. (* Date.addition.months *)

Module years. (* Date.addition.years *)

(* Date.addition.years.specification *)
Theorem specification
  : forall (d : Date) (k : Nat0.Fast),
      (year (add.years d k) : Nat0.Fast) = year d + k
      /\ month (add.years d k) = month d
      /\ day (add.years d k) = Nat.Fast.min (day d) (days.in'.month (year (add.years d k)) (month d)).
Proof.
  intros d k.
  lemma facto : (Nat0.Fast.successor (years.before (year d) + k) : Nat0.Fast) = year d + k.
  {
    lemma specification
      : (Nat0.Fast.Positive (Nat0.Fast.successor (years.before (year d) + k))
          = (years.before (year d) + k) + 1)%nat0_fast.
    {
      mutatis mutandis in |- *.
      ipso (Nat0.successor.specification _).
    }
    leibniz &specification in |- *.
    leibniz
      (Nat0.Fast.addition.associativity (years.before (year &d)) &k 1),
      (Nat0.Fast.addition.commutativity &k 1),
      <- (Nat0.Fast.addition.associativity (years.before (year &d)) 1 &k)
      in |- *.
    leibniz (year.antecedence.restoration (year &d)) in |- *.
    quod idem est.
  }
  ipso (conjoin &facto, (conjoin (refl (month &d)), (refl (day (add.years &d &k))))).
Qed.

(* Date.addition.years.preservation *)
Theorem preservation
  : forall (d : Date) (k : Nat0.Fast),
      (day d <= days.in'.month (year (add.years d k)) (month d))%nat_fast
      -> day (add.years d k) = day d.
Proof.
  intros d k h.
  lemma below
    : Closure.Reflexive Nat.Fast.LessThan (day d) (days.in'.month (year (add.years d k)) (month d)).
  {
    ipso &h.
  }
  lemma facto : Nat.Fast.min (day d) (days.in'.month (year (add.years d k)) (month d)) = day d.
  {
    ipso (modus aequans
            (Ordered.minimum.specification
              (day &d) (days.in'.month (year (add.years &d &k)) (month &d))),
            &below).
  }
  ipso facto.
Qed.

(* Date.addition.years.identity *)
Theorem identity : forall (d : Date), add.years d 0%nat0_fast = d.
Proof.
  intro d.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  match (Nat0.Fast.addition.identity (years.before &y)) with | _ vanishing end.
  lemma same_year : year (add.years X 0%nat0_fast) = year X.
  {
    lemma facto : Nat0.Fast.successor (years.before y + 0%nat0_fast) = y.
    {
      leibniz &vanishing in |- *.
      ipso (year.antecedence.section &y).
    }
    ipso facto.
  }
  lemma same_month : month (add.years X 0%nat0_fast) = month X.
  {
    ipso (refl &m).
  }
  lemma same_day : day (add.years X 0%nat0_fast) = day X.
  {
    lemma below : Closure.Reflexive Nat.Fast.LessThan n (days.in'.month y m).
    {
      ipso (modus aequans (Ordered.order.reflection &n (days.in'.month &y &m)),
              (modus aequans (Assert.specification _), &a)).
    }
    lemma facto : Nat.Fast.min n (days.in'.month (year (add.years X 0%nat0_fast)) m) = n.
    {
      leibniz &same_year in |- *.
      ipso (modus aequans (Ordered.minimum.specification &n (days.in'.month &y &m)), &below).
    }
    ipso facto.
  }
  ipso (extensionality (add.years &X 0%nat0_fast) &X &same_year &same_month &same_day).
Qed.

(* [k] years are [k * 12] months: the month number plus [k * 12] divides by 12
 * into the years before plus [k], with the month's place left over.
 *)
(* Date.addition.years.reduction *)
Theorem reduction
  : forall (d : Date) (k : Nat0.Fast), add.years d k = add.months d (k * Month.months.in'.year).
Proof.
  intros d k.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  lemma bounded : Month.convert.into.nat0.fast m < Month.months.in'.year.
  {
    lemma facto : Nat0.Fast.compare (Month.convert.into.nat0.fast m) Month.months.in'.year = Comparison.Less.
    {
      simpl Month.months.in'.year, Nat0.Fast.compare, Nat.Fast.compare in |- *.
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
    }
    match (Nat0.Fast.comparison.specification (Month.convert.into.nat0.fast &m) Month.months.in'.year)
      with | strict _ end.
    ipso (modus aequans &strict, &facto).
  }
  lemma balanced
    : (years.before y + k) * Month.months.in'.year + Month.convert.into.nat0.fast m
      = years.before y * Month.months.in'.year + Month.convert.into.nat0.fast m + k * Month.months.in'.year.
  {
    match (Nat0.Fast.multiplication.distributivity.over.addition
            Month.months.in'.year (years.before &y) &k)
      with | _ distributed end.
    leibniz &distributed in |- *.
    euclid years.before &y * Month.months.in'.year + &k * Month.months.in'.year
            + Month.convert.into.nat0.fast &m
      = years.before &y * Month.months.in'.year
            + (&k * Month.months.in'.year + Month.convert.into.nat0.fast &m)
          per Nat0.Fast.addition.associativity
                (years.before &y * Month.months.in'.year) (&k * Month.months.in'.year)
                (Month.convert.into.nat0.fast &m)
      = years.before &y * Month.months.in'.year
            + (Month.convert.into.nat0.fast &m + &k * Month.months.in'.year)
          per Nat0.Fast.addition.commutativity
                (&k * Month.months.in'.year) (Month.convert.into.nat0.fast &m)
      = years.before &y * Month.months.in'.year + Month.convert.into.nat0.fast &m
            + &k * Month.months.in'.year
          per Nat0.Fast.addition.associativity
                (years.before &y * Month.months.in'.year) (Month.convert.into.nat0.fast &m)
                (&k * Month.months.in'.year).
  }
  lemma unique
    : forall (q : Nat0.Fast) (w : Nat.Fast) (r : Nat0.Fast) (t : Nat0.Fast),
        ((q * w) + r = t)%nat0_fast -> (r < Nat0.Fast.Positive w)%nat0_fast
        -> ((t /. w = q)%nat0_fast) /\ ((t %. w = r)%nat0_fast).
  {
    intros q w r t sum bound.
    mutatis mutandis in &sum, &bound.
    match (Nat0.division.uniqueness _ _ _ _ (conjoin &sum, &bound)) with | quotient remainder end.
    divide et impera.
    - mutatis mutandis in |- *.
      ipso &quotient.
    - mutatis mutandis in |- *.
      ipso &remainder.
  }
  match (&unique (years.before &y + &k) Month.months.in'.year (Month.convert.into.nat0.fast &m) _
          &balanced &bounded)
    with | quotient remainder end.
  lemma same_year : year (add.years X k) = year (add.months X (k * Month.months.in'.year)).
  {
    lemma facto
      : Nat0.Fast.successor (years.before y + k)
        = Nat0.Fast.successor
            ((years.before y * Month.months.in'.year + Month.convert.into.nat0.fast m + k * Month.months.in'.year)
              /. Month.months.in'.year).
    {
      leibniz &quotient in |- *.
      quod idem est.
    }
    ipso facto.
  }
  lemma same_month : month (add.years X k) = month (add.months X (k * Month.months.in'.year)).
  {
    lemma facto
      : m
        = match
            Month.convert.from.nat0.fast
              ((years.before y * Month.months.in'.year + Month.convert.into.nat0.fast m + k * Month.months.in'.year)
                %. Month.months.in'.year)
          with
          | Some m' => m'
          | None    => Month.January
          end.
    {
      leibniz &remainder, (Month.conversion.nat0.fast.retraction &m) in |- *.
      ipso (refl &m).
    }
    ipso facto.
  }
  lemma same_day : day (add.years X k) = day (add.months X (k * Month.months.in'.year)).
  {
    lemma facto
      : Nat.Fast.min n (days.in'.month (year (add.years X k)) (month (add.years X k)))
        = Nat.Fast.min n
            (days.in'.month
              (year (add.months X (k * Month.months.in'.year)))
              (month (add.months X (k * Month.months.in'.year)))).
    {
      leibniz <- &same_year, <- &same_month in |- *.
      quod idem est.
    }
    ipso facto.
  }
  ipso (extensionality (add.years &X &k) (add.months &X (&k * Month.months.in'.year))
          &same_year &same_month &same_day).
Qed.

End years. (* Date.addition.years *)

End addition. (* Date.addition *)

Module subtraction. (* Date.subtraction *)

Module inversion. (* Date.subtraction.inversion *)

(* Date.subtraction.inversion.addition *)
Theorem addition : forall (x : Date) (k : Days), sub.days (add.days x k) k = Some x.
Proof.
  intros x k.
  simpl sub.days in |- *.
  leibniz (addition.days.specification &x &k) in |- *.
  lemma below : Nat0.Fast.less_than_or_equal_to k (day.number x + k) = true.
  {
    lemma within : k <= day.number x + k.
    {
      mutatis mutandis in |- *.
      ipso (Nat0.addition.right.order.extensivity _ _).
    }
    ipso (modus aequans (Ordered.order.reflection &k (day.number &x + &k)), &within).
  }
  leibniz &below in |- *.
  lemma facto : Some (convert.from.days (Nat0.Fast.sub.saturating (day.number x + k) k)) = Some x.
  {
    lemma inverted : Nat0.Fast.sub.saturating (day.number x + k) k = day.number x.
    {
      mutatis mutandis in |- *.
      ipso (Nat0.subtraction.saturating.inversion.addition _ _).
    }
    leibniz &inverted, (number.section &x) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End inversion. (* Date.subtraction.inversion *)

(* [sub.days] takes the saturating difference only when [k] is at most
 * the day number, where adding [k] back restores it.
 *)
(* Date.subtraction.specification *)
Theorem specification
  : forall (x : Date) (k : Days) (y : Date), sub.days x k = Some y <-> add.days y k = x.
Proof.
  intros x k y.
  divide et impera.
  -
    simpl sub.days in |- *.
    match (Nat0.Fast.less_than_or_equal_to &k (day.number &x)) with | | end |- c.
    +
      intro e.
      let proof same := Option.some.injectivity &e.
      leibniz <- &same in |- *.
      lemma below : k <= day.number x.
      {
        ipso (modus aequans (Ordered.order.reflection &k (day.number &x)), &c).
      }
      lemma facto
        : day.number (add.days (convert.from.days (Nat0.Fast.sub.saturating (day.number x) k)) k)
          = day.number x.
      {
        leibniz
          (addition.days.specification (convert.from.days (Nat0.Fast.sub.saturating (day.number &x) &k)) &k),
          (number.retraction (Nat0.Fast.sub.saturating (day.number &x) &k)),
          (Nat0.Fast.addition.commutativity (Nat0.Fast.sub.saturating (day.number &x) &k) &k)
          in |- *.
        mutatis mutandis in &below |- *.
        ipso (Nat0.subtraction.saturating.specification &below).
      }
      ipso (number.injectivity &facto).
    +
      intro e.
      ex &e quodlibet.
  -
    intro e.
    leibniz <- &e in |- *.
    ipso (subtraction.inversion.addition &y &k).
Qed.

(* Date.subtraction.failure *)
Theorem failure : forall (x : Date) (k : Days), sub.days x k = None <-> day.number x < k.
Proof.
  intros x k.
  simpl sub.days in |- *.
  match (Nat0.Fast.less_than_or_equal_to &k (day.number &x)) with | | end |- c.
  -
    lemma below : k <= day.number x.
    {
      ipso (modus aequans (Ordered.order.reflection &k (day.number &x)), &c).
    }
    divide et impera.
    +
      intro e.
      ex &e quodlibet.
    +
      intro h.
      match &below with | same | smaller end.
      *
        leibniz &same in &h.
        mutatis mutandis in &h.
        ex (Nat0.order.strict.irreflexivity _ &h) quodlibet.
      *
        let proof loop := Nat0.Fast.order.strict.transitivity &smaller &h.
        mutatis mutandis in &loop.
        ex (Nat0.order.strict.irreflexivity _ &loop) quodlibet.
  -
    divide et impera.
    +
      intro e.
      match (Ordered.order.strict.trichotomy (day.number &x) &k) with | smaller | rest end.
      *
        ipso &smaller.
      *
        lemma reached : k <= day.number x.
        {
          match &rest with | same | greater end.
          - ipso (disjoin (symm &same), _).
          - ipso (disjoin _, &greater).
        }
        let proof t := modus aequans (Ordered.order.reflection &k (day.number &x)), &reached.
        leibniz &c in &t.
        ex &t quodlibet.
    +
      intro h.
      ipso (refl (@None Date)).
Qed.

End subtraction. (* Date.subtraction *)

Module succession. (* Date.succession *)

(* Date.succession.specification *)
Theorem specification : forall (x : Date), day.number (next.day x) = day.number x + 1.
Proof.
  intro x.
  simpl next.day in |- *.
  ipso (addition.days.specification &x 1).
Qed.

(* Date.succession.inversion *)
Theorem inversion : forall (x : Date) (y : Date), previous.day x = Some y <-> next.day y = x.
Proof.
  intros x y.
  simpl previous.day, next.day in |- *.
  ipso (subtraction.specification &x 1 &y).
Qed.

(* Only day number 0 has no day before it, and that is the first day of
 * year 1.
 *)
(* Date.succession.origin *)
Theorem origin
  : forall (d : Date), previous.day d = None <-> (year d = 1 /\ d = year's.first.day d).
Proof.
  intro d.
  simpl previous.day in |- *.
  divide et impera.
  -
    intro e.
    let proof below := modus aequans (subtraction.failure &d 1), &e.
    lemma zero : day.number d = 0%nat0_fast.
    {
      mutatis mutandis in &below |- *.
      lemma within : (Nat0.Fast.convert.into.nat0 (day.number d) <= 0)%n0.
      {
        ipso (modus aequans (Nat0.order.discreteness _ 0%n0), &below).
      }
      ipso (@Closure.Reflexive.antisymmetry _ Nat0.LessThan _ _ _ &within (Nat0.order.bottom _)).
    }
    lemma start : d = convert.from.days 0%nat0_fast.
    {
      leibniz <- &zero in |- *.
      symm in |- *.
      ipso (number.section &d).
    }
    leibniz &start in |- *.
    divide et impera.
    +
      ipso (refl 1).
    +
      lemma same
        : day.number (convert.from.days 0%nat0_fast)
          = day.number (year's.first.day (convert.from.days 0%nat0_fast)).
      {
        leibniz
          (number.retraction 0%nat0_fast),
          (first.year.decomposition (convert.from.days 0%nat0_fast))
          in |- *.
        ipso (refl 0%nat0_fast).
      }
      ipso (number.injectivity &same).
  -
    intro h.
    match &h with | one same end.
    lemma below : day.number d < 1.
    {
      leibniz &same in |- *.
      leibniz (first.year.decomposition &d), &one in |- *.
      simpl Nat0.Fast.LessThan in |- *.
      exists Nat.Fast.Unity.
      ipso (refl (Nat0.Fast.Positive Nat.Fast.Unity)).
    }
    ipso (modus aequans (subtraction.failure &d 1), &below).
Qed.

End succession. (* Date.succession *)

Module difference. (* Date.difference *)

(* The days from [x] to [k] days later balance as [k] against none. *)
(* Date.difference.specification *)
Theorem specification
  : forall (x : Date) (k : Days), between.days x (add.days x k) = Bin.Signed.convert.from.nat0.fast k.
Proof.
  intros x k.
  simpl between.days in |- *.
  leibniz (addition.days.specification &x &k) in |- *.
  lemma balanced : (day.number x + k) + 0%nat0_fast = k + day.number x.
  {
    match (Nat0.Fast.addition.identity (day.number &x + &k)) with | _ zero end.
    leibniz &zero, (Nat0.Fast.addition.commutativity (day.number &x) &k) in |- *.
    quod idem est.
  }
  mutatis mutandis in &balanced |- *.
  leibniz (Integer.difference.nat0.invariance &balanced) in |- *.
  ipso (Integer.difference.nat0.right.identity _).
Qed.

End difference. (* Date.difference *)

Module unix. (* Date.unix *)

(* Date.unix.addition *)
Theorem addition
  : forall (d : Date) (k : Days), convert.into.unix.day (add.days d k) = (convert.into.unix.day d + k)%b.
Proof.
  intros d k.
  simpl convert.into.unix.day, between.days in |- *.
  leibniz (addition.days.specification &d &k) in |- *.
  mutatis mutandis in |- *.
  leibniz <- (Integer.difference.nat0.right.identity (Nat0.Fast.convert.into.nat0 &k)) in |- *.
  leibniz
    (Integer.difference.nat0.additivity
      (Nat0.Fast.convert.into.nat0 (day.number &d))
      (Nat0.Fast.convert.into.nat0 (day.number epoch.unix))
      (Nat0.Fast.convert.into.nat0 &k) Nat0.Zero)
    in |- *.
  leibniz (Nat0.addition.right.identity (Nat0.Fast.convert.into.nat0 (day.number epoch.unix)))
    in |- *.
  quod idem est.
Qed.

(* Adding the epoch's day number back to the Unix day gives the day number,
 * which [Bin.Signed.convert.into.nat0.fast] keeps.
 *)
(* Date.unix.section *)
Theorem section : forall (d : Date), convert.from.unix.day (convert.into.unix.day d) = Some d.
Proof.
  intro d.
  lemma shifted : (convert.into.unix.day d + day.number epoch.unix)%b = day.number d.
  {
    simpl convert.into.unix.day, between.days in |- *.
    mutatis mutandis in |- *.
    let e := Nat0.Fast.convert.into.nat0 (day.number epoch.unix) in |- *.
    let n := Nat0.Fast.convert.into.nat0 (day.number &d) in |- *.
    leibniz <- (Integer.difference.nat0.right.identity &e) in |- *.
    leibniz (Integer.difference.nat0.additivity &n &e &e Nat0.Zero) in |- *.
    leibniz (Nat0.addition.right.identity &e) in |- *.
    let proof balanced := Nat0.addition.right.identity (&n + &e)%n0.
    leibniz (Integer.difference.nat0.invariance &balanced) in |- *.
    ipso (Integer.difference.nat0.right.identity &n).
  }
  simpl convert.from.unix.day in |- *.
  leibniz &shifted, (Bin.Signed.narrowing.nat0.fast.retraction (day.number &d)) in |- *.
  lemma facto : Some (convert.from.days (day.number d)) = Some d.
  {
    leibniz (number.section &d) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* A Unix day with a date gives back the day number of that date, and the
 * epoch's day number added and taken away again cancels.
 *)
(* Date.unix.specification *)
Theorem specification
  : forall (u : Bin.Signed) (d : Date), convert.from.unix.day u = Some d <-> convert.into.unix.day d = u.
Proof.
  intros u d.
  divide et impera.
  -
    simpl convert.from.unix.day in |- *.
    match (Bin.Signed.convert.into.nat0.fast (&u + day.number epoch.unix)%b) with | | n end |- e.
    +
      intro h.
      simpl in &h.
      ex &h quodlibet.
    +
      intro h.
      let proof same := Option.some.injectivity &h.
      leibniz <- &same in |- *.
      lemma facto
        : convert.into.unix.day (convert.from.days n) = (n + (- day.number epoch.unix))%b.
      {
        simpl convert.into.unix.day, between.days in |- *.
        leibniz (number.retraction &n) in |- *.
        mutatis mutandis in |- *.
        let e := Nat0.Fast.convert.into.nat0 (day.number epoch.unix) in |- *.
        let m := Nat0.Fast.convert.into.nat0 &n in |- *.
        leibniz
          <- (Integer.difference.nat0.right.identity &m),
          <- (Integer.difference.nat0.left.negation &e)
          in |- *.
        leibniz (Integer.difference.nat0.additivity &m Nat0.Zero Nat0.Zero &e) in |- *.
        let proof right_zero := Nat0.addition.right.identity &m.
        leibniz &right_zero, (Nat0.addition.left.identity &e) in |- *.
        quod idem est.
      }
      leibniz &facto in |- *.
      modus aequans
        (Bin.Signed.narrowing.nat0.fast.specification (&u + day.number epoch.unix)%b &n), &e
        |- g.
      leibniz <- &g in |- *.
      mutatis mutandis in |- *.
      ipso (Integer.subtraction.inversion.addition _ _).
  -
    intro e.
    leibniz <- &e in |- *.
    ipso (unix.section &d).
Qed.

End unix. (* Date.unix *)

Module order. (* Date.order *)

Module strict. (* Date.order.strict *)

(* Date.order.strict.transitivity *)
Theorem transitivity
  : forall {x1 : Date} {x2 : Date} {x3 : Date},
      (x1 < x2)%date -> (x2 < x3)%date -> (x1 < x3)%date.
Proof.
  intros x1 x2 x3 h1 h2.
  let proof n1 := modus aequans (number.order &x1 &x2), &h1.
  let proof n2 := modus aequans (number.order &x2 &x3), &h2.
  ipso (modus aequans (number.order &x1 &x3), (Nat0.Fast.order.strict.transitivity &n1 &n2)).
Qed.

End strict. (* Date.order.strict *)

End order. (* Date.order *)

Module comparison. (* Date.comparison *)

(* Date.comparison.specification *)
Theorem specification
  : forall (x1 : Date) (x2 : Date),
      (compare x1 x2 = Comparison.Less <-> (x1 < x2)%date)
      /\ (compare x1 x2 = Comparison.Equal <-> x1 = x2).
Proof.
  intros x1 x2.
  divide et impera.
  - simpl LessThan in |- *.
    divide et impera.
    + intro c.
      ipso &c.
    + intro c.
      ipso &c.
  - divide et impera.
    + ipso (separation &x1 &x2).
    + intro e.
      leibniz &e, (number.comparison &x2 &x2) in |- *.
      ipso (@Ordered.comparison.reflexivity _ Nat0.Fast.compare Nat0.Fast.LessThan _
              (day.number &x2)).
Qed.

End comparison. (* Date.comparison *)

Instance Date_ordered
  : Ordered compare LessThan :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := antisymmetry |}.

End Date. (* Date *)

Abbreviation Date := Date.T.

Export (notations) Date.

Existing Instance Date.Date_ordered.
