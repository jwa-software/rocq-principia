(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Calendar.Month.
From Principia Require Import Coding.Calendar.Weekday.
From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

(* A date of the proleptic Gregorian calendar: the Gregorian leap rule holds
 * for every year, the years count from 1, and day 0 is 0001-01-01.
 *)
Module Date. (* Date *)

(* Numbers are written in decimal: a bare literal is a [Nat.Fast], and a
 * [Nat0.Fast] literal carries its key ([0%nat0_fast], [1%nat0_fast_decimal]).
 *)
#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_nat_fast_decimal_scope.

#[export]
Abbreviation Year := \Nat.Fast (only parsing).
#[export]
Abbreviation Day := \Nat.Fast (only parsing).
#[export]
Abbreviation Days := \Nat0.Fast (only parsing).

(* The constructor takes only a day that its month has, so the checks it
 * asserts come first, with the lengths they read.
 *)

Module year's1. (* Date.year's *)

(* The lengths of the periods the leap rule repeats over. Each period's leap
 * year is its last year, so a period that is not complete has no leap day.
 * None is zero, so each is a [Nat.Fast] and can divide.
 *)
Module days. (* Date.year's.days *)

(* Date.year's.days.common *)
(* [\Nat.Fast] *)
Definition common : \Nat.Fast := 365.

(* Date.year's.days.leap *)
(* [\Nat.Fast] *)
Definition leap : \Nat.Fast := (year's1.days.common \add 1)%nat_fast.

End days. (* Date.year's.days *)

End year's1. (* Date.year's *)

Module quadrennium's. (* Date.quadrennium's *)

(* Date.quadrennium's.years *)
(* [\Nat.Fast] *)
Definition years : \Nat.Fast := 4.

(* A quadrennium, four years: three common years and a leap year. *)
(* Date.quadrennium's.days *)
(* [\Nat.Fast] *)
Definition days : \Nat.Fast :=
  ((3%nat_fast_decimal \mul year's1.days.common) \add year's1.days.leap)%nat_fast.

End quadrennium's. (* Date.quadrennium's *)

Module century's. (* Date.century's *)

(* Date.century's.years *)
(* [\Nat.Fast] *)
Definition years : \Nat.Fast := 100.

(* A century, 100 years: 25 quadrennia, but the century year is not leap, so
 * the last quadrennium has four common years.
 *)
(* Date.century's.days *)
(* [\Nat.Fast] *)
Definition days : \Nat.Fast :=
  ((24%nat_fast_decimal \mul quadrennium's.days)
    \add (quadrennium's.years \mul year's1.days.common))%nat_fast.

End century's. (* Date.century's *)

Module quadricentennium's. (* Date.quadricentennium's *)

(* Date.quadricentennium's.years *)
(* [\Nat.Fast] *)
Definition years : \Nat.Fast := 400.

(* A quadricentennium, 400 years: four centuries, and the last year of the
 * fourth is leap after all.
 *)
(* Date.quadricentennium's.days *)
(* [\Nat.Fast] *)
Definition days : \Nat.Fast
  := ((4%nat_fast_decimal \mul century's.days) \add 1)%nat_fast.

End quadricentennium's. (* Date.quadricentennium's *)

Module years. (* Date.years *)

(* The years before [y], the first year being 1. *)
(* Date.years.before *)
(* [Year -> \Nat0.Fast] *)
Definition before := \fun (y : Year) .
  Nat0.Fast.sub.saturating (y \into \Nat0.Fast) 1%nat0_fast_decimal.

End years. (* Date.years *)

(* A year divisible by 4 is a leap year, except one divisible by 100 and not
 * by 400. [month's.days] and [year's.days] read this test and [test.valid]
 * reads [month's.days], so it stands here and [test] takes it by
 * abbreviation.
 *)
(* Date.leap *)
(* [Year -> \Bool] *)
Definition leap := \fun (y : Year) .
  ((((y \into \Nat0.Fast) \modulo quadrennium's.years) == 0%nat0_fast)
    \and (\not (((y \into \Nat0.Fast) \modulo century's.years) == 0%nat0_fast)
          \or (((y \into \Nat0.Fast) \modulo quadricentennium's.years) == 0%nat0_fast))).

Module month's1. (* Date.month's *)

(* Date.month's.days *)
(* [Year -> Month -> \Nat.Fast] *)
Definition days := \fun (y : Year) (m : Month) .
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

End month's1. (* Date.month's *)

Module year's2. (* Date.year's *)

(* Date.year's.days *)
(* [Year -> \Nat.Fast] *)
Definition days := \fun (y : Year) .
  match leap y with
  | true  => year's1.days.leap
  | false => year's1.days.common
  end.

End year's2. (* Date.year's *)

Module days. (* Date.days *)

Module before. (* Date.days.before *)

(* The days before January 1 of [y]: the years before [y] taken apart into
 * whole quadricentennia, then whole centuries, then whole quadrennia, then
 * single years.
 *)
(* Date.days.before.year *)
(* [Year -> Days] *)
Definition year := \fun (y : Year) .
  let n := years.before y in
  let in_quadricentennium := n \modulo quadricentennium's.years in
  let in_century := in_quadricentennium \modulo century's.years in
  ((quadricentennium's.days \into \Nat0.Fast) \mul (n \div quadricentennium's.years))
    \add ((century's.days \into \Nat0.Fast) \mul (in_quadricentennium \div century's.years))
    \add ((quadrennium's.days \into \Nat0.Fast) \mul (in_century \div quadrennium's.years))
    \add ((year's1.days.common \into \Nat0.Fast) \mul (in_century \modulo quadrennium's.years)).

(* The days of [y] before day 1 of [m], each month's count the one before it
 * plus the length of the month before it.
 *)
(* Date.days.before.month *)
(* [Year -> Month -> Days] *)
Definition month := \fun (y : Year) (m : Month) .
  let january   := 0%nat0_fast in
  let february  := january \add (month's1.days y Month.January \into \Nat0.Fast) in
  let march     := february \add (month's1.days y Month.February \into \Nat0.Fast) in
  let april     := march \add (month's1.days y Month.March \into \Nat0.Fast) in
  let may       := april \add (month's1.days y Month.April \into \Nat0.Fast) in
  let june      := may \add (month's1.days y Month.May \into \Nat0.Fast) in
  let july      := june \add (month's1.days y Month.June \into \Nat0.Fast) in
  let august    := july \add (month's1.days y Month.July \into \Nat0.Fast) in
  let september := august \add (month's1.days y Month.August \into \Nat0.Fast) in
  let october   := september \add (month's1.days y Month.September \into \Nat0.Fast) in
  let november  := october \add (month's1.days y Month.October \into \Nat0.Fast) in
  let december  := november \add (month's1.days y Month.November \into \Nat0.Fast) in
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

(* [Year -> \Bool] *)
#[export]
Abbreviation leap := Date.leap.

(* A day is a [Nat.Fast], never 0, so the only check is the length of its month. *)
(* Date.test.valid *)
(* [Year -> Month -> Day -> \Bool] *)
Definition valid := \fun (y : Year) (m : Month) (d : Day) .
  (d \precedes_or_equal_to (month's1.days y m)).

End test. (* Date.test *)

(* The year, the month and the day of the month, with the proof that the
 * month has that day, so no other value can be built.
 *)
(* Date.T *)
Inductive T : \Universe :=
  | introduction
    : \forall (y : Year) (m : Month) (d : Day), Assert (test.valid y m d) -> T.

#[export]
Abbreviation Date := T.

(* Date.year *)
(* [Date -> Year] *)
Definition year := \fun (x : Date) .
  match x with
  | Date.introduction y _ _ _ => y
  end.

(* Date.month *)
(* [Date -> Month] *)
Definition month := \fun (x : Date) .
  match x with
  | Date.introduction _ m _ _ => m
  end.

(* Date.day *)
(* [Date -> Day] *)
Definition day := \fun (x : Date) .
  match x with
  | Date.introduction _ _ d _ => d
  end.

(* The date, [None] when its month has no such day. *)
(* Date.make *)
(* [Year -> Month -> Day -> Option Date] *)
Definition make := \fun (y : Year) (m : Month) (d : Day) .
  Assert.guard (test.valid y m d) (Date.introduction y m d).

Module divide. (* Date.divide *)

Module euclidean. (* Date.divide.euclidean *)

Module clamped. (* Date.divide.euclidean.clamped *)

(* [r] divided by [d], the quotient held at 3: a fourth period may be one day
 * longer than [d], and its last day stays in it.
 *)
(* Date.divide.euclidean.clamped.three *)
(* [\Nat0.Fast -> \Nat.Fast -> \Nat0.Fast \Product \Nat0.Fast] *)
Definition three := \fun (r : \Nat0.Fast) (d : \Nat.Fast) .
  let quotient := \min (r \div d) 3%nat0_fast_decimal in
  (quotient \product (Nat0.Fast.sub.saturating r (quotient \mul (d \into \Nat0.Fast)))).

End clamped. (* Date.divide.euclidean.clamped *)

(* The whole years before day number [n], and the days of its year before it,
 * counted through the quadricentennia, the centuries, the quadrennia and the
 * years.
 *)
(* Date.divide.euclidean.year *)
(* [Days -> \Nat0.Fast \Product Days] *)
Definition year := \fun (n : Days) .
  let centuries
    := divide.euclidean.clamped.three (n \modulo quadricentennium's.days) century's.days in
  let years
    := divide.euclidean.clamped.three (\pi_2 centuries \modulo quadrennium's.days)
      year's1.days.common in
  ((((quadricentennium's.years \into \Nat0.Fast) \mul (n \div quadricentennium's.days))
    \add ((century's.years \into \Nat0.Fast) \mul \pi_1 centuries)
    \add ((quadrennium's.years \into \Nat0.Fast) \mul (\pi_2 centuries \div quadrennium's.days))
    \add \pi_1 years) \product
    \pi_2 years).

End euclidean. (* Date.divide.euclidean *)

End divide. (* Date.divide *)

(* The month and the day of the month of the date which is [days] days after
 * January 1 of year [y].
 *)
(* Date.calendar *)
(* [Year -> Days -> Month \Product Day] *)
Definition calendar := \fun (y : Year) (days : Days) .
  let begun := \fun (m : Month) . ((days.before.month y m) \precedes_or_equal_to days) in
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
  (month \product
    (Nat0.Fast.successor (Nat0.Fast.sub.saturating days (days.before.month y month)))).

Module month. (* Date.month *)

(* The months from January of year 1 to the date's month, January of year 1
 * being 0.
 *)
(* Date.month.number *)
(* [Date -> \Nat0.Fast] *)
Definition number := \fun (d : Date) .
  years.before (year d) \mul (Month.year's.months \into \Nat0.Fast)
    \add Month.represent.nat0.fast (month d).

Module after. (* Date.month.after *)

(* The month in year [y] that holds the date [days] days after January 1. *)
(* Date.month.after.days *)
(* [Year -> Days -> Month] *)
Definition days := \fun (y : Year) (days : Days) .
  \pi_1 (calendar y days).

End after. (* Date.month.after *)

End month. (* Date.month *)

Module year's3. (* Date.year's *)

(* The day's place in its year, January 1 being 1. *)
(* Date.year's.day *)
(* [Date -> Day] *)
Definition day := \fun (x : Date) .
  match days.before.month (year x) (month x) with
  | Nat0.Fast.Zero       => day x
  | Nat0.Fast.Positive p => (p \add day x)
  end.

End year's3. (* Date.year's *)

Module day. (* Date.day *)

(* The days from 0001-01-01 to the date, 0001-01-01 itself being 0. *)
(* Date.day.number *)
(* [Date -> Days] *)
Definition number := \fun (x : Date) .
  days.before.year (year x)
    \add days.before.month (year x) (month x)
    \add Nat0.Fast.sub.saturating (day x \into \Nat0.Fast) 1%nat0_fast_decimal.

Module after. (* Date.day.after *)

(* The day of the month of the date [days] days after January 1 of year [y]. *)
(* Date.day.after.days *)
(* [Year -> Days -> Day] *)
Definition days := \fun (y : Year) (days : Days) .
  \pi_2 (calendar y days).

End after. (* Date.day.after *)

End day. (* Date.day *)

Module day's. (* Date.day's *)

Module weekday. (* Date.day's.weekday *)

(* The weekday of day number [n], 0001-01-01 being a Monday. The remainder
 * by 7 is below 7, so [Weekday.interpret.nat0.fast] never gives [None] here.
 *)
(* Date.day's.weekday.number *)
(* [Days -> Weekday] *)
Definition number := \fun (n : Days) .
  match Weekday.interpret.nat0.fast (n \modulo Weekday.week's.days) with
  | Some w => w
  | None   => Weekday.Monday
  end.

End weekday. (* Date.day's.weekday *)

End day's. (* Date.day's *)

(* Date.weekday *)
(* [Date -> Weekday] *)
Definition weekday := day's.weekday.number \compose day.number.

(* Date.equal_to *)
(* [Date -> Date -> \Bool] *)
Definition equal_to := \fun (x1 : Date) (x2 : Date) .
  (((year x1) \product ((month x1) \product (day x1))) ==
    ((year x2) \product ((month x2) \product (day x2)))).

Module hash. (* Date.hash *)

(* [x] read into a hasher as [equal_to] compares it: its year, its month,
 * then its day.
 *)
(* Date.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Date -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (x : Date)
  (s : S) .
  Nat.Fast.hash.absorb (day x) (Month.hash.absorb (month x) (Nat.Fast.hash.absorb (year x) s)).

End hash. (* Date.hash *)

(* The order of time: by year, then by month, then by day. *)
(* Date.precedes *)
(* [Date -> Date -> \Bool] *)
Definition precedes := \fun (x1 : Date) (x2 : Date) .
  (((year x1) \product ((month x1) \product (day x1))) \precedes
    ((year x2) \product ((month x2) \product (day x2)))).


(* [x1] comes before [x2] in the order of time. *)
(* Date.Precedes *)
(* [Date -> Date -> \Prop] *)
Definition Precedes := \fun (x1 : Date) (x2 : Date) .
  Product.Precedes Nat.Fast.LessThan (Product.Precedes Month.Precedes Nat.Fast.LessThan)
    ((year x1) \product ((month x1) \product (day x1)))
    ((year x2) \product ((month x2) \product (day x2))).

#[global]
Notation "x1 < x2" := (Precedes x1 x2) (only parsing)
  : principia_date_scope.

(* Date.PrecedesOrEqualTo *)
(* [Date -> Date -> \Prop] *)
Definition PrecedesOrEqualTo := Closure.Reflexive Precedes.

#[global]
Notation "x1 <= x2" := (PrecedesOrEqualTo x1 x2) (only parsing)
  : principia_date_scope.

#[global]
Notation "x1 > x2" := (Precedes x2 x1) (only parsing)
  : principia_date_scope.
#[global]
Notation "x1 >= x2" := (PrecedesOrEqualTo x2 x1) (only parsing)
  : principia_date_scope.

#[global]
Notation "'(<)'" := Precedes (only parsing)
  : principia_date_scope.
#[global]
Notation "'(<=)'" := PrecedesOrEqualTo (only parsing)
  : principia_date_scope.
#[global]
Notation "'(>)'" := (\swap Precedes) (only parsing)
  : principia_date_scope.
#[global]
Notation "'(>=)'" := (\swap PrecedesOrEqualTo) (only parsing)
  : principia_date_scope.

Module Law1. (* Date.Law *)

(* Two proofs of one validity are equal, so a date is its year, month and
 * day.
 *)
(* Date.Law.extensionality *)
Theorem extensionality
  : \forall (x1 : Date) (x2 : Date),
      year x1 = year x2 -> month x1 = month x2 -> day x1 = day x2 -> x1 = x2.
Proof.
  intros x1 x2.
  match &x1 with | introduction y1 m1 d1 a1 end.
  match &x2 with | introduction y2 m2 d2 a2 end.
  unfold year, month, day in |- *.
  intros ey em ed.
  extro &a2.
  match &ey with | end.
  match &em with | end.
  match &ed with | end.
  intro a2.
  leibniz (Assert.Law.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

Module leap. (* Date.Law.leap *)

(* Date.Law.leap.periodicity *)
Theorem periodicity : \forall (y : Year), test.leap (y \add 400) = test.leap y.
Proof.
  intro y.
  lemma four : ((y \add 400) \into \Nat0.Fast) \modulo 4 = (y \into \Nat0.Fast) \modulo 4.
  {
    lemma zero : 400%nat0_fast_decimal \modulo 4 = 0%nat0_fast.
    {
      quod idem est.
    }
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (&y \add 400)) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &zero |- *.
    ipso (Nat0.Law.modulo.sum.right.invariance (&y \into \Nat \into \Nat0) _ _
      &zero).
  }
  lemma hundred
    : ((y \add 400) \into \Nat0.Fast) \modulo 100 = (y \into \Nat0.Fast) \modulo 100.
  {
    lemma zero : 400%nat0_fast_decimal \modulo 100 = 0%nat0_fast.
    {
      quod idem est.
    }
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (&y \add 400)) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &zero |- *.
    ipso (Nat0.Law.modulo.sum.right.invariance (&y \into \Nat \into \Nat0) _ _
      &zero).
  }
  lemma four_hundred
    : ((y \add 400) \into \Nat0.Fast) \modulo 400 = (y \into \Nat0.Fast) \modulo 400.
  {
    lemma zero : 400%nat0_fast_decimal \modulo 400 = 0%nat0_fast.
    {
      quod idem est.
    }
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (&y \add 400)) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &zero |- *.
    ipso (Nat0.Law.modulo.sum.right.invariance (&y \into \Nat \into \Nat0) _ _
      &zero).
  }
  unfold test.leap in |- *.
  unfold quadrennium's.years, century's.years, quadricentennium's.years in |- *.
  leibniz
    -> &four,
    -> &hundred,
    -> &four_hundred
    in |- *.
  quod idem est.
Qed.

End leap. (* Date.Law.leap *)

(* The laws of the months of a year: their lengths, the days before each, the
 * days valid in each and the month of a remainder by 12, under a noun of
 * their own since [month] names the module of [month.number] and
 * [month.after.days].
 *)
Module months. (* Date.Law.months *)

Module length. (* Date.Law.months.length *)

(* The statement compares days of a month, so [<=] is read as [Nat.Fast]'s. *)
#[local]
Open Scope principia_nat_fast_scope.
#[local]
Open Scope principia_nat_fast_decimal_scope.

(* Date.Law.months.length.boundedness *)
Theorem boundedness
  : \forall (y : Year) (m : Month), 28 <= month's1.days y m \Conjunction month's1.days y m <= 31.
Proof.
  intros y m.
  lemma lower : (28 \precedes_or_equal_to (month's1.days y m)) = true.
  {
    unfold month's1.days, (\precedes_or_equal_to) in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; quod idem est.
  }
  lemma upper : ((month's1.days y m) \precedes_or_equal_to 31) = true.
  {
    unfold month's1.days, (\precedes_or_equal_to) in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; quod idem est.
  }
  divide et impera.
  - ipso (modus aequans (Ordered.Law.order.reflection 28 (month's1.days &y &m)), &lower).
  - ipso (modus aequans (Ordered.Law.order.reflection (month's1.days &y &m) 31), &upper).
Qed.

End length. (* Date.Law.months.length *)

(* Each month's count is defined as the one before it plus the length of the
 * month before it, so each case reduces to the same term on both sides.
 *)
(* Date.Law.months.succession *)
Theorem succession
  : \forall (y : Year) (m : Month),
      \neg (m = Month.December)
      -> days.before.month y (Month.next m)
        = days.before.month y m \add (month's1.days y m \into \Nat0.Fast).
Proof.
  intros y m h.
  match &m with
  | January | February | March | April | May | June
  | July | August | September | October | November | December
  end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ex (&h (refl Month.December)) quodlibet.
Qed.

(* Date.Law.months.completion *)
Theorem completion
  : \forall (y : Year), days.before.month y Month.December \add 31%nat0_fast_decimal
    = (year's2.days y \into \Nat0.Fast).
Proof.
  intro y.
  unfold days.before.month, month's1.days, year's2.days in |- *.
  unfold year's1.days.leap, year's1.days.common in |- *.
  match (test.leap &y) with | | end;
    quod idem est.
Qed.

(* Date.Law.months.boundedness *)
Theorem boundedness
  : \forall (y : Year) (m : Month),
      days.before.month y m \add (month's1.days y m \into \Nat0.Fast)
        <= (year's2.days y \into \Nat0.Fast).
Proof.
  intros y m.
  lemma facto
    : ((days.before.month y m \add (month's1.days y m \into \Nat0.Fast))
      \precedes_or_equal_to (year's2.days y \into \Nat0.Fast))
      = true.
  {
    unfold days.before.month, month's1.days, year's2.days, (\precedes_or_equal_to)
      in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; quod idem est.
  }
  let proof facto := modus aequans
    (Ordered.Law.order.reflection
      (days.before.month &y &m \add (month's1.days &y &m \into \Nat0.Fast))
        (year's2.days &y \into \Nat0.Fast)),
    &facto.
  ipso facto.
Qed.

(* The days through a month are at most the days before any later month.
 * The check is computed for every pair of months and both kinds of year;
 * a pair that is not in order checks [true].
 *)
(* Date.Law.months.monotonicity *)
Theorem monotonicity
  : \forall (y : Year) (m1 : Month) (m2 : Month),
      (m1 <=> m2) = Comparison.Less
      -> days.before.month y m1 \add (month's1.days y m1 \into \Nat0.Fast) <= days.before.month y m2.
Proof.
  intros y m1 m2 h.
  lemma facto
    : match (m1 <=> m2) with
      | Comparison.Less    =>
          ((days.before.month y m1 \add (month's1.days y m1 \into \Nat0.Fast))
            \precedes_or_equal_to (days.before.month y m2))
      | Comparison.Equal   => true
      | Comparison.Greater => true
      end
      = true.
  {
    unfold (<=>) in |- *.
    unfold days.before.month, month's1.days, (\precedes_or_equal_to)
      in |- *.
    match (test.leap &y) with | | end;
      match &m1 with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end;
      match &m2 with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; quod idem est.
  }
  leibniz &h in &facto.
  let proof facto := modus aequans
    (Ordered.Law.order.reflection
      (days.before.month &y &m1 \add (month's1.days &y &m1 \into \Nat0.Fast))
        (days.before.month &y &m2)),
    &facto.
  ipso facto.
Qed.

Module validity. (* Date.Law.months.validity *)

(* Date.Law.months.validity.minimum *)
Theorem minimum : \forall (y : Year) (m : Month), Assert (test.valid y m 1).
Proof.
  intros y m.
  lemma facto : test.valid y m 1 = true.
  {
    unfold test.valid, month's1.days, (\precedes_or_equal_to) in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; quod idem est.
  }
  ipso (modus aequans (Assert.Law.specification _), &facto).
Qed.

(* Date.Law.months.validity.maximum *)
Theorem maximum : \forall (y : Year) (m : Month), Assert (test.valid y m (month's1.days y m)).
Proof.
  intros y m.
  lemma facto : test.valid y m (month's1.days y m) = true.
  {
    unfold test.valid, month's1.days, (\precedes_or_equal_to) in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; quod idem est.
  }
  ipso (modus aequans (Assert.Law.specification _), &facto).
Qed.

(* A day held at the month's length is at most the month's length. *)
(* Date.Law.months.validity.clamping *)
Theorem clamping
  : \forall (y : Year) (m : Month) (n : Day),
      Assert (test.valid y m (\min n (month's1.days y m))).
Proof.
  intros y m n.
  let proof below
    := Ordered.Law.minimum.right.projection &n (month's1.days &y &m).
  let proof checked
    := modus aequans
      (Ordered.Law.order.reflection (\min &n (month's1.days &y &m)) (month's1.days &y &m)),
      &below.
  unfold test.valid in |- *.
  ipso (modus aequans (Assert.Law.specification _), &checked).
Qed.

End validity. (* Date.Law.months.validity *)

(* The remainder by 12 is one of 0 to 11, pinned from 11 down, and each has
 * its month; so a month always answers it.
 *)
(* Date.Law.months.totality *)
Theorem totality
  : \forall (n : \Nat0.Fast),
    \neg (Month.interpret.nat0.fast (n \modulo Month.year's.months) = None).
Proof.
  intro n.
  lemma below
    : (n \modulo Month.year's.months < (Month.year's.months \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Nat0.Law.division.specification
            (&n \into \Nat0) (Month.year's.months \into \Nat))
    with | _ facto end.
    ipso &facto.
  }
  let r := n \modulo Month.year's.months in &below |- *.
  let proof r := &r.
  lemma pin : \forall (k : \Nat0.Fast), r < k \add 1%nat0_fast_decimal -> r = k \Disjunction r < k.
  {
    intros k h.
    match (Ordered.trichotomy r k) with | smaller | rest end.
    - disj _, &smaller.
    - match &rest with | same | greater end.
      + disj &same, _.
      + mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &greater, &h.
        let proof after := Nat0.Law.order.succession _ _ &greater.
        let proof loop := Closure.Reflexive.Law.left.absorption &after &h.
        ex (Nat0.Law.order.strict.irreflexivity _ &loop) quodlibet.
  }
  intro e.
  match (&pin 11%nat0_fast_decimal &below) with | eleven | below11 end.
  {
    leibniz &eleven in &e.
    ex &e quodlibet.
  }
  match (&pin 10%nat0_fast_decimal &below11) with | ten | below10 end.
  {
    leibniz &ten in &e.
    ex &e quodlibet.
  }
  match (&pin 9%nat0_fast_decimal &below10) with | nine | below9 end.
  {
    leibniz &nine in &e.
    ex &e quodlibet.
  }
  match (&pin 8%nat0_fast_decimal &below9) with | eight | below8 end.
  {
    leibniz &eight in &e.
    ex &e quodlibet.
  }
  match (&pin 7%nat0_fast_decimal &below8) with | seven | below7 end.
  {
    leibniz &seven in &e.
    ex &e quodlibet.
  }
  match (&pin 6%nat0_fast_decimal &below7) with | six | below6 end.
  {
    leibniz &six in &e.
    ex &e quodlibet.
  }
  match (&pin 5%nat0_fast_decimal &below6) with | five | below5 end.
  {
    leibniz &five in &e.
    ex &e quodlibet.
  }
  match (&pin 4%nat0_fast_decimal &below5) with | four | below4 end.
  {
    leibniz &four in &e.
    ex &e quodlibet.
  }
  match (&pin 3%nat0_fast_decimal &below4) with | three | below3 end.
  {
    leibniz &three in &e.
    ex &e quodlibet.
  }
  match (&pin 2%nat0_fast_decimal &below3) with | two | below2 end.
  {
    leibniz &two in &e.
    ex &e quodlibet.
  }
  match (&pin 1%nat0_fast_decimal &below2) with | one | below1 end.
  {
    leibniz &one in &e.
    ex &e quodlibet.
  }
  match (&pin 0%nat0_fast &below1) with | zero | below0 end.
  {
    leibniz &zero in &e.
    ex &e quodlibet.
  }
  match &below0 with | k f end.
  match &r with | | p end.
  {
    ex &f quodlibet.
  }
  ex &f quodlibet.
Qed.

End months. (* Date.Law.months *)

(* Laws of [Nat0] stated for [Nat0.Fast], which the proofs below share. *)
(* Date.Law.division_dividend_reconstruction *)
#[local]
Lemma division_dividend_reconstruction
  : \forall (m : \Nat0.Fast) (d : \Nat.Fast),
    (((m \div d) \mul (d \into \Nat0.Fast)) \add (m \modulo d) = m).
Proof.
  intros m d.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  match
    (Nat0.Law.division.specification (&m \into \Nat0)
      (&d \into \Nat))
    with | facto _ end.
  ipso &facto.
Qed.

(* Date.Law.division_remainder_boundedness *)
#[local]
Lemma division_remainder_boundedness
  : \forall (m : \Nat0.Fast) (d : \Nat.Fast), (m \modulo d < (d \into \Nat0.Fast))%nat0_fast.
Proof.
  intros m d.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  match
    (Nat0.Law.division.specification (&m \into \Nat0)
      (&d \into \Nat))
    with | _ facto end.
  ipso &facto.
Qed.

(* Date.Law.modulo_nesting *)
#[local]
Lemma modulo_nesting
  : \forall (m : \Nat0.Fast) (d : \Nat.Fast) (k : \Nat.Fast),
      ((m \modulo (d \mul k)) \modulo d = m \modulo d)%nat0_fast.
Proof.
  intros m d k.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  ipso (Nat0.Law.modulo.nesting _ _ _).
Qed.

Module year. (* Date.Law.year *)

Module length. (* Date.Law.year.length *)

(* Date.Law.year.length.dichotomy *)
Theorem dichotomy : \forall (y : Year), year's2.days y = 365 \Disjunction year's2.days y = 366.
Proof.
  intro y.
  unfold year's2.days in |- *.
  match (test.leap &y) with | | end.
  - ipso (_ \disj (refl 366)).
  - ipso ((refl 365) \disj _).
Qed.

(* Date.Law.year.length.specification *)
Theorem specification : \forall (y : Year), year's2.days y = 366 \Biconditional test.leap y = true.
Proof.
  intro y.
  unfold year's2.days in |- *.
  unfold year's1.days.leap, year's1.days.common in |- *.
  match (test.leap &y) with | | end.
  - divide et impera.
    + intro e.
      quod idem est.
    + intro e.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro e.
      ex &e quodlibet.
Qed.

End length. (* Date.Law.year.length *)

Module antecedence. (* Date.Law.year.antecedence *)

(* Both sides are read in [Nat0], where [y] is [1] or a successor and each
 * case computes.
 *)
(* Date.Law.year.antecedence.translation *)
Theorem translation
  : \forall (y : Year) (k : \Nat.Fast), years.before (y \add k)
    = years.before y \add (k \into \Nat0.Fast).
Proof.
  intros y k.
  lemma facto
    : (years.before (y \add k)) \into \Nat0
      = (years.before y \add (k \into \Nat0.Fast)) \into \Nat0.
  {
    unfold years.before in |- *.
    leibniz
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation (&y \add &k)),
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &y),
      -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &k)
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    match (&y \into \Nat) with | | a' end; quod idem est.
  }
  ipso (Nat0.Fast.Law.conversion.injectivity &facto).
Qed.

(* Read in [Nat0] as [translation] is, with the [1] put first so that each
 * case computes.
 *)
(* Date.Law.year.antecedence.restoration *)
Theorem restoration
  : \forall (y : Year), years.before y \add 1%nat0_fast_decimal = (y \into \Nat0.Fast).
Proof.
  intro y.
  lemma facto
    : (years.before y \add 1%nat0_fast_decimal) \into \Nat0
      = y \into \Nat0.Fast \into \Nat0.
  {
    unfold years.before in |- *.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation &y) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    match (&y \into \Nat) with | | a' end.
    - quod idem est.
    - ipso (Nat0.Law.addition.commutativity _ _).
  }
  ipso (Nat0.Fast.Law.conversion.injectivity &facto).
Qed.

(* Date.Law.year.antecedence.section *)
Theorem section : \forall (y : Year), Nat0.Fast.successor (years.before y) = y.
Proof.
  intro y.
  lemma specification
    : ((Nat0.Fast.successor (years.before &y)) \into \Nat0.Fast
      = years.before &y \add 1)%nat0_fast.
  {
    leibniz
      (Nat0.Fast.Law.conversion.from.nat.fast.computation (Nat0.Fast.successor (years.before &y)))
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    ipso (Nat0.Law.successor.specification _).
  }
  let proof e := trans &specification, (year.antecedence.restoration &y).
  ipso (Option.Law.some.injectivity (congru (\into Option \Nat.Fast), &e)).
Qed.

End antecedence. (* Date.Law.year.antecedence *)

(* 400 more years before [y] add one whole quadricentennium and leave the rest
 * of the decomposition as it was.
 *)
(* Date.Law.year.periodicity *)
Theorem periodicity
  : \forall (y : Year),
      days.before.year (y \add 400%nat_fast_decimal)%nat_fast
      = days.before.year y \add (quadricentennium's.days \into \Nat0.Fast).
Proof.
  intro y.
  unfold days.before.year in |- *.
  unfold quadrennium's.years, century's.years, quadricentennium's.years in |- *.
  leibniz (year.antecedence.translation &y 400) in |- *.
  let n := years.before &y in |- *.
  lemma quotient
    : (n \add (400 \into \Nat0.Fast)) \div 400 = (n \div 400) \add 1%nat0_fast_decimal.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    ipso (Nat0.Law.division.translation _ _).
  }
  lemma remainder : (n \add (400 \into \Nat0.Fast)) \modulo 400 = n \modulo 400.
  {
    lemma zero : (400 \into \Nat0.Fast) \modulo 400 = 0%nat0_fast.
    {
      quod idem est.
    }
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &zero |- *.
    ipso (Nat0.Law.modulo.sum.right.invariance _ _ _ &zero).
  }
  leibniz
    -> &quotient,
    -> &remainder
    in |- *.
  match (Nat0.Fast.Law.multiplication.distributivity.over.addition
          (quadricentennium's.days \into \Nat0.Fast) (n \div 400) 1%nat0_fast_decimal)
    with | left _ end.
  leibniz &left in |- *.
  match (Nat0.Fast.Law.multiplication.identity (quadricentennium's.days \into \Nat0.Fast))
    with | _ right end.
  leibniz &right in |- *.
  lemma swap
    : \forall (u : \Nat0.Fast) (v : \Nat0.Fast),
        (u \add (quadricentennium's.days \into \Nat0.Fast)) \add v
          = (u \add v) \add (quadricentennium's.days \into \Nat0.Fast).
  {
    intros u v.
    euclid (&u \add (quadricentennium's.days \into \Nat0.Fast)) \add &v
      = &u \add ((quadricentennium's.days \into \Nat0.Fast) \add &v)
          per Nat0.Fast.Law.addition.associativity &u (quadricentennium's.days \into \Nat0.Fast) &v
      = &u \add (&v \add (quadricentennium's.days \into \Nat0.Fast))
          per Nat0.Fast.Law.addition.commutativity (quadricentennium's.days \into \Nat0.Fast) &v
      = (&u \add &v) \add (quadricentennium's.days \into \Nat0.Fast)
          per Nat0.Fast.Law.addition.associativity &u &v (quadricentennium's.days \into \Nat0.Fast).
  }
  let a := (quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400) in |- *.
  let b := (century's.days \into \Nat0.Fast) \mul ((n \modulo 400) \div 100) in |- *.
  let c := (quadrennium's.days \into \Nat0.Fast) \mul (((n \modulo 400) \modulo 100) \div 4) in |- *.
  let e
    := (year's1.days.common \into \Nat0.Fast) \mul (((n \modulo 400) \modulo 100) \modulo 4) in |- *.
  leibniz
    -> (&swap &a &b),
    -> (&swap (&a \add &b) &c),
    -> (&swap ((&a \add &b) \add &c) &e)
    in |- *.
  quod idem est.
Qed.

(* One more year before [y] carries through the decomposition and stops at
 * one of four levels: the single years, which adds a common year; the
 * quadrennia, a leap year; the centuries, a common century year; the
 * quadricentennia, a leap year divisible by 400. Each level of the carry is
 * the one the leap rule reads for [y].
 *)
(* Date.Law.year.succession *)
Theorem succession
  : \forall (y : Year),
      days.before.year (y \add 1)%nat_fast = days.before.year y \add (year's2.days y \into \Nat0.Fast).
Proof.
  intro y.
  unfold days.before.year in |- *.
  unfold quadrennium's.years, century's.years, quadricentennium's.years in |- *.
  leibniz (year.antecedence.translation &y 1) in |- *.
  leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation 1%nat_fast_decimal) in |- *.
  let n := years.before &y in |- *.
  let proof restored := year.antecedence.restoration &y.
  let &n in &restored.
  lemma after
    : \forall (m : \Nat0.Fast) (k : \Nat0.Fast), (m < k)%nat0_fast -> (m \add 1 <= k)%nat0_fast.
  {
    intros m k h.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &h |- *.
    ipso (Nat0.Law.order.succession _ _ &h).
  }
  lemma carry
    : \forall (m : \Nat0.Fast) (d : \Nat.Fast),
        ((m \modulo d) \add 1 = (d \into \Nat0.Fast))%nat0_fast
        -> ((m \add 1) \div d = (m \div d) \add 1)%nat0_fast
          \Conjunction ((m \add 1) \modulo d = 0)%nat0_fast.
  {
    intros m d h.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &h.
    match (Nat0.Law.division.succession.carry _ _ &h) with | q r end.
    divide et impera.
    - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      ipso &q.
    - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      ipso &r.
  }
  lemma interior
    : \forall (m : \Nat0.Fast) (d : \Nat.Fast),
        ((m \modulo d) \add 1 < (d \into \Nat0.Fast))%nat0_fast
        -> ((m \add 1) \div d = m \div d)%nat0_fast
          \Conjunction ((m \add 1) \modulo d = (m \modulo d) \add 1)%nat0_fast.
  {
    intros m d h.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &h.
    match (Nat0.Law.division.succession.interior _ _ &h) with | q r end.
    divide et impera.
    - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      ipso &q.
    - mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      ipso &r.
  }
  let proof below400 := division_remainder_boundedness &n 400%nat_fast_decimal.
  let proof below100 := division_remainder_boundedness (n \modulo 400) 100%nat_fast_decimal.
  let proof below4
    := division_remainder_boundedness ((n \modulo 400) \modulo 100) 4%nat_fast_decimal.
  lemma hundred : (n \modulo 400) \modulo 100 = n \modulo 100.
  {
    ipso (modulo_nesting &n 100%nat_fast_decimal 4%nat_fast_decimal).
  }
  lemma four : ((n \modulo 400) \modulo 100) \modulo 4 = n \modulo 4.
  {
    leibniz &hundred in |- *.
    ipso (modulo_nesting &n 4%nat_fast_decimal 25%nat_fast_decimal).
  }
  lemma hundred_y : ((y \into \Nat0.Fast) \modulo 400) \modulo 100 = (y \into \Nat0.Fast) \modulo 100.
  {
    ipso (modulo_nesting (&y \into \Nat0.Fast) 100%nat_fast_decimal 4%nat_fast_decimal).
  }
  lemma four_y : ((y \into \Nat0.Fast) \modulo 100) \modulo 4 = (y \into \Nat0.Fast) \modulo 4.
  {
    ipso (modulo_nesting (&y \into \Nat0.Fast) 4%nat_fast_decimal 25%nat_fast_decimal).
  }
  lemma zero_by_hundred : 0%nat0_fast \div 100 = 0%nat0_fast.
  {
    quod idem est.
  }
  lemma zero_mod_hundred : 0%nat0_fast \modulo 100 = 0%nat0_fast.
  {
    quod idem est.
  }
  lemma zero_by_four : 0%nat0_fast \div 4 = 0%nat0_fast.
  {
    quod idem est.
  }
  lemma zero_mod_four : 0%nat0_fast \modulo 4 = 0%nat0_fast.
  {
    quod idem est.
  }
  lemma last_by_hundred : 399%nat0_fast_decimal \div 100 = 3%nat0_fast_decimal.
  {
    quod idem est.
  }
  lemma last_mod_hundred : 399%nat0_fast_decimal \modulo 100 = 99%nat0_fast_decimal.
  {
    quod idem est.
  }
  lemma last_by_four : 99%nat0_fast_decimal \div 4 = 24%nat0_fast_decimal.
  {
    quod idem est.
  }
  lemma last_mod_four : 99%nat0_fast_decimal \modulo 4 = 3%nat0_fast_decimal.
  {
    quod idem est.
  }
  match (Nat0.Fast.Law.multiplication.annihilativity (century's.days \into \Nat0.Fast))
    with | _ century_zero end.
  match (Nat0.Fast.Law.multiplication.annihilativity (quadrennium's.days \into \Nat0.Fast)) with
  | _ quadrennium_zero
  end.
  match (Nat0.Fast.Law.multiplication.annihilativity (year's1.days.common \into \Nat0.Fast))
    with | _ common_zero end.
  match (&after _ _ &below400) with | carry400 | interior400 end.
  - (* [y] is divisible by 400. *)
    match (&carry _ _ &carry400) with | q400 r400 end.
    lemma r1 : n \modulo 400 = 399%nat0_fast_decimal.
    {
      lemma shifted
        : (n \modulo 400) \add 1%nat0_fast_decimal = 399%nat0_fast_decimal \add 1%nat0_fast_decimal.
      {
        ipso &carry400.
      }
      match (Nat0.Fast.Law.addition.cancellativity (n \modulo 400) 1%nat0_fast_decimal
        399%nat0_fast_decimal)
        with | _ right end.
      ipso (&right &shifted).
    }
    lemma y400 : (y \into \Nat0.Fast) \modulo 400 = 0%nat0_fast.
    {
      leibniz (symm &restored) in |- *.
      ipso &r400.
    }
    lemma y100 : (y \into \Nat0.Fast) \modulo 100 = 0%nat0_fast.
    {
      leibniz?
        &hundred_y,
        &y400
        in |- *.
      ipso &zero_mod_hundred.
    }
    lemma y4 : (y \into \Nat0.Fast) \modulo 4 = 0%nat0_fast.
    {
      leibniz?
        &four_y,
        &y100
        in |- *.
      ipso &zero_mod_four.
    }
    lemma length : year's2.days y = 366.
    {
      unfold year's2.days, year's1.days.leap, year's1.days.common, test.leap in |- *.
      unfold quadrennium's.years, century's.years, quadricentennium's.years in |- *.
      leibniz
        -> &y4,
        -> &y100,
        -> &y400
        in |- *.
      quod idem est.
    }
    leibniz
      -> &q400,
      -> &r400,
      -> &length,
      -> &r1
      in |- *.
    leibniz
      -> &zero_by_hundred,
      -> &zero_mod_hundred,
      -> &zero_by_four,
      -> &zero_mod_four,
      -> &last_by_hundred,
      -> &last_mod_hundred,
      -> &last_by_four,
      -> &last_mod_four
      in |- *.
    leibniz
      -> &century_zero,
      -> &quadrennium_zero,
      -> &common_zero
      in |- *.
    match (Nat0.Fast.Law.addition.identity
      ((quadricentennium's.days \into \Nat0.Fast) \mul ((n \div 400) \add 1%nat0_fast_decimal)))
      with | _ plus_zero end.
    leibniz
      -> &plus_zero,
      -> &plus_zero,
      -> &plus_zero
      in |- *.
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            (quadricentennium's.days \into \Nat0.Fast) (n \div 400) 1%nat0_fast_decimal)
      with | distributed _ end.
    match (Nat0.Fast.Law.multiplication.identity (quadricentennium's.days \into \Nat0.Fast))
      with | _ times_one end.
    leibniz
      -> &distributed,
      -> &times_one
      in |- *.
    leibniz
      -> (Nat0.Fast.Law.addition.associativity
        ((((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
          \add ((century's.days \into \Nat0.Fast) \mul 3%nat0_fast_decimal))
            \add ((quadrennium's.days \into \Nat0.Fast) \mul 24%nat0_fast_decimal))
        ((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal)
        (366 \into \Nat0.Fast)),
      -> (Nat0.Fast.Law.addition.associativity
        (((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
          \add ((century's.days \into \Nat0.Fast) \mul 3%nat0_fast_decimal))
        ((quadrennium's.days \into \Nat0.Fast) \mul 24%nat0_fast_decimal)
          (((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal) \add (366 \into \Nat0.Fast))),
      -> (Nat0.Fast.Law.addition.associativity
        ((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
          ((century's.days \into \Nat0.Fast) \mul 3%nat0_fast_decimal)
        (((quadrennium's.days \into \Nat0.Fast) \mul 24%nat0_fast_decimal)
          \add (((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal)
            \add (366 \into \Nat0.Fast))))
      in |- *.
    lemma constant
      : ((century's.days \into \Nat0.Fast) \mul 3%nat0_fast_decimal)
        \add (((quadrennium's.days \into \Nat0.Fast) \mul 24%nat0_fast_decimal)
          \add (((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal)
            \add (366 \into \Nat0.Fast)))
        = (quadricentennium's.days \into \Nat0.Fast).
    {
      unfold quadricentennium's.days, century's.days, quadrennium's.days, year's1.days.common
        in |- *.
      quod idem est.
    }
    leibniz &constant in |- *.
    quod idem est.
  - (* [y] is not divisible by 400. *)
    match (&interior _ _ &interior400) with | q400 r400 end.
    lemma y400 : (y \into \Nat0.Fast) \modulo 400 = (n \modulo 400) \add 1%nat0_fast_decimal.
    {
      leibniz (symm &restored) in |- *.
      ipso &r400.
    }
    leibniz
      -> &q400,
      -> &r400
      in |- *.
    match (&after _ _ &below100) with | carry100 | interior100 end.
    + (* [y] is divisible by 100 and not by 400. *)
      match (&carry _ _ &carry100) with | q100 r100 end.
      lemma r2 : (n \modulo 400) \modulo 100 = 99%nat0_fast_decimal.
      {
        lemma shifted
          : ((n \modulo 400) \modulo 100) \add 1%nat0_fast_decimal
            = 99%nat0_fast_decimal \add 1%nat0_fast_decimal.
        {
          ipso &carry100.
        }
        match (Nat0.Fast.Law.addition.cancellativity ((n \modulo 400) \modulo 100)
          1%nat0_fast_decimal 99%nat0_fast_decimal) with
        | _ right
        end.
        ipso (&right &shifted).
      }
      lemma carry100n : (n \modulo 100) \add 1%nat0_fast_decimal = 100%nat0_fast_decimal.
      {
        leibniz (symm &hundred) in |- *.
        ipso &carry100.
      }
      match (&carry &n 100%nat_fast_decimal &carry100n) with | _ r100n end.
      lemma y100 : (y \into \Nat0.Fast) \modulo 100 = 0%nat0_fast.
      {
        leibniz (symm &restored) in |- *.
        ipso &r100n.
      }
      lemma y4 : (y \into \Nat0.Fast) \modulo 4 = 0%nat0_fast.
      {
        leibniz?
          &four_y,
          &y100
          in |- *.
        ipso &zero_mod_four.
      }
      lemma length : year's2.days y = 365.
      {
        unfold year's2.days, year's1.days.leap, year's1.days.common, test.leap in |- *.
        unfold quadrennium's.years, century's.years, quadricentennium's.years in |- *.
        leibniz
          -> &y4,
          -> &y100,
          -> &y400
          in |- *.
        match (n \modulo 400) with | | p end;
          quod idem est.
      }
      leibniz
        -> &q100,
        -> &r100,
        -> &r2,
        -> &length
        in |- *.
      leibniz
        -> &zero_by_four,
        -> &zero_mod_four,
        -> &last_by_four,
        -> &last_mod_four
        in |- *.
      leibniz
        -> &quadrennium_zero,
        -> &common_zero
        in |- *.
      match (Nat0.Fast.Law.addition.identity
              (((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
                  \add ((century's.days \into \Nat0.Fast)
                    \mul (((n \modulo 400) \div 100) \add 1%nat0_fast_decimal))))
        with | _ plus_zero end.
      leibniz
        -> &plus_zero,
        -> &plus_zero
        in |- *.
      match (Nat0.Fast.Law.multiplication.distributivity.over.addition
              (century's.days \into \Nat0.Fast) ((n \modulo 400) \div 100) 1%nat0_fast_decimal)
        with | distributed _ end.
      match (Nat0.Fast.Law.multiplication.identity (century's.days \into \Nat0.Fast))
        with | _ times_one end.
      leibniz
        -> &distributed,
        -> &times_one
        in |- *.
      leibniz?
        (Nat0.Fast.Law.addition.associativity
              ((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
              ((century's.days \into \Nat0.Fast) \mul ((n \modulo 400) \div 100))
              (century's.days \into \Nat0.Fast)),
        (Nat0.Fast.Law.addition.associativity
          ((((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
            \add ((century's.days \into \Nat0.Fast) \mul ((n \modulo 400) \div 100)))
              \add ((quadrennium's.days \into \Nat0.Fast) \mul 24%nat0_fast_decimal))
          ((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal)
          (365 \into \Nat0.Fast)),
        (Nat0.Fast.Law.addition.associativity
          (((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
            \add ((century's.days \into \Nat0.Fast) \mul ((n \modulo 400) \div 100)))
          ((quadrennium's.days \into \Nat0.Fast) \mul 24%nat0_fast_decimal)
            (((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal) \add (365 \into \Nat0.Fast)))
        in |- *.
      lemma constant
        : ((quadrennium's.days \into \Nat0.Fast) \mul 24%nat0_fast_decimal)
          \add (((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal) \add (365 \into \Nat0.Fast))
          = (century's.days \into \Nat0.Fast).
      {
        quod idem est.
      }
      leibniz &constant in |- *.
      quod idem est.
    + (* [y] is not divisible by 100. *)
      match (&interior _ _ &interior100) with | q100 r100 end.
      leibniz
        -> &q100,
        -> &r100
        in |- *.
      lemma interior100n : (n \modulo 100) \add 1%nat0_fast_decimal < (100 \into \Nat0.Fast).
      {
        leibniz (symm &hundred) in |- *.
        ipso &interior100.
      }
      match (&interior &n 100%nat_fast_decimal &interior100n) with | _ r100n end.
      lemma y100 : (y \into \Nat0.Fast) \modulo 100 = (n \modulo 100) \add 1%nat0_fast_decimal.
      {
        leibniz (symm &restored) in |- *.
        ipso &r100n.
      }
      match (&after _ _ &below4) with | carry4 | interior4 end.
      * (* [y] is divisible by 4 and not by 100. *)
        match (&carry _ _ &carry4) with | q4 r4 end.
        lemma r3 : ((n \modulo 400) \modulo 100) \modulo 4 = 3%nat0_fast_decimal.
        {
          lemma shifted
            : (((n \modulo 400) \modulo 100) \modulo 4) \add 1%nat0_fast_decimal
              = 3%nat0_fast_decimal \add 1%nat0_fast_decimal.
          {
            ipso &carry4.
          }
          match (Nat0.Fast.Law.addition.cancellativity (((n \modulo 400) \modulo 100) \modulo 4)
            1%nat0_fast_decimal 3%nat0_fast_decimal)
            with | _ right end.
          ipso (&right &shifted).
        }
        lemma carry4n : (n \modulo 4) \add 1%nat0_fast_decimal = 4%nat0_fast_decimal.
        {
          leibniz (symm &four) in |- *.
          ipso &carry4.
        }
        match (&carry &n 4%nat_fast_decimal &carry4n) with | _ r4n end.
        lemma y4 : (y \into \Nat0.Fast) \modulo 4 = 0%nat0_fast.
        {
          leibniz (symm &restored) in |- *.
          ipso &r4n.
        }
        lemma length : year's2.days y = 366.
        {
          unfold year's2.days, year's1.days.leap, year's1.days.common, test.leap in |- *.
          unfold quadrennium's.years, century's.years, quadricentennium's.years in |- *.
          leibniz
            -> &y4,
            -> &y100
            in |- *.
          match (n \modulo 100) with | | p end;
            quod idem est.
        }
        leibniz
          -> &q4,
          -> &r4,
          -> &r3,
          -> &length
          in |- *.
        leibniz &common_zero in |- *.
        match (Nat0.Fast.Law.addition.identity
                ((((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
                    \add ((century's.days \into \Nat0.Fast) \mul ((n \modulo 400) \div 100)))
                    \add ((quadrennium's.days \into \Nat0.Fast)
                      \mul ((((n \modulo 400) \modulo 100) \div 4) \add 1%nat0_fast_decimal))))
          with | _ plus_zero end.
        leibniz &plus_zero in |- *.
        match (Nat0.Fast.Law.multiplication.distributivity.over.addition
                (quadrennium's.days \into \Nat0.Fast) (((n \modulo 400) \modulo 100) \div 4)
                1%nat0_fast_decimal)
          with | distributed _ end.
        match (Nat0.Fast.Law.multiplication.identity (quadrennium's.days \into \Nat0.Fast))
          with | _ times_one end.
        leibniz
          -> &distributed,
          -> &times_one
          in |- *.
        leibniz?
          (Nat0.Fast.Law.addition.associativity
                (((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
                  \add ((century's.days \into \Nat0.Fast) \mul ((n \modulo 400) \div 100)))
                ((quadrennium's.days \into \Nat0.Fast) \mul (((n \modulo 400) \modulo 100) \div 4))
                  (quadrennium's.days \into \Nat0.Fast)),
          (Nat0.Fast.Law.addition.associativity
            ((((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
                \add ((century's.days \into \Nat0.Fast) \mul ((n \modulo 400) \div 100)))
                \add ((quadrennium's.days \into \Nat0.Fast)
                  \mul (((n \modulo 400) \modulo 100) \div 4)))
            ((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal)
            (366 \into \Nat0.Fast))
          in |- *.
        lemma constant
          : ((year's1.days.common \into \Nat0.Fast) \mul 3%nat0_fast_decimal) \add (366 \into \Nat0.Fast)
            = (quadrennium's.days \into \Nat0.Fast).
        {
          quod idem est.
        }
        leibniz &constant in |- *.
        quod idem est.
      * (* [y] is not divisible by 4. *)
        match (&interior _ _ &interior4) with | q4 r4 end.
        lemma interior4n : (n \modulo 4) \add 1%nat0_fast_decimal < (4 \into \Nat0.Fast).
        {
          leibniz (symm &four) in |- *.
          ipso &interior4.
        }
        match (&interior &n 4%nat_fast_decimal &interior4n) with | _ r4n end.
        lemma y4 : (y \into \Nat0.Fast) \modulo 4 = (n \modulo 4) \add 1%nat0_fast_decimal.
        {
          leibniz (symm &restored) in |- *.
          ipso &r4n.
        }
        lemma length : year's2.days y = 365.
        {
          unfold year's2.days, year's1.days.leap, year's1.days.common, test.leap in |- *.
          unfold quadrennium's.years, century's.years, quadricentennium's.years in |- *.
          leibniz &y4 in |- *.
          match (n \modulo 4) with | | p end;
            quod idem est.
        }
        leibniz
          -> &q4,
          -> &r4,
          -> &length
          in |- *.
        match (Nat0.Fast.Law.multiplication.distributivity.over.addition
                (year's1.days.common \into \Nat0.Fast) (((n \modulo 400) \modulo 100) \modulo 4)
                1%nat0_fast_decimal)
          with | distributed _ end.
        match (Nat0.Fast.Law.multiplication.identity (year's1.days.common \into \Nat0.Fast))
          with | _ times_one end.
        leibniz
          -> &distributed,
          -> &times_one
          in |- *.
        leibniz (symm (Nat0.Fast.Law.addition.associativity
                ((((quadricentennium's.days \into \Nat0.Fast) \mul (n \div 400))
                    \add ((century's.days \into \Nat0.Fast) \mul ((n \modulo 400) \div 100)))
                  \add ((quadrennium's.days \into \Nat0.Fast)
                    \mul (((n \modulo 400) \modulo 100) \div 4)))
                ((year's1.days.common \into \Nat0.Fast) \mul (((n \modulo 400) \modulo 100) \modulo 4))
                  (year's1.days.common \into \Nat0.Fast))) in |- *.
        quod idem est.
Qed.

(* The days through a year are at most the days before any later year: by
 * induction on how many years later, each one adding a year's length by
 * [year.succession].
 *)
(* Date.Law.year.monotonicity *)
Theorem monotonicity
  : \forall (y : Year) (k : \Nat.Fast),
      days.before.year y \add (year's2.days y \into \Nat0.Fast) <= days.before.year (y \add k).
Proof.
  intros y k.
  leibniz (symm (Nat.Fast.Law.conversion.section &k)) in |- *.
  let n := &k \into \Nat in |- *.
  let proof n := &n.
  extro &n.
  intro n.
  match &n with | One | Successor (n' by IH) end by Nat.induction.
  - lemma facto
      : days.before.year y \add (year's2.days y \into \Nat0.Fast)
        <= days.before.year (y \add 1)%nat_fast.
    {
      leibniz (year.succession &y) in |- *.
      ipso ((refl (days.before.year &y \add (year's2.days &y \into \Nat0.Fast))) \disj _).
    }
    ipso &facto.
  - lemma shift : \forall (b : \Nat.Fast), (y \add (\increment b)) = ((y \add b) \add 1)%nat_fast.
    {
      intro b.
      lemma facto
        : (y \add (\increment b)) \into \Nat
          = (((y \add b) \add 1)%nat_fast) \into \Nat.
      {
        leibniz
          -> (Nat.Fast.Law.conversion.addition &y (\increment &b)),
          -> (Nat.Fast.Law.conversion.incrementation &b),
          -> (Nat.Fast.Law.conversion.addition (&y \add &b) 1),
          -> (Nat.Fast.Law.conversion.addition &y &b)
          in |- *.
        leibniz
          -> (Nat.Law.addition.right.successor (&y \into \Nat) (&b \into \Nat)),
          -> (Nat.Law.addition.commutativity
            ((&y \into \Nat) \add (&b \into \Nat)) (1%nat_fast_decimal \into \Nat))
          in |- *.
        quod idem est.
      }
      ipso (Nat.Fast.Law.conversion.injectivity &facto).
    }
    lemma extended
      : days.before.year (y \add (n' \into \Nat.Fast))
        <= days.before.year (y \add (n' \into \Nat.Fast))
          \add (year's2.days (y \add (n' \into \Nat.Fast)) \into \Nat0.Fast).
    {
      leibniz
        (Nat0.Fast.Law.addition.commutativity
          (days.before.year (&y \add (&n' \into \Nat.Fast)))
          (year's2.days (&y \add (&n' \into \Nat.Fast)) \into \Nat0.Fast))
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.addition.right.order.extensivity _ _).
    }
    lemma step
      : days.before.year y \add (year's2.days y \into \Nat0.Fast)
        <= days.before.year ((y \add (n' \into \Nat.Fast)) \add 1)%nat_fast.
    {
      leibniz (year.succession (&y \add (&n' \into \Nat.Fast))) in |- *.
      euclid days.before.year &y \add (year's2.days &y \into \Nat0.Fast)
        <= days.before.year (&y \add (&n' \into \Nat.Fast))   per &IH
        <= days.before.year (&y \add (&n' \into \Nat.Fast))
            \add (year's2.days (&y \add (&n' \into \Nat.Fast)) \into \Nat0.Fast)  per &extended.
    }
    lemma facto
      : days.before.year y \add (year's2.days y \into \Nat0.Fast)
        <= days.before.year (y \add (\increment (n' \into \Nat.Fast))).
    {
      leibniz (&shift (&n' \into \Nat.Fast)) in |- *.
      ipso &step.
    }
    ipso &facto.
Qed.

(* A later year begins no earlier than the earlier one ends, by
 * [monotonicity], so two years cannot both hold one day number.
 *)
(* Date.Law.year.uniqueness *)
Theorem uniqueness
  : \forall {y1 : Year} {y2 : Year} {n : Days},
      days.before.year y1 <= n -> n < days.before.year (y1 \add 1)%nat_fast
      -> days.before.year y2 <= n -> n < days.before.year (y2 \add 1)%nat_fast
      -> y1 = y2.
Proof.
  intros y1 y2 n l1 u1 l2 u2.
  lemma apart
    : \forall (a : Year) (b : Year),
        n < days.before.year (a \add 1)%nat_fast -> days.before.year b <= n
          -> \neg ((a < b)%nat_fast).
  {
    intros a b ua lb.
    intro h.
    match &h with | k e end.
    let proof m := year.monotonicity &a &k.
    leibniz?
      (year.succession &a),
      &e
      in &m.
    euclid &n
      <  days.before.year (&a \add 1)%nat_fast   per &ua
      <= days.before.year &b                  per &m
      <= &n                                   per &lb
      |- g.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &g.
    ex (Nat0.Law.order.strict.irreflexivity _ &g) quodlibet.
  }
  match (Ordered.trichotomy &y1 &y2) with | smaller | rest end.
  - ex (&apart &y1 &y2 &u1 &l2 &smaller) quodlibet.
  - match &rest with | same | greater end.
    + ipso &same.
    + ex (&apart &y2 &y1 &u2 &l1 &greater) quodlibet.
Qed.

End year. (* Date.Law.year *)

Module calendar. (* Date.Law.calendar *)

(* The months are tried from December down, so the month found is the last
 * that has begun by the date, and the date comes before the next one begins.
 *)
(* Date.Law.calendar.boundedness *)
Theorem boundedness
  : \forall (y : Year) (days : Days),
      days < (year's2.days y \into \Nat0.Fast)
      -> days.before.month y (month.after.days y days) <= days
        \Conjunction days
                      < days.before.month y (month.after.days y days)
                        \add (month's1.days y (month.after.days y days) \into \Nat0.Fast).
Proof.
  intros y days h.
  lemma placed
    : \forall (m : Month),
        ((days.before.month y m) \precedes_or_equal_to days) = true
        -> days < days.before.month y m \add (month's1.days y m \into \Nat0.Fast)
        -> days.before.month y m <= days
          \Conjunction days < days.before.month y m \add (month's1.days y m \into \Nat0.Fast).
  {
    intros m after before.
    let proof facto
      := (modus aequans (Ordered.Law.order.reflection (days.before.month &y &m) &days), &after)
        \conj
      &before.
    ipso facto.
  }
  lemma below : \forall (x : \Nat0.Fast), (x \precedes_or_equal_to days) = false -> days < x.
  {
    intros x f.
    match (Ordered.trichotomy days x) with | smaller | rest end.
    - ipso &smaller.
    - lemma reached : x <= days.
      {
        match &rest with | same | greater end.
        - ipso ((symm &same) \disj _).
        - disj _, &greater.
      }
      let proof t := modus aequans (Ordered.Law.order.reflection &x &days), &reached.
      leibniz &f in &t.
      ex &t quodlibet.
  }
  lemma first : ((days.before.month y Month.January) \precedes_or_equal_to days) = true.
  {
    unfold days.before.month, (\precedes_or_equal_to) in |- *.
    match &days with | | p end; quod idem est.
  }
  lemma last
    : days < days.before.month y Month.December \add (month's1.days y Month.December \into \Nat0.Fast).
  {
    leibniz (symm (months.completion &y)) in &h.
    ipso &h.
  }
  unfold month.after.days, calendar in |- *.
  match ((days.before.month y Month.December) \precedes_or_equal_to days) with | | end |- december.
  {
    ipso (&placed Month.December &december &last).
  }
  match ((days.before.month y Month.November) \precedes_or_equal_to days) with | | end |- november.
  {
    ipso (&placed Month.November &november (&below _ &december)).
  }
  match ((days.before.month y Month.October) \precedes_or_equal_to days) with | | end |- october.
  {
    ipso (&placed Month.October &october (&below _ &november)).
  }
  match ((days.before.month y Month.September) \precedes_or_equal_to days) with
  |
  |
  end |- september.
  {
    ipso (&placed Month.September &september (&below _ &october)).
  }
  match ((days.before.month y Month.August) \precedes_or_equal_to days) with | | end |- august.
  {
    ipso (&placed Month.August &august (&below _ &september)).
  }
  match ((days.before.month y Month.July) \precedes_or_equal_to days) with | | end |- july.
  {
    ipso (&placed Month.July &july (&below _ &august)).
  }
  match ((days.before.month y Month.June) \precedes_or_equal_to days) with | | end |- june.
  {
    ipso (&placed Month.June &june (&below _ &july)).
  }
  match ((days.before.month y Month.May) \precedes_or_equal_to days) with | | end |- may.
  {
    ipso (&placed Month.May &may (&below _ &june)).
  }
  match ((days.before.month y Month.April) \precedes_or_equal_to days) with | | end |- april.
  {
    ipso (&placed Month.April &april (&below _ &may)).
  }
  match ((days.before.month y Month.March) \precedes_or_equal_to days) with | | end |- march.
  {
    ipso (&placed Month.March &march (&below _ &april)).
  }
  match ((days.before.month y Month.February) \precedes_or_equal_to days) with | | end |- february.
  {
    ipso (&placed Month.February &february (&below _ &march)).
  }
  ipso (&placed Month.January &first (&below _ &february)).
Qed.

(* Date.Law.calendar.validity *)
Theorem validity
  : \forall (y : Year) (days : Days),
      days < (year's2.days y \into \Nat0.Fast)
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
    unfold test.valid in |- *.
    let m := month.after.days y days in &started, &before |- *.
    let proof m := &m.
    let c := days.before.month y m in &started, &before |- *.
    let proof c := &c.
    let k := month's1.days y m in &before |- *.
    let proof k := &k.
    lemma restored : c \add Nat0.Fast.sub.saturating days c = days.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &started |- *.
      ipso (Nat0.Law.subtraction.saturating.specification &started).
    }
    let s := Nat0.Fast.sub.saturating days c in &restored |- *.
    let proof s := &s.
    lemma inside : s < (k \into \Nat0.Fast).
    {
      leibniz (symm &restored) in &before.
      match &before with | j e end.
      unfold Nat0.Fast.LessThan in |- *.
      exists &j.
      leibniz (Nat0.Fast.Law.addition.associativity &c &s (Nat0.Fast.Positive &j)) in &e.
      match (Nat0.Fast.Law.addition.cancellativity &c (&s \add Nat0.Fast.Positive &j)
        (&k \into \Nat0.Fast))
        with | left _ end.
      ipso (&left &e).
    }
    lemma fits : ((Nat0.Fast.successor s) \into \Nat0.Fast) <= (k \into \Nat0.Fast).
    {
      leibniz
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation (Nat0.Fast.successor &s)),
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &k)
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &inside |- *.
      leibniz (Nat0.Law.successor.specification (&s \into \Nat0)) in |- *.
      ipso (Nat0.Law.order.succession _ _ &inside).
    }
    let proof checked
      := modus aequans
        (Ordered.Law.order.reflection ((Nat0.Fast.successor &s) \into \Nat0.Fast)
          (&k \into \Nat0.Fast)),
        &fits.
    ipso (modus aequans (Assert.Law.specification _), &checked).
  }
  ipso facto.
Qed.

Module ordinal. (* Date.Law.calendar.ordinal *)

(* The day of the year [d] counts from 1, so [d \sub 1] days of [y] come
 * before it.
 *)
(* Date.Law.calendar.ordinal.validity *)
Theorem validity
  : \forall (y : Year) (d : Day),
      Assert (d \precedes_or_equal_to (year's2.days y))
      -> Assert
          (test.valid y
              (month.after.days y (Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal))
              (day.after.days y (Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal))).
Proof.
  intros y d a.
  let proof t := modus aequans (Assert.Law.specification _), &a.
  let proof b := modus aequans (Ordered.Law.order.reflection &d (year's2.days &y)), &t.
  lemma within : (d \into \Nat0.Fast) <= (year's2.days y \into \Nat0.Fast).
  {
    match &b with | e | s end.
    - ipso ((congru (\into \Nat0.Fast), &e) \disj _).
    - match &s with | k e end.
      lemma facto : (d \into \Nat0.Fast) < (year's2.days y \into \Nat0.Fast).
      {
        unfold Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru (\into \Nat0.Fast), &e).
      }
      disj _, &facto.
  }
  lemma earlier : Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal < (d \into \Nat0.Fast).
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists 1.
    ipso (year.antecedence.restoration &d).
  }
  euclid Nat0.Fast.sub.saturating (&d \into \Nat0.Fast) 1%nat0_fast_decimal
    <  (&d \into \Nat0.Fast)                    per &earlier
    <= (year's2.days &y \into \Nat0.Fast)      per &within
    |- inside.
  ipso (calendar.validity &y (Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal) &inside).
Qed.

End ordinal. (* Date.Law.calendar.ordinal *)

(* The month search finds the month of a valid date back: no other month
 * holds the days before the date, by [months.monotonicity].
 *)
(* Date.Law.calendar.inversion *)
Theorem inversion
  : \forall (y : Year) (m : Month) (d : Day),
      Assert (test.valid y m d)
      -> calendar y (days.before.month y m \add Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal) = (m \product d).
Proof.
  intros y m d a.
  unfold test.valid in &a.
  let proof t := modus aequans (Assert.Law.specification _), &a.
  let proof b := modus aequans (Ordered.Law.order.reflection &d (month's1.days &y &m)), &t.
  lemma fits : (d \into \Nat0.Fast) <= (month's1.days y m \into \Nat0.Fast).
  {
    match &b with | e | s end.
    - ipso ((congru (\into \Nat0.Fast), &e) \disj _).
    - match &s with | k e end.
      lemma facto : (d \into \Nat0.Fast) < (month's1.days y m \into \Nat0.Fast).
      {
        unfold Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru (\into \Nat0.Fast), &e).
      }
      disj _, &facto.
  }
  lemma earlier : Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal < (d \into \Nat0.Fast).
  {
    unfold Nat0.Fast.LessThan in |- *.
    exists 1.
    ipso (year.antecedence.restoration &d).
  }
  let s := Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal in &earlier |- *.
  let proof restored
    : s \add 1%nat0_fast_decimal = (d \into \Nat0.Fast)
    := year.antecedence.restoration &d.
  let c := days.before.month y m in |- *.
  lemma lower : c <= c \add s.
  {
    leibniz (Nat0.Fast.Law.addition.commutativity &c &s) in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.addition.right.order.extensivity _ _).
  }
  lemma upper : c \add s < c \add (month's1.days y m \into \Nat0.Fast).
  {
    euclid &s
      <  (&d \into \Nat0.Fast)                        per &earlier
      <= (month's1.days &y &m \into \Nat0.Fast)      per &fits
      |- below.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &below |- *.
    ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &below).
  }
  lemma inside : c \add s < (year's2.days y \into \Nat0.Fast).
  {
    euclid &c \add &s
      <  &c \add (month's1.days &y &m \into \Nat0.Fast)    per &upper
      <= (year's2.days &y \into \Nat0.Fast)         per months.boundedness &y &m.
  }
  match (calendar.boundedness &y (&c \add &s) &inside) with | started before end.
  lemma same : month.after.days y (c \add s) = m.
  {
    match (&m <=> (month.after.days &y (&c \add &s))) with | | | end |- order.
    - let proof through := months.monotonicity &y &m (month.after.days &y (&c \add &s)) &order.
      euclid days.before.month &y &m \add (month's1.days &y &m \into \Nat0.Fast)
        <= days.before.month &y (month.after.days &y (&c \add &s))   per &through
        <= &c \add &s                                                per &started
        <  &c \add (month's1.days &y &m \into \Nat0.Fast)                per &upper
        |- loop.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &loop.
      ex (Nat0.Law.order.strict.irreflexivity _ &loop) quodlibet.
    - match (Ordered.Law.comparison.specification &m (month.after.days &y (&c \add &s)))
        with | _ equality end.
      ipso (modus aequans &equality, &order).
    - lemma reversed : ((month.after.days y (c \add s)) <=> m) = Comparison.Less.
      {
        leibniz
          -> (Ordered.Law.comparison.antisymmetry (month.after.days &y (&c \add &s)) &m),
          -> &order
          in |- *.
        quod idem est.
      }
      let proof through := months.monotonicity &y (month.after.days &y (&c \add &s)) &m &reversed.
      euclid days.before.month &y (month.after.days &y (&c \add &s))
              \add (month's1.days &y (month.after.days &y (&c \add &s)) \into \Nat0.Fast)
        <= &c         per &through
        <= &c \add &s    per &lower
        <  days.before.month &y (month.after.days &y (&c \add &s))
            \add (month's1.days &y (month.after.days &y (&c \add &s)) \into \Nat0.Fast)   per &before
        |- loop.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &loop.
      ex (Nat0.Law.order.strict.irreflexivity _ &loop) quodlibet.
  }
  lemma day : Nat0.Fast.successor (Nat0.Fast.sub.saturating (c \add s) c) = d.
  {
    leibniz (Nat0.Fast.Law.addition.commutativity &c &s) in |- *.
    lemma inverted : Nat0.Fast.sub.saturating (s \add c) c = s.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
    }
    leibniz &inverted in |- *.
    lemma lifted : (Nat0.Fast.successor s) \into \Nat0.Fast = (d \into \Nat0.Fast).
    {
      leibniz
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation (Nat0.Fast.successor &s)),
        -> (Nat0.Fast.Law.conversion.from.nat.fast.computation &d)
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &restored |- *.
      leibniz (Nat0.Law.successor.specification (&s \into \Nat0)) in |- *.
      ipso &restored.
    }
    let proof f
      : Nat0.Fast.successor s = d
      := congru (\fun (z : \Nat0.Fast) . match z with | Nat0.Fast.Zero
        => 1 | Nat0.Fast.Positive p => p end),
          &lifted.
    ipso &f.
  }
  lemma pair
    : calendar y (c \add s)
      = ((month.after.days y (c \add s)) \product
        (Nat0.Fast.successor
          (Nat0.Fast.sub.saturating (c \add s)
            (days.before.month y (month.after.days y (c \add s)))))).
  {
    quod idem est.
  }
  leibniz
    -> &pair,
    -> &same
    in |- *.
  let &c in |- *.
  leibniz &day in |- *.
  quod idem est.
Qed.

(* The days before the month the search finds, and the days of that month
 * before the date, are the days the search started from.
 *)
(* Date.Law.calendar.reconstruction *)
Theorem reconstruction
  : \forall (y : Year) (days : Days),
      days < (year's2.days y \into \Nat0.Fast)
      -> days.before.month y (month.after.days y days)
          \add Nat0.Fast.sub.saturating (day.after.days y days \into \Nat0.Fast) 1%nat0_fast_decimal
        = days.
Proof.
  intros y days h.
  match (calendar.boundedness &y &days &h) with | started _ end.
  lemma facto
    : days.before.month y (month.after.days y days)
        \add Nat0.Fast.sub.saturating
            ((Nat0.Fast.successor
              (Nat0.Fast.sub.saturating days (days.before.month y (month.after.days y days))))
              \into \Nat0.Fast)
            1%nat0_fast_decimal
      = days.
  {
    lemma restored
      : days.before.month y (month.after.days y days)
        \add Nat0.Fast.sub.saturating days (days.before.month y (month.after.days y days))
        = days.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &started |- *.
      ipso (Nat0.Law.subtraction.saturating.specification &started).
    }
    let s := Nat0.Fast.sub.saturating days (days.before.month y (month.after.days y days))
      in &restored |- *.
    let proof s := &s.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (Nat0.Fast.successor &s))
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &restored |- *.
    leibniz
      -> (Nat0.Law.successor.specification (&s \into \Nat0)),
      -> (Nat0.Law.subtraction.saturating.inversion.addition
        (&s \into \Nat0) 1%n0)
      in |- *.
    ipso &restored.
  }
  ipso facto.
Qed.

End calendar. (* Date.Law.calendar *)

Module division. (* Date.Law.division *)

Module clamped. (* Date.Law.division.clamped *)

Module remainder. (* Date.Law.division.clamped.remainder *)

(* The remainder is below [d], except when [r] is [4 \mul d], the one case the
 * clamp changes.
 *)
(* Date.Law.division.clamped.remainder.boundedness *)
Lemma boundedness
  : \forall (r : \Nat0.Fast) (d : \Nat.Fast),
      r < (4%nat0_fast_decimal \mul (d \into \Nat0.Fast)) \add 1%nat0_fast_decimal
      -> \pi_2 (divide.euclidean.clamped.three r d) < (d \into \Nat0.Fast)
        \Disjunction (r = 4%nat0_fast_decimal \mul (d \into \Nat0.Fast)
          \Conjunction \pi_2 (divide.euclidean.clamped.three r d) = (d \into \Nat0.Fast)
          \Conjunction \pi_1 (divide.euclidean.clamped.three r d) = 3%nat0_fast_decimal).
Proof.
  intros r d h.
  lemma discreteness
    : \forall (x : \Nat0.Fast) (y : \Nat0.Fast), x < y \add 1%nat0_fast_decimal -> x <= y.
  {
    intros x y g.
    match (Ordered.trichotomy x y) with | smaller | rest end.
    - disj _, &smaller.
    - match &rest with | same | greater end.
      + disj &same, _.
      + mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &greater, &g.
        let proof after := Nat0.Law.order.succession _ _ &greater.
        let proof loop := Closure.Reflexive.Law.left.absorption &after &g.
        ex (Nat0.Law.order.strict.irreflexivity _ &loop) quodlibet.
  }
  unfold divide.euclidean.clamped.three in |- *.
  unfold \pi_1, \pi_2, (\min) in |- *.
  lemma reconstruction : ((r \div d) \mul (d \into \Nat0.Fast)) \add (r \modulo d) = r.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Nat0.Law.division.specification (&r \into \Nat0)
      (&d \into \Nat))
    with | facto _ end.
    ipso &facto.
  }
  lemma bounded : r \modulo d < (d \into \Nat0.Fast).
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Nat0.Law.division.specification (&r \into \Nat0)
      (&d \into \Nat))
    with | _ facto end.
    ipso &facto.
  }
  lemma swapped : r = (r \modulo d) \add ((r \div d) \mul (d \into \Nat0.Fast)).
  {
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity (r \modulo d) ((r \div d) \mul (d \into \Nat0.Fast))),
      -> &reconstruction
      in |- *.
    quod idem est.
  }
  lemma remainder
    : Nat0.Fast.sub.saturating r ((r \div d) \mul (d \into \Nat0.Fast)) < (d \into \Nat0.Fast).
  {
    lemma inverted
      : Nat0.Fast.sub.saturating ((r \modulo d) \add ((r \div d) \mul (d \into \Nat0.Fast)))
        ((r \div d) \mul (d \into \Nat0.Fast))
        = r \modulo d.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
    }
    leibniz (symm &swapped) in &inverted.
    leibniz &inverted in |- *.
    ipso &bounded.
  }
  match (3%nat0_fast_decimal \precedes (r \div d)) with | true | false end |- c;
    try? [disj &remainder, _].
  let proof three := modus aequans (Ordered.reflection 3%nat0_fast_decimal (r \div d)), &c.
  lemma four : 3%nat0_fast_decimal \add 1%nat0_fast_decimal <= r \div d.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &three |- *.
    ipso (Nat0.Law.order.succession _ _ &three).
  }
  lemma scaled : (4%nat0_fast_decimal \mul (d \into \Nat0.Fast)) <= (r \div d) \mul (d \into \Nat0.Fast).
  {
    match &four with | same | smaller end.
    - leibniz (symm &same) in |- *.
      ipso ((refl (4%nat0_fast_decimal \mul (d \into \Nat0.Fast))) \disj _).
    - lemma f : (d \into \Nat0.Fast) \mul 4%nat0_fast_decimal < (d \into \Nat0.Fast) \mul (r \div d).
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &smaller |- *.
        ipso (Nat0.Law.multiplication.left.order.strict.monotonicity _ _ _ &smaller).
      }
      leibniz
        -> (Nat0.Fast.Law.multiplication.commutativity (&d \into \Nat0.Fast) 4%nat0_fast_decimal),
        -> (Nat0.Fast.Law.multiplication.commutativity (&d \into \Nat0.Fast) (r \div d))
        in &f.
      disj _, &f.
  }
  lemma widened : (r \div d) \mul (d \into \Nat0.Fast) <= r.
  {
    lemma f
      : (r \div d) \mul (d \into \Nat0.Fast) <= (r \modulo d) \add ((r \div d) \mul (d \into \Nat0.Fast)).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.addition.right.order.extensivity _ _).
    }
    leibniz (symm &swapped) in &f.
    ipso &f.
  }
  lemma equal : r = (4%nat0_fast_decimal \mul (d \into \Nat0.Fast)).
  {
    euclid (4%nat0_fast_decimal \mul (d \into \Nat0.Fast))
      <= (r \div d) \mul (d \into \Nat0.Fast)   per &scaled
      <= r              per &widened
      |- above.
    let proof facto
      := @Closure.Reflexive.Law.antisymmetry _ Nat0.Fast.LessThan _ r (4%nat0_fast_decimal \mul (d \into \Nat0.Fast))
      (&discreteness r (4%nat0_fast_decimal \mul (d \into \Nat0.Fast)) &h) &above.
    ipso facto.
  }
  lemma split
    : (4%nat0_fast_decimal \mul (d \into \Nat0.Fast))
      = (d \into \Nat0.Fast) \add (3%nat0_fast_decimal \mul (d \into \Nat0.Fast)).
  {
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition (d \into \Nat0.Fast)
      1%nat0_fast_decimal 3%nat0_fast_decimal) with | _ right end.
    match (Nat0.Fast.Law.multiplication.identity (d \into \Nat0.Fast)) with | left _ end.
    leibniz &left in &right.
    ipso &right.
  }
  lemma facto
    : r = (4%nat0_fast_decimal \mul (d \into \Nat0.Fast))
      \Conjunction Nat0.Fast.sub.saturating r (3%nat0_fast_decimal \mul (d \into \Nat0.Fast))
        = (d \into \Nat0.Fast)
      \Conjunction 3%nat0_fast_decimal = 3%nat0_fast_decimal.
  {
    divide et impera.
    - ipso &equal.
    - divide et impera.
      + leibniz
          -> &equal,
          -> &split
          in |- *.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
        ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
      + quod idem est.
  }
  disj _, &facto.
Qed.

End remainder. (* Date.Law.division.clamped.remainder *)

Module dividend. (* Date.Law.division.clamped.dividend *)

(* Date.Law.division.clamped.dividend.reconstruction *)
Lemma reconstruction
  : \forall (r : \Nat0.Fast) (d : \Nat.Fast),
      (\pi_1 (divide.euclidean.clamped.three r d) \mul (d \into \Nat0.Fast))
        \add \pi_2 (divide.euclidean.clamped.three r d)
        = r.
Proof.
  intros r d.
  unfold divide.euclidean.clamped.three in |- *.
  unfold \pi_1, \pi_2 in |- *.
  let q := \min (r \div d) 3%nat0_fast_decimal in |- *.
  lemma below : q <= r \div d.
  {
    ipso (Ordered.Law.minimum.left.projection (r \div d) 3%nat0_fast_decimal).
  }
  let proof q := &q.
  lemma scaled : q \mul (d \into \Nat0.Fast) <= (r \div d) \mul (d \into \Nat0.Fast).
  {
    match &below with | same | smaller end.
    - leibniz &same in |- *.
      ipso ((refl ((r \div d) \mul (d \into \Nat0.Fast))) \disj _).
    - lemma f : (d \into \Nat0.Fast) \mul q < (d \into \Nat0.Fast) \mul (r \div d).
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in &smaller |- *.
        ipso (Nat0.Law.multiplication.left.order.strict.monotonicity _ _ _ &smaller).
      }
      leibniz
        -> (Nat0.Fast.Law.multiplication.commutativity (&d \into \Nat0.Fast) &q),
        -> (Nat0.Fast.Law.multiplication.commutativity (&d \into \Nat0.Fast) (r \div d))
        in &f.
      disj _, &f.
  }
  lemma reconstruction : ((r \div d) \mul (d \into \Nat0.Fast)) \add (r \modulo d) = r.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Nat0.Law.division.specification (&r \into \Nat0)
      (&d \into \Nat))
    with | facto _ end.
    ipso &facto.
  }
  lemma widened : (r \div d) \mul (d \into \Nat0.Fast) <= r.
  {
    lemma f
      : (r \div d) \mul (d \into \Nat0.Fast) <= (r \modulo d) \add ((r \div d) \mul (d \into \Nat0.Fast)).
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.addition.right.order.extensivity _ _).
    }
    leibniz
      -> (Nat0.Fast.Law.addition.commutativity (r \modulo d) ((r \div d) \mul (d \into \Nat0.Fast))),
      -> &reconstruction
      in &f.
    ipso &f.
  }
  lemma within : q \mul (d \into \Nat0.Fast) <= r.
  {
    euclid &q \mul (d \into \Nat0.Fast)
      <= (r \div d) \mul (d \into \Nat0.Fast)   per &scaled
      <= r              per &widened.
  }
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &within |- *.
  ipso (Nat0.Law.subtraction.saturating.specification &within).
Qed.

End dividend. (* Date.Law.division.clamped.dividend *)

Module quotient. (* Date.Law.division.clamped.quotient *)

(* Date.Law.division.clamped.quotient.boundedness *)
Lemma boundedness
  : \forall (r : \Nat0.Fast) (d : \Nat.Fast),
      \pi_1 (divide.euclidean.clamped.three r d) <= 3%nat0_fast_decimal.
Proof.
  intros r d.
  unfold divide.euclidean.clamped.three in |- *.
  unfold \pi_1 in |- *.
  ipso (Ordered.Law.minimum.right.projection (r \div d) 3%nat0_fast_decimal).
Qed.

End quotient. (* Date.Law.division.clamped.quotient *)

End clamped. (* Date.Law.division.clamped *)

Module year. (* Date.Law.division.year *)

(* Only the last day of a quadrennium reaches day 365 of its year, and that
 * year is leap: it ends a quadrennium, and when it also ends a century, the
 * century is the last of a quadricentennium.
 *)
(* Date.Law.division.year.boundedness *)
Theorem boundedness
  : \forall (n : Days),
      \pi_2 (divide.euclidean.year n)
        < (year's2.days (Nat0.Fast.successor (\pi_1 (divide.euclidean.year n))) \into \Nat0.Fast).
Proof.
  intro n.
  lemma absorption
    : \forall (k : \Nat.Fast) (a : \Nat0.Fast) (b : \Nat0.Fast), (((k \into \Nat0.Fast) \mul a) \add b)
      \modulo k
      = b \modulo k.
  {
    intros k a b.
    lemma whole : (k \into \Nat0.Fast) \modulo k = 0%nat0_fast.
    {
      lemma sum
        : (1%nat0_fast_decimal \mul (k \into \Nat0.Fast)) \add 0%nat0_fast = (k \into \Nat0.Fast).
      {
        match (Nat0.Fast.Law.multiplication.identity (k \into \Nat0.Fast)) with | left _ end.
        leibniz &left in |- *.
        match (Nat0.Fast.Law.addition.identity (k \into \Nat0.Fast)) with | _ right end.
        ipso &right.
      }
      lemma below : 0%nat0_fast < (k \into \Nat0.Fast).
      {
        unfold Nat0.Fast.LessThan in |- *.
        exists &k.
        quod idem est.
      }
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &sum, &below |- *.
      match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &below)) with | _ r end.
      ipso &r.
    }
    lemma empty : 0%nat0_fast \modulo k = 0%nat0_fast.
    {
      quod idem est.
    }
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &whole, &empty |- *.
    let K := &k \into \Nat in &whole, &empty |- *.
    let A := &a \into \Nat0 in |- *.
    let B := &b \into \Nat0 in |- *.
    leibniz?
      (Nat0.Law.modulo.sum.left.absorption ((&k \into \Nat0.Fast \into \Nat0) \mul &A) &B &K),
      (Nat0.Law.modulo.product.left.absorption (&k \into \Nat0.Fast \into \Nat0) &A &K),
      &whole
      in |- *.
    match (Nat0.Law.multiplication.annihilativity &A) with | left _ end.
    leibniz
      -> &left,
      -> &empty,
      -> (Nat0.Law.addition.left.identity &B)
      in |- *.
    quod idem est.
  }
  lemma facto
    : \pi_2 (divide.euclidean.clamped.three
      (\pi_2 (divide.euclidean.clamped.three (n \modulo 146097) 36524) \modulo 1461) 365)
      < (year's2.days
          (Nat0.Fast.successor
            ((400%nat0_fast_decimal \mul (n \div 146097))
                \add (100%nat0_fast_decimal
                  \mul \pi_1 (divide.euclidean.clamped.three (n \modulo 146097) 36524))
                \add (4%nat0_fast_decimal
                  \mul (\pi_2 (divide.euclidean.clamped.three (n \modulo 146097) 36524)
                    \div 1461))
                \add \pi_1
                    (divide.euclidean.clamped.three
                      (\pi_2 (divide.euclidean.clamped.three (n \modulo 146097) 36524)
                        \modulo 1461)
                      365)))
          \into \Nat0.Fast).
  {
    let proof bounded400 := division_remainder_boundedness &n 146097%nat_fast_decimal.
    let proof clamped100
      := division.clamped.remainder.boundedness (n \modulo 146097) 36524 &bounded400.
    let q400 := n \div 146097 in |- *.
    let proof q400 := &q400.
    let r400 := n \modulo 146097 in &clamped100 |- *.
    let proof r400 := &r400.
    let C := divide.euclidean.clamped.three r400 36524 in &clamped100 |- *.
    let proof C := &C.
    let r100 := \pi_2 C in &clamped100 |- *.
    let proof r100 := &r100.
    let c := \pi_1 C in &clamped100 |- *.
    let proof c := &c.
    let proof e4 := division_dividend_reconstruction &r100 1461%nat_fast_decimal.
    let proof bounded4 := division_remainder_boundedness &r100 1461%nat_fast_decimal.
    let proof clamped4 := division.clamped.remainder.boundedness (r100 \modulo 1461) 365 &bounded4.
    let Y := divide.euclidean.clamped.three (r100 \modulo 1461) 365 in &clamped4 |- *.
    let proof Y := &Y.
    let r1 := \pi_2 Y in &clamped4 |- *.
    let proof r1 := &r1.
    let c1 := \pi_1 Y in &clamped4 |- *.
    let proof c1 := &c1.
    let q4 := r100 \div 1461 in &e4 |- *.
    let proof q4 := &q4.
    let r4 := r100 \modulo 1461 in &e4, &clamped4.
    let proof r4 := &r4.
    rm &Y &C &bounded400 &bounded4.
    lemma common_below_leap : (365 \into \Nat0.Fast) < (366 \into \Nat0.Fast).
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists 1.
      quod idem est.
    }
    match &clamped4 with | short | full end.
    - let y
        := Nat0.Fast.successor
          ((((400%nat0_fast_decimal \mul q400) \add (100%nat0_fast_decimal \mul c))
            \add (4%nat0_fast_decimal \mul q4))
            \add c1) in |- *.
      let proof y := &y.
      match (year.length.dichotomy &y) with | common | leap end.
      + leibniz &common in |- *.
        ipso &short.
      + leibniz &leap in |- *.
        ipso (Nat0.Fast.Law.order.strict.transitivity &short &common_below_leap).
    - match &full with | four_years rest end.
      match &rest with | last_day third end.
      leibniz
        -> &last_day,
        -> &third
        in |- *.
      lemma leap
        : test.leap (Nat0.Fast.successor
          ((((400%nat0_fast_decimal \mul q400) \add (100%nat0_fast_decimal \mul c))
            \add (4%nat0_fast_decimal \mul q4))
            \add 3%nat0_fast_decimal))
          = true.
      {
        unfold test.leap in |- *.
        unfold quadrennium's.years, century's.years, quadricentennium's.years in |- *.
        lemma specification
          : (Nat0.Fast.successor
              ((((400%nat0_fast_decimal \mul q400) \add (100%nat0_fast_decimal \mul c))
                \add (4%nat0_fast_decimal \mul q4))
                \add 3%nat0_fast_decimal)) \into \Nat0.Fast
            = ((((400%nat0_fast_decimal \mul q400) \add (100%nat0_fast_decimal \mul c))
              \add (4%nat0_fast_decimal \mul q4))
              \add 3%nat0_fast_decimal)
              \add 1%nat0_fast_decimal.
        {
          leibniz
            (Nat0.Fast.Law.conversion.from.nat.fast.computation
              (Nat0.Fast.successor
                (((((400%nat0_fast_decimal \mul &q400) \add (100%nat0_fast_decimal \mul &c))
                  \add (4%nat0_fast_decimal \mul &q4))
                  \add 3%nat0_fast_decimal))))
            in |- *.
          mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
          ipso (Nat0.Law.successor.specification _).
        }
        leibniz &specification in |- *.
        lemma shape
          : ((((400%nat0_fast_decimal \mul q400) \add (100%nat0_fast_decimal \mul c))
            \add (4%nat0_fast_decimal \mul q4))
            \add 3%nat0_fast_decimal)
            \add 1%nat0_fast_decimal
            = (400%nat0_fast_decimal \mul q400)
              \add ((100%nat0_fast_decimal \mul c)
                \add ((4%nat0_fast_decimal \mul q4) \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal))).
        {
          euclid ((((400%nat0_fast_decimal \mul &q400) \add (100%nat0_fast_decimal \mul &c))
            \add (4%nat0_fast_decimal \mul &q4))
            \add 3%nat0_fast_decimal)
            \add 1%nat0_fast_decimal
            = (((400%nat0_fast_decimal \mul &q400) \add (100%nat0_fast_decimal \mul &c))
              \add (4%nat0_fast_decimal \mul &q4))
              \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal)
                per Nat0.Fast.Law.addition.associativity
                      (((400%nat0_fast_decimal \mul &q400) \add (100%nat0_fast_decimal \mul &c))
                        \add (4%nat0_fast_decimal \mul &q4))
                        3%nat0_fast_decimal 1%nat0_fast_decimal
            = ((400%nat0_fast_decimal \mul &q400) \add (100%nat0_fast_decimal \mul &c))
              \add ((4%nat0_fast_decimal \mul &q4) \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal))
                per Nat0.Fast.Law.addition.associativity
                  ((400%nat0_fast_decimal \mul &q400) \add (100%nat0_fast_decimal \mul &c))
                  (4%nat0_fast_decimal \mul &q4) (3%nat0_fast_decimal \add 1%nat0_fast_decimal)
            = (400%nat0_fast_decimal \mul &q400)
              \add ((100%nat0_fast_decimal \mul &c)
                \add ((4%nat0_fast_decimal \mul &q4) \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal)))
                per Nat0.Fast.Law.addition.associativity (400%nat0_fast_decimal \mul &q400)
                  (100%nat0_fast_decimal \mul &c)
                  ((4%nat0_fast_decimal \mul &q4) \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal)).
        }
        leibniz &shape in |- *.
        let X
          := (100%nat0_fast_decimal \mul c)
            \add ((4%nat0_fast_decimal \mul q4) \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal)) in |- *.
        let N := (400%nat0_fast_decimal \mul q400) \add X in |- *.
        lemma y400 : N \modulo 400 = X \modulo 400.
        {
          ipso (&absorption 400 &q400 &X).
        }
        let proof y100
          : (N \modulo 400) \modulo 100 = N \modulo 100
          := modulo_nesting &N 100%nat_fast_decimal 4%nat_fast_decimal.
        leibniz &y400 in &y100.
        let proof outer100
          : (X \modulo 400) \modulo 100 = X \modulo 100
          := modulo_nesting &X 100%nat_fast_decimal 4%nat_fast_decimal.
        leibniz &outer100 in &y100.
        let proof y4
          : (N \modulo 100) \modulo 4 = N \modulo 4
          := modulo_nesting &N 4%nat_fast_decimal 25%nat_fast_decimal.
        leibniz (symm &y100) in &y4.
        let proof outer4
          : (X \modulo 100) \modulo 4 = X \modulo 4
          := modulo_nesting &X 4%nat_fast_decimal 25%nat_fast_decimal.
        leibniz &outer4 in &y4.
        let V := (4%nat0_fast_decimal \mul q4) \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal) in &X.
        lemma x100 : X \modulo 100 = V \modulo 100.
        {
          ipso (&absorption 100 &c &V).
        }
        lemma v4 : V \modulo 4 = 0%nat0_fast.
        {
          unfold &V in |- *.
          euclid ((4%nat0_fast_decimal \mul &q4) \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal))
            \modulo 4
            = (((4 \into \Nat0.Fast) \mul &q4) \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal))
              \modulo 4
                per definitionem
            = (3%nat0_fast_decimal \add 1%nat0_fast_decimal) \modulo 4
                per &absorption 4 &q4 (3%nat0_fast_decimal \add 1%nat0_fast_decimal)
            = 0%nat0_fast per definitionem.
        }
        lemma n4 : N \modulo 4 = 0%nat0_fast.
        {
          leibniz?
            &y4,
            &outer4,
            &x100
            in |- *.
          let proof nested
            : (V \modulo 100) \modulo 4 = V \modulo 4
            := modulo_nesting &V 4%nat_fast_decimal 25%nat_fast_decimal.
          leibniz
            -> &nested,
            -> &v4
            in |- *.
          quod idem est.
        }
        lemma n100 : N \modulo 100 = V \modulo 100.
        {
          leibniz?
            &y100,
            &x100
            in |- *.
          quod idem est.
        }
        leibniz
          -> &n4,
          -> &n100
          in |- *.
        leibniz &four_years in &e4.
        match &clamped100 with | inside | boundary end.
        - (* The quadrennium ends inside its century, so the year is not a
           * century year.
           *)
          leibniz (symm &e4) in &inside.
          lemma q4_below : q4 < 24%nat0_fast_decimal.
          {
            match (Ordered.trichotomy q4 24%nat0_fast_decimal) with | smaller | rest end.
            - ipso &smaller.
            - match &rest with | same | greater end.
              + leibniz &same in &inside.
                ex (Ordered.irreflexivity _ &inside) quodlibet.
              + lemma h
                  : (4%nat0_fast_decimal \mul 365%nat0_fast_decimal)
                    \add (1461%nat0_fast_decimal \mul 24%nat0_fast_decimal)
                    < (4%nat0_fast_decimal \mul 365%nat0_fast_decimal) \add (1461%nat0_fast_decimal \mul q4).
                {
                  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &greater |- *.
                  ipso
                    (Nat0.Law.addition.order.strict.monotonicity _ _ _
                      (Nat0.Law.multiplication.left.order.strict.monotonicity _ _ _ &greater)).
                }
                leibniz
                  -> (Nat0.Fast.Law.addition.commutativity
                    (4%nat0_fast_decimal \mul 365%nat0_fast_decimal) (1461%nat0_fast_decimal \mul &q4)),
                  -> (Nat0.Fast.Law.multiplication.commutativity 1461%nat0_fast_decimal &q4)
                  in &h.
                let proof loop := Nat0.Fast.Law.order.strict.transitivity &h &inside.
                ex (Ordered.irreflexivity _ &loop) quodlibet.
          }
          lemma v_below : V < 100%nat0_fast_decimal.
          {
            lemma h
              : (3%nat0_fast_decimal \add 1%nat0_fast_decimal) \add (4%nat0_fast_decimal \mul q4)
                < (3%nat0_fast_decimal \add 1%nat0_fast_decimal)
                  \add (4%nat0_fast_decimal \mul 24%nat0_fast_decimal).
            {
              mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &q4_below |- *.
              ipso
                (Nat0.Law.addition.order.strict.monotonicity _ _ _
                  (Nat0.Law.multiplication.left.order.strict.monotonicity _ _ _ &q4_below)).
            }
            leibniz
              -> (Nat0.Fast.Law.addition.commutativity (3%nat0_fast_decimal \add 1%nat0_fast_decimal)
                (4%nat0_fast_decimal \mul &q4)),
              -> (Nat0.Fast.Law.addition.commutativity (3%nat0_fast_decimal \add 1%nat0_fast_decimal)
                (4%nat0_fast_decimal \mul 24%nat0_fast_decimal))
              in &h.
            ipso &h.
          }
          lemma v_identity : V \modulo 100 = V.
          {
            mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &v_below |- *.
            ipso (Nat0.Law.modulo.identity _ _ &v_below).
          }
          leibniz &v_identity in |- *.
          unfold &V in |- *.
          let proof N := &N.
          let proof X := &X.
          let proof V := &V.
          match &q4 with | | p end;
            quod idem est.
        - (* The day is the last of a quadricentennium, so the year is
           * divisible by 400.
           *)
          match &boundary with | _ rest end.
          match &rest with | full_century third_century end.
          lemma q4_value : q4 = 24%nat0_fast_decimal.
          {
            leibniz &full_century in &e4.
            lemma within : (4%nat0_fast_decimal \mul 365%nat0_fast_decimal) < 1461%nat0_fast_decimal.
            {
              unfold Nat0.Fast.LessThan in |- *.
              exists 1.
              quod idem est.
            }
            lemma quotient : 36524%nat0_fast_decimal \div 1461 = q4.
            {
              mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e4, &within |- *.
              match (Nat0.Law.division.uniqueness _ _ _ _ (&e4 \conj &within)) with | facto _ end.
              ipso &facto.
            }
            leibniz (symm &quotient) in |- *.
            quod idem est.
          }
          leibniz &y400 in |- *.
          unfold &X, &V in |- *.
          leibniz
            -> &third_century,
            -> &q4_value
            in |- *.
          quod idem est.
      }
      unfold year's2.days in |- *.
      leibniz &leap in |- *.
      ipso &common_below_leap.
  }
  ipso facto.
Qed.

(* The year that [divide.euclidean.year] finds, taken apart by [days.before.year], gives
 * back the quotients it was built from, since each one is below its limit.
 *)
(* Date.Law.division.year.reconstruction *)
Theorem reconstruction
  : \forall (n : Days),
      days.before.year (Nat0.Fast.successor (\pi_1 (divide.euclidean.year n)))
        \add \pi_2 (divide.euclidean.year n)
        = n.
Proof.
  intro n.
  lemma scaled
    : \forall (k : \Nat.Fast) (a : \Nat0.Fast) (b : \Nat0.Fast), a <= b
      -> a \mul (k \into \Nat0.Fast) <= b \mul (k \into \Nat0.Fast).
  {
    intros k a b h.
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso ((refl (&b \mul (k \into \Nat0.Fast))) \disj _).
    - lemma f : (k \into \Nat0.Fast) \mul a < (k \into \Nat0.Fast) \mul b.
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in &smaller |- *.
        ipso (Nat0.Law.multiplication.left.order.strict.monotonicity _ _ _ &smaller).
      }
      leibniz
        -> (Nat0.Fast.Law.multiplication.commutativity (&k \into \Nat0.Fast) &a),
        -> (Nat0.Fast.Law.multiplication.commutativity (&k \into \Nat0.Fast) &b)
        in &f.
      disj _, &f.
  }
  lemma next : \forall (a : \Nat0.Fast) (b : \Nat0.Fast), a <= b -> a < b \add 1%nat0_fast_decimal.
  {
    intros a b h.
    lemma step : b < b \add 1%nat0_fast_decimal.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists 1.
      quod idem est.
    }
    euclid &a
      <= &b       per &h
      <  &b \add 1%nat0_fast_decimal   per &step.
  }
  lemma unique
    : \forall (m : \Nat0.Fast) (d : \Nat.Fast) (r : \Nat0.Fast),
        (r < (d \into \Nat0.Fast))%nat0_fast
        -> ((((m \mul (d \into \Nat0.Fast)) \add r) \div d = m))
          \Conjunction ((((m \mul (d \into \Nat0.Fast)) \add r) \modulo d = r)).
  {
    intros m d r h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &h.
    match (Nat0.Law.division.uniqueness _ _ (&m \into \Nat0) _ ((refl _) \conj &h))
    with | quotient remainder end.
    divide et impera.
    - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &quotient.
    - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &remainder.
  }
  lemma facto
    : let C
      := divide.euclidean.clamped.three (n \modulo quadricentennium's.days)
        century's.days in
      let Y
        := divide.euclidean.clamped.three (\pi_2 C \modulo quadrennium's.days)
          year's1.days.common in
      days.before.year
        (Nat0.Fast.successor
          (((quadricentennium's.years \into \Nat0.Fast) \mul (n \div quadricentennium's.days))
              \add ((century's.years \into \Nat0.Fast) \mul \pi_1 C)
              \add ((quadrennium's.years \into \Nat0.Fast) \mul (\pi_2 C \div quadrennium's.days))
              \add \pi_1 Y))
        \add \pi_2 Y
      = n.
  {
    intros C Y.
    let proof e400 := division_dividend_reconstruction &n quadricentennium's.days.
    let proof bounded400 := division_remainder_boundedness &n quadricentennium's.days.
    let proof rc := division.clamped.dividend.reconstruction (n \modulo quadricentennium's.days)
                      century's.days.
    let proof qc := division.clamped.quotient.boundedness (n \modulo quadricentennium's.days)
                      century's.days.
    let proof bc := division.clamped.remainder.boundedness (n \modulo quadricentennium's.days)
                      century's.days &bounded400.
    let &C in &rc, &qc, &bc.
    let q400 := n \div quadricentennium's.days in &e400 |- *.
    let proof q400 := &q400.
    let r400 := n \modulo quadricentennium's.days in &e400, &rc, &bc.
    let proof r400 := &r400.
    let c := \pi_1 C in &rc, &qc, &bc |- *.
    let proof c := &c.
    let r100 := \pi_2 C in &rc, &bc, &Y |- *.
    let proof r100 := &r100.
    let proof e4 := division_dividend_reconstruction &r100 quadrennium's.days.
    let proof bounded4 := division_remainder_boundedness &r100 quadrennium's.days.
    let proof ry := division.clamped.dividend.reconstruction (r100 \modulo quadrennium's.days)
                      year's1.days.common.
    let proof qy := division.clamped.quotient.boundedness (r100 \modulo quadrennium's.days)
                      year's1.days.common.
    let &Y in &ry, &qy.
    let q4 := r100 \div quadrennium's.days in &e4 |- *.
    let proof q4 := &q4.
    let r4 := r100 \modulo quadrennium's.days in &e4, &ry.
    let proof r4 := &r4.
    let c1 := \pi_1 Y in &ry, &qy |- *.
    let proof c1 := &c1.
    let r1 := \pi_2 Y in &ry |- *.
    let proof r1 := &r1.
    rm &C &Y &bounded400 &bounded4.
    lemma century_bounded : r100 <= (century's.days \into \Nat0.Fast).
    {
      match &bc with | below | rest end.
      - disj _, &below.
      - match &rest with | _ more end.
        match &more with | full _ end.
        disj &full, _.
    }
    lemma quadrennia_bounded : q4 <= 24%nat0_fast_decimal.
    {
      lemma part : q4 \mul (quadrennium's.days \into \Nat0.Fast) <= r100.
      {
        lemma f
          : q4 \mul (quadrennium's.days \into \Nat0.Fast)
            <= r4 \add (q4 \mul (quadrennium's.days \into \Nat0.Fast)).
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
          ipso (Nat0.Law.addition.right.order.extensivity _ _).
        }
        leibniz
          -> (Nat0.Fast.Law.addition.commutativity &r4
            (&q4 \mul (quadrennium's.days \into \Nat0.Fast))),
          -> &e4
          in &f.
        ipso &f.
      }
      match (Ordered.trichotomy q4 24%nat0_fast_decimal) with | smaller | rest end.
      - disj _, &smaller.
      - match &rest with | same | greater end.
        + disj &same, _.
        + lemma g : 24%nat0_fast_decimal \add 1%nat0_fast_decimal <= q4.
          {
            mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &greater |- *.
            ipso (Nat0.Law.order.succession _ _ &greater).
          }
          let proof h
            := &scaled quadrennium's.days (24%nat0_fast_decimal \add 1%nat0_fast_decimal) &q4 &g.
          euclid (24%nat0_fast_decimal \add 1%nat0_fast_decimal) \mul (quadrennium's.days \into \Nat0.Fast)
            <= &q4 \mul (quadrennium's.days \into \Nat0.Fast)   per &h
            <= &r100                                         per &part
            <= (century's.days \into \Nat0.Fast)           per &century_bounded
            |- chain.
          let proof t
            := modus aequans
              (Ordered.Law.order.reflection
                ((24%nat0_fast_decimal \add 1%nat0_fast_decimal)
                  \mul (quadrennium's.days \into \Nat0.Fast))
                  (century's.days \into \Nat0.Fast)),
              &chain.
          unfold century's.days, quadrennium's.days, year's1.days.leap, year's1.days.common
            in &t.
          ex &t quodlibet.
    }
    lemma antecedence : \forall (x : \Nat0.Fast), years.before (Nat0.Fast.successor x) = x.
    {
      intro x.
      unfold years.before in |- *.
      leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (Nat0.Fast.successor &x))
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      leibniz (Nat0.Law.successor.specification (&x \into \Nat0)) in |- *.
      ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
    }
    lemma years_below
      : (q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add c1 < (century's.years \into \Nat0.Fast).
    {
      lemma step
        : (q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add c1
          < (q4 \mul (quadrennium's.years \into \Nat0.Fast))
            \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal).
      {
        let proof right := &next &c1 3%nat0_fast_decimal &qy.
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &right |- *.
        ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &right).
      }
      lemma widen
        : (q4 \mul (quadrennium's.years \into \Nat0.Fast))
          \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal)
          <= (24%nat0_fast_decimal \mul (quadrennium's.years \into \Nat0.Fast))
            \add (3%nat0_fast_decimal \add 1%nat0_fast_decimal).
      {
        let proof left := &scaled quadrennium's.years &q4 24%nat0_fast_decimal &quadrennia_bounded.
        leibniz
          -> (Nat0.Fast.Law.addition.commutativity (&q4 \mul (quadrennium's.years \into \Nat0.Fast))
            (3%nat0_fast_decimal \add 1%nat0_fast_decimal)),
          -> (Nat0.Fast.Law.addition.commutativity
            (24%nat0_fast_decimal \mul (quadrennium's.years \into \Nat0.Fast))
            (3%nat0_fast_decimal \add 1%nat0_fast_decimal))
          in |- *.
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &left |- *.
        ipso (Nat0.Law.addition.order.monotonicity _ _ _ &left).
      }
      ipso (Closure.Reflexive.Law.right.absorption &step &widen).
    }
    lemma centuries_below
      : (c \mul (century's.years \into \Nat0.Fast))
        \add ((q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add c1)
        < (quadricentennium's.years \into \Nat0.Fast).
    {
      lemma step
        : (c \mul (century's.years \into \Nat0.Fast))
          \add ((q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add c1)
          < (c \mul (century's.years \into \Nat0.Fast)) \add (century's.years \into \Nat0.Fast).
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in &years_below |- *.
        ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &years_below).
      }
      lemma widen
        : (c \mul (century's.years \into \Nat0.Fast)) \add (century's.years \into \Nat0.Fast)
          <= (3%nat0_fast_decimal \mul (century's.years \into \Nat0.Fast))
            \add (century's.years \into \Nat0.Fast).
      {
        let proof left := &scaled century's.years &c 3%nat0_fast_decimal &qc.
        leibniz
          -> (Nat0.Fast.Law.addition.commutativity (&c \mul (century's.years \into \Nat0.Fast))
            (century's.years \into \Nat0.Fast)),
          -> (Nat0.Fast.Law.addition.commutativity
            (3%nat0_fast_decimal \mul (century's.years \into \Nat0.Fast))
            (century's.years \into \Nat0.Fast))
          in |- *.
        mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &left |- *.
        ipso (Nat0.Law.addition.order.monotonicity _ _ _ &left).
      }
      ipso (Closure.Reflexive.Law.right.absorption &step &widen).
    }
    lemma shape
      : ((quadricentennium's.years \into \Nat0.Fast) \mul q400)
        \add ((century's.years \into \Nat0.Fast) \mul c)
          \add ((quadrennium's.years \into \Nat0.Fast) \mul q4) \add c1
        = (q400 \mul (quadricentennium's.years \into \Nat0.Fast))
          \add ((c \mul (century's.years \into \Nat0.Fast))
            \add ((q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add c1)).
    {
      euclid ((quadricentennium's.years \into \Nat0.Fast) \mul &q400)
        \add ((century's.years \into \Nat0.Fast) \mul &c)
              \add ((quadrennium's.years \into \Nat0.Fast) \mul &q4) \add &c1
        = (((quadricentennium's.years \into \Nat0.Fast) \mul &q400)
          \add ((century's.years \into \Nat0.Fast) \mul &c))
              \add (((quadrennium's.years \into \Nat0.Fast) \mul &q4) \add &c1)
            per Nat0.Fast.Law.addition.associativity
                  (((quadricentennium's.years \into \Nat0.Fast) \mul &q400)
                    \add ((century's.years \into \Nat0.Fast) \mul &c))
                  ((quadrennium's.years \into \Nat0.Fast) \mul &q4) &c1
        = ((quadricentennium's.years \into \Nat0.Fast) \mul &q400)
              \add (((century's.years \into \Nat0.Fast) \mul &c)
                \add (((quadrennium's.years \into \Nat0.Fast) \mul &q4) \add &c1))
            per Nat0.Fast.Law.addition.associativity
                  ((quadricentennium's.years \into \Nat0.Fast) \mul &q400)
                    ((century's.years \into \Nat0.Fast) \mul &c)
                  (((quadrennium's.years \into \Nat0.Fast) \mul &q4) \add &c1)
        = (&q400 \mul (quadricentennium's.years \into \Nat0.Fast))
              \add ((&c \mul (century's.years \into \Nat0.Fast))
                \add ((&q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add &c1))
            per Nat0.Fast.Law.multiplication.commutativity
                  (quadricentennium's.years \into \Nat0.Fast) &q400,
                Nat0.Fast.Law.multiplication.commutativity (century's.years \into \Nat0.Fast) &c,
                Nat0.Fast.Law.multiplication.commutativity
                  (quadrennium's.years \into \Nat0.Fast) &q4.
    }
    leibniz &shape in |- *.
    unfold days.before.year in |- *.
    leibniz
      (&antecedence
        ((&q400 \mul (quadricentennium's.years \into \Nat0.Fast))
            \add ((&c \mul (century's.years \into \Nat0.Fast))
              \add ((&q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add &c1))))
      in |- *.
    match (&unique &q400 quadricentennium's.years
            ((&c \mul (century's.years \into \Nat0.Fast))
              \add ((&q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add &c1))
            &centuries_below)
      with | quadricentennia rest400 end.
    leibniz
      -> &quadricentennia,
      -> &rest400
      in |- *.
    match (&unique &c century's.years ((&q4 \mul (quadrennium's.years \into \Nat0.Fast)) \add &c1)
      &years_below)
      with | centuries rest100 end.
    leibniz
      -> &centuries,
      -> &rest100
      in |- *.
    match (&unique &q4 quadrennium's.years &c1 (&next &c1 3%nat0_fast_decimal &qy))
      with | quadrennia rest4 end.
    leibniz
      -> &quadrennia,
      -> &rest4
      in |- *.
    leibniz
      <- &e400,
      <- &rc,
      <- &e4,
      <- &ry
      in |- *.
    euclid ((quadricentennium's.days \into \Nat0.Fast) \mul &q400)
      \add ((century's.days \into \Nat0.Fast) \mul &c)
            \add ((quadrennium's.days \into \Nat0.Fast) \mul &q4)
              \add ((year's1.days.common \into \Nat0.Fast) \mul &c1) \add &r1
      = ((((quadricentennium's.days \into \Nat0.Fast) \mul &q400)
        \add ((century's.days \into \Nat0.Fast) \mul &c))
            \add ((quadrennium's.days \into \Nat0.Fast)
              \mul &q4)) \add (((year's1.days.common \into \Nat0.Fast) \mul &c1)
              \add &r1)
          per Nat0.Fast.Law.addition.associativity
                ((((quadricentennium's.days \into \Nat0.Fast) \mul &q400)
                  \add ((century's.days \into \Nat0.Fast) \mul &c))
                    \add ((quadrennium's.days \into \Nat0.Fast) \mul &q4))
                ((year's1.days.common \into \Nat0.Fast) \mul &c1) &r1
      = (((quadricentennium's.days \into \Nat0.Fast) \mul &q400)
        \add ((century's.days \into \Nat0.Fast) \mul &c))
            \add (((quadrennium's.days \into \Nat0.Fast) \mul &q4)
              \add (((year's1.days.common \into \Nat0.Fast) \mul &c1) \add &r1))
          per Nat0.Fast.Law.addition.associativity
                (((quadricentennium's.days \into \Nat0.Fast) \mul &q400)
                  \add ((century's.days \into \Nat0.Fast) \mul &c))
                ((quadrennium's.days \into \Nat0.Fast) \mul &q4)
                  (((year's1.days.common \into \Nat0.Fast) \mul &c1) \add &r1)
      = ((quadricentennium's.days \into \Nat0.Fast) \mul &q400)
        \add (((century's.days \into \Nat0.Fast) \mul &c)
            \add (((quadrennium's.days \into \Nat0.Fast) \mul &q4)
              \add (((year's1.days.common \into \Nat0.Fast) \mul &c1) \add &r1)))
          per Nat0.Fast.Law.addition.associativity
                ((quadricentennium's.days \into \Nat0.Fast) \mul &q400)
                  ((century's.days \into \Nat0.Fast) \mul &c)
                (((quadrennium's.days \into \Nat0.Fast) \mul &q4)
                  \add (((year's1.days.common \into \Nat0.Fast) \mul &c1) \add &r1))
      = (&q400 \mul (quadricentennium's.days \into \Nat0.Fast))
        \add ((&c \mul (century's.days \into \Nat0.Fast))
            \add ((&q4 \mul (quadrennium's.days \into \Nat0.Fast))
              \add ((&c1 \mul (year's1.days.common \into \Nat0.Fast)) \add &r1)))
          per Nat0.Fast.Law.multiplication.commutativity
                (quadricentennium's.days \into \Nat0.Fast) &q400,
              Nat0.Fast.Law.multiplication.commutativity (century's.days \into \Nat0.Fast) &c,
              Nat0.Fast.Law.multiplication.commutativity
                (quadrennium's.days \into \Nat0.Fast) &q4,
              Nat0.Fast.Law.multiplication.commutativity
                (year's1.days.common \into \Nat0.Fast) &c1.
  }
  ipso facto.
Qed.

End year. (* Date.Law.division.year *)

End division. (* Date.Law.division *)

End Law1. (* Date.Law *)
Import Law1.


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
Definition days := \fun (d1 : Date) (d2 : Date) .
  Bin.Signed.sub.nat0.fast (day.number d2) (day.number d1).

End between. (* Date.between *)

Module represent. (* Date.represent *)

Module unix. (* Date.represent.unix *)

(* The days from 1970-01-01 to [d], negative before it. *)
(* Date.represent.unix.day *)
(* [Date -> Bin.Signed] *)
Definition day := \fun (d : Date) . between.days epoch.unix d.

End unix. (* Date.represent.unix *)

End represent. (* Date.represent *)

Module interpret. (* Date.interpret *)

(* The date of day number [n]. It stands below [calendar.validity] and
 * [division.year.boundedness] because its constructor takes their proofs.
 *)
(* Date.interpret.days *)
(* [Days -> Date] *)
Definition days := \fun (n : Days) .
  let y := Nat0.Fast.successor (\pi_1 (divide.euclidean.year n)) in
  let days := \pi_2 (divide.euclidean.year n) in
  Date.introduction y
    (month.after.days y days)
    (day.after.days y days)
    (calendar.validity y days
    (division.year.boundedness n)).

(* The date that is day [d] of year [y], ISO 8601's ordinal date, [None] when
 * the year has fewer than [d] days. It stands below [calendar.ordinal.validity]
 * because its constructor takes that proof.
 *)
(* Date.interpret.ordinal *)
(* [Year -> Day -> Option Date] *)
Definition ordinal := \fun (y : Year) (d : Day) .
  Assert.guard (d \precedes_or_equal_to (year's2.days y))
    (\fun (a : Assert (d \precedes_or_equal_to (year's2.days y))) .
      let days := Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal in
      Date.introduction y (month.after.days y days) (day.after.days y days)
        (calendar.ordinal.validity y d a)).

Module unix. (* Date.interpret.unix *)

(* The date of Unix day [u], [None] before 0001-01-01. *)
(* Date.interpret.unix.day *)
(* [Bin.Signed -> Option Date] *)
Definition day := \fun (u : Bin.Signed) .
  interpret.days \map
    ((u \add (day.number epoch.unix \into Bin.Signed)) \into Option \Nat0.Fast).

End unix. (* Date.interpret.unix *)

End interpret. (* Date.interpret *)

Module add. (* Date.add *)

(* The date [k] days after [x]. *)
(* Date.add.days *)
(* [Date -> Days -> Date] *)
Definition days := \fun (x : Date) (k : Days) . interpret.days (day.number x \add k).

(* The date [k] months after [d], its day held at the length of the month it
 * lands in. The remainder by 12 always has a month, so the [None] case never
 * occurs, by [months.totality].
 *)
(* Date.add.months *)
(* [Date -> \Nat0.Fast -> Date] *)
Definition months := \fun (d : Date) (k : \Nat0.Fast) .
  let n := month.number d \add k in
  let y := Nat0.Fast.successor (n \div Month.year's.months) in
  let m :=
    match Month.interpret.nat0.fast (n \modulo Month.year's.months) with
    | Some m => m
    | None   => Month.January
    end in
  Date.introduction y m (\min (day d) (month's1.days y m)) (months.validity.clamping y m (day d)).

(* The date [k] years after [d], its day held at the length of its month in
 * the new year, so February 29 becomes February 28 in a common year.
 *)
(* Date.add.years *)
(* [Date -> \Nat0.Fast -> Date] *)
Definition years := \fun (d : Date) (k : \Nat0.Fast) .
  let y := Nat0.Fast.successor (years.before (year d) \add k) in
  Date.introduction y (month d) (\min (day d) (month's1.days y (month d)))
    (months.validity.clamping y (month d) (day d)).

End add. (* Date.add *)

Module sub. (* Date.sub *)

(* The date [k] days before [x], [None] when it would fall before 0001-01-01. *)
(* Date.sub.days *)
(* [Date -> Days -> Option Date] *)
Definition days := \fun (x : Date) (k : Days) .
  match (k \precedes_or_equal_to (day.number x)) with
  | true  => Some (interpret.days (Nat0.Fast.sub.saturating (day.number x) k))
  | false => None
  end.

End sub. (* Date.sub *)

Module next. (* Date.next *)

(* Date.next.day *)
(* [Date -> Date] *)
Definition day := \fun (d : Date) . add.days d 1%nat0_fast_decimal.

End next. (* Date.next *)

Module previous. (* Date.previous *)

(* Date.previous.day *)
(* [Date -> Option Date] *)
Definition day := \fun (d : Date) . sub.days d 1%nat0_fast_decimal.

End previous. (* Date.previous *)

Module month's2. (* Date.month's *)

Module first. (* Date.month's.first *)

(* Date.month's.first.day *)
(* [Date -> Date] *)
Definition day := \fun (d : Date) .
  Date.introduction (year d) (month d) 1 (months.validity.minimum (year d) (month d)).

End first. (* Date.month's.first *)

Module last. (* Date.month's.last *)

(* Date.month's.last.day *)
(* [Date -> Date] *)
Definition day := \fun (d : Date) .
  Date.introduction (year d) (month d) (month's1.days (year d) (month d))
    (months.validity.maximum (year d) (month d)).

End last. (* Date.month's.last *)

End month's2. (* Date.month's *)

Module month's := month's1 <+ month's2. (* Date.month's *)

Module year's4. (* Date.year's *)

Module first. (* Date.year's.first *)

(* Date.year's.first.day *)
(* [Date -> Date] *)
Definition day := \fun (d : Date) .
  Date.introduction (year d) Month.January 1 (months.validity.minimum (year d) Month.January).

End first. (* Date.year's.first *)

Module last. (* Date.year's.last *)

(* Date.year's.last.day *)
(* [Date -> Date] *)
Definition day := \fun (d : Date) .
  Date.introduction (year d) Month.December (month's.days (year d) Month.December)
    (months.validity.maximum (year d) Month.December).

End last. (* Date.year's.last *)

End year's4. (* Date.year's *)

Module year's := year's1 <+ year's2 <+ year's3 <+ year's4. (* Date.year's *)

Module Law2. (* Date.Law *)

Module equality. (* Date.Law.equality *)

(* Date.Law.equality.reflection *)
Theorem reflection : \forall (x1 : Date) (x2 : Date), equal_to x1 x2 = true \Biconditional x1 = x2.
Proof.
  intros x1 x2.
  unfold equal_to in |- *.
  let proof r
    := Setoid.Decidable.reflection
        ((year &x1) \product ((month &x1) \product (day &x1)))
        ((year &x2) \product ((month &x2) \product (day &x2))).
  divide et impera.
  - intro c.
    let proof same := modus aequans &r, &c.
    match (Product.Law.injectivity &same) : Conjunction with
    | introduction ey rest
    end.
    match (Product.Law.injectivity &rest) : Conjunction with | introduction em ed end.
    ipso (extensionality &x1 &x2 &ey &em &ed).
  - intro e.
    leibniz &e in |- *.
    ipso (Setoid.Decidable.Law.equality.reflexivity _).
Qed.

End equality. (* Date.Law.equality *)

Module order. (* Date.Law.order *)

Module strict. (* Date.Law.order.strict *)

(* Date.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : Date), \neg (x < x)%date.
Proof.
  intro x.
  unfold Precedes in |- *.
  ipso (Ordered.irreflexivity _).
Qed.

(* Date.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {x1 : Date} {x2 : Date} {x3 : Date},
      (x1 < x2)%date -> (x2 < x3)%date -> (x1 < x3)%date.
Proof.
  intros x1 x2 x3 h1 h2.
  unfold Precedes in &h1, &h2 |- *.
  ipso (Ordered.transitivity _ _ _ &h1 &h2).
Qed.

(* Date.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (x1 : Date) (x2 : Date), (x1 < x2)%date \Disjunction x1 = x2
    \Disjunction (x2 < x1)%date.
Proof.
  intros x1 x2.
  unfold Precedes in |- *.
  let proof t
    := Ordered.trichotomy
        ((year &x1) \product ((month &x1) \product (day &x1)))
        ((year &x2) \product ((month &x2) \product (day &x2))).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj &less, _.
  - match &rest : Disjunction with | introduction_left same | introduction_right greater end.
    + match (Product.Law.injectivity &same)
        : Conjunction with | introduction ey rest' end.
      match (Product.Law.injectivity &rest') : Conjunction with
      | introduction em ed
      end.
      disj _, ((extensionality &x1 &x2 &ey &em &ed) \disj _).
    + disj _, (_ \disj &greater).
Qed.

(* Date.Law.order.strict.reflection *)
Theorem reflection
  : \forall (x1 : Date) (x2 : Date), precedes x1 x2 = true \Biconditional (x1 < x2)%date.
Proof.
  intros x1 x2.
  unfold precedes, Precedes in |- *.
  ipso (Ordered.reflection _ _).
Qed.

End strict. (* Date.Law.order.strict *)

End order. (* Date.Law.order *)

Module ordinal. (* Date.Law.ordinal *)

(* Date.Law.ordinal.decomposition *)
Theorem decomposition
  : \forall (d : Date), (year's.day d \into \Nat0.Fast)
    = days.before.month (year d) (month d) \add (day d \into \Nat0.Fast).
Proof.
  intro d.
  unfold year's.day in |- *.
  match (days.before.month (year &d) (month &d)) with | | p end; quod idem est.
Qed.

(* Date.Law.ordinal.boundedness *)
Theorem boundedness
  : \forall (d : Date), (year's.day d \into \Nat0.Fast) <= (year's.days (year d) \into \Nat0.Fast).
Proof.
  intro d.
  leibniz (ordinal.decomposition &d) in |- *.
  match &d with | introduction y m d a end.
  unfold year, month, day in |- *.
  unfold test.valid in &a.
  let proof t := modus aequans (Assert.Law.specification _), &a.
  let proof b := modus aequans (Ordered.Law.order.reflection &d (month's.days &y &m)), &t.
  lemma widened : (d \into \Nat0.Fast) <= (month's.days y m \into \Nat0.Fast).
  {
    match &b with | e | s end.
    - ipso ((congru (\into \Nat0.Fast), &e) \disj _).
    - match &s with | k e end.
      lemma facto : (d \into \Nat0.Fast) < (month's.days y m \into \Nat0.Fast).
      {
        unfold Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru (\into \Nat0.Fast), &e).
      }
      disj _, &facto.
  }
  lemma shifted
    : days.before.month y m \add (d \into \Nat0.Fast)
      <= days.before.month y m \add (month's.days y m \into \Nat0.Fast).
  {
    match &widened with | e | s end.
    - leibniz &e in |- *.
      ipso ((refl (days.before.month &y &m \add (month's.days &y &m \into \Nat0.Fast))) \disj _).
    - lemma strict
        : days.before.month y m \add (d \into \Nat0.Fast)
          < days.before.month y m \add (month's.days y m \into \Nat0.Fast).
      {
        mutatis mutandis (\Nat0.Fast -> \Nat0) in &s |- *.
        ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &s).
      }
      disj _, &strict.
  }
  euclid days.before.month &y &m \add (d \into \Nat0.Fast)
    <= days.before.month &y &m \add (month's.days &y &m \into \Nat0.Fast)   per &shifted
    <= (year's.days &y \into \Nat0.Fast)              per months.boundedness &y &m.
Qed.

(* The guard of [interpret.ordinal] holds by [ordinal.boundedness],
 * and the month search finds the date back by [calendar.inversion].
 *)
(* Date.Law.ordinal.section *)
Theorem section : \forall (d : Date), interpret.ordinal (year d) (year's.day d) = Some d.
Proof.
  intro d.
  match &d with | introduction y m d a end.
  let X := introduction y m d a in |- *.
  lemma within : Assert ((year's.day X) \precedes_or_equal_to (year's.days y)).
  {
    let proof bounded
      : (year's.day X \into \Nat0.Fast) <= (year's.days y \into \Nat0.Fast)
      := ordinal.boundedness &X.
    let proof checked
      := modus aequans
        (Ordered.Law.order.reflection
          (year's.day &X \into \Nat0.Fast) (year's.days &y \into \Nat0.Fast)),
        &bounded.
    ipso (modus aequans (Assert.Law.specification _), &checked).
  }
  lemma located
    : calendar y (Nat0.Fast.sub.saturating (year's.day X \into \Nat0.Fast) 1%nat0_fast_decimal) = (m \product d).
  {
    lemma days
      : Nat0.Fast.sub.saturating (year's.day X \into \Nat0.Fast) 1%nat0_fast_decimal
        = days.before.month y m \add Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal.
    {
      let proof decomposed
        : (year's.day X \into \Nat0.Fast) = days.before.month y m \add (d \into \Nat0.Fast)
        := ordinal.decomposition &X.
      leibniz &decomposed in |- *.
      leibniz (symm (year.antecedence.restoration &d)) in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      let u := (days.before.month &y &m) \into \Nat0 in |- *.
      let v := (years.before &d) \into \Nat0 in |- *.
      euclid (Nat0.sub.saturating (&u \add (&v \add 1)) 1)%n0
        = (Nat0.sub.saturating ((&u \add &v) \add 1) 1)%n0
            per Nat0.Law.addition.associativity &u &v 1%n0
        = (&u \add &v)
            per Nat0.Law.subtraction.saturating.inversion.addition (&u \add &v) 1%n0
        = (&u \add Nat0.sub.saturating (&v \add 1) 1)%n0
            per Nat0.Law.subtraction.saturating.inversion.addition &v 1%n0.
    }
    leibniz &days in |- *.
    ipso (calendar.inversion &y &m &d &a).
  }
  let proof month_found
    : month.after.days y (Nat0.Fast.sub.saturating (year's.day X \into \Nat0.Fast) 1%nat0_fast_decimal) = m
    := congru \pi_1, &located.
  let proof day_found
    : day.after.days y (Nat0.Fast.sub.saturating (year's.day X \into \Nat0.Fast) 1%nat0_fast_decimal) = d
    := congru \pi_2, &located.
  lemma same
    : Date.introduction y
        (month.after.days y (Nat0.Fast.sub.saturating (year's.day X \into \Nat0.Fast) 1%nat0_fast_decimal))
        (day.after.days y (Nat0.Fast.sub.saturating (year's.day X \into \Nat0.Fast) 1%nat0_fast_decimal))
        (calendar.ordinal.validity y (year's.day X) within)
      = X.
  {
    ipso
      (extensionality
        (Date.introduction &y
          (month.after.days &y (Nat0.Fast.sub.saturating (year's.day &X \into \Nat0.Fast) 1%nat0_fast_decimal))
          (day.after.days &y (Nat0.Fast.sub.saturating (year's.day &X \into \Nat0.Fast) 1%nat0_fast_decimal))
          (calendar.ordinal.validity &y (year's.day &X) &within))
        &X (refl _) &month_found &day_found).
  }
  lemma facto : year X = y.
  {
    quod idem est.
  }
  unfold interpret.ordinal in |- *.
  leibniz &facto in |- *.
  ipso (trans (Assert.Law.guarding.evaluation _ _ &within), (congru Some, &same)).
Qed.

End ordinal. (* Date.Law.ordinal *)

Module validity. (* Date.Law.validity *)

(* The constructor's proof, read as an order between numbers. *)
(* Date.Law.validity.boundedness *)
Theorem boundedness
  : \forall (d : Date), (day d \into \Nat0.Fast) <= (month's.days (year d) (month d) \into \Nat0.Fast).
Proof.
  intro d.
  match &d with | introduction y m d a end.
  unfold year, month, day in |- *.
  unfold test.valid in &a.
  let proof t := modus aequans (Assert.Law.specification _), &a.
  let proof b := modus aequans (Ordered.Law.order.reflection &d (month's.days &y &m)), &t.
  match &b with | e | s end.
  - ipso ((congru (\into \Nat0.Fast), &e) \disj _).
  - match &s with | k e end.
    lemma facto : (d \into \Nat0.Fast) < (month's.days y m \into \Nat0.Fast).
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists &k.
      ipso (congru (\into \Nat0.Fast), &e).
    }
    disj _, &facto.
Qed.

End validity. (* Date.Law.validity *)

Module number. (* Date.Law.number *)

(* One more than the day number counts the days before the year and the
 * days of the year up to and including the date.
 *)
(* Date.Law.number.decomposition *)
Theorem decomposition
  : \forall (d : Date), day.number d \add 1%nat0_fast_decimal
    = days.before.year (year d) \add (year's.day d \into \Nat0.Fast).
Proof.
  intro d.
  unfold day.number in |- *.
  leibniz (ordinal.decomposition &d) in |- *.
  leibniz
    (Nat0.Fast.Law.addition.associativity
      (days.before.year (year &d) \add days.before.month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d \into \Nat0.Fast) 1%nat0_fast_decimal) 1%nat0_fast_decimal)
    in |- *.
  lemma restored
    : Nat0.Fast.sub.saturating (day d \into \Nat0.Fast) 1%nat0_fast_decimal \add 1%nat0_fast_decimal
      = (day d \into \Nat0.Fast).
  {
    ipso (year.antecedence.restoration (day &d)).
  }
  leibniz &restored in |- *.
  leibniz
    (Nat0.Fast.Law.addition.associativity
      (days.before.year (year &d)) (days.before.month (year &d) (month &d))
      (day &d \into \Nat0.Fast))
    in |- *.
  quod idem est.
Qed.

(* The day number lies within its year: from the days before the year up to,
 * not including, the days before the next one.
 *)
(* Date.Law.number.boundedness *)
Theorem boundedness
  : \forall (d : Date),
      days.before.year (year d) <= day.number d
      \Conjunction day.number d < days.before.year (year d \add 1)%nat_fast.
Proof.
  intro d.
  divide et impera.
  - unfold day.number in |- *.
    leibniz
      -> (Nat0.Fast.Law.addition.associativity
        (days.before.year (year &d)) (days.before.month (year &d) (month &d))
        (Nat0.Fast.sub.saturating (day &d \into \Nat0.Fast) 1%nat0_fast_decimal)),
      -> (Nat0.Fast.Law.addition.commutativity
        (days.before.year (year &d))
        (days.before.month (year &d) (month &d) \add Nat0.Fast.sub.saturating (day &d \into \Nat0.Fast) 1%nat0_fast_decimal))
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    ipso (Nat0.Law.addition.right.order.extensivity _ _).
  - leibniz (year.succession (year &d)) in |- *.
    lemma raised
      : day.number d \add 1%nat0_fast_decimal
        <= days.before.year (year d) \add (year's.days (year d) \into \Nat0.Fast).
    {
      leibniz (number.decomposition &d) in |- *.
      let proof bounded := ordinal.boundedness &d.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &bounded |- *.
      ipso (Nat0.Law.addition.order.monotonicity _ _ _ &bounded).
    }
    lemma step : day.number d < day.number d \add 1%nat0_fast_decimal.
    {
      unfold Nat0.Fast.LessThan in |- *.
      exists 1.
      quod idem est.
    }
    ipso (Closure.Reflexive.Law.right.absorption &step &raised).
Qed.

(* An earlier date has the smaller day number: by an earlier year, the
 * earlier date's year ends no later than the later year begins; by an
 * earlier month of the same year, its month ends no later than the later
 * month begins; by an earlier day of the same month, it is a smaller day.
 *)
(* Date.Law.number.monotonicity *)
Theorem monotonicity
  : \forall (d1 : Date) (d2 : Date), Precedes d1 d2
    -> Nat0.Fast.LessThan (day.number d1) (day.number d2).
Proof.
  intros d1 d2 h.
  unfold Precedes in &h.
  lemma cancelled
    : \forall (a : \Nat0.Fast) (b : \Nat0.Fast), a \add 1%nat0_fast_decimal < b \add 1%nat0_fast_decimal
      -> a < b.
  {
    intros a b g.
    unfold Nat0.Fast.LessThan in &g |- *.
    match &g with | k e end.
    exists &k.
    leibniz?
      (Nat0.Fast.Law.addition.associativity &a 1%nat0_fast_decimal (Nat0.Fast.Positive &k)),
      (Nat0.Fast.Law.addition.commutativity 1%nat0_fast_decimal (Nat0.Fast.Positive &k)),
      (Nat0.Fast.Law.addition.associativity &a (Nat0.Fast.Positive &k) 1%nat0_fast_decimal)
      in &e.
    match (Nat0.Fast.Law.addition.cancellativity (&a \add Nat0.Fast.Positive &k)
      1%nat0_fast_decimal &b) with
    | _ right
    end.
    ipso (&right &e).
  }
  lemma widened
    : \forall (n1 : \Nat.Fast) (n2 : \Nat.Fast),
        (n1 < n2)%nat_fast -> (n1 \into \Nat0.Fast) < (n2 \into \Nat0.Fast).
  {
    intros n1 n2 g.
    match &g with | k e end.
    unfold Nat0.Fast.LessThan in |- *.
    exists &k.
    ipso (congru (\into \Nat0.Fast), &e).
  }
  lemma ordered
    : days.before.year (year d1) \add (year's.day d1 \into \Nat0.Fast)
      < days.before.year (year d2) \add (year's.day d2 \into \Nat0.Fast).
  {
    match &d1 with | introduction y1 m1 d1 a1 end.
    match &d2 with | introduction y2 m2 d2 a2 end.
    unfold Product.Precedes, year, month, day in &h.
    unfold \pi_1, \pi_2 in &h.
    match &h : Disjunction with | introduction_left earlier | introduction_right rest end.
    - match &earlier with | k e end.
      let proof through := ordinal.boundedness (introduction &y1 &m1 &d1 &a1).
      lemma first
        : days.before.year y1 \add (year's.day (introduction y1 m1 d1 a1) \into \Nat0.Fast)
          <= days.before.year y1 \add (year's.days y1 \into \Nat0.Fast).
      {
        match &through with | same | smaller end.
        - leibniz &same in |- *.
          ipso ((refl (days.before.year &y1 \add (year's.days &y1 \into \Nat0.Fast))) \disj _).
        - lemma strict
            : days.before.year y1 \add (year's.day (introduction y1 m1 d1 a1) \into \Nat0.Fast)
              < days.before.year y1 \add (year's.days y1 \into \Nat0.Fast).
          {
            mutatis mutandis (\Nat0.Fast -> \Nat0) in &smaller |- *.
            ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &smaller).
          }
          disj _, &strict.
      }
      lemma second
        : days.before.year y1 \add (year's.days y1 \into \Nat0.Fast) <= days.before.year y2.
      {
        leibniz (symm &e) in |- *.
        ipso (year.monotonicity &y1 &k).
      }
      lemma third
        : days.before.year y2
          < days.before.year y2 \add (year's.day (introduction y2 m2 d2 a2) \into \Nat0.Fast).
      {
        match (Nat0.Fast.Law.addition.identity (days.before.year &y2)) with | _ plus_zero end.
        lemma positive : 0%nat0_fast < (year's.day (introduction y2 m2 d2 a2) \into \Nat0.Fast).
        {
          unfold Nat0.Fast.LessThan in |- *.
          exists (year's.day (introduction &y2 &m2 &d2 &a2)).
          quod idem est.
        }
        lemma s
          : days.before.year y2 \add 0%nat0_fast
            < days.before.year y2 \add (year's.day (introduction y2 m2 d2 a2) \into \Nat0.Fast).
        {
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &positive |- *.
          ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &positive).
        }
        leibniz &plus_zero in &s.
        ipso &s.
      }
      euclid days.before.year &y1 \add (year's.day (introduction &y1 &m1 &d1 &a1) \into \Nat0.Fast)
        <= days.before.year &y1 \add (year's.days &y1 \into \Nat0.Fast)
          per &first
        <= days.before.year &y2
          per &second
        <  days.before.year &y2 \add (year's.day (introduction &y2 &m2 &d2 &a2) \into \Nat0.Fast)
          per &third.
    - match &rest : Conjunction with | introduction ey later end.
      match &ey with | end.
      lemma inner
        : days.before.month y1 m1 \add (d1 \into \Nat0.Fast)
          < days.before.month y1 m2 \add (d2 \into \Nat0.Fast).
      {
        match &later : Disjunction with | introduction_left mless | introduction_right mrest end.
        + let proof cm
            := modus aequans (Ordered.Law.comparison.strict.specification &m1 &m2), &mless.
          lemma valid : (d1 \into \Nat0.Fast) <= (month's.days y1 m1 \into \Nat0.Fast).
          {
            ipso (validity.boundedness (introduction &y1 &m1 &d1 &a1)).
          }
          lemma first
            : days.before.month y1 m1 \add (d1 \into \Nat0.Fast)
              <= days.before.month y1 m1 \add (month's.days y1 m1 \into \Nat0.Fast).
          {
            match &valid with | same | smaller end.
            - leibniz &same in |- *.
              ipso ((refl (days.before.month &y1 &m1 \add (month's.days &y1 &m1 \into \Nat0.Fast)))
                \disj _).
            - lemma strict
                : days.before.month y1 m1 \add (d1 \into \Nat0.Fast)
                  < days.before.month y1 m1 \add (month's.days y1 m1 \into \Nat0.Fast).
              {
                mutatis mutandis (\Nat0.Fast -> \Nat0) in &smaller |- *.
                ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &smaller).
              }
              disj _, &strict.
          }
          lemma third : days.before.month y1 m2 < days.before.month y1 m2 \add (d2 \into \Nat0.Fast).
          {
            match (Nat0.Fast.Law.addition.identity (days.before.month &y1 &m2))
              with | _ plus_zero end.
            lemma positive : 0%nat0_fast < (d2 \into \Nat0.Fast).
            {
              unfold Nat0.Fast.LessThan in |- *.
              exists &d2.
              quod idem est.
            }
            lemma s
              : days.before.month y1 m2 \add 0%nat0_fast
                < days.before.month y1 m2 \add (d2 \into \Nat0.Fast).
            {
              mutatis mutandis (\Nat0.Fast -> \Nat0) in &positive |- *.
              ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &positive).
            }
            leibniz &plus_zero in &s.
            ipso &s.
          }
          euclid days.before.month &y1 &m1 \add (d1 \into \Nat0.Fast)
            <= days.before.month &y1 &m1 \add (month's.days &y1 &m1 \into \Nat0.Fast)   per &first
            <= days.before.month &y1 &m2            per months.monotonicity &y1 &m1 &m2 &cm
            <  days.before.month &y1 &m2 \add (d2 \into \Nat0.Fast)                       per &third.
        + match &mrest : Conjunction with | introduction em smaller end.
          match &em with | end.
          let proof below := &widened &d1 &d2 &smaller.
          mutatis mutandis (\Nat0.Fast -> \Nat0) in &below |- *.
          ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &below).
      }
      leibniz
        -> (ordinal.decomposition (introduction &y1 &m1 &d1 &a1)),
        -> (ordinal.decomposition (introduction &y1 &m2 &d2 &a2))
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0) in &inner |- *.
      ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &inner).
  }
  leibniz
    <- (number.decomposition &d1),
    <- (number.decomposition &d2)
    in &ordered.
  ipso (&cancelled (day.number &d1) (day.number &d2) &ordered).
Qed.

(* Spec law 9: the order of dates is the order of their day numbers. *)
(* Date.Law.number.order *)
Theorem order
  : \forall (d1 : Date) (d2 : Date), Precedes d1 d2
    \Biconditional Nat0.Fast.LessThan (day.number d1) (day.number d2).
Proof.
  intros d1 d2.
  divide et impera.
  - ipso (number.monotonicity &d1 &d2).
  - intro smaller.
    match (order.strict.trichotomy &d1 &d2) : Disjunction with
    | introduction_left less | introduction_right rest
    end.
    + ipso &less.
    + match &rest : Disjunction with | introduction_left same | introduction_right greater end.
      * leibniz &same in &smaller.
        ex (Nat0.Fast.Law.order.strict.irreflexivity _ &smaller) quodlibet.
      * let proof larger := number.monotonicity &d2 &d1 &greater.
        ex
          (Nat0.Fast.Law.order.strict.irreflexivity _
            (Nat0.Fast.Law.order.strict.transitivity &smaller &larger))
          quodlibet.
Qed.

(* Spec law 10. *)
(* Date.Law.number.injectivity *)
Theorem injectivity
  : \forall {d1 : Date} {d2 : Date}, day.number d1 = day.number d2 -> d1 = d2.
Proof.
  intros d1 d2 e.
  match (order.strict.trichotomy &d1 &d2) : Disjunction with
  | introduction_left less | introduction_right rest
  end.
  - let proof smaller := number.monotonicity &d1 &d2 &less.
    leibniz &e in &smaller.
    ex (Nat0.Fast.Law.order.strict.irreflexivity _ &smaller) quodlibet.
  - match &rest : Disjunction with | introduction_left same | introduction_right greater end.
    + ipso &same.
    + let proof smaller := number.monotonicity &d2 &d1 &greater.
      leibniz &e in &smaller.
      ex (Nat0.Fast.Law.order.strict.irreflexivity _ &smaller) quodlibet.
Qed.

(* The days before the month and the day give back the days of the year
 * before the date, by [calendar.reconstruction]; with the days before the
 * year they give back [n], by [division.year.reconstruction].
 *)
(* Date.Law.number.retraction *)
Theorem retraction : \forall (n : Days), day.number (interpret.days n) = n.
Proof.
  intro n.
  lemma facto
    : let y := Nat0.Fast.successor (\pi_1 (divide.euclidean.year n)) in
      let days := \pi_2 (divide.euclidean.year n) in
      (days.before.year y \add days.before.month y (month.after.days y days))
        \add Nat0.Fast.sub.saturating (day.after.days y days \into \Nat0.Fast) 1%nat0_fast_decimal
      = n.
  {
    intros y days.
    leibniz
      (Nat0.Fast.Law.addition.associativity
        (days.before.year &y) (days.before.month &y (month.after.days &y &days))
        (Nat0.Fast.sub.saturating (day.after.days &y &days \into \Nat0.Fast)
          1%nat0_fast_decimal))
      in |- *.
    leibniz (calendar.reconstruction &y &days (division.year.boundedness &n)) in |- *.
    ipso (division.year.reconstruction &n).
  }
  ipso facto.
Qed.

(* [day.number] is injective, so [retraction] decides it. *)
(* Date.Law.number.section *)
Theorem section : \forall (x : Date), interpret.days (day.number x) = x.
Proof.
  intro x.
  ipso (number.injectivity (number.retraction (day.number &x))).
Qed.

End number. (* Date.Law.number *)

(* The laws of [day's.weekday.number], under a noun of their own since
 * [weekday] names the module of that operation.
 *)
Module weekdays. (* Date.Law.weekdays *)

(* The remainder by 7 is one of 0 to 6, pinned from 6 down, and each has its
 * weekday; so the [None] case of [day's.weekday.number] never occurs.
 *)
(* Date.Law.weekdays.totality *)
Theorem totality
  : \forall (n : Days),
    \neg (Weekday.interpret.nat0.fast (n \modulo Weekday.week's.days) = None).
Proof.
  intro n.
  lemma below
    : (n \modulo Weekday.week's.days < (Weekday.week's.days \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Nat0.Law.division.specification
            (&n \into \Nat0) (Weekday.week's.days \into \Nat))
    with | _ facto end.
    ipso &facto.
  }
  let r := n \modulo Weekday.week's.days in &below |- *.
  let proof r := &r.
  lemma pin : \forall (k : \Nat0.Fast), r < k \add 1%nat0_fast_decimal -> r = k \Disjunction r < k.
  {
    intros k h.
    match (Ordered.trichotomy r k) with | smaller | rest end.
    - disj _, &smaller.
    - match &rest with | same | greater end.
      + disj &same, _.
      + mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &greater, &h.
        let proof after := Nat0.Law.order.succession _ _ &greater.
        let proof loop := Closure.Reflexive.Law.left.absorption &after &h.
        ex (Nat0.Law.order.strict.irreflexivity _ &loop) quodlibet.
  }
  intro e.
  match (&pin 6%nat0_fast_decimal &below) with | six | below6 end.
  {
    leibniz &six in &e.
    ex &e quodlibet.
  }
  match (&pin 5%nat0_fast_decimal &below6) with | five | below5 end.
  {
    leibniz &five in &e.
    ex &e quodlibet.
  }
  match (&pin 4%nat0_fast_decimal &below5) with | four | below4 end.
  {
    leibniz &four in &e.
    ex &e quodlibet.
  }
  match (&pin 3%nat0_fast_decimal &below4) with | three | below3 end.
  {
    leibniz &three in &e.
    ex &e quodlibet.
  }
  match (&pin 2%nat0_fast_decimal &below3) with | two | below2 end.
  {
    leibniz &two in &e.
    ex &e quodlibet.
  }
  match (&pin 1%nat0_fast_decimal &below2) with | one | below1 end.
  {
    leibniz &one in &e.
    ex &e quodlibet.
  }
  match (&pin 0%nat0_fast &below1) with | zero | below0 end.
  {
    leibniz &zero in &e.
    ex &e quodlibet.
  }
  match &below0 with | k f end.
  match &r with | | p end.
  {
    ex &f quodlibet.
  }
  ex &f quodlibet.
Qed.

(* The weekday's place counted from 0 is the remainder by 7, since its
 * [None] case never occurs.
 *)
(* Date.Law.weekdays.specification *)
Theorem specification
  : \forall (n : Days),
      Weekday.represent.nat0.fast (day's.weekday.number n) = n \modulo Weekday.week's.days.
Proof.
  intro n.
  unfold day's.weekday.number in |- *.
  match (Weekday.interpret.nat0.fast (&n \modulo Weekday.week's.days)) with | | w end |- e.
  - ex (weekdays.totality &n &e) quodlibet.
  - let proof facto := modus aequans
      (Weekday.Law.interpretation.nat0.fast.specification (&n \modulo Weekday.week's.days) &w), &e.
    ipso facto.
Qed.

(* The remainder by 7 either steps up by one or wraps from 6 to 0, and the
 * weekday follows it; every remainder from 6 on is refused by computing its
 * comparison with 7.
 *)
(* Date.Law.weekdays.succession *)
Theorem succession
  : \forall (n : Days),
      day's.weekday.number (n \add 1%nat0_fast_decimal) = Weekday.next (day's.weekday.number n).
Proof.
  intro n.
  unfold day's.weekday.number in |- *.
  lemma below
    : (n \modulo Weekday.week's.days < (Weekday.week's.days \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Nat0.Law.division.specification
            (&n \into \Nat0) (Weekday.week's.days \into \Nat))
    with | _ facto end.
    ipso &facto.
  }
  lemma after
    : ((n \modulo Weekday.week's.days) \add 1%nat0_fast_decimal
      <= (Weekday.week's.days \into \Nat0.Fast))%nat0_fast.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &below |- *.
    ipso (Nat0.Law.order.succession _ _ &below).
  }
  match &after with | carry | interior end.
  - lemma wrapped : ((n \add 1) \modulo Weekday.week's.days = 0)%nat0_fast.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &carry |- *.
      match (Nat0.Law.division.succession.carry _ _ &carry) with | _ facto end.
      ipso &facto.
    }
    leibniz &wrapped in |- *.
    lemma last : n \modulo Weekday.week's.days = 6%nat0_fast_decimal.
    {
      lemma shifted
        : (n \modulo Weekday.week's.days) \add 1%nat0_fast_decimal
          = 6%nat0_fast_decimal \add 1%nat0_fast_decimal.
      {
        ipso &carry.
      }
      match (Nat0.Fast.Law.addition.cancellativity (n \modulo Weekday.week's.days)
        1%nat0_fast_decimal 6%nat0_fast_decimal) with
      | _ right
      end.
      ipso (&right &shifted).
    }
    leibniz &last in |- *.
    quod idem est.
  - lemma stepped
      : ((n \add 1) \modulo Weekday.week's.days
        = (n \modulo Weekday.week's.days) \add 1)%nat0_fast.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &interior |- *.
      match (Nat0.Law.division.succession.interior _ _ &interior) with | _ facto end.
      ipso &facto.
    }
    leibniz &stepped in |- *.
    let r := n \modulo Weekday.week's.days in &interior, &below |- *.
    let proof r := &r.
    match (Ordered.Law.comparison.specification (&r \add 1%nat0_fast_decimal)
      (Weekday.week's.days \into \Nat0.Fast))
      with
    | strict _
    end.
    let proof c := modus aequans &strict, &interior.
    lemma pin : \forall (k : \Nat0.Fast), r < k \add 1%nat0_fast_decimal -> r = k \Disjunction r < k.
    {
      intros k h.
      match (Ordered.trichotomy r k) with | smaller | rest end.
      - disj _, &smaller.
      - match &rest with | same | greater end.
        + disj &same, _.
        + mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &greater, &h.
          let proof after := Nat0.Law.order.succession _ _ &greater.
          let proof loop := Closure.Reflexive.Law.left.absorption &after &h.
          ex (Nat0.Law.order.strict.irreflexivity _ &loop) quodlibet.
    }
    match (&pin 6%nat0_fast_decimal &below) with | six | below6 end.
    {
      leibniz &six in &c.
      ex &c quodlibet.
    }
    match (&pin 5%nat0_fast_decimal &below6) with | five | below5 end.
    {
      leibniz &five in |- *.
      quod idem est.
    }
    match (&pin 4%nat0_fast_decimal &below5) with | four | below4 end.
    {
      leibniz &four in |- *.
      quod idem est.
    }
    match (&pin 3%nat0_fast_decimal &below4) with | three | below3 end.
    {
      leibniz &three in |- *.
      quod idem est.
    }
    match (&pin 2%nat0_fast_decimal &below3) with | two | below2 end.
    {
      leibniz &two in |- *.
      quod idem est.
    }
    match (&pin 1%nat0_fast_decimal &below2) with | one | below1 end.
    {
      leibniz &one in |- *.
      quod idem est.
    }
    match (&pin 0%nat0_fast &below1) with | zero | below0 end.
    {
      leibniz &zero in |- *.
      quod idem est.
    }
    match &below0 with | k e end.
    match &r with | | p end.
    {
      ex &e quodlibet.
    }
    ex &e quodlibet.
Qed.

(* Date.Law.weekdays.periodicity *)
Theorem periodicity
  : \forall (n : Days),
      day's.weekday.number (n \add (Weekday.week's.days \into \Nat0.Fast))
        = day's.weekday.number n.
Proof.
  intro n.
  lemma whole : (Weekday.week's.days \into \Nat0.Fast) \modulo Weekday.week's.days = 0%nat0_fast.
  {
    quod idem est.
  }
  unfold day's.weekday.number in |- *.
  lemma invariant
    : (n \add (Weekday.week's.days \into \Nat0.Fast)) \modulo Weekday.week's.days
      = n \modulo Weekday.week's.days.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &whole |- *.
    ipso (Nat0.Law.modulo.sum.right.invariance _ _ _ &whole).
  }
  leibniz &invariant in |- *.
  quod idem est.
Qed.

Module quadricentennium. (* Date.Law.weekdays.quadricentennium *)

(* A quadricentennium is 20871 whole weeks. *)
(* Date.Law.weekdays.quadricentennium.periodicity *)
Theorem periodicity
  : \forall (n : Days),
      day's.weekday.number (n \add (quadricentennium's.days \into \Nat0.Fast))
        = day's.weekday.number n.
Proof.
  intro n.
  lemma whole
    : (quadricentennium's.days \into \Nat0.Fast) \modulo Weekday.week's.days = 0%nat0_fast.
  {
    unfold quadricentennium's.days, century's.days, quadrennium's.days, year's.days.leap,
      year's.days.common, quadrennium's.years, Weekday.week's.days
      in |- *.
    quod idem est.
  }
  unfold day's.weekday.number in |- *.
  lemma invariant
    : (n \add (quadricentennium's.days \into \Nat0.Fast)) \modulo Weekday.week's.days
      = n \modulo Weekday.week's.days.
  {
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &whole |- *.
    ipso (Nat0.Law.modulo.sum.right.invariance _ _ _ &whole).
  }
  leibniz &invariant in |- *.
  quod idem est.
Qed.

End quadricentennium. (* Date.Law.weekdays.quadricentennium *)

End weekdays. (* Date.Law.weekdays *)

Module first. (* Date.Law.first *)

Module month. (* Date.Law.first.month *)

(* Date.Law.first.month.specification *)
Theorem specification
  : \forall (d : Date),
      year (month's.first.day d) = year d
      \Conjunction month (month's.first.day d) = month d
      \Conjunction day (month's.first.day d) = 1.
Proof.
  intro d.
  ipso ((refl (year &d)) \conj ((refl (month &d)) \conj (refl 1))).
Qed.

(* Date.Law.first.month.decomposition *)
Theorem decomposition
  : \forall (d : Date),
      day.number (month's.first.day d)
      = days.before.year (year d) \add days.before.month (year d) (month d).
Proof.
  intro d.
  match (first.month.specification &d) with | year_kept rest end.
  match &rest with | month_kept day_one end.
  unfold day.number in |- *.
  leibniz
    -> &year_kept,
    -> &month_kept,
    -> &day_one
    in |- *.
  lemma zero
    : Nat0.Fast.sub.saturating (1 \into \Nat0.Fast) 1%nat0_fast_decimal = 0%nat0_fast.
  {
    quod idem est.
  }
  leibniz &zero in |- *.
  match (Nat0.Fast.Law.addition.identity
          (days.before.year (year &d) \add days.before.month (year &d) (month &d)))
    with | _ vanishing end.
  ipso &vanishing.
Qed.

(* Date.Law.first.month.order *)
Theorem order : \forall (d : Date), day.number (month's.first.day d) <= day.number d.
Proof.
  intro d.
  leibniz (first.month.decomposition &d) in |- *.
  unfold day.number in |- *.
  leibniz
    (Nat0.Fast.Law.addition.commutativity
      (days.before.year (year &d) \add days.before.month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d \into \Nat0.Fast) 1%nat0_fast_decimal))
    in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  ipso (Nat0.Law.addition.right.order.extensivity _ _).
Qed.

End month. (* Date.Law.first.month *)

Module year. (* Date.Law.first.year *)

(* Date.Law.first.year.specification *)
Theorem specification
  : \forall (d : Date),
      year (year's.first.day d) = year d
      \Conjunction month (year's.first.day d) = Month.January
      \Conjunction day (year's.first.day d) = 1.
Proof.
  intro d.
  ipso ((refl (year &d)) \conj ((refl Month.January) \conj (refl 1))).
Qed.

(* Date.Law.first.year.decomposition *)
Theorem decomposition
  : \forall (d : Date), day.number (year's.first.day d) = days.before.year (year d).
Proof.
  intro d.
  match (first.year.specification &d) with | year_kept rest end.
  match &rest with | january day_one end.
  unfold day.number in |- *.
  leibniz
    -> &year_kept,
    -> &january,
    -> &day_one
    in |- *.
  lemma start : days.before.month (year d) Month.January = 0%nat0_fast.
  {
    quod idem est.
  }
  lemma zero
    : Nat0.Fast.sub.saturating (1 \into \Nat0.Fast) 1%nat0_fast_decimal = 0%nat0_fast.
  {
    quod idem est.
  }
  leibniz
    -> &start,
    -> &zero
    in |- *.
  match (Nat0.Fast.Law.addition.identity (days.before.year (year &d))) with | _ vanishing end.
  leibniz &vanishing in |- *.
  ipso &vanishing.
Qed.

(* Date.Law.first.year.order *)
Theorem order : \forall (d : Date), day.number (year's.first.day d) <= day.number d.
Proof.
  intro d.
  leibniz (first.year.decomposition &d) in |- *.
  unfold day.number in |- *.
  leibniz
    (Nat0.Fast.Law.addition.associativity
      (days.before.year (year &d)) (days.before.month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d \into \Nat0.Fast) 1%nat0_fast_decimal))
    in |- *.
  leibniz
    (Nat0.Fast.Law.addition.commutativity
      (days.before.year (year &d))
      (days.before.month (year &d) (month &d) \add Nat0.Fast.sub.saturating (day &d \into \Nat0.Fast) 1%nat0_fast_decimal))
    in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  ipso (Nat0.Law.addition.right.order.extensivity _ _).
Qed.

End year. (* Date.Law.first.year *)

End first. (* Date.Law.first *)

Module last. (* Date.Law.last *)

Module month. (* Date.Law.last.month *)

(* Date.Law.last.month.specification *)
Theorem specification
  : \forall (d : Date),
      year (month's.last.day d) = year d
      \Conjunction month (month's.last.day d) = month d
      \Conjunction day (month's.last.day d) = month's.days (year d) (month d).
Proof.
  intro d.
  let proof facto := (refl (year &d)) \conj
    ((refl (month &d)) \conj (refl (month's.days (year &d) (month &d)))).
  ipso facto.
Qed.

(* One more than the day number of the month's last day counts the days
 * through the month.
 *)
(* Date.Law.last.month.decomposition *)
Theorem decomposition
  : \forall (d : Date),
      day.number (month's.last.day d) \add 1%nat0_fast_decimal
      = days.before.year (year d)
        \add (days.before.month (year d) (month d)
          \add (month's.days (year d) (month d) \into \Nat0.Fast)).
Proof.
  intro d.
  leibniz
    -> (number.decomposition (month's.last.day &d)),
    -> (ordinal.decomposition (month's.last.day &d))
    in |- *.
  match (last.month.specification &d) with | year_kept rest end.
  match &rest with | month_kept day_last end.
  leibniz
    -> &year_kept,
    -> &month_kept,
    -> &day_last
    in |- *.
  quod idem est.
Qed.

(* The day is at most the month's length, so the days through it are at most
 * the days through the month.
 *)
(* Date.Law.last.month.order *)
Theorem order : \forall (d : Date), day.number d <= day.number (month's.last.day d).
Proof.
  intro d.
  lemma raised
    : day.number d \add 1%nat0_fast_decimal <= day.number (month's.last.day d) \add 1%nat0_fast_decimal.
  {
    leibniz
      -> (number.decomposition &d),
      -> (ordinal.decomposition &d),
      -> (last.month.decomposition &d)
      in |- *.
    let proof bounded := validity.boundedness &d.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bounded |- *.
    ipso
      (Nat0.Law.addition.order.monotonicity _ _ _
        (Nat0.Law.addition.order.monotonicity _ _ _ &bounded)).
  }
  leibniz
    -> (Nat0.Fast.Law.addition.commutativity (day.number &d) 1%nat0_fast_decimal),
    -> (Nat0.Fast.Law.addition.commutativity (day.number (month's.last.day &d)) 1%nat0_fast_decimal)
    in &raised.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &raised |- *.
  ipso (Nat0.Law.addition.order.cancellation _ _ _ &raised).
Qed.

End month. (* Date.Law.last.month *)

Module year. (* Date.Law.last.year *)

(* Date.Law.last.year.specification *)
Theorem specification
  : \forall (d : Date),
      year (year's.last.day d) = year d
      \Conjunction month (year's.last.day d) = Month.December
      \Conjunction day (year's.last.day d) = 31.
Proof.
  intro d.
  ipso ((refl (year &d)) \conj ((refl Month.December) \conj (refl 31))).
Qed.

(* One more than the day number of the year's last day counts the days
 * through the year.
 *)
(* Date.Law.last.year.decomposition *)
Theorem decomposition
  : \forall (d : Date),
      day.number (year's.last.day d) \add 1%nat0_fast_decimal
        = days.before.year (year d) \add (year's.days (year d) \into \Nat0.Fast).
Proof.
  intro d.
  leibniz
    -> (number.decomposition (year's.last.day &d)),
    -> (ordinal.decomposition (year's.last.day &d))
    in |- *.
  match (last.year.specification &d) with | year_kept rest end.
  match &rest with | december day_last end.
  leibniz
    -> &year_kept,
    -> &december,
    -> &day_last
    in |- *.
  leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation 31%nat_fast_decimal) in |- *.
  leibniz (months.completion (year &d)) in |- *.
  quod idem est.
Qed.

(* The day's place in its year is at most the year's length. *)
(* Date.Law.last.year.order *)
Theorem order : \forall (d : Date), day.number d <= day.number (year's.last.day d).
Proof.
  intro d.
  lemma raised
    : day.number d \add 1%nat0_fast_decimal <= day.number (year's.last.day d) \add 1%nat0_fast_decimal.
  {
    leibniz
      -> (number.decomposition &d),
      -> (last.year.decomposition &d)
      in |- *.
    let proof bounded := ordinal.boundedness &d.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &bounded |- *.
    ipso (Nat0.Law.addition.order.monotonicity _ _ _ &bounded).
  }
  leibniz
    -> (Nat0.Fast.Law.addition.commutativity (day.number &d) 1%nat0_fast_decimal),
    -> (Nat0.Fast.Law.addition.commutativity (day.number (year's.last.day &d)) 1%nat0_fast_decimal)
    in &raised.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &raised |- *.
  ipso (Nat0.Law.addition.order.cancellation _ _ _ &raised).
Qed.

End year. (* Date.Law.last.year *)

End last. (* Date.Law.last *)

Module addition. (* Date.Law.addition *)

Module days. (* Date.Law.addition.days *)

(* Date.Law.addition.days.specification *)
Theorem specification
  : \forall (x : Date) (k : Days), day.number (add.days x k) = day.number x \add k.
Proof.
  intros x k.
  unfold add.days in |- *.
  ipso (number.retraction (day.number &x \add &k)).
Qed.

(* Date.Law.addition.days.identity *)
Theorem identity : \forall (x : Date), add.days x 0%nat0_fast = x.
Proof.
  intro x.
  lemma facto : day.number (add.days x 0%nat0_fast) = day.number x.
  {
    match (Nat0.Fast.Law.addition.identity (day.number &x)) with | _ zero end.
    leibniz
      -> (addition.days.specification &x 0%nat0_fast),
      -> &zero
      in |- *.
    quod idem est.
  }
  ipso (number.injectivity &facto).
Qed.

(* Date.Law.addition.days.associativity *)
Theorem associativity
  : \forall (x : Date) (k : Days) (l : Days), add.days (add.days x k) l = add.days x (k \add l).
Proof.
  intros x k l.
  lemma facto : day.number (add.days (add.days x k) l) = day.number (add.days x (k \add l)).
  {
    leibniz
      -> (addition.days.specification (add.days &x &k) &l),
      -> (addition.days.specification &x &k),
      -> (addition.days.specification &x (&k \add &l))
      in |- *.
    ipso (Nat0.Fast.Law.addition.associativity (day.number &x) &k &l).
  }
  ipso (number.injectivity &facto).
Qed.

End days. (* Date.Law.addition.days *)

Module months. (* Date.Law.addition.months *)

(* The new year and month are the quotient and the remainder by 12 of the
 * month number, which [Nat0.Law.division.specification] puts back together.
 *)
(* Date.Law.addition.months.specification *)
Theorem specification
  : \forall (d : Date) (k : \Nat0.Fast),
      month.number (add.months d k) = month.number d \add k
      \Conjunction day (add.months d k)
                    = \min (day d)
                      (month's.days (year (add.months d k)) (month (add.months d k))).
Proof.
  intros d k.
  lemma facto
    : let n := month.number d \add k in
      let y := Nat0.Fast.successor (n \div Month.year's.months) in
      let m :=
        match Month.interpret.nat0.fast (n \modulo Month.year's.months) with
        | Some m => m
        | None   => Month.January
        end in
      years.before y \mul (Month.year's.months \into \Nat0.Fast) \add Month.represent.nat0.fast m
        = n.
  {
    intros n y m.
    lemma restored : years.before y = n \div Month.year's.months.
    {
      unfold years.before, &y in |- *.
      leibniz
        (Nat0.Fast.Law.conversion.from.nat.fast.computation
          (Nat0.Fast.successor (&n \div Month.year's.months)))
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      leibniz
        (Nat0.Law.successor.specification
          ((\div)
            (&n \into \Nat0) (Month.year's.months \into \Nat)))
        in |- *.
      ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
    }
    lemma placed : Month.represent.nat0.fast m = n \modulo Month.year's.months.
    {
      unfold &m in |- *.
      match (Month.interpret.nat0.fast (&n \modulo Month.year's.months)) with
      |
      | found
      end |- e.
      - ex (months.totality &n &e) quodlibet.
      - let proof facto := modus aequans
          (Month.Law.interpretation.nat0.fast.specification (&n \modulo Month.year's.months) &found),
            &e.
        ipso facto.
    }
    leibniz
      -> &restored,
      -> &placed
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    match (Nat0.Law.division.specification
            (&n \into \Nat0) (Month.year's.months \into \Nat))
    with | facto _ end.
    ipso &facto.
  }
  ipso (&facto \conj (refl (day (add.months &d &k)))).
Qed.

(* Date.Law.addition.months.preservation *)
Theorem preservation
  : \forall (d : Date) (k : \Nat0.Fast),
      (day d <= month's.days (year (add.months d k)) (month (add.months d k)))%nat_fast
      -> day (add.months d k) = day d.
Proof.
  intros d k h.
  lemma below
    : Closure.Reflexive Nat.Fast.LessThan
        (day d) (month's.days (year (add.months d k)) (month (add.months d k))).
  {
    ipso &h.
  }
  lemma facto
    : \min (day d) (month's.days (year (add.months d k)) (month (add.months d k))) = day d.
  {
    let proof facto := modus aequans
      (Ordered.Law.minimum.specification
        (day &d) (month's.days (year (add.months &d &k)) (month (add.months &d &k)))),
      &below.
    ipso facto.
  }
  ipso facto.
Qed.

(* The month number of [d] divides by 12 into the years before it and its
 * month's place, below 12, so every part comes back.
 *)
(* Date.Law.addition.months.identity *)
Theorem identity : \forall (d : Date), add.months d 0%nat0_fast = d.
Proof.
  intro d.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  lemma bounded : Month.represent.nat0.fast m < (Month.year's.months \into \Nat0.Fast).
  {
    lemma facto
      : ((Month.represent.nat0.fast m) <=> (Month.year's.months \into \Nat0.Fast))
        = Comparison.Less.
    {
      unfold Month.year's.months in |- *.
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; quod idem est.
    }
    match (Ordered.Law.comparison.specification (Month.represent.nat0.fast &m)
      (Month.year's.months \into \Nat0.Fast))
      with | strict _ end.
    ipso (modus aequans &strict, &facto).
  }
  lemma unique
    : \forall (q : \Nat0.Fast) (d : \Nat.Fast) (r : \Nat0.Fast),
        (r < (d \into \Nat0.Fast))%nat0_fast
        -> ((((q \mul (d \into \Nat0.Fast)) \add r) \div d = q))
          \Conjunction ((((q \mul (d \into \Nat0.Fast)) \add r) \modulo d = r)).
  {
    intros q d r h.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &h.
    match (Nat0.Law.division.uniqueness _ _ (&q \into \Nat0) _ ((refl _) \conj &h))
    with | quotient remainder end.
    divide et impera.
    - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &quotient.
    - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &remainder.
  }
  match (&unique (years.before &y) Month.year's.months (Month.represent.nat0.fast &m) &bounded)
    with | quotient remainder end.
  match (Nat0.Fast.Law.addition.identity
    (years.before &y \mul (Month.year's.months \into \Nat0.Fast)
      \add Month.represent.nat0.fast &m))
    with | _ vanishing end.
  lemma same_year : year (add.months X 0%nat0_fast) = year X.
  {
    lemma facto
      : Nat0.Fast.successor
          ((years.before y \mul (Month.year's.months \into \Nat0.Fast)
            \add Month.represent.nat0.fast m \add 0%nat0_fast)
            \div Month.year's.months)
        = y.
    {
      leibniz
        -> &vanishing,
        -> &quotient
        in |- *.
      ipso (year.antecedence.section &y).
    }
    ipso facto.
  }
  lemma same_month : month (add.months X 0%nat0_fast) = month X.
  {
    lemma facto
      : match
          Month.interpret.nat0.fast
            ((years.before y \mul (Month.year's.months \into \Nat0.Fast)
              \add Month.represent.nat0.fast m \add 0%nat0_fast)
              \modulo Month.year's.months)
        with
        | Some m' => m'
        | None    => Month.January
        end
        = m.
    {
      leibniz
        -> &vanishing,
        -> &remainder,
        -> (Month.Law.interpretation.nat0.fast.retraction &m)
        in |- *.
      quod idem est.
    }
    ipso facto.
  }
  lemma same_day : day (add.months X 0%nat0_fast) = day X.
  {
    lemma below : Closure.Reflexive Nat.Fast.LessThan n (month's.days y m).
    {
      let proof facto := modus aequans (Ordered.Law.order.reflection &n (month's.days &y &m)),
        (modus aequans (Assert.Law.specification _), &a).
      ipso facto.
    }
    lemma facto
      : \min n (month's.days (year (add.months X 0%nat0_fast)) (month (add.months X 0%nat0_fast)))
        = n.
    {
      leibniz
        -> &same_year,
        -> &same_month
        in |- *.
      ipso (modus aequans (Ordered.Law.minimum.specification &n (month's.days &y &m)), &below).
    }
    ipso facto.
  }
  ipso (extensionality (add.months &X 0%nat0_fast) &X &same_year &same_month &same_day).
Qed.

End months. (* Date.Law.addition.months *)

Module years. (* Date.Law.addition.years *)

(* Date.Law.addition.years.specification *)
Theorem specification
  : \forall (d : Date) (k : \Nat0.Fast),
      (year (add.years d k) \into \Nat0.Fast) = (year d \into \Nat0.Fast) \add k
      \Conjunction month (add.years d k) = month d
      \Conjunction day (add.years d k)
        = \min (day d) (month's.days (year (add.years d k)) (month d)).
Proof.
  intros d k.
  lemma facto
    : (Nat0.Fast.successor (years.before (year d) \add k)) \into \Nat0.Fast
      = (year d \into \Nat0.Fast) \add k.
  {
    lemma specification
      : ((Nat0.Fast.successor (years.before (year d) \add k)) \into \Nat0.Fast
          = (years.before (year d) \add k) \add 1)%nat0_fast.
    {
      leibniz
        (Nat0.Fast.Law.conversion.from.nat.fast.computation
          (Nat0.Fast.successor (years.before (year &d) \add &k)))
        in |- *.
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
      ipso (Nat0.Law.successor.specification _).
    }
    leibniz &specification in |- *.
    leibniz?
      (Nat0.Fast.Law.addition.associativity (years.before (year &d)) &k 1%nat0_fast_decimal),
      (Nat0.Fast.Law.addition.commutativity &k 1%nat0_fast_decimal),
      (Nat0.Fast.Law.addition.associativity (years.before (year &d)) 1%nat0_fast_decimal &k)
      in |- *.
    leibniz (year.antecedence.restoration (year &d)) in |- *.
    quod idem est.
  }
  ipso (&facto \conj ((refl (month &d)) \conj (refl (day (add.years &d &k))))).
Qed.

(* Date.Law.addition.years.preservation *)
Theorem preservation
  : \forall (d : Date) (k : \Nat0.Fast),
      (day d <= month's.days (year (add.years d k)) (month d))%nat_fast
      -> day (add.years d k) = day d.
Proof.
  intros d k h.
  lemma below
    : Closure.Reflexive Nat.Fast.LessThan (day d) (month's.days (year (add.years d k)) (month d)).
  {
    ipso &h.
  }
  lemma facto : \min (day d) (month's.days (year (add.years d k)) (month d)) = day d.
  {
    let proof facto := modus aequans
      (Ordered.Law.minimum.specification
        (day &d) (month's.days (year (add.years &d &k)) (month &d))),
      &below.
    ipso facto.
  }
  ipso facto.
Qed.

(* Date.Law.addition.years.identity *)
Theorem identity : \forall (d : Date), add.years d 0%nat0_fast = d.
Proof.
  intro d.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  match (Nat0.Fast.Law.addition.identity (years.before &y)) with | _ vanishing end.
  lemma same_year : year (add.years X 0%nat0_fast) = year X.
  {
    lemma facto : Nat0.Fast.successor (years.before y \add 0%nat0_fast) = y.
    {
      leibniz &vanishing in |- *.
      ipso (year.antecedence.section &y).
    }
    ipso facto.
  }
  lemma same_month : month (add.years X 0%nat0_fast) = month X.
  {
    quod idem est.
  }
  lemma same_day : day (add.years X 0%nat0_fast) = day X.
  {
    lemma below : Closure.Reflexive Nat.Fast.LessThan n (month's.days y m).
    {
      let proof facto := modus aequans (Ordered.Law.order.reflection &n (month's.days &y &m)),
        (modus aequans (Assert.Law.specification _), &a).
      ipso facto.
    }
    lemma facto : \min n (month's.days (year (add.years X 0%nat0_fast)) m) = n.
    {
      leibniz &same_year in |- *.
      ipso (modus aequans (Ordered.Law.minimum.specification &n (month's.days &y &m)), &below).
    }
    ipso facto.
  }
  ipso (extensionality (add.years &X 0%nat0_fast) &X &same_year &same_month &same_day).
Qed.

(* [k] years are [k \mul 12] months: the month number plus [k \mul 12] divides by 12
 * into the years before plus [k], with the month's place left over.
 *)
(* Date.Law.addition.years.reduction *)
Theorem reduction
  : \forall (d : Date) (k : \Nat0.Fast), add.years d k
    = add.months d (k \mul (Month.year's.months \into \Nat0.Fast)).
Proof.
  intros d k.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  lemma bounded : Month.represent.nat0.fast m < (Month.year's.months \into \Nat0.Fast).
  {
    lemma facto
      : ((Month.represent.nat0.fast m) <=> (Month.year's.months \into \Nat0.Fast))
        = Comparison.Less.
    {
      unfold Month.year's.months in |- *.
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; quod idem est.
    }
    match (Ordered.Law.comparison.specification (Month.represent.nat0.fast &m)
      (Month.year's.months \into \Nat0.Fast))
      with | strict _ end.
    ipso (modus aequans &strict, &facto).
  }
  lemma balanced
    : (years.before y \add k) \mul (Month.year's.months \into \Nat0.Fast)
      \add Month.represent.nat0.fast m
      = years.before y \mul (Month.year's.months \into \Nat0.Fast) \add Month.represent.nat0.fast m
        \add k \mul (Month.year's.months \into \Nat0.Fast).
  {
    match (Nat0.Fast.Law.multiplication.distributivity.over.addition
            (Month.year's.months \into \Nat0.Fast) (years.before &y) &k)
      with | _ distributed end.
    leibniz &distributed in |- *.
    euclid years.before &y \mul (Month.year's.months \into \Nat0.Fast) \add &k
      \mul (Month.year's.months \into \Nat0.Fast)
            \add Month.represent.nat0.fast &m
      = years.before &y \mul (Month.year's.months \into \Nat0.Fast)
            \add (&k \mul (Month.year's.months \into \Nat0.Fast) \add Month.represent.nat0.fast &m)
          per Nat0.Fast.Law.addition.associativity
                (years.before &y \mul (Month.year's.months \into \Nat0.Fast))
                  (&k \mul (Month.year's.months \into \Nat0.Fast))
                (Month.represent.nat0.fast &m)
      = years.before &y \mul (Month.year's.months \into \Nat0.Fast)
            \add (Month.represent.nat0.fast &m \add &k \mul (Month.year's.months \into \Nat0.Fast))
          per Nat0.Fast.Law.addition.commutativity
                (&k \mul (Month.year's.months \into \Nat0.Fast)) (Month.represent.nat0.fast &m)
      = years.before &y \mul (Month.year's.months \into \Nat0.Fast)
        \add Month.represent.nat0.fast &m
            \add &k \mul (Month.year's.months \into \Nat0.Fast)
          per Nat0.Fast.Law.addition.associativity
                (years.before &y \mul (Month.year's.months \into \Nat0.Fast))
                  (Month.represent.nat0.fast &m)
                (&k \mul (Month.year's.months \into \Nat0.Fast)).
  }
  lemma unique
    : \forall (q : \Nat0.Fast) (w : \Nat.Fast) (r : \Nat0.Fast) (t : \Nat0.Fast),
        ((q \mul (w \into \Nat0.Fast)) \add r = t) -> (r < (w \into \Nat0.Fast))%nat0_fast
        -> ((t \div w = q)) \Conjunction ((t \modulo w = r)).
  {
    intros q w r t sum bound.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in &sum, &bound.
    match (Nat0.Law.division.uniqueness _ _ _ _ (&sum \conj &bound)) with | quotient remainder end.
    divide et impera.
    - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &quotient.
    - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso &remainder.
  }
  match (&unique (years.before &y \add &k) Month.year's.months (Month.represent.nat0.fast &m) _
          &balanced &bounded)
    with | quotient remainder end.
  lemma same_year
    : year (add.years X k) = year (add.months X (k \mul (Month.year's.months \into \Nat0.Fast))).
  {
    lemma facto
      : Nat0.Fast.successor (years.before y \add k)
        = Nat0.Fast.successor
            ((years.before y \mul (Month.year's.months \into \Nat0.Fast)
              \add Month.represent.nat0.fast m \add k \mul (Month.year's.months \into \Nat0.Fast))
              \div Month.year's.months).
    {
      leibniz &quotient in |- *.
      quod idem est.
    }
    ipso facto.
  }
  lemma same_month
    : month (add.years X k) = month (add.months X (k \mul (Month.year's.months \into \Nat0.Fast))).
  {
    lemma facto
      : m
        = match
            Month.interpret.nat0.fast
              ((years.before y \mul (Month.year's.months \into \Nat0.Fast)
                \add Month.represent.nat0.fast m \add k
                \mul (Month.year's.months \into \Nat0.Fast))
                \modulo Month.year's.months)
          with
          | Some m' => m'
          | None    => Month.January
          end.
    {
      leibniz
        -> &remainder,
        -> (Month.Law.interpretation.nat0.fast.retraction &m)
        in |- *.
      quod idem est.
    }
    ipso facto.
  }
  lemma same_day
    : day (add.years X k) = day (add.months X (k \mul (Month.year's.months \into \Nat0.Fast))).
  {
    lemma facto
      : \min n (month's.days (year (add.years X k)) (month (add.years X k)))
        = \min n
            (month's.days
              (year (add.months X (k \mul (Month.year's.months \into \Nat0.Fast))))
              (month (add.months X (k \mul (Month.year's.months \into \Nat0.Fast))))).
    {
      leibniz
        <- &same_year,
        <- &same_month
        in |- *.
      quod idem est.
    }
    ipso facto.
  }
  let proof facto
    := extensionality (add.years &X &k)
      (add.months &X (&k \mul (Month.year's.months \into \Nat0.Fast)))
    &same_year &same_month &same_day.
  ipso facto.
Qed.

End years. (* Date.Law.addition.years *)

End addition. (* Date.Law.addition *)

Module subtraction. (* Date.Law.subtraction *)

Module inversion. (* Date.Law.subtraction.inversion *)

(* Date.Law.subtraction.inversion.addition *)
Theorem addition : \forall (x : Date) (k : Days), sub.days (add.days x k) k = Some x.
Proof.
  intros x k.
  unfold sub.days in |- *.
  leibniz (addition.days.specification &x &k) in |- *.
  lemma below : (k \precedes_or_equal_to (day.number x \add k)) = true.
  {
    lemma within : k <= day.number x \add k.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.addition.right.order.extensivity _ _).
    }
    ipso (modus aequans (Ordered.Law.order.reflection &k (day.number &x \add &k)), &within).
  }
  leibniz &below in |- *.
  lemma facto
    : Some (interpret.days (Nat0.Fast.sub.saturating (day.number x \add k) k)) = Some x.
  {
    lemma inverted : Nat0.Fast.sub.saturating (day.number x \add k) k = day.number x.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
      ipso (Nat0.Law.subtraction.saturating.inversion.addition _ _).
    }
    leibniz
      -> &inverted,
      -> (number.section &x)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End inversion. (* Date.Law.subtraction.inversion *)

(* [sub.days] takes the saturating difference only when [k] is at most
 * the day number, where adding [k] back restores it.
 *)
(* Date.Law.subtraction.specification *)
Theorem specification
  : \forall (x : Date) (k : Days) (y : Date), sub.days x k = Some y \Biconditional add.days y k = x.
Proof.
  intros x k y.
  divide et impera.
  -
    unfold sub.days in |- *.
    match (&k \precedes_or_equal_to (day.number &x)) with | | end |- c.
    +
      intro e.
      let proof same := Option.Law.some.injectivity &e.
      leibniz (symm &same) in |- *.
      lemma below : k <= day.number x.
      {
        ipso (modus aequans (Ordered.Law.order.reflection &k (day.number &x)), &c).
      }
      lemma facto
        : day.number (add.days (interpret.days (Nat0.Fast.sub.saturating (day.number x) k)) k)
          = day.number x.
      {
        leibniz
          -> (addition.days.specification
            (interpret.days (Nat0.Fast.sub.saturating (day.number &x) &k)) &k),
          -> (number.retraction (Nat0.Fast.sub.saturating (day.number &x) &k)),
          -> (Nat0.Fast.Law.addition.commutativity (Nat0.Fast.sub.saturating (day.number &x) &k) &k)
          in |- *.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in &below |- *.
        ipso (Nat0.Law.subtraction.saturating.specification &below).
      }
      ipso (number.injectivity &facto).
    +
      quod est absurdum.
  -
    intro e.
    leibniz (symm &e) in |- *.
    ipso (subtraction.inversion.addition &y &k).
Qed.

(* Date.Law.subtraction.failure *)
Theorem failure
  : \forall (x : Date) (k : Days), sub.days x k = None \Biconditional day.number x < k.
Proof.
  intros x k.
  unfold sub.days in |- *.
  match (&k \precedes_or_equal_to (day.number &x)) with | | end |- c.
  -
    lemma below : k <= day.number x.
    {
      ipso (modus aequans (Ordered.Law.order.reflection &k (day.number &x)), &c).
    }
    divide et impera.
    +
      quod est absurdum.
    +
      intro h.
      match &below with | same | smaller end.
      *
        leibniz &same in &h.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in &h.
        ex (Nat0.Law.order.strict.irreflexivity _ &h) quodlibet.
      *
        let proof loop := Nat0.Fast.Law.order.strict.transitivity &smaller &h.
        mutatis mutandis (\Nat0.Fast -> \Nat0) in &loop.
        ex (Nat0.Law.order.strict.irreflexivity _ &loop) quodlibet.
  -
    divide et impera.
    +
      intro e.
      match (Ordered.trichotomy (day.number &x) &k) with | smaller | rest end.
      *
        ipso &smaller.
      *
        lemma reached : k <= day.number x.
        {
          match &rest with | same | greater end.
          - ipso ((symm &same) \disj _).
          - disj _, &greater.
        }
        let proof t := modus aequans (Ordered.Law.order.reflection &k (day.number &x)), &reached.
        leibniz &c in &t.
        ex &t quodlibet.
    +
      intro h.
      quod idem est.
Qed.

End subtraction. (* Date.Law.subtraction *)

Module succession. (* Date.Law.succession *)

(* Date.Law.succession.specification *)
Theorem specification
  : \forall (x : Date), day.number (next.day x) = day.number x \add 1%nat0_fast_decimal.
Proof.
  intro x.
  unfold next.day in |- *.
  ipso (addition.days.specification &x 1%nat0_fast_decimal).
Qed.

(* Date.Law.succession.inversion *)
Theorem inversion
  : \forall (x : Date) (y : Date), previous.day x = Some y \Biconditional next.day y = x.
Proof.
  intros x y.
  unfold previous.day, next.day in |- *.
  ipso (subtraction.specification &x 1%nat0_fast_decimal &y).
Qed.

(* Only day number 0 has no day before it, and that is the first day of
 * year 1.
 *)
(* Date.Law.succession.origin *)
Theorem origin
  : \forall (d : Date), previous.day d = None
    \Biconditional (year d = 1 \Conjunction d = year's.first.day d).
Proof.
  intro d.
  unfold previous.day in |- *.
  divide et impera.
  -
    intro e.
    let proof below := modus aequans (subtraction.failure &d 1%nat0_fast_decimal), &e.
    lemma zero : day.number d = 0%nat0_fast.
    {
      mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in &below |- *.
      lemma within : ((day.number d \into \Nat0) <= 0)%n0.
      {
        ipso (modus aequans (Nat0.Law.order.discreteness _ 0%n0), &below).
      }
      ipso (@Closure.Reflexive.Law.antisymmetry _ Nat0.LessThan _ _ _ &within
        (Nat0.Law.order.bottom _)).
    }
    lemma start : d = interpret.days 0%nat0_fast.
    {
      leibniz (symm &zero) in |- *.
      symm in |- *.
      ipso (number.section &d).
    }
    leibniz &start in |- *.
    divide et impera.
    +
      quod idem est.
    +
      lemma same
        : day.number (interpret.days 0%nat0_fast)
          = day.number (year's.first.day (interpret.days 0%nat0_fast)).
      {
        leibniz
          -> (number.retraction 0%nat0_fast),
          -> (first.year.decomposition (interpret.days 0%nat0_fast))
          in |- *.
        quod idem est.
      }
      ipso (number.injectivity &same).
  -
    intro h.
    match &h with | one same end.
    lemma below : day.number d < 1%nat0_fast_decimal.
    {
      leibniz &same in |- *.
      leibniz
        -> (first.year.decomposition &d),
        -> &one
        in |- *.
      unfold Nat0.Fast.LessThan in |- *.
      exists 1.
      quod idem est.
    }
    ipso (modus aequans (subtraction.failure &d 1%nat0_fast_decimal), &below).
Qed.

End succession. (* Date.Law.succession *)

Module difference. (* Date.Law.difference *)

(* The days from [x] to [k] days later balance as [k] against none. *)
(* Date.Law.difference.specification *)
Theorem specification
  : \forall (x : Date) (k : Days), between.days x (add.days x k)
    = (k \into Bin.Signed).
Proof.
  intros x k.
  unfold between.days in |- *.
  leibniz (addition.days.specification &x &k) in |- *.
  lemma balanced : (day.number x \add k) \add 0%nat0_fast = k \add day.number x.
  {
    match (Nat0.Fast.Law.addition.identity (day.number &x \add &k)) with | _ zero end.
    leibniz
      -> &zero,
      -> (Nat0.Fast.Law.addition.commutativity (day.number &x) &k)
      in |- *.
    quod idem est.
  }
  mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in &balanced |- *.
  leibniz (Integer.Law.difference.nat0.invariance &balanced) in |- *.
  ipso (Integer.Law.difference.nat0.right.identity _).
Qed.

End difference. (* Date.Law.difference *)

Module unix. (* Date.Law.unix *)

(* Date.Law.unix.addition *)
Theorem addition
  : \forall (d : Date) (k : Days), represent.unix.day (add.days d k)
    = (represent.unix.day d \add (k \into Bin.Signed)).
Proof.
  intros d k.
  unfold represent.unix.day, between.days in |- *.
  leibniz (addition.days.specification &d &k) in |- *.
  mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in |- *.
  leibniz (symm (Integer.Law.difference.nat0.right.identity
    (&k \into \Nat0))) in |- *.
  leibniz
    (Integer.Law.difference.nat0.additivity
      (day.number &d \into \Nat0)
      (day.number epoch.unix \into \Nat0)
      (&k \into \Nat0) 0%n0)
    in |- *.
  leibniz (Nat0.Law.addition.right.identity (day.number epoch.unix \into \Nat0))
    in |- *.
  quod idem est.
Qed.

(* Adding the epoch's day number back to the Unix day gives the day number,
 * which its conversion into [Option \Nat0.Fast] keeps.
 *)
(* Date.Law.unix.section *)
Theorem section : \forall (d : Date), interpret.unix.day (represent.unix.day d) = Some d.
Proof.
  intro d.
  lemma shifted
    : (represent.unix.day d \add (day.number epoch.unix \into Bin.Signed))
      = (day.number d \into Bin.Signed).
  {
    unfold represent.unix.day, between.days in |- *.
    mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    let e := day.number epoch.unix \into \Nat0 in |- *.
    let n := day.number &d \into \Nat0 in |- *.
    leibniz (symm (Integer.Law.difference.nat0.right.identity &e)) in |- *.
    leibniz (Integer.Law.difference.nat0.additivity &n &e &e 0%n0) in |- *.
    leibniz (Nat0.Law.addition.right.identity &e) in |- *.
    let proof balanced := Nat0.Law.addition.right.identity (&n \add &e).
    leibniz (Integer.Law.difference.nat0.invariance &balanced) in |- *.
    ipso (Integer.Law.difference.nat0.right.identity &n).
  }
  unfold interpret.unix.day in |- *.
  leibniz
    -> &shifted,
    -> (Bin.Signed.Law.narrowing.nat0.fast.retraction (day.number &d))
    in |- *.
  lemma facto : Some (interpret.days (day.number d)) = Some d.
  {
    leibniz (number.section &d) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* A Unix day with a date gives back the day number of that date, and the
 * epoch's day number added and taken away again cancels.
 *)
(* Date.Law.unix.specification *)
Theorem specification
  : \forall (u : Bin.Signed) (d : Date), interpret.unix.day u = Some d
    \Biconditional represent.unix.day d = u.
Proof.
  intros u d.
  divide et impera.
  -
    unfold interpret.unix.day in |- *.
    match ((&u \add (day.number epoch.unix \into Bin.Signed)) \into Option \Nat0.Fast) with
    |
    | n
    end |- e.
    +
      quod est absurdum.
    +
      intro h.
      let proof same := Option.Law.some.injectivity &h.
      leibniz (symm &same) in |- *.
      lemma facto
        : represent.unix.day (interpret.days n)
          = ((n \into Bin.Signed) \add (\negate (day.number epoch.unix \into Bin.Signed))).
      {
        unfold represent.unix.day, between.days in |- *.
        leibniz (number.retraction &n) in |- *.
        mutatis mutandis (Bin.Signed -> \Integer) in |- *.
        let e := day.number epoch.unix \into \Nat0 in |- *.
        let m := &n \into \Nat0 in |- *.
        leibniz
          <- (Integer.Law.difference.nat0.right.identity &m),
          <- (Integer.Law.difference.nat0.left.negation &e)
          in |- *.
        leibniz (Integer.Law.difference.nat0.additivity &m 0%n0 0%n0 &e) in |- *.
        let proof right_zero := Nat0.Law.addition.right.identity &m.
        leibniz
          -> &right_zero,
          -> (Nat0.Law.addition.left.identity &e)
          in |- *.
        quod idem est.
      }
      leibniz &facto in |- *.
      modus aequans
        (Bin.Signed.Law.narrowing.nat0.fast.specification
          (&u \add (day.number epoch.unix \into Bin.Signed)) &n),
          &e
        |- g.
      leibniz (symm &g) in |- *.
      mutatis mutandis (Bin.Signed -> \Integer) in |- *.
      ipso (Integer.Law.subtraction.inversion.addition _ _).
  -
    intro e.
    leibniz (symm &e) in |- *.
    ipso (unix.section &d).
Qed.

End unix. (* Date.Law.unix *)

End Law2. (* Date.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Date.Law *)

#[export]
Instance Date_comparable
  : Comparable Date :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := Date.Law.equality.reflection |}.

#[export]
Instance Date_hash
  : Hash Date :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Date_ordered
  : Ordered Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := Date.Law.order.strict.reflection
   ; Ordered.irreflexivity := Date.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @Date.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Date.Law.order.strict.trichotomy |}.

End Date. (* Date *)

#[export]
Abbreviation Date := Date.T.

Export (notations) Date.

#[export]
Existing Instance Date.Date_comparable.
#[export]
Existing Instance Date.Date_hash.
#[export]
Existing Instance Date.Date_ordered.

#[export]
Instance Date_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Date.Precedes) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.
