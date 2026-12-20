(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Calendar.All.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Ordered.

Local Open Scope principia_nat_fast_decimal_scope.

Example coding_calendar_all_delivers_month
  : Month
  := Month.January.

Example coding_calendar_all_delivers_month_conversion_nat_fast_retraction
  : forall (m : Month), Month.interpret.nat.fast (Month.represent.nat.fast m) = Some m
  := Month.Law.interpretation.nat.fast.retraction.

Example coding_calendar_all_delivers_month_conversion_nat_fast_specification
  : forall (n : Nat.Fast) (m : Month), Month.interpret.nat.fast n = Some m
    <-> Month.represent.nat.fast m = n
  := Month.Law.interpretation.nat.fast.specification.

Example coding_calendar_all_delivers_month_conversion_nat0_fast_retraction
  : forall (m : Month), Month.interpret.nat0.fast (Month.represent.nat0.fast m) = Some m
  := Month.Law.interpretation.nat0.fast.retraction.

Example coding_calendar_all_delivers_month_conversion_nat0_fast_specification
  : forall (k : Nat0.Fast) (m : Month), Month.interpret.nat0.fast k = Some m
    <-> Month.represent.nat0.fast m = k
  := Month.Law.interpretation.nat0.fast.specification.

Example coding_calendar_all_delivers_month_succession_forward_inverse
  : forall (m : Month), Month.prev (Month.next m) = m
  := Month.Law.succession.forward.inverse.

Example coding_calendar_all_delivers_month_succession_backward_inverse
  : forall (m : Month), Month.next (Month.prev m) = m
  := Month.Law.succession.backward.inverse.

Example coding_calendar_all_delivers_month_ordered
  : Ordered Month.Precedes
  := _.

Example coding_calendar_all_computes_month_represent_nat_fast
  : Month.represent.nat.fast Month.December = 12
  := Identity.reflexivity _.

Example coding_calendar_all_computes_month_interpret_nat_fast
  : Month.interpret.nat.fast 9 = Some Month.September
  := Identity.reflexivity _.

Example coding_calendar_all_computes_month_interpret_nat_fast_refusal
  : Month.interpret.nat.fast 13 = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_month_represent_nat0_fast
  : Month.represent.nat0.fast Month.December = 11%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_month_interpret_nat0_fast
  : Month.interpret.nat0.fast 0%nat0_fast_decimal = Some Month.January
  := Identity.reflexivity _.

Example coding_calendar_all_computes_month_interpret_nat0_fast_refusal
  : Month.interpret.nat0.fast 12%nat0_fast_decimal = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_month_next
  : Month.next Month.December = Month.January
  := Identity.reflexivity _.

Example coding_calendar_all_computes_month_prev
  : Month.prev Month.January = Month.December
  := Identity.reflexivity _.

Example coding_calendar_all_computes_month_compare
  : (Month.March <=> Month.October) = Comparison.Less
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_weekday
  : Weekday
  := Weekday.Monday.

Example coding_calendar_all_delivers_weekday_conversion_nat_fast_retraction
  : forall (w : Weekday), Weekday.interpret.nat.fast (Weekday.represent.nat.fast w) = Some w
  := Weekday.Law.interpretation.nat.fast.retraction.

Example coding_calendar_all_delivers_weekday_conversion_nat_fast_specification
  : forall (n : Nat.Fast) (w : Weekday), Weekday.interpret.nat.fast n = Some w
    <-> Weekday.represent.nat.fast w = n
  := Weekday.Law.interpretation.nat.fast.specification.

Example coding_calendar_all_delivers_weekday_conversion_nat0_fast_retraction
  : forall (w : Weekday), Weekday.interpret.nat0.fast (Weekday.represent.nat0.fast w) = Some w
  := Weekday.Law.interpretation.nat0.fast.retraction.

Example coding_calendar_all_delivers_weekday_conversion_nat0_fast_specification
  : forall (k : Nat0.Fast) (w : Weekday), Weekday.interpret.nat0.fast k = Some w
    <-> Weekday.represent.nat0.fast w = k
  := Weekday.Law.interpretation.nat0.fast.specification.

Example coding_calendar_all_delivers_weekday_succession_forward_inverse
  : forall (w : Weekday), Weekday.prev (Weekday.next w) = w
  := Weekday.Law.succession.forward.inverse.

Example coding_calendar_all_delivers_weekday_succession_backward_inverse
  : forall (w : Weekday), Weekday.next (Weekday.prev w) = w
  := Weekday.Law.succession.backward.inverse.

Example coding_calendar_all_computes_weekday_represent_nat_fast
  : Weekday.represent.nat.fast Weekday.Sunday = 7
  := Identity.reflexivity _.

Example coding_calendar_all_computes_weekday_interpret_nat_fast_refusal
  : Weekday.interpret.nat.fast 8 = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_weekday_represent_nat0_fast
  : Weekday.represent.nat0.fast Weekday.Sunday = 6%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_weekday_interpret_nat0_fast_refusal
  : Weekday.interpret.nat0.fast 7%nat0_fast_decimal = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_weekday_next
  : Weekday.next Weekday.Sunday = Weekday.Monday
  := Identity.reflexivity _.

Example coding_calendar_all_computes_weekday_prev
  : Weekday.prev Weekday.Monday = Weekday.Sunday
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_date
  : Date
  := Date.introduction 2024 Month.February 29 Assert.introduction.

Example coding_calendar_all_computes_date_leap_1900
  : Date.test.leap 1900 = false
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_leap_2000
  : Date.test.leap 2000 = true
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_leap_2023
  : Date.test.leap 2023 = false
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_leap_2024
  : Date.test.leap 2024 = true
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_days_in_year_common
  : Date.year's.days.common = 365
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_days_in_quadrennium
  : Date.quadrennium's.days = 1461
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_days_in_century
  : Date.century's.days = 36524
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_days_in_quadricentennium
  : Date.quadricentennium's.days = 146097
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_number_0001_01_01
  : Date.day.number (Date.introduction 1 Month.January 1 Assert.introduction) = 0%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_number_0004_12_31
  : Date.day.number (Date.introduction 4 Month.December 31 Assert.introduction) = 1460%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_number_0100_12_31
  : Date.day.number (Date.introduction 100 Month.December 31 Assert.introduction) = 36523%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_number_0400_12_31
  : Date.day.number (Date.introduction 400 Month.December 31 Assert.introduction) = 146096%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_number_1970_01_01
  : Date.day.number (Date.introduction 1970 Month.January 1 Assert.introduction) = 719162%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_number_2000_01_01
  : Date.day.number (Date.introduction 2000 Month.January 1 Assert.introduction) = 730119%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_number_2024_02_29
  : Date.day.number (Date.introduction 2024 Month.February 29 Assert.introduction) = 738944%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_number_9999_12_31
  : Date.day.number (Date.introduction 9999 Month.December 31 Assert.introduction) = 3652058%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_days_before_year_2001
  : Date.days.before.year 2001 = 730485%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_days_before_year_10000
  : Date.days.before.year 10000 = 3652059%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_day_of_year_2024_12_31
  : Date.year's.day (Date.introduction 2024 Month.December 31 Assert.introduction) = 366
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_make
  : Date.make 2024 Month.February 29 = Some (Date.introduction 2024 Month.February 29 Assert.introduction)
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_make_refusal_2023_02_29
  : Date.make 2023 Month.February 29 = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_make_refusal_1900_02_29
  : Date.make 1900 Month.February 29 = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_make_refusal_2024_04_31
  : Date.make 2024 Month.April 31 = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_compare
  : ((Date.introduction 1970 Month.January 1 Assert.introduction) <=>
    (Date.introduction 2000 Month.January 1 Assert.introduction))
    = Comparison.Less
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_date_leap_periodicity
  : forall (y : Nat.Fast), Date.test.leap (y + 400%nat_fast_decimal)%nat_fast = Date.test.leap y
  := Date.Law.leap.periodicity.

Example coding_calendar_all_delivers_date_months_length_boundedness
  : forall (y : Nat.Fast) (m : Month),
      (28%nat_fast_decimal <= Date.month's.days y m
        /\ Date.month's.days y m <= 31%nat_fast_decimal)%nat_fast
  := Date.Law.months.length.boundedness.

Example coding_calendar_all_delivers_date_months_succession
  : forall (y : Nat.Fast) (m : Month),
      ~ (m = Month.December)
      -> Date.days.before.month y (Month.next m)
        = (Date.days.before.month y m + (Date.month's.days y m \into \Nat0.Fast))%nat0_fast
  := Date.Law.months.succession.

Example coding_calendar_all_delivers_date_months_completion
  : forall (y : Nat.Fast),
      (Date.days.before.month y Month.December + 31%nat0_fast_decimal)%nat0_fast
      = (Date.year's.days y \into \Nat0.Fast)
  := Date.Law.months.completion.

Example coding_calendar_all_delivers_date_months_boundedness
  : forall (y : Nat.Fast) (m : Month),
      (Date.days.before.month y m + (Date.month's.days y m \into \Nat0.Fast)
        <= (Date.year's.days y \into \Nat0.Fast))%nat0_fast
  := Date.Law.months.boundedness.

Example coding_calendar_all_delivers_date_year_length_dichotomy
  : forall (y : Nat.Fast), Date.year's.days y = 365 \/ Date.year's.days y = 366
  := Date.Law.year.length.dichotomy.

Example coding_calendar_all_delivers_date_year_length_specification
  : forall (y : Nat.Fast), Date.year's.days y = 366 <-> Date.test.leap y = true
  := Date.Law.year.length.specification.

Example coding_calendar_all_delivers_date_ordinal_decomposition
  : forall (x : Date),
      (Date.year's.day x \into \Nat0.Fast)
      = (Date.days.before.month (Date.year x) (Date.month x) + (Date.day x \into \Nat0.Fast))%nat0_fast
  := Date.Law.ordinal.decomposition.

Example coding_calendar_all_delivers_date_ordinal_boundedness
  : forall (x : Date),
      ((Date.year's.day x \into \Nat0.Fast) <= (Date.year's.days (Date.year x) \into \Nat0.Fast))%nat0_fast
  := Date.Law.ordinal.boundedness.

Example coding_calendar_all_delivers_date_year_antecedence_translation
  : forall (y : Nat.Fast) (k : Nat.Fast),
      Date.years.before (y + k)%nat_fast = (Date.years.before y + (k \into \Nat0.Fast))%nat0_fast
  := Date.Law.year.antecedence.translation.

Example coding_calendar_all_delivers_date_year_periodicity
  : forall (y : Nat.Fast),
      Date.days.before.year (y + 400%nat_fast_decimal)%nat_fast
      = (Date.days.before.year y + (Date.quadricentennium's.days \into \Nat0.Fast))%nat0_fast
  := Date.Law.year.periodicity.

Example coding_calendar_all_delivers_date_year_antecedence_restoration
  : forall (y : Nat.Fast), (Date.years.before y + 1%nat0_fast_decimal)%nat0_fast
    = (y \into \Nat0.Fast)
  := Date.Law.year.antecedence.restoration.

Example coding_calendar_all_delivers_date_year_succession
  : forall (y : Nat.Fast),
      Date.days.before.year (y + 1)%nat_fast
      = (Date.days.before.year y + (Date.year's.days y \into \Nat0.Fast))%nat0_fast
  := Date.Law.year.succession.

Example coding_calendar_all_delivers_date_year_monotonicity
  : forall (y : Nat.Fast) (k : Nat.Fast),
      (Date.days.before.year y + (Date.year's.days y \into \Nat0.Fast)
        <= Date.days.before.year (y + k)%nat_fast)%nat0_fast
  := Date.Law.year.monotonicity.

Example coding_calendar_all_delivers_date_months_monotonicity
  : forall (y : Nat.Fast) (m1 : Month) (m2 : Month),
      (m1 <=> m2) = Comparison.Less
      -> (Date.days.before.month y m1 + (Date.month's.days y m1 \into \Nat0.Fast)
          <= Date.days.before.month y m2)%nat0_fast
  := Date.Law.months.monotonicity.

Example coding_calendar_all_delivers_date_validity_boundedness
  : forall (x : Date),
      ((Date.day x \into \Nat0.Fast)
        <= (Date.month's.days (Date.year x) (Date.month x) \into \Nat0.Fast))%nat0_fast
  := Date.Law.validity.boundedness.

Example coding_calendar_all_delivers_date_order_strict_reflection
  : forall (x1 : Date) (x2 : Date), Date.precedes x1 x2 = true <-> (x1 < x2)%date
  := Date.Law.order.strict.reflection.

Example coding_calendar_all_delivers_date_equality_reflection
  : forall (x1 : Date) (x2 : Date), Date.equal_to x1 x2 = true <-> x1 = x2
  := Date.Law.equality.reflection.

Example coding_calendar_all_delivers_date_number_decomposition
  : forall (x : Date),
      (Date.day.number x + 1%nat0_fast_decimal)%nat0_fast
      = (Date.days.before.year (Date.year x) + (Date.year's.day x \into \Nat0.Fast))%nat0_fast
  := Date.Law.number.decomposition.

Example coding_calendar_all_delivers_date_number_comparison
  : forall (x1 : Date) (x2 : Date),
      (x1 <=> x2) = ((Date.day.number x1) <=> (Date.day.number x2))
  := Ordered.Law.comparison.embedding Date.day.number Date.Law.number.order.

Example coding_calendar_all_delivers_date_number_order
  : forall (x1 : Date) (x2 : Date),
      (x1 < x2)%date <-> (Date.day.number x1 < Date.day.number x2)%nat0_fast
  := Date.Law.number.order.

Example coding_calendar_all_delivers_date_number_injectivity
  : forall (x1 : Date) (x2 : Date), Date.day.number x1 = Date.day.number x2 -> x1 = x2
  := @Date.Law.number.injectivity.

Example coding_calendar_all_delivers_date_ordered
  : Ordered Date.Precedes
  := _.

Example coding_calendar_all_delivers_date_calendar_boundedness
  : forall (y : Nat.Fast) (days : Nat0.Fast),
      (days < (Date.year's.days y \into \Nat0.Fast))%nat0_fast
      -> (Date.days.before.month y (Date.month.after.days y days) <= days)%nat0_fast
        /\ (days
            < Date.days.before.month y (Date.month.after.days y days)
              + (Date.month's.days y (Date.month.after.days y days) \into \Nat0.Fast))%nat0_fast
  := Date.Law.calendar.boundedness.

Example coding_calendar_all_delivers_date_calendar_validity
  : forall (y : Nat.Fast) (days : Nat0.Fast),
      (days < (Date.year's.days y \into \Nat0.Fast))%nat0_fast
      -> Assert
          (Date.test.valid y (Date.month.after.days y days) (Date.day.after.days y days))
  := Date.Law.calendar.validity.

Example coding_calendar_all_delivers_date_calendar_ordinal_validity
  : forall (y : Nat.Fast) (d : Nat.Fast),
      Assert (d \precedes_or_equal_to (Date.year's.days y))
      -> Assert
          (Date.test.valid y
              (Date.month.after.days y
                (Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal))
              (Date.day.after.days y
                (Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal)))
  := Date.Law.calendar.ordinal.validity.

Example coding_calendar_all_delivers_date_calendar_inversion
  : forall (y : Nat.Fast) (m : Month) (d : Nat.Fast),
      Assert (Date.test.valid y m d)
      -> Date.calendar y
          (Date.days.before.month y m
            + Nat0.Fast.sub.saturating (d \into \Nat0.Fast) 1%nat0_fast_decimal)%nat0_fast
        = (m \product d)
  := Date.Law.calendar.inversion.

Example coding_calendar_all_delivers_date_calendar_reconstruction
  : forall (y : Nat.Fast) (days : Nat0.Fast),
      (days < (Date.year's.days y \into \Nat0.Fast))%nat0_fast
      -> (Date.days.before.month y (Date.month.after.days y days)
            + Nat0.Fast.sub.saturating (Date.day.after.days y days \into \Nat0.Fast)
                1%nat0_fast_decimal)%nat0_fast
        = days
  := Date.Law.calendar.reconstruction.

Example coding_calendar_all_delivers_date_division_year_boundedness
  : forall (n : Nat0.Fast),
      (\pi_2 (Date.divide.euclidean.year n)
        < (Date.year's.days (Nat0.Fast.successor (\pi_1 (Date.divide.euclidean.year n)))
            \into \Nat0.Fast))%nat0_fast
  := Date.Law.division.year.boundedness.

Example coding_calendar_all_delivers_date_division_year_reconstruction
  : forall (n : Nat0.Fast),
      (Date.days.before.year (Nat0.Fast.successor (\pi_1 (Date.divide.euclidean.year n)))
        + \pi_2 (Date.divide.euclidean.year n))%nat0_fast
      = n
  := Date.Law.division.year.reconstruction.

Example coding_calendar_all_delivers_date_ordinal_section
  : forall (x : Date), Date.interpret.ordinal (Date.year x) (Date.year's.day x) = Some x
  := Date.Law.ordinal.section.

Example coding_calendar_all_delivers_date_number_retraction
  : forall (n : Nat0.Fast), Date.day.number (Date.interpret.days n) = n
  := Date.Law.number.retraction.

Example coding_calendar_all_delivers_date_number_section
  : forall (x : Date), Date.interpret.days (Date.day.number x) = x
  := Date.Law.number.section.

Example coding_calendar_all_delivers_date_weekdays_totality
  : forall (n : Nat0.Fast),
    ~ (Weekday.interpret.nat0.fast (Nat0.Fast.modulo n Weekday.week's.days) = None)
  := Date.Law.weekdays.totality.

Example coding_calendar_all_delivers_date_weekdays_succession
  : forall (n : Nat0.Fast),
      Date.day's.weekday.number (n + 1%nat0_fast_decimal)%nat0_fast
      = Weekday.next (Date.day's.weekday.number n)
  := Date.Law.weekdays.succession.

Example coding_calendar_all_delivers_date_weekdays_periodicity
  : forall (n : Nat0.Fast),
      Date.day's.weekday.number (n + (Weekday.week's.days \into \Nat0.Fast))%nat0_fast
        = Date.day's.weekday.number n
  := Date.Law.weekdays.periodicity.

Example coding_calendar_all_delivers_date_weekdays_quadricentennium_periodicity
  : forall (n : Nat0.Fast),
      Date.day's.weekday.number (n + (Date.quadricentennium's.days \into \Nat0.Fast))%nat0_fast
      = Date.day's.weekday.number n
  := Date.Law.weekdays.quadricentennium.periodicity.

Example coding_calendar_all_computes_date_interpret_days_0
  : ((Date.interpret.days 0%nat0_fast_decimal) <=> (Date.introduction 1 Month.January 1 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_days_1460
  : ((Date.interpret.days 1460%nat0_fast_decimal) <=>
    (Date.introduction 4 Month.December 31 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_days_36523
  : ((Date.interpret.days 36523%nat0_fast_decimal) <=>
    (Date.introduction 100 Month.December 31 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_days_146096
  : ((Date.interpret.days 146096%nat0_fast_decimal) <=>
    (Date.introduction 400 Month.December 31 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_days_738944
  : ((Date.interpret.days 738944%nat0_fast_decimal) <=>
    (Date.introduction 2024 Month.February 29 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_days_739940
  : ((Date.interpret.days 739940%nat0_fast_decimal) <=>
    (Date.introduction 2026 Month.November 21 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_days_3652058
  : ((Date.interpret.days 3652058%nat0_fast_decimal) <=>
    (Date.introduction 9999 Month.December 31 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_ordinal_2024_60
  : Option.map Date.day.number (Date.interpret.ordinal 2024 60) = Some 738944%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_ordinal_2024_366
  : Option.map Date.day.number (Date.interpret.ordinal 2024 366) = Some 739250%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_ordinal_refusal_2023_366
  : Option.map Date.day.number (Date.interpret.ordinal 2023 366) = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_weekday_0001_01_01
  : Date.weekday (Date.introduction 1 Month.January 1 Assert.introduction) = Weekday.Monday
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_weekday_0400_12_31
  : Date.weekday (Date.introduction 400 Month.December 31 Assert.introduction) = Weekday.Sunday
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_weekday_1970_01_01
  : Date.weekday (Date.introduction 1970 Month.January 1 Assert.introduction) = Weekday.Thursday
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_weekday_2000_01_01
  : Date.weekday (Date.introduction 2000 Month.January 1 Assert.introduction) = Weekday.Saturday
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_weekday_2026_11_21
  : Date.weekday (Date.introduction 2026 Month.November 21 Assert.introduction) = Weekday.Saturday
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_date_extensionality
  : forall (x1 : Date) (x2 : Date),
      Date.year x1 = Date.year x2 -> Date.month x1 = Date.month x2 -> Date.day x1 = Date.day x2
      -> x1 = x2
  := Date.Law.extensionality.

Example coding_calendar_all_delivers_date_year_antecedence_section
  : forall (y : Nat.Fast), Nat0.Fast.successor (Date.years.before y) = y
  := Date.Law.year.antecedence.section.

Example coding_calendar_all_delivers_date_months_validity_minimum
  : forall (y : Nat.Fast) (m : Month), Assert (Date.test.valid y m 1)
  := Date.Law.months.validity.minimum.

Example coding_calendar_all_delivers_date_months_validity_maximum
  : forall (y : Nat.Fast) (m : Month), Assert (Date.test.valid y m (Date.month's.days y m))
  := Date.Law.months.validity.maximum.

Example coding_calendar_all_delivers_date_months_validity_clamping
  : forall (y : Nat.Fast) (m : Month) (n : Nat.Fast),
      Assert (Date.test.valid y m (\min n (Date.month's.days y m)))
  := Date.Law.months.validity.clamping.

Example coding_calendar_all_delivers_date_months_totality
  : forall (n : Nat0.Fast),
    ~ (Month.interpret.nat0.fast (n %. Month.year's.months)%nat0_fast = None)
  := Date.Law.months.totality.

Example coding_calendar_all_delivers_date_first_month_specification
  : forall (d : Date),
      Date.year (Date.month's.first.day d) = Date.year d
      /\ Date.month (Date.month's.first.day d) = Date.month d
      /\ Date.day (Date.month's.first.day d) = 1
  := Date.Law.first.month.specification.

Example coding_calendar_all_delivers_date_first_month_decomposition
  : forall (d : Date),
      Date.day.number (Date.month's.first.day d)
      = (Date.days.before.year (Date.year d)
        + Date.days.before.month (Date.year d) (Date.month d))%nat0_fast
  := Date.Law.first.month.decomposition.

Example coding_calendar_all_delivers_date_first_month_order
  : forall (d : Date), (Date.day.number (Date.month's.first.day d) <= Date.day.number d)%nat0_fast
  := Date.Law.first.month.order.

Example coding_calendar_all_delivers_date_first_year_specification
  : forall (d : Date),
      Date.year (Date.year's.first.day d) = Date.year d
      /\ Date.month (Date.year's.first.day d) = Month.January
      /\ Date.day (Date.year's.first.day d) = 1
  := Date.Law.first.year.specification.

Example coding_calendar_all_delivers_date_first_year_decomposition
  : forall (d : Date), Date.day.number (Date.year's.first.day d)
    = Date.days.before.year (Date.year d)
  := Date.Law.first.year.decomposition.

Example coding_calendar_all_delivers_date_first_year_order
  : forall (d : Date), (Date.day.number (Date.year's.first.day d) <= Date.day.number d)%nat0_fast
  := Date.Law.first.year.order.

Example coding_calendar_all_delivers_date_last_month_specification
  : forall (d : Date),
      Date.year (Date.month's.last.day d) = Date.year d
      /\ Date.month (Date.month's.last.day d) = Date.month d
      /\ Date.day (Date.month's.last.day d) = Date.month's.days (Date.year d) (Date.month d)
  := Date.Law.last.month.specification.

Example coding_calendar_all_delivers_date_last_month_decomposition
  : forall (d : Date),
      (Date.day.number (Date.month's.last.day d) + 1
        = Date.days.before.year (Date.year d)
          + (Date.days.before.month (Date.year d) (Date.month d)
            + (Date.month's.days (Date.year d) (Date.month d) \into \Nat0.Fast)))%nat0_fast
  := Date.Law.last.month.decomposition.

Example coding_calendar_all_delivers_date_last_month_order
  : forall (d : Date), (Date.day.number d <= Date.day.number (Date.month's.last.day d))%nat0_fast
  := Date.Law.last.month.order.

Example coding_calendar_all_delivers_date_last_year_specification
  : forall (d : Date),
      Date.year (Date.year's.last.day d) = Date.year d
      /\ Date.month (Date.year's.last.day d) = Month.December
      /\ Date.day (Date.year's.last.day d) = 31
  := Date.Law.last.year.specification.

Example coding_calendar_all_delivers_date_last_year_decomposition
  : forall (d : Date),
      (Date.day.number (Date.year's.last.day d) + 1
        = Date.days.before.year (Date.year d)
          + (Date.year's.days (Date.year d) \into \Nat0.Fast))%nat0_fast
  := Date.Law.last.year.decomposition.

Example coding_calendar_all_delivers_date_last_year_order
  : forall (d : Date), (Date.day.number d <= Date.day.number (Date.year's.last.day d))%nat0_fast
  := Date.Law.last.year.order.

Example coding_calendar_all_delivers_date_addition_days_specification
  : forall (x : Date) (k : Nat0.Fast),
      Date.day.number (Date.add.days x k) = (Date.day.number x + k)%nat0_fast
  := Date.Law.addition.days.specification.

Example coding_calendar_all_delivers_date_addition_days_identity
  : forall (x : Date), Date.add.days x 0%nat0_fast = x
  := Date.Law.addition.days.identity.

Example coding_calendar_all_delivers_date_addition_days_associativity
  : forall (x : Date) (k : Nat0.Fast) (l : Nat0.Fast),
      Date.add.days (Date.add.days x k) l = Date.add.days x (k + l)%nat0_fast
  := Date.Law.addition.days.associativity.

Example coding_calendar_all_delivers_date_addition_months_specification
  : forall (d : Date) (k : Nat0.Fast),
      Date.month.number (Date.add.months d k) = (Date.month.number d + k)%nat0_fast
      /\ Date.day (Date.add.months d k)
          = \min (Date.day d)
              (Date.month's.days (Date.year (Date.add.months d k))
                (Date.month (Date.add.months d k)))
  := Date.Law.addition.months.specification.

Example coding_calendar_all_delivers_date_addition_months_preservation
  : forall (d : Date) (k : Nat0.Fast),
      (Date.day d
        <= Date.month's.days (Date.year (Date.add.months d k))
          (Date.month (Date.add.months d k)))%nat_fast
      -> Date.day (Date.add.months d k) = Date.day d
  := Date.Law.addition.months.preservation.

Example coding_calendar_all_delivers_date_addition_months_identity
  : forall (d : Date), Date.add.months d 0%nat0_fast = d
  := Date.Law.addition.months.identity.

Example coding_calendar_all_delivers_date_addition_years_specification
  : forall (d : Date) (k : Nat0.Fast),
      (Date.year (Date.add.years d k) \into \Nat0.Fast) = ((Date.year d \into \Nat0.Fast) + k)%nat0_fast
      /\ Date.month (Date.add.years d k) = Date.month d
      /\ Date.day (Date.add.years d k)
          = \min (Date.day d) (Date.month's.days (Date.year (Date.add.years d k)) (Date.month d))
  := Date.Law.addition.years.specification.

Example coding_calendar_all_delivers_date_addition_years_preservation
  : forall (d : Date) (k : Nat0.Fast),
      (Date.day d <= Date.month's.days (Date.year (Date.add.years d k)) (Date.month d))%nat_fast
      -> Date.day (Date.add.years d k) = Date.day d
  := Date.Law.addition.years.preservation.

Example coding_calendar_all_delivers_date_addition_years_identity
  : forall (d : Date), Date.add.years d 0%nat0_fast = d
  := Date.Law.addition.years.identity.

Example coding_calendar_all_delivers_date_addition_years_reduction
  : forall (d : Date) (k : Nat0.Fast),
      Date.add.years d k = Date.add.months d (k * (Month.year's.months \into \Nat0.Fast))%nat0_fast
  := Date.Law.addition.years.reduction.

Example coding_calendar_all_delivers_date_subtraction_inversion_addition
  : forall (x : Date) (k : Nat0.Fast), Date.sub.days (Date.add.days x k) k = Some x
  := Date.Law.subtraction.inversion.addition.

Example coding_calendar_all_delivers_date_subtraction_specification
  : forall (x : Date) (k : Nat0.Fast) (y : Date),
      Date.sub.days x k = Some y <-> Date.add.days y k = x
  := Date.Law.subtraction.specification.

Example coding_calendar_all_delivers_date_subtraction_failure
  : forall (x : Date) (k : Nat0.Fast),
      Date.sub.days x k = None <-> (Date.day.number x < k)%nat0_fast
  := Date.Law.subtraction.failure.

Example coding_calendar_all_delivers_date_succession_specification
  : forall (x : Date), Date.day.number (Date.next.day x) = (Date.day.number x + 1)%nat0_fast
  := Date.Law.succession.specification.

Example coding_calendar_all_delivers_date_succession_inversion
  : forall (x : Date) (y : Date), Date.previous.day x = Some y <-> Date.next.day y = x
  := Date.Law.succession.inversion.

Example coding_calendar_all_delivers_date_succession_origin
  : forall (d : Date),
      Date.previous.day d = None <-> (Date.year d = 1 /\ d = Date.year's.first.day d)
  := Date.Law.succession.origin.

Example coding_calendar_all_delivers_date_difference_specification
  : forall (x : Date) (k : Nat0.Fast), Date.between.days x (Date.add.days x k) = (k \into Bin.Signed)
  := Date.Law.difference.specification.

Example coding_calendar_all_delivers_date_unix_addition
  : forall (d : Date) (k : Nat0.Fast),
      Date.represent.unix.day (Date.add.days d k)
        = (Date.represent.unix.day d + (k \into Bin.Signed))%b
  := Date.Law.unix.addition.

Example coding_calendar_all_delivers_date_unix_section
  : forall (d : Date), Date.interpret.unix.day (Date.represent.unix.day d) = Some d
  := Date.Law.unix.section.

Example coding_calendar_all_delivers_date_unix_specification
  : forall (u : Bin.Signed) (d : Date), Date.interpret.unix.day u = Some d
    <-> Date.represent.unix.day d = u
  := Date.Law.unix.specification.

Example coding_calendar_all_computes_date_precedes_or_equal_to
  : ((Date.introduction 1970 Month.January 1 Assert.introduction)
    \precedes_or_equal_to (Date.introduction 2000 Month.January 1 Assert.introduction))
    = true
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_next_day_2023_12_31
  : ((Date.next.day (Date.introduction 2023 Month.December 31 Assert.introduction)) <=>
      (Date.introduction 2024 Month.January 1 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_add_days_2024_02_28
  : ((Date.add.days (Date.introduction 2024 Month.February 28 Assert.introduction) 1%nat0_fast_decimal) <=>
      (Date.introduction 2024 Month.February 29 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_sub_days_2024_03_01
  : Option.map Date.day.number
      (Date.sub.days (Date.introduction 2024 Month.March 1 Assert.introduction) 1%nat0_fast_decimal)
    = Some 738944%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_previous_day_refusal_0001_01_01
  : Date.previous.day (Date.introduction 1 Month.January 1 Assert.introduction) = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_between_days_2000_01_01_2024_02_29
  : Date.between.days
      (Date.introduction 2000 Month.January 1 Assert.introduction)
        (Date.introduction 2024 Month.February 29 Assert.introduction)
    = (8825%nat0_fast_decimal \into Bin.Signed)
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_between_days_2024_02_29_2000_01_01
  : Date.between.days
      (Date.introduction 2024 Month.February 29 Assert.introduction)
        (Date.introduction 2000 Month.January 1 Assert.introduction)
    = (- (8825%nat0_fast_decimal \into Bin.Signed))%b
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_months_first_day_2024_07_15
  : ((Date.month's.first.day (Date.introduction 2024 Month.July 15 Assert.introduction)) <=>
      (Date.introduction 2024 Month.July 1 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_months_last_day_2024_02_10
  : ((Date.month's.last.day (Date.introduction 2024 Month.February 10 Assert.introduction)) <=>
      (Date.introduction 2024 Month.February 29 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_months_last_day_2023_02_10
  : ((Date.month's.last.day (Date.introduction 2023 Month.February 10 Assert.introduction)) <=>
      (Date.introduction 2023 Month.February 28 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_years_first_day_2024_07_15
  : ((Date.year's.first.day (Date.introduction 2024 Month.July 15 Assert.introduction)) <=>
      (Date.introduction 2024 Month.January 1 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_years_last_day_2024_07_15
  : ((Date.year's.last.day (Date.introduction 2024 Month.July 15 Assert.introduction)) <=>
      (Date.introduction 2024 Month.December 31 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_month_number_2024_03_15
  : Date.month.number (Date.introduction 2024 Month.March 15 Assert.introduction) = 24278%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_add_months_2024_01_31
  : ((Date.add.months (Date.introduction 2024 Month.January 31 Assert.introduction) 1%nat0_fast_decimal) <=>
      (Date.introduction 2024 Month.February 29 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_add_months_2023_01_31
  : ((Date.add.months (Date.introduction 2023 Month.January 31 Assert.introduction) 1%nat0_fast_decimal) <=>
      (Date.introduction 2023 Month.February 28 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_add_months_2024_03_15
  : ((Date.add.months (Date.introduction 2024 Month.March 15 Assert.introduction) 11%nat0_fast_decimal) <=>
      (Date.introduction 2025 Month.February 15 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_add_months_stepwise_2024_01_31
  : ((Date.add.months
        (Date.add.months (Date.introduction 2024 Month.January 31 Assert.introduction) 1%nat0_fast_decimal)
          1%nat0_fast_decimal) <=>
      (Date.introduction 2024 Month.March 29 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_add_months_whole_2024_01_31
  : ((Date.add.months (Date.introduction 2024 Month.January 31 Assert.introduction) 2%nat0_fast_decimal) <=>
      (Date.introduction 2024 Month.March 31 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_add_years_2024_02_29
  : ((Date.add.years (Date.introduction 2024 Month.February 29 Assert.introduction) 1%nat0_fast_decimal) <=>
      (Date.introduction 2025 Month.February 28 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_add_years_2024_02_29_by_4
  : ((Date.add.years (Date.introduction 2024 Month.February 29 Assert.introduction) 4%nat0_fast_decimal) <=>
      (Date.introduction 2028 Month.February 29 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_epoch_unix
  : Date.day.number Date.epoch.unix = 719162%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_represent_unix_day_1970_01_01
  : Date.represent.unix.day (Date.introduction 1970 Month.January 1 Assert.introduction) = 0%b
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_represent_unix_day_2000_01_01
  : Date.represent.unix.day (Date.introduction 2000 Month.January 1 Assert.introduction)
    = (10957%nat0_fast_decimal \into Bin.Signed)
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_represent_unix_day_0001_01_01
  : Date.represent.unix.day (Date.introduction 1 Month.January 1 Assert.introduction)
    = (- (719162%nat0_fast_decimal \into Bin.Signed))%b
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_unix_day_0
  : Option.map Date.day.number (Date.interpret.unix.day 0%b) = Some 719162%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_date_interpret_unix_day_refusal
  : Date.interpret.unix.day (- (719163%nat0_fast_decimal \into Bin.Signed))%b = None
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_date_weekdays_specification
  : forall (n : Nat0.Fast),
      Weekday.represent.nat0.fast (Date.day's.weekday.number n)
        = (n %. Weekday.week's.days)%nat0_fast
  := Date.Law.weekdays.specification.

Example coding_calendar_all_delivers_date_number_boundedness
  : forall (d : Date),
      (Date.days.before.year (Date.year d) <= Date.day.number d
        /\ Date.day.number d < Date.days.before.year (Date.year d + 1)%nat_fast)%nat0_fast
  := Date.Law.number.boundedness.

Example coding_calendar_all_delivers_date_year_uniqueness
  : forall (y1 : Nat.Fast) (y2 : Nat.Fast) (n : Nat0.Fast),
      (Date.days.before.year y1 <= n)%nat0_fast
        -> (n < Date.days.before.year (y1 + 1)%nat_fast)%nat0_fast
      -> (Date.days.before.year y2 <= n)%nat0_fast
        -> (n < Date.days.before.year (y2 + 1)%nat_fast)%nat0_fast
      -> y1 = y2
  := @Date.Law.year.uniqueness.

Example coding_calendar_all_delivers_iso_week_date
  : IsoWeekDate
  := IsoWeekDate.introduction 2025 1 Weekday.Monday Assert.introduction.

Example coding_calendar_all_delivers_iso_week_date_january_decomposition
  : forall (y : Nat.Fast),
      Date.day.number (IsoWeekDate.year's.january.fourth y)
        = (Date.days.before.year y + 3%nat0_fast_decimal)%nat0_fast
  := IsoWeekDate.Law.january.decomposition.

Example coding_calendar_all_delivers_iso_week_date_january_succession
  : forall (y : Nat.Fast),
      Date.day.number (IsoWeekDate.year's.january.fourth (y + 1)%nat_fast)
      = (Date.day.number (IsoWeekDate.year's.january.fourth y)
        + (Date.year's.days y \into \Nat0.Fast))%nat0_fast
  := IsoWeekDate.Law.january.succession.

Example coding_calendar_all_delivers_iso_week_date_january_weekday
  : forall (y : Nat.Fast),
      (Date.day.number (IsoWeekDate.year's.january.fourth y) %. Weekday.week's.days)%nat0_fast
      = Weekday.represent.nat0.fast
          (Weekday.next (Weekday.next (Weekday.next
            (Date.day's.weekday.number (Date.days.before.year y)))))
  := IsoWeekDate.Law.january.weekday.

Example coding_calendar_all_delivers_iso_week_date_start_decomposition
  : forall (y : Nat.Fast),
      IsoWeekDate.year's.start y
      = (Date.day.number (IsoWeekDate.year's.january.fourth y) /. Weekday.week's.days
        * (Weekday.week's.days \into \Nat0.Fast))%nat0_fast
  := IsoWeekDate.Law.start.decomposition.

Example coding_calendar_all_delivers_iso_week_date_start_weekday
  : forall (y : Nat.Fast), Date.day's.weekday.number (IsoWeekDate.year's.start y) = Weekday.Monday
  := IsoWeekDate.Law.start.weekday.

Example coding_calendar_all_delivers_iso_week_date_start_boundedness
  : forall (y : Nat.Fast),
      (IsoWeekDate.year's.start y <= Date.day.number (IsoWeekDate.year's.january.fourth y)
        /\ Date.day.number (IsoWeekDate.year's.january.fourth y)
            < IsoWeekDate.year's.start y + (Weekday.week's.days \into \Nat0.Fast))%nat0_fast
  := IsoWeekDate.Law.start.boundedness.

Example coding_calendar_all_delivers_iso_week_date_year_length_dichotomy
  : forall (y : Nat.Fast),
      IsoWeekDate.year's.weeks y = 52%nat0_fast_decimal
        \/ IsoWeekDate.year's.weeks y = 53%nat0_fast_decimal
  := IsoWeekDate.Law.year.length.dichotomy.

Example coding_calendar_all_delivers_iso_week_date_year_length_specification
  : forall (y : Nat.Fast),
      IsoWeekDate.year's.weeks y = 53%nat0_fast_decimal
      <-> (Date.day's.weekday.number (Date.days.before.year y) = Weekday.Thursday
          \/ (Date.test.leap y = true
              /\ Date.day's.weekday.number (Date.days.before.year y) = Weekday.Wednesday))
  := IsoWeekDate.Law.year.length.specification.

Example coding_calendar_all_delivers_iso_week_date_year_length_carry
  : forall (y : Nat.Fast),
      (Date.day.number (IsoWeekDate.year's.january.fourth (y + 1)%nat_fast) /. Weekday.week's.days
        = Date.day.number (IsoWeekDate.year's.january.fourth y) /. Weekday.week's.days
          + IsoWeekDate.year's.weeks y)%nat0_fast
  := IsoWeekDate.Law.year.length.carry.

Example coding_calendar_all_delivers_iso_week_date_year_succession
  : forall (y : Nat.Fast),
      IsoWeekDate.year's.start (y + 1)%nat_fast
      = (IsoWeekDate.year's.start y + IsoWeekDate.year's.weeks y
        * (Weekday.week's.days \into \Nat0.Fast))%nat0_fast
  := IsoWeekDate.Law.year.succession.

Example coding_calendar_all_delivers_iso_week_date_extensionality
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      IsoWeekDate.year x1 = IsoWeekDate.year x2
      -> IsoWeekDate.week x1 = IsoWeekDate.week x2
      -> IsoWeekDate.weekday x1 = IsoWeekDate.weekday x2
      -> x1 = x2
  := IsoWeekDate.Law.extensionality.

Example coding_calendar_all_delivers_iso_week_date_week_boundedness
  : forall (k : Nat0.Fast),
      let y :=
        Date.year
          (Date.interpret.days
            (k * (Weekday.week's.days \into \Nat0.Fast)
              + Weekday.represent.nat0.fast Weekday.Thursday)%nat0_fast) in
      (Date.day.number (IsoWeekDate.year's.january.fourth y) /. Weekday.week's.days <= k
        /\ k
          < Date.day.number (IsoWeekDate.year's.january.fourth (y + 1)%nat_fast)
            /. Weekday.week's.days)%nat0_fast
  := IsoWeekDate.Law.week.boundedness.

Example coding_calendar_all_delivers_iso_week_date_week_location
  : forall (y : Nat.Fast) (k : Nat0.Fast),
      (Date.day.number (IsoWeekDate.year's.january.fourth y) /. Weekday.week's.days <= k
        -> k
          < Date.day.number (IsoWeekDate.year's.january.fourth (y + 1)%nat_fast)
            /. Weekday.week's.days
        -> Date.days.before.year y
          <= k * (Weekday.week's.days \into \Nat0.Fast)
            + Weekday.represent.nat0.fast Weekday.Thursday
          /\ k * (Weekday.week's.days \into \Nat0.Fast)
            + Weekday.represent.nat0.fast Weekday.Thursday
              < Date.days.before.year (y + 1)%nat_fast)%nat0_fast
  := IsoWeekDate.Law.week.location.

Example coding_calendar_all_delivers_iso_week_date_conversion_date_retraction
  : forall (d : Date), (d \into IsoWeekDate) \into Date = d
  := IsoWeekDate.Law.conversion.date.retraction.

Example coding_calendar_all_delivers_iso_week_date_conversion_date_section
  : forall (x : IsoWeekDate), (x \into Date) \into IsoWeekDate = x
  := IsoWeekDate.Law.conversion.date.section.

Example coding_calendar_all_delivers_iso_week_date_weekday_agreement_forward
  : forall (d : Date), IsoWeekDate.weekday (d \into IsoWeekDate) = Date.weekday d
  := IsoWeekDate.Law.weekday.agreement.forward.

Example coding_calendar_all_delivers_iso_week_date_weekday_agreement_backward
  : forall (x : IsoWeekDate), Date.weekday (x \into Date) = IsoWeekDate.weekday x
  := IsoWeekDate.Law.weekday.agreement.backward.

Example coding_calendar_all_computes_iso_week_date_years_start_2025
  : IsoWeekDate.year's.start 2025
    = Date.day.number (Date.introduction 2024 Month.December 30 Assert.introduction)
  := Identity.reflexivity _.

Example coding_calendar_all_computes_iso_week_date_weeks_in_year_2015
  : IsoWeekDate.year's.weeks 2015 = 53%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_iso_week_date_weeks_in_year_2020
  : IsoWeekDate.year's.weeks 2020 = 53%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_iso_week_date_weeks_in_year_2024
  : IsoWeekDate.year's.weeks 2024 = 52%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_iso_week_date_weeks_in_year_2026
  : IsoWeekDate.year's.weeks 2026 = 53%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_iso_week_date_test_valid_refusal_2024_53
  : IsoWeekDate.test.valid 2024 53 = false
  := Identity.reflexivity _.

Example coding_calendar_all_computes_iso_week_date_into_iso_week_date_2024_12_30
  : (Date.introduction 2024 Month.December 30 Assert.introduction) \into IsoWeekDate
    = IsoWeekDate.introduction 2025 1 Weekday.Monday Assert.introduction
  := IsoWeekDate.Law.extensionality
      ((Date.introduction 2024 Month.December 30 Assert.introduction) \into IsoWeekDate)
      (IsoWeekDate.introduction 2025 1 Weekday.Monday Assert.introduction)
      (Identity.reflexivity _) (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_calendar_all_computes_iso_week_date_into_iso_week_date_2021_01_03
  : (Date.introduction 2021 Month.January 3 Assert.introduction) \into IsoWeekDate
    = IsoWeekDate.introduction 2020 53 Weekday.Sunday Assert.introduction
  := IsoWeekDate.Law.extensionality
      ((Date.introduction 2021 Month.January 3 Assert.introduction) \into IsoWeekDate)
      (IsoWeekDate.introduction 2020 53 Weekday.Sunday Assert.introduction)
      (Identity.reflexivity _) (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_calendar_all_computes_iso_week_date_into_iso_week_date_2026_11_21
  : (Date.introduction 2026 Month.November 21 Assert.introduction) \into IsoWeekDate
    = IsoWeekDate.introduction 2026 47 Weekday.Saturday Assert.introduction
  := IsoWeekDate.Law.extensionality
      ((Date.introduction 2026 Month.November 21 Assert.introduction) \into IsoWeekDate)
      (IsoWeekDate.introduction 2026 47 Weekday.Saturday Assert.introduction)
      (Identity.reflexivity _) (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_calendar_all_computes_iso_week_date_into_date_2020_53_7
  : (((IsoWeekDate.introduction 2020 53 Weekday.Sunday Assert.introduction) \into Date) <=>
      (Date.introduction 2021 Month.January 3 Assert.introduction))
    = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_weekday_ordered
  : Ordered Weekday.Precedes
  := _.

Example coding_calendar_all_delivers_weekday_order_strict_transitivity
  : forall (w1 : Weekday) (w2 : Weekday) (w3 : Weekday),
      Weekday.Precedes w1 w2 -> Weekday.Precedes w2 w3 -> Weekday.Precedes w1 w3
  := @Weekday.Law.order.strict.transitivity.

Example coding_calendar_all_delivers_weekday_order_strict_reflection
  : forall (w1 : Weekday) (w2 : Weekday), Weekday.precedes w1 w2 = true <-> Weekday.Precedes w1 w2
  := Weekday.Law.order.strict.reflection.

Example coding_calendar_all_delivers_weekday_equality_reflection
  : forall (w1 : Weekday) (w2 : Weekday), Weekday.equal_to w1 w2 = true <-> w1 = w2
  := Weekday.Law.equality.reflection.

Example coding_calendar_all_computes_weekday_compare_monday_sunday
  : (Weekday.Monday <=> Weekday.Sunday) = Comparison.Less
  := Identity.reflexivity _.

Example coding_calendar_all_computes_weekday_compare_friday_friday
  : (Weekday.Friday <=> Weekday.Friday) = Comparison.Equal
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_iso_week_date_ordered
  : Ordered IsoWeekDate.Precedes
  := _.

Example coding_calendar_all_delivers_iso_week_date_conversion_date_injectivity
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      x1 \into Date = x2 \into Date -> x1 = x2
  := @IsoWeekDate.Law.conversion.date.injectivity.

Example coding_calendar_all_delivers_iso_week_date_order_strict_transitivity
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate) (x3 : IsoWeekDate),
      IsoWeekDate.Precedes x1 x2 -> IsoWeekDate.Precedes x2 x3 -> IsoWeekDate.Precedes x1 x3
  := @IsoWeekDate.Law.order.strict.transitivity.

Example coding_calendar_all_delivers_iso_week_date_order_strict_reflection
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate), IsoWeekDate.precedes x1 x2 = true
    <-> IsoWeekDate.Precedes x1 x2
  := IsoWeekDate.Law.order.strict.reflection.

Example coding_calendar_all_delivers_iso_week_date_equality_reflection
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate), IsoWeekDate.equal_to x1 x2 = true <-> x1 = x2
  := IsoWeekDate.Law.equality.reflection.

Example coding_calendar_all_computes_iso_week_date_compare_across_a_year
  : ((IsoWeekDate.introduction 2020 53 Weekday.Sunday Assert.introduction) <=>
      (IsoWeekDate.introduction 2021 1 Weekday.Monday Assert.introduction))
    = Comparison.Less
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_time
  : Time
  := Time.introduction 49530000000005%nat0_fast_decimal Assert.introduction.

Example coding_calendar_all_computes_time_nanoseconds_in_day
  : Time.day's.nanoseconds = 86400000000000
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_make
  : Option.map Time.represent.nanoseconds (Time.make 13%nat0_fast_decimal 45%nat0_fast_decimal 30%nat0_fast_decimal 5%nat0_fast_decimal)
    = Some 49530000000005%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_make_midnight
  : Time.make 0%nat0_fast 0%nat0_fast 0%nat0_fast 0%nat0_fast = Some Time.midnight
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_make_minute_61
  : Time.make 0%nat0_fast 61%nat0_fast_decimal 0%nat0_fast 0%nat0_fast = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_make_hour_24
  : Time.make 24%nat0_fast_decimal 0%nat0_fast 0%nat0_fast 0%nat0_fast = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_hour
  : Option.map Time.hour (Time.make 13%nat0_fast_decimal 45%nat0_fast_decimal 30%nat0_fast_decimal 5%nat0_fast_decimal) = Some 13%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_minute
  : Option.map Time.minute (Time.make 13%nat0_fast_decimal 45%nat0_fast_decimal 30%nat0_fast_decimal 5%nat0_fast_decimal) = Some 45%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_second
  : Option.map Time.second (Time.make 13%nat0_fast_decimal 45%nat0_fast_decimal 30%nat0_fast_decimal 5%nat0_fast_decimal) = Some 30%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_nanosecond
  : Option.map Time.nanosecond (Time.make 13%nat0_fast_decimal 45%nat0_fast_decimal 30%nat0_fast_decimal 5%nat0_fast_decimal) = Some 5%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_interpret_nanoseconds_a_day
  : Time.interpret.nanoseconds 86400000000000%nat0_fast_decimal = None
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_compare
  : (Time.midnight <=> (Time.introduction 49530000000005%nat0_fast_decimal Assert.introduction)) = Comparison.Less
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_time_extensionality
  : forall (x1 : Time) (x2 : Time),
      Time.represent.nanoseconds x1 = Time.represent.nanoseconds x2 -> x1 = x2
  := Time.Law.extensionality.

Example coding_calendar_all_delivers_time_conversion_nanoseconds_boundedness
  : forall (x : Time),
      (Time.represent.nanoseconds x < (Time.day's.nanoseconds \into \Nat0.Fast))%nat0_fast
  := Time.Law.representation.nanoseconds.boundedness.

Example coding_calendar_all_delivers_time_conversion_nanoseconds_retraction
  : forall (x : Time),
      Time.interpret.nanoseconds (Time.represent.nanoseconds x) = Some x
  := Time.Law.interpretation.nanoseconds.retraction.

Example coding_calendar_all_delivers_time_conversion_nanoseconds_specification
  : forall (n : Nat0.Fast) (x : Time),
      Time.interpret.nanoseconds n = Some x <-> Time.represent.nanoseconds x = n
  := Time.Law.interpretation.nanoseconds.specification.

Example coding_calendar_all_delivers_time_conversion_nanoseconds_decomposition
  : forall (x : Time),
      Time.represent.nanoseconds x
      = ((Time.hour x * (Time.hour's.nanoseconds \into \Nat0.Fast))
          + (Time.minute x * (Time.minute's.nanoseconds \into \Nat0.Fast))
          + (Time.second x * (Time.second's.nanoseconds \into \Nat0.Fast))
          + Time.nanosecond x)%nat0_fast
  := Time.Law.representation.nanoseconds.decomposition.

Example coding_calendar_all_delivers_time_hour_boundedness
  : forall (x : Time), (Time.hour x < (Time.day's.hours \into \Nat0.Fast))%nat0_fast
  := Time.Law.hour.boundedness.

Example coding_calendar_all_delivers_time_minute_boundedness
  : forall (x : Time), (Time.minute x < (Time.hour's.minutes \into \Nat0.Fast))%nat0_fast
  := Time.Law.minute.boundedness.

Example coding_calendar_all_delivers_time_second_boundedness
  : forall (x : Time), (Time.second x < (Time.minute's.seconds \into \Nat0.Fast))%nat0_fast
  := Time.Law.second.boundedness.

Example coding_calendar_all_delivers_time_nanosecond_boundedness
  : forall (x : Time), (Time.nanosecond x < (Time.second's.nanoseconds \into \Nat0.Fast))%nat0_fast
  := Time.Law.nanosecond.boundedness.

Example coding_calendar_all_delivers_time_making_retraction
  : forall (x : Time),
      Time.make (Time.hour x) (Time.minute x) (Time.second x) (Time.nanosecond x) = Some x
  := Time.Law.making.retraction.

Example coding_calendar_all_delivers_time_making_specification
  : forall (h : Nat0.Fast) (m : Nat0.Fast) (s : Nat0.Fast) (ns : Nat0.Fast) (x : Time),
      Time.make h m s ns = Some x
      <-> Time.hour x = h /\ Time.minute x = m /\ Time.second x = s /\ Time.nanosecond x = ns
  := Time.Law.making.specification.

Example coding_calendar_all_delivers_time_order_strict_transitivity
  : forall (x1 : Time) (x2 : Time) (x3 : Time),
      (x1 < x2)%time -> (x2 < x3)%time -> (x1 < x3)%time
  := @Time.Law.order.strict.transitivity.

Example coding_calendar_all_delivers_time_order_strict_reflection
  : forall (x1 : Time) (x2 : Time), Time.precedes x1 x2 = true <-> (x1 < x2)%time
  := Time.Law.order.strict.reflection.

Example coding_calendar_all_delivers_time_equality_reflection
  : forall (x1 : Time) (x2 : Time), Time.equal_to x1 x2 = true <-> x1 = x2
  := Time.Law.equality.reflection.

Example coding_calendar_all_delivers_time_ordered
  : Ordered Time.Precedes
  := _.

Example coding_calendar_all_delivers_time_unix
  : Time.Unix
  := Time.Unix.introduction (-1)%b.

Example coding_calendar_all_computes_time_unix_day_before_the_epoch
  : Time.Unix.day (Time.Unix.introduction (-1)%b) = (-1)%b
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_unix_time_before_the_epoch
  : Time.represent.nanoseconds (Time.Unix.time (Time.Unix.introduction (-1)%b))
    = 86399999999999%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_unix_day_at_the_epoch
  : Time.Unix.day (Time.Unix.introduction 0%b) = 0%b
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_unix_make
  : Time.Unix.make (-1)%b (Time.introduction 86399999999999%nat0_fast_decimal Assert.introduction) = Time.Unix.introduction (-1)%b
  := Identity.reflexivity _.

Example coding_calendar_all_computes_time_unix_compare
  : ((Time.Unix.introduction (-1)%b) <=> (Time.Unix.introduction 0%b))
    = Comparison.Less
  := Identity.reflexivity _.

Example coding_calendar_all_delivers_time_unix_validity
  : forall (n : Bin.Signed),
      Assert (Time.test.valid (Bin.Signed.modulo.floored n Time.day's.nanoseconds))
  := Time.Unix.Law.validity.

Example coding_calendar_all_delivers_time_unix_extensionality
  : forall (u1 : Time.Unix) (u2 : Time.Unix),
      Time.Unix.represent.nanoseconds u1 = Time.Unix.represent.nanoseconds u2 -> u1 = u2
  := Time.Unix.Law.extensionality.

Example coding_calendar_all_delivers_time_unix_making_retraction
  : forall (u : Time.Unix), Time.Unix.make (Time.Unix.day u) (Time.Unix.time u) = u
  := Time.Unix.Law.making.retraction.

Example coding_calendar_all_delivers_time_unix_making_specification
  : forall (d : Bin.Signed) (t : Time) (u : Time.Unix),
      Time.Unix.make d t = u <-> Time.Unix.day u = d /\ Time.Unix.time u = t
  := Time.Unix.Law.making.specification.

Example coding_calendar_all_delivers_time_unix_order_strict_transitivity
  : forall (u1 : Time.Unix) (u2 : Time.Unix) (u3 : Time.Unix),
      (u1 < u2)%unix -> (u2 < u3)%unix -> (u1 < u3)%unix
  := @Time.Unix.Law.order.strict.transitivity.

Example coding_calendar_all_delivers_time_unix_order_strict_reflection
  : forall (u1 : Time.Unix) (u2 : Time.Unix), Time.Unix.precedes u1 u2 = true <-> (u1 < u2)%unix
  := Time.Unix.Law.order.strict.reflection.

Example coding_calendar_all_delivers_time_unix_equality_reflection
  : forall (u1 : Time.Unix) (u2 : Time.Unix), Time.Unix.equal_to u1 u2 = true <-> u1 = u2
  := Time.Unix.Law.equality.reflection.

Example coding_calendar_all_delivers_time_unix_ordered
  : Ordered Time.Unix.Precedes
  := _.
