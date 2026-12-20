(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Coding.Calendar.Gregorian.All] by importing that umbrella and
 * nothing else, so anything it fails to re-export is a build failure here.
 * What [Coding.Calendar.All] forwards from it is guarded separately in
 * [CodingCalendarAll.v].
 *)
From Principia Require Import Coding.Calendar.Gregorian.All.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Ordered.

Local Open Scope principia_nat_fast_decimal_scope.

Example coding_calendar_gregorian_all_delivers_types
  : Date -> IsoWeekDate -> Month -> Weekday -> Verum
  := fun (_ : Date) (_ : IsoWeekDate) (_ : Month) (_ : Weekday) . \verum.

Example coding_calendar_gregorian_all_delivers_date
  : Date
  := Date.introduction 2024 Month.February 29 Assert.introduction.

Example coding_calendar_gregorian_all_delivers_iso_week_date
  : IsoWeekDate
  := IsoWeekDate.introduction 2025 1 Weekday.Monday Assert.introduction.

Example coding_calendar_gregorian_all_delivers_date_order_notation
  : forall (x1 : Date) (x2 : Date),
      (x1 < x2)%date <-> (Date.day.number x1 < Date.day.number x2)%nat0_fast
  := Date.Law.number.order.

Example coding_calendar_gregorian_all_computes_date_precedes_or_equal_to
  : ((Date.introduction 1970 Month.January 1 Assert.introduction)
    \precedes_or_equal_to (Date.introduction 2000 Month.January 1 Assert.introduction))
    = true
  := Identity.reflexivity _.

Example coding_calendar_gregorian_all_computes_date_day_number
  : Date.day.number (Date.introduction 1970 Month.January 1 Assert.introduction) = 719162%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_calendar_gregorian_all_delivers_date_ordered
  : Ordered Date.Precedes
  := _.

Example coding_calendar_gregorian_all_delivers_iso_week_date_ordered
  : Ordered IsoWeekDate.Precedes
  := _.

Example coding_calendar_gregorian_all_delivers_iso_week_date_conversion_date_retraction
  : forall (d : Date), (d \into IsoWeekDate) \into Date = d
  := IsoWeekDate.Law.conversion.date.retraction.

Example coding_calendar_gregorian_all_delivers_iso_week_date_conversion_date_section
  : forall (x : IsoWeekDate), (x \into Date) \into IsoWeekDate = x
  := IsoWeekDate.Law.conversion.date.section.
