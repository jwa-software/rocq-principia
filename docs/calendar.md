<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Calendar

`theories/Coding/Calendar/` holds the months, the weekdays, the dates of the Gregorian calendar, the week dates of ISO 8601 and the time of day. `From Principia Require Import Coding.Calendar.All` brings them.

- **The problem.** A date is three numbers that do not combine freely: February 30 is no day, and February 29 is one only in some years. A type that takes any three numbers lets a program hold a date that does not exist, and every law about dates then needs a premise that rules it out.
- **Proleptic.** The Gregorian leap rule holds for every year, also for the years before 1582, when the calendar came into use.
- **The years count from 1.** There is no year 0 and no negative year, so every number is a binary number without a sign: a `Nat.Fast` for the year and the day, and a `Nat0.Fast` for a count of days.
- **Day 0 is 0001-01-01.** `Date.day.number` counts the days from it.
- **The laws of a type stand in its file**, in its module `Law`: `Date.Law.year.succession` in `theories/Coding/Calendar/Gregorian/Date.v`. `Search _ inside Date.Law.` lists them.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat_fast_decimal_scope.

Compute Date.weekday \map (Date.make 2024 Month.February 29).         (* Some Weekday.Thursday *)
Compute Date.weekday \map (Date.make 2023 Month.February 29).         (* None *)
Compute Date.test.leap 1900.                                          (* false *)
Compute Date.day.number (Date.introduction 2024 Month.February 29 Assert.introduction). (* day 738944, in binary *)
Compute Month.next Month.December.                                    (* Month.January *)
Compute Time.hour \map (Time.make 13 45 30 5).                        (* Some 13, in binary *)
Compute Time.make 13 61 30 5.                                         (* None *)
Compute Time.Unix.day (Time.Unix.introduction (-1)%b).                (* day -1 *)
```

---

## Month and Weekday

- **The types.** `Month` has `Month.January` to `Month.December`, and `Weekday` has `Weekday.Monday` to `Weekday.Sunday`, the week of ISO 8601, Monday first.
- **The operations.** `Month.next` and `Month.prev` go round the year, and `Weekday.next` and `Weekday.prev` round the week. `Month.represent.nat.fast` gives the place of a month in the year, January being 1, and `Weekday.represent.nat.fast` the place of a weekday in the week.
- **Each is an ordered type**, by its place.

---

## Date

- **Only a real date can be built.** The constructor `Date.introduction y m d` takes, as its last argument, a proof that the month `m` of the year `y` has a day `d`. For written numbers that proof is `Assert.introduction`, and the file is refused where the date does not exist:

  ```
  Date.introduction 2024 Month.February 29 Assert.introduction    (* a date *)
  Date.introduction 2023 Month.February 29 Assert.introduction    (* refused: 2023 is not a leap year *)
  ```

- **`Date.make y m d` checks instead**, and answers `None` for a date that does not exist.
- **Write the numbers in decimal.** Under `principia_nat_fast_decimal_scope`, `2024` is the year. The binary scopes would read it as binary digits and refuse it.
- **The leap rule.** A year divisible by 4 is a leap year, except a year divisible by 100 that is not divisible by 400. `Date.test.leap` computes it.
- **A date and its day number.** `Date.day.number x` is the number of days from 0001-01-01 to `x`, and `Date.interpret.days n` is the date of day number `n`. The two undo each other, so a question about dates can be asked about numbers.
- **The weekday.** `Date.weekday x` reads the remainder of the day number by 7: 0001-01-01 was a Monday.
- **The order.** `Ordered.compare` orders dates by year, then month, then day, which is the order of the day numbers. `(x1 < x2)%date` and `<=` are written under the key `%date`.
- **Days after and before.** `Date.add.days x k` is the date `k` days after `x`. `Date.sub.days x k` is the date `k` days before it, and answers `None` before 0001-01-01. `Date.between.days x1 x2` is the signed number of days from one to the other.
- **Months and years after.** `Date.add.months x k` and `Date.add.years x k` move the month or the year, and hold the day at the length of the month they land in: one month after January 31 is the last day of February.
- **The Unix day.** `Date.represent.unix.day x` is the number of days from 1970-01-01 to `x`, negative before it, and `Date.interpret.unix.day` goes back.
- **The other operations**, `Date.month's.first.day`, `Date.year's.day`, etc., stand in the same file.
- **What it does not say.** That adding months is associative. The day is held at each step, so two steps of one month differ from one step of two: from January 31, one month and then one more reach March 29 in a leap year, and two months at once reach March 31. Nor anything of a time zone.

---

## IsoWeekDate

- **The problem.** ISO 8601 also names a day by a year, a week and a weekday. Week 1 is the week that holds January 4, so an ISO year starts on a Monday, which may fall in the last days of the year before; its first and last days belong to another year than the Gregorian date says.
- **The type.** `IsoWeekDate.introduction y w d` takes the ISO year, the week, the weekday, and a proof that the year has a week `w`: an ISO year has 52 or 53 weeks, which `IsoWeekDate.year's.weeks` gives.
- **To and from a date.** `d \into IsoWeekDate` gives the week date of a date `d`, and `w \into Date` goes back: 2021-01-03 is the Sunday of week 53 of the ISO year 2020.
- **The order** is the order of the dates the week dates stand for.

---

## Time

- **The problem.** A time of day is four numbers with a limit each: there is no hour 24 and no minute 61. Held as one number, the nanoseconds from midnight, it has one limit, the length of a day.
- **Only a real time can be built.** The constructor `Time.introduction n a` takes the nanoseconds from midnight and a proof that they are fewer than a day has. For a written number that proof is `Assert.introduction`, and the file is refused for a day or more:

  ```
  Time.introduction 86399999999999 Assert.introduction    (* one nanosecond before midnight *)
  Time.introduction 86400000000000 Assert.introduction    (* refused: a whole day *)
  ```

- **`Time.make h m s ns` checks instead**, each part against its unit: `Time.make 13 61 30 5` is `None`, since no hour has a minute 61.
- **The parts.** `Time.hour`, `Time.minute`, `Time.second` and `Time.nanosecond` read a time back. `Time.represent.nanoseconds x` is the whole count from midnight, and `Time.interpret.nanoseconds` goes back.
- **The lengths have names**, `Time.day's.hours`, `Time.second's.nanoseconds`, etc., and a bound is stated against them: `Time.hour x < Time.day's.hours`.
- **The order** is the order of the nanoseconds. `(x1 < x2)%time` and `<=` are written under the key `%time`.
- **A moment.** A `Time.Unix` is the nanoseconds from 1970-01-01 00:00 to a moment, negative before it. `Time.Unix.day u` is its Unix day and `Time.Unix.time u` its time of day, and `Time.Unix.make d t` goes back. The day rounds down, so one nanosecond before 1970 is day `-1` at 23:59:59.999999999. `Date.interpret.unix.day` gives the date of that day. Its order is written under the key `%unix`.
- **What it does not say.** Nothing of a time zone or of a leap second: every day has the same length. Nor the sum of two times, which may leave the day.

---

*Last revision: 2026-12-21*
