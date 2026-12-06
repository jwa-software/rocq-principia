<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Coding

`Principia.Coding` holds the encodings of values: how a number is stored in a fixed number of bits, how a text is spelled in bytes, how a day is named by a calendar, how a value is written as text. `From Principia Require Import Coding.All` brings the layer, with the layers below it.

- **The problem.** The types of mathematics have no size and no spelling: an integer is as large as it needs to be, and a set has no order of its own. A program meets its values in an encoding, and a proof about the program has to state what the encoding keeps and what it loses.
- **An encoding states itself against the value.** A fixed-width integer has a law that gives its value as a number, a string has its list of characters, a date has its day number. A proof crosses to the value, uses the laws of the layer below, and crosses back.
- **Only a value that exists can be built.** A `Utf8` holds only bytes that spell a character, and a `Date` only a day that the calendar has: the constructor takes the proof.
- **Each group is a directory** of `theories/Coding/`, with a guide of its own:

| Group | Holds | Guide |
|:---|:---|:---|
| `Coding/Machine/` | Bits, bytes, words, the integers of fixed width, the floating-point numbers | [Machine units](machine.md) |
| `Coding/Text/` | The characters and the strings, in ASCII and UTF-8 | [Text](text.md) |
| `Coding/Calendar/` | The months, the weekdays, the Gregorian dates, the ISO week dates and the time of day | [Calendar](calendar.md) |
| `Coding/Serialization/` | JSON: the value, its generator and its parser | [JSON](json.md) |
| `Coding/Structure/` | The structures a program knows by name, such as `Stack`, `Queue` and `Array` | [Collections](collections.md#stack-and-queue) |

---

*Last revision: 2026-12-05*
