<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `try`

`try <t1>, <t2>, ...` closes the goal with the first tactic of the list that closes it. If no tactic closes the goal, `try` gives an error and `try?` leaves the goal as it was. In Rocq: `solve [t1 | t2]` and `try solve [t1 | t2]`.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example december : forall (m : Month), Month.next m = Month.January -> m = Month.December.
Proof.
  intros m e.
  match &m with | | | | | | | | | | | | end; simpl Month.next in &e.
```

There are twelve goals, one for each month:

```
12 goals
  e : Month.February = Month.January
  ============================
  Month.January = Month.December

goal 2 is:
 Month.February = Month.December
goal 3 is:
 Month.March = Month.December
goal 4 is:
 Month.April = Month.December
goal 5 is:
 Month.May = Month.December
goal 6 is:
 Month.June = Month.December
goal 7 is:
 Month.July = Month.December
goal 8 is:
 Month.August = Month.December
goal 9 is:
 Month.September = Month.December
goal 10 is:
 Month.October = Month.December
goal 11 is:
 Month.November = Month.December
goal 12 is:
 Month.December = Month.December
```

In each of the first eleven goals `e` is impossible, and `ex &e quodlibet` closes the goal. The twelfth goal is different:

```
  e : Month.January = Month.January
  ============================
  Month.December = Month.December
```

Here `e` is not impossible, and `quod idem est` closes the goal. Without `try`, each goal has its own line:

```
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
```

With `try`, the line that makes the goals continues after a `;` and closes all twelve:

```
  match &m with | | | | | | | | | | | | end; simpl Month.next in &e;
    try ex &e quodlibet, quod idem est.
```

---

## `try`

- **`try` runs the tactics from the left.** It uses the first tactic that closes the goal and does not run the tactics after it.
- **After `;`, `try` treats each goal by itself.** In the proof above, `ex &e quodlibet` closes the first eleven goals. On the twelfth goal `ex &e quodlibet` fails, and `quod idem est` closes it.
- **A tactic closes the goal when no goal is left after it.** A tactic that changes the goal and leaves it open counts as a tactic that fails. `try` puts the goal back before it runs the next tactic.
- **One goal that no tactic closes is an error for the whole line.**

The examples start from this state:

```
  m : Month
  e : m = Month.December
  ============================
  Month.December = m
```

| Line | Result | Reason |
|:---|:---|:---|
| `try quod idem est, ipso &e.` | The goal is closed | `quod idem est` fails, because the two sides are different. `ipso &e` closes the goal. |
| `try quod idem est.` | Error | The only tactic of the list fails. |
| <code>try symm in &#124;- *.</code> | Error | `symm` changes the goal to `m = Month.December` and leaves it open. |
| `try ipso &f.` | Error | `f` is not in the context, so `ipso &f` fails. |

---

## `try?`

`try?` takes the same list. A goal that no tactic closes stays as it was, and there is no error. From the state above:

| Line | Result | Reason |
|:---|:---|:---|
| `try? quod idem est, ipso &e.` | The goal is closed | As with `try`. |
| `try? quod idem est.` | The goal stays `Month.December = m` | `quod idem est` fails. |
| <code>try? symm in &#124;- *.</code> | The goal stays `Month.December = m` | `symm` leaves the goal open, so `try?` puts the goal back. |

After `;`, `try?` closes the goals that it can and leaves the others. On the twelve goals of `december`:

```
  match &m with | | | | | | | | | | | | end; simpl Month.next in &e; try? ex &e quodlibet.
```

One goal is left, for the lines below:

```
  e : Month.January = Month.January
  ============================
  Month.December = Month.December
```

---

## `try verbose` and `try? verbose`

With `verbose` after `try` or `try?`, each goal that is closed prints one line. The line gives the place of the tactic in the list. On the twelve goals, `try verbose ex &e quodlibet, quod idem est.` prints:

```
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 1 closes the goal
try: tactic 2 closes the goal
```

`try? verbose ex &e quodlibet.` prints `try?: tactic 1 closes the goal` eleven times. For the goal that it leaves it prints `try?: no tactic of the list closes the goal`.

A build prints these lines too. Write `verbose` to see what a line does, then remove it.

---

## The four forms

| | A tactic closes the goal | No tactic closes the goal |
|:---|:---|:---|
| `try` | Prints nothing | Error |
| `try?` | Prints nothing | The goal stays, no error |
| `try verbose` | Prints `try: tactic <n> closes the goal` | Error |
| `try? verbose` | Prints `try?: tactic <n> closes the goal` | The goal stays, no error. Prints `try?: no tactic of the list closes the goal` |

---

## The list

The list has one tactic or more, with commas between them, or in brackets with `|` between them. After a comma a tactic stands as it is or in parentheses.

| Line | Rule |
|:---|:---|
| `try ex &e quodlibet, quod idem est.` | Two tactics, as they are. |
| `try (ex &e quodlibet), (quod idem est).` | The same list, each tactic in parentheses. |
| `try (simpl Month.next in &e; ex &e quodlibet), quod idem est.` | A sequence with `;` stands in parentheses. |
| `try (euclid a = c per &e1, &e2), quod idem est.` | `euclid` ends in a list of its own, with commas. When another tactic follows it, it stands in parentheses. |
| `try euclid a = c per &e1, &e2.` | The same tactic at the end of the list needs no parentheses. |
| `try [simpl Month.next in &e; ex &e quodlibet \| quod idem est].` | The list in brackets, `\|` between the tactics. No tactic needs parentheses, a sequence with `;` included. |

---

## Errors

| Line | Cause | Message |
|:---|:---|:---|
| <code>match &amp;m with &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; end; simpl Month.next in &amp;e; try ex &amp;e quodlibet.</code> | `ex &e quodlibet` closes eleven goals and fails on the twelfth | `try: no tactic of the list closes the goal` |
| <code>match &amp;m with &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; &#124; end; try simpl Month.next in &amp;e; ex &amp;e quodlibet, quod idem est.</code> | The sequence has no parentheses. The list of `try` ends at the `;`, and `simpl` leaves the goal open | Rocq's warning `This expression should have type unit but has type unit * unit.`, then `try: no tactic of the list closes the goal` |
| `try euclid a = c per &e1, &e2, quod idem est.` | `euclid` has no parentheses, so the last comma belongs to `euclid` | `try: no tactic of the list closes the goal` |

---

## Limits

- `try` does not show the error of a tactic of the list. `try ipso &f.` with no `f` in the context gives `try: no tactic of the list closes the goal`, and `try? ipso &f.` gives no message at all.
- The line does not say which tactic closes a goal. `verbose` prints it.
- `try?` is not Rocq's `try`. Rocq's `try` keeps the changes of a tactic that leaves the goal open. `try?` puts the goal back.

---

## Grammar

The header of [`theories/Tactic/TRY.v`](../../theories/Tactic/TRY.v).

---

*Last revision: 2026-12-07*
