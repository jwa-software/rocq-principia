<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `ex ... quodlibet`

`ex <proof> quodlibet` closes any goal when `<proof>` proves something impossible. In Rocq: `contradiction` and `discriminate`. The words are Latin, from "ex falso quodlibet": from a falsehood, anything.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example clash : forall (A : Prop), Month.February = Month.January -> A.
Proof.
  intros A e.
```

```
  A : Prop
  e : Month.February = Month.January
  ============================
  A
```

February is not January, so `e` is impossible. After `ex &e quodlibet.` the goal is closed.

---

## Use

The proof between `ex` and `quodlibet` is one of three kinds.

| Line | The proof | Reason |
|:---|:---|:---|
| `ex &h quodlibet.` | `h : Falsum` | `Falsum` has no proof. |
| `ex &e quodlibet.` | `e : Month.February = Month.January` | The two sides start with different constructors, so they are never equal. |
| `ex (&n &a) quodlibet.` | `n : ~ A` and `a : A` | `n &a` proves `Falsum`. A proof that is an application stands in parentheses. |

The goal can be any statement.

---

## It does not compute

`ex ... quodlibet` reads the statement of the proof as it is written. `Assert false` computes to `Falsum`, but it is not written as `Falsum`:

```
  A : Prop
  h : Assert false
  ============================
  A
```

Here `ex &h quodlibet.` stops with an error. Write the line that computes first. After `simpl Assert in &h.`:

```
  A : Prop
  h : Falsum
  ============================
  A
```

`ex &h quodlibet.` now closes the goal.

---

## Errors

| Line | The proof | Message |
|:---|:---|:---|
| `ex &a quodlibet.` | `a : A`, which is not impossible | `ex quodlibet: a proves A, which as written is neither empty nor an equation between different constructors; if it computes to one, simplify it first` |
| `ex &e quodlibet.` | `e : Month.January = Month.January`, the same constructor on both sides | `ex quodlibet: e proves (Month.January = Month.January), which as written is neither empty nor an equation between different constructors; if it computes to one, simplify it first` |
| `ex &h quodlibet.` | `h : Assert false`, not yet computed | `ex quodlibet: h proves (Assert false), which as written is neither empty nor an equation between different constructors; if it computes to one, simplify it first` |
| `ex &n quodlibet.` | `n : ~ A`, not yet applied to a proof of `A` | `ex quodlibet: n proves (~ A), a function; apply it first: ex (n <argument>) quodlibet` |

---

## Limits

- The impossible proof must exist before the line. Rocq's `exfalso` is a different step: it changes the goal to `False` and leaves it open.

---

## Grammar

The header of [`theories/Tactic/EX_FALSO_QUODLIBET.v`](../../theories/Tactic/EX_FALSO_QUODLIBET.v).
