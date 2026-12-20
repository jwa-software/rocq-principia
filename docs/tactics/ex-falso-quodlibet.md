<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `ex ... quodlibet`

`ex <proof> quodlibet` closes any goal when `<proof>` proves something impossible. It computes the statement of `<proof>` first. In Rocq: `contradiction` and `discriminate`. The words are Latin, from "ex falso quodlibet": from a falsehood, anything.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example clash : \forall (A : \Prop), Month.February = Month.January -> A.
Proof.
  intros A e.
```

```
  A : Prop
  e : Month.February = Month.January
  ============================
  A
```

February is not January, so `e` is impossible. After `ex e quodlibet.` the goal is closed.

---

## Use

The proof between `ex` and `quodlibet` is one of three kinds.

| Line | The proof | Reason |
|:---|:---|:---|
| `ex h quodlibet.` | `h : Falsum` | `Falsum` has no proof. |
| `ex e quodlibet.` | `e : Month.February = Month.January` | Different constructors build the two sides, so they are never equal. |
| `ex (n a) quodlibet.` | `n : ~ A` and `a : A` | `n a` proves `Falsum`. A proof that is an application stands in parentheses. |

The goal can be any statement.

---

## It computes

`ex ... quodlibet` computes the statement of the proof before it reads it. The context stays as it was. So no line that computes stands before `ex ... quodlibet`.

**A function is run.** `List.Proposition.Any P []` computes to `Falsum`:

```
  A : Prop
  h : List.Proposition.Any (fun _ : Nat0 . Verum) []%list
  ============================
  A
```

`ex h quodlibet.` closes the goal.

**The sides of an equation are computed.** `Month.next Month.January` computes to `Month.February`:

```
  A : Prop
  e : Month.next Month.January = Month.January
  ============================
  A
```

`ex e quodlibet.` closes the goal.

**The constructors are compared at every depth.** `5%n` is `Nat.One` under four `Nat.Successor`, and `6%n` is `Nat.One` under five. Under the first four the left side is `Nat.One` and the right side is `Nat.Successor Nat.One`:

```
  A : Prop
  e : 5%n = 6%n
  ============================
  A
```

`ex e quodlibet.` closes the goal.

**A variable is not divided into cases.** `Nat.add` computes by the cases of its first argument. The left side has the variable `n` there, so it stays `Nat.add n 1`, and no constructor stands on the left to compare with `Nat.One` on the right:

```
  A : Prop
  n : Nat
  e : Nat.add n 1 = 1%n
  ============================
  A
```

`ex e quodlibet.` stops with an error. With the case analysis first, the line closes both goals:

```
  match n with | One | Successor n' end; ex e quodlibet.
```

---

## Errors

| Line | The proof | Message |
|:---|:---|:---|
| `ex a quodlibet.` | `a : A`, which is not impossible | `ex quodlibet: the premise is neither an empty type nor an identity between distinct constructors` |
| `ex e quodlibet.` | `e : Month.January = Month.January`, the same constructor on both sides | `ex quodlibet: the premise is neither an empty type nor an identity between distinct constructors` |
| `ex e quodlibet.` | `e : Nat.add n 1 = 1%n`, impossible only after a case analysis on `n` | `ex quodlibet: the premise is neither an empty type nor an identity between distinct constructors` |
| `ex n quodlibet.` | `n : ~ A`, not yet applied to a proof of `A` | `ex quodlibet: the premise is a function, to be applied first` |

---

## Limits

- The impossible proof must exist before the line. Rocq's `exfalso` is a different step: it changes the goal to `False` and leaves it open.

---

## Grammar

The header of [`theories/Tactic/EX_FALSO_QUODLIBET.v`](../../theories/Tactic/EX_FALSO_QUODLIBET.v).

---

*Last revision: 2026-12-21*
