<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `quod idem est`

`quod idem est` closes a goal `a = b` when `a` and `b` are the same term. In Rocq: `reflexivity`. The words are Latin for "which is the same thing".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example same : forall (m : Nat) (n : Nat), (m + n = m + n)%n.
Proof.
  intros m n.
```

```
  m, n : Nat
  ============================
  Nat.add m n = Nat.add m n
```

After `quod idem est.` the goal is closed.

---

## It does not compute

Rocq's `reflexivity` computes both sides before it compares them. `quod idem est` compares them as they are written. On this goal it stops with an error:

```
  ============================
  Nat.add 1 1 = 2%n
```

Write the line that computes first. After `simpl in |- *.`:

```
  ============================
  2%n = 2%n
```

`quod idem est.` now closes the goal.

---

## Use

| Goal | Result | Reason |
|:---|:---|:---|
| `Nat.add m n = Nat.add m n` | Closed | The two sides are the same term. |
| `(fun (x : Nat) . x) = (fun (y : Nat) . y)` | Closed | The names of bound variables do not count. |
| `Nat.add 1 1 = 2%n` | Error | The sides are the same only after computing. |
| `A` | Error | The goal is not an equation. |
| `Verum` | Error | The goal is not an equation. `ipso I.` closes it, with the constructor `I`. |

---

## Errors

| Goal | Message |
|:---|:---|
| `Nat.add 1 1 = 2%n` | `quod idem est: the sides differ, (Nat.add 1 1) and 2%n; make them the same first` |
| `A` | `quod idem est: the goal is not an equation: A` |

---

## Grammar

The header of [`theories/Tactic/QUOD_IDEM_EST.v`](../../theories/Tactic/QUOD_IDEM_EST.v).
