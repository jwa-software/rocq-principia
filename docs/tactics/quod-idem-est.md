<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `quod idem est`

`quod idem est` closes a goal `a = b` when `a` and `b` are the same. The two sides are the same when they compute to the same term. In Rocq: `reflexivity`. The words are Latin for "which is the same thing".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example same : \forall (m : \Nat) (n : \Nat), m \add n = m \add n.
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

## It computes

`quod idem est` computes the two sides before it compares them. Rocq compares the statement of a proof with the goal in the same way. So no line that computes stands before `quod idem est`.

**A function is run.** `Nat.add 1 1` computes to `2%n`:

```
  ============================
  Nat.add 1 1 = 2%n
```

`quod idem est.` closes the goal.

**Sides that compute to two different terms are refused.** `Nat.add` computes by the cases of its first argument:

```
  n : Nat
  ============================
  Nat.add n 1 = Nat.add 1 n
```

| Side | First argument | Computes to |
|:---|:---|:---|
| `Nat.add n 1` | `n`, a variable | `Nat.add n 1`, as it is |
| `Nat.add 1 n` | `1`, a constructor | `Nat.Successor n` |

`Nat.add n 1` and `Nat.Successor n` are two different terms, so `quod idem est.` stops with an error. The goal stays as it was.

---

## Use

| Goal | Result | Reason |
|:---|:---|:---|
| `Nat.add m n = Nat.add m n` | Closed | The two sides are the same term. |
| `(fun (x : Nat) . x) = (fun (y : Nat) . y)` | Closed | The names of bound variables do not count. |
| `Nat.add 1 1 = 2%n` | Closed | The left side computes to `2%n`. |
| `(~ A) = (A -> Falsum)` | Closed | `~ A` computes to `A -> Falsum`. |
| `Nat.add n 1 = Nat.add 1 n` | Error | The two sides do not compute to the same term. |
| `A` | Error | The goal is not an equation. |
| `Verum` | Error | The goal is not an equation. `ipso \verum.` closes it, with the constructor `\verum`. |

---

## Errors

| Goal | Message |
|:---|:---|
| `Nat.add n 1 = Nat.add 1 n` | `quod idem est: the two sides are not identical` |
| `A` | `quod idem est: the goal is not an identity` |

---

## Grammar

The header of [`theories/Tactic/QUOD_IDEM_EST.v`](../../theories/Tactic/QUOD_IDEM_EST.v).

---

*Last revision: 2026-12-12*
