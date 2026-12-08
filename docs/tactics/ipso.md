<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `ipso`

`ipso <proof>` closes the goal with a proof of it. In Rocq: `exact`. The word is Latin for "by itself".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example hypothesis : forall (A : Prop) (B : Prop), A -> B -> A.
Proof.
  intros A B a b.
```

```
  A, B : Prop
  a : A
  b : B
  ============================
  A
```

After `ipso &a.`:

```
No more goals.
```

---

## Use

The proof after `ipso` is a name of the context, or a term that is built from names and laws.

| Line | State | Reason |
|:---|:---|:---|
| `ipso &a.` | `a : A`, goal `A` | `a` proves `A`. |
| `ipso (f &a).` | `f : A -> B`, `a : A`, goal `B` | `f &a` proves `B`. Rocq's `apply f` is written this way. |
| `ipso (Nat.Law.addition.commutativity &m &n).` | Goal `Nat.add m n = Nat.add n m` | The law, with `m` and `n`, proves the goal. |
| `ipso (disjoin &a, _).` | `a : A`, goal `A \/ B` | `ipso` fills the `_` from the goal. |
| `ipso (refl _).` | Goal `Nat.add 1 1 = 2%n` | Both sides compute to the same number. `ipso` accepts a proof whose statement computes to the goal. |
| `ipso &e.` | `e : m = n`, goal `n = m` | The goal is the equation of `e` with its sides exchanged. `ipso` accepts an equation in both directions. |
| `ipso &h.` | `h : ~ (m = n)`, goal `~ (n = m)` | The same, under `~`. |

### `ipso facto`

A fact that is proved only to close the goal is named `facto`. The last line then reads `ipso facto`. `facto` is the one name of the context that is written without `&`.

```
  lemma facto : B.
  {
    ipso (f &a).
  }
  ipso facto.
```

---

## Errors

In the state `A, B : Prop`, `a : A`, `b : B`, `n : ~ A`, with the goal `A`. The messages are Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| `ipso &b.` | `b` proves `B`, and the goal is `A` | `The term "b" has type "B" while it is expected to have type "A".` |
| `ipso &c.` | `c` is not in the context | `Hypothesis "c" not found` |

---

## Limits

- `ipso` does not look for a proof. The line states all of it.

---

## Grammar

The header of [`theories/Tactic/IPSO.v`](../../theories/Tactic/IPSO.v).

---

*Last revision: 2026-12-08*
