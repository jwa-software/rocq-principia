<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `intro` and `intros`

`intro` moves the first `forall` variable or premise of the goal into the context. `intros` moves several in one line. Both are Rocq's own tactics, unchanged.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example first : \forall (A : \Prop) (B : \Prop), A -> B -> A.
Proof.
  intro A.
  intro B.
  intro a.
```

```
  A, B : Prop
  a : A
  ============================
  B -> A
```

On the same goal, `intros A B a b.` gives:

```
  A, B : Prop
  a : A
  b : B
  ============================
  A
```

---

## Use

- **The new name takes no `&`.** `intro a.` creates `a`. Since no global named `a` is in scope here, later lines also write `a`.
- **State every name.** Without names, Rocq selects them: `intros.` on the goal above gives `H : A` and `H0 : B`. A later line such as `ipso H.` then depends on Rocq's selection.
- **`intros` accepts Rocq's patterns.** On `\forall (A : \Prop) (B : \Prop), A \Conjunction B -> A`, `intros A B [a b].` gives `a : A` and `b : B`. The proofs of this library name the hypothesis and split it with [`match`](match.md) instead.

---

## Errors

The messages are Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| `intro a.` | `a` is in the context | `a is already used.` |
| `intro b.` | The goal starts with no `forall` variable and no premise | `No product even after head-reduction.` |

---

## Limits

- They do not move anything back into the goal. [`extro` and `extros`](extro.md) do.

---

## Grammar

The headers of [`theories/Tactic/INTRO.v`](../../theories/Tactic/INTRO.v) and [`theories/Tactic/INTROS.v`](../../theories/Tactic/INTROS.v).

---

*Last revision: 2026-12-19*
