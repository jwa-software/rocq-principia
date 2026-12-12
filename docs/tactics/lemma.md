<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `lemma`

`lemma <name> : <statement>.` states a fact in the middle of a proof. The proof of the fact follows at once, in a block. After the block the fact is in the context. In Rocq: `assert`.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example chain : \forall (A : \Prop) (B : \Prop) (C : \Prop), (A -> B) -> (B -> C) -> A -> C.
Proof.
  intros A B C f g a.
```

```
  A, B, C : Prop
  f : A -> B
  g : B -> C
  a : A
  ============================
  C
```

After `lemma b : B.` there are two goals. The first is the fact, `B`. The second is the old goal, `C`:

```
2 goals
  A, B, C : Prop
  f : A -> B
  g : B -> C
  a : A
  ============================
  B

goal 2 is:
 C
```

The block proves the first goal:

```
  {
    ipso (f &a).
  }
```

After the block the old goal is back, and the context has `b : B`:

```
  A, B, C : Prop
  f : A -> B
  g : B -> C
  a : A
  b : B
  ============================
  C
```

`ipso (g &b).` closes it.

---

## Use

- **The block follows the `lemma` line at once.** Inside the block the context is the same as before the `lemma` line.
- **The name must be new.** A name that is in the context is an error.
- **A fact that is proved only to close the goal is named `facto`.** The last line of the proof is then `ipso facto.`, as [`ipso`](ipso.md) describes.
- **`lemma` or `let proof`.** If the proof of the fact is one term, [`let proof`](let.md) is shorter: `let proof b := f &a.` If the proof needs several lines, use `lemma`.

---

## Errors

| Line | Cause | Message |
|:---|:---|:---|
| `lemma a : B.` | `a` is in the context | `lemma: a is already in the context` |

---

## Grammar

The header of [`theories/Tactic/LEMMA.v`](../../theories/Tactic/LEMMA.v).

---

*Last revision: 2026-12-12*
