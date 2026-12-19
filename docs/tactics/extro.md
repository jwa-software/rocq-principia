<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `extro` and `extros`

`extro` moves an item of the context back into the goal. `extros` moves several. An item is a variable, a hypothesis or a local definition. They reverse [`intro` and `intros`](intro.md). In Rocq: `revert` and `generalize dependent`.

Back to [The tactic language](../tactic.md).

---

## When to use them

Before an induction. The induction hypothesis is a copy of the goal. If `n` is in the context, that copy is about this one `n`. If `n` is in the goal as `forall n`, the copy is about every `n`. `extro n.` puts `n` back into the goal.

---

## Before and after

```
Example back : \forall (m : \Nat) (n : \Nat), m = n -> n = m.
Proof.
  intros m n e.
```

```
  m, n : Nat
  e : m = n
  ============================
  n = m
```

After `extro e.`:

```
  m, n : Nat
  ============================
  m = n -> n = m
```

From the first state, after `extros n e.`:

```
  m : Nat
  ============================
  forall n : Nat, m = n -> n = m
```

---

## Use

- **Write the name as it appears in the context.** Add `&` only if a global of the same name is in scope.
- **A name comes back as `forall` if the rest of the new goal uses it.** Above, `m = n` and `n = m` use `n`, so `n` comes back as `forall n : Nat`.
- **A name comes back as a premise if nothing uses it.** Nothing uses `e`, so `e` comes back as `m = n ->`.
- **A local definition comes back as `let`.** With `d := Nat.add m m` and the goal `d = d`, `extro d.` gives `let d := Nat.add m m in d = d`.
- **In `extros`, a name stands before the hypotheses that use it.** `e` uses `n`, so the line is `extros n e.`

---

## Errors

In the state `m, n : Nat`, `e : m = n`:

| Line | Cause | Message |
|:---|:---|:---|
| `extro n.` | `e` uses `n`, and `e` stays | `extro: e would be left depending on what goes back; write extros &n &e` |
| `extros e n.` | `e` uses `n`, but `e` is first | `extros: e depends on n, so n comes first` |
| `extro k.` | `k` is not in the context | `extro: k is not in the context` |

---

## Limits

- They move only the names of the line. Rocq's `generalize dependent n` also moves every hypothesis that uses `n`. Here: `extros n e.`
- They do not replace a term of the goal with a variable. For that, name the term with [`let`](let.md), drop its value, and move it back:

  ```
  let b := t in |- *.
  let proof b := b.
  extro b.
  ```

---

## Grammar

The headers of [`theories/Tactic/EXTRO.v`](../../theories/Tactic/EXTRO.v) and [`theories/Tactic/EXTROS.v`](../../theories/Tactic/EXTROS.v).

---

*Last revision: 2026-12-19*
