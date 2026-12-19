<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `mv` and `rm`

`mv` renames an item of the context. `rm` removes items of the context. An item is a variable, a hypothesis or a local definition. In Rocq: `rename ... into ...` and `clear`.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example renamed : \forall (A : \Prop) (B : \Prop), A -> B -> A.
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

After `mv a proof.`:

```
  A, B : Prop
  proof : A
  b : B
  ============================
  A
```

After `rm b.`:

```
  A, B : Prop
  proof : A
  ============================
  A
```

---

## `mv`

In `mv <old> <new>`, the old name takes `&` only if a global of the same name is in scope. The new name is always bare.

- **Everything that uses the old name uses the new name afterwards.** With `e : m = n` and the goal `m = n`, `mv m k.` gives `e : k = n` and the goal `k = n`.
- **`mv` does not replace an existing name.** If the new name is in the context, `mv` stops with an error.

---

## `rm`

The examples start from this state. `e` uses `m` and `n`. The goal uses `n`.

```
  m, n : Nat
  e : m = n
  ============================
  n = n
```

### `rm <names>`

`rm` removes a name only if nothing that remains uses it: no hypothesis that the line keeps, and not the goal. It removes all the names of the line, or none.

| Line | Result | Reason |
|:---|:---|:---|
| `rm e.` | `e` is removed | Nothing uses `e`. |
| `rm m.` | Error | `e` uses `m`, and `e` remains. The goal does not use `m`. |
| `rm m e.` | `m` and `e` are removed | Only `e` uses `m`, and the line removes `e` too. |
| `rm e m.` | `m` and `e` are removed | The order of the names does not matter. |
| `rm n.` | Error | `e` uses `n`, and the goal uses `n`. |
| `rm n e.` | Error | The line removes `e`, but the goal still uses `n`. |

### `rm -r <names>`

`rm -r` also removes every hypothesis that uses one of the names. `rm -r m.` removes `m`, and removes `e` because `e` uses `m`:

```
  n : Nat
  ============================
  n = n
```

`rm -r n.` is an error. It would remove `e`, but the goal uses `n`.

### `rm -f <names>`

`rm -f` removes the names that it can, keeps the others, and gives no error.

| Line | Result | Reason |
|:---|:---|:---|
| `rm -f n e.` | `e` is removed, `n` is kept | Nothing uses `e`. The goal uses `n`. |
| `rm -f m e.` | `m` and `e` are removed | `rm -f` tries the names again after each removal. After `e` is removed, nothing uses `m`. |
| `rm -f n.` | Nothing is removed, no error | `e` uses `n`, and the goal uses `n`. |

### The three forms

| | A hypothesis that the line keeps uses the name | The goal uses the name |
|:---|:---|:---|
| `rm` | Error | Error |
| `rm -r` | Removes that hypothesis too | Error |
| `rm -f` | Keeps the name | Keeps the name |

No form removes a name that the goal uses.

---

## Errors

| Line | Cause | Message |
|:---|:---|:---|
| `mv a b.` | `b` is in the context | `mv: b is already in the context, and mv never overwrites` |
| `mv c d.` | `c` is not in the context | `mv: c is not in the context` |
| `rm m.` | `e : m = n` uses `m`, and the line keeps `e` | `rm: e would be left depending on what is cleared; write rm &m &e, or rm -r &m` |
| `rm n.` | `e : m = n` and the goal `n = n` both use `n`. `rm` reports the goal | `rm: the goal depends on n, so it cannot be cleared` |
| `rm n e.` | The line removes `e`. The goal `n = n` uses `n` | `rm: the goal depends on n, so it cannot be cleared` |
| `rm -r n.` | `rm -r` would remove `e`. The goal `n = n` uses `n` | `rm -r: the goal depends on n, so it cannot be cleared` |

---

## Limits

- `rm -f` does not report the names that it keeps. Use `rm` when every name must be removed.

---

## Grammar

The headers of [`theories/Tactic/MV.v`](../../theories/Tactic/MV.v) and [`theories/Tactic/RM.v`](../../theories/Tactic/RM.v).

---

*Last revision: 2026-12-19*
