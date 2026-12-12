<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `exists`

`exists <w>` proves a goal `\forsome x, P x` by a value `w` for `x`. The goal becomes `P w`. In Rocq: `exists`.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example found : \forall (m : \Nat), \forsome (n : \Nat), n = m.
Proof.
  intros m.
```

```
  m : Nat
  ============================
  forsome n : Nat, n = m
```

After `exists &m.`, `m` is written for `n`:

```
  m : Nat
  ============================
  m = m
```

---

## Use

| Line | Goal before | Goal after |
|:---|:---|:---|
| `exists &m.` | `forsome n : Nat, n = m` | `m = m` |
| `exists (Nat.Successor &m).` | `forsome n : Nat, n = Nat.Successor m` | `Nat.Successor m = Nat.Successor m` |
| `exists &m, &m.` | `forsome a b : Nat, Nat.add a b = Nat.add m m` | `Nat.add m m = Nat.add m m` |
| `exists &m.` | `forsome a b : Nat, Nat.add a b = Nat.add m m` | `forsome b : Nat, Nat.add m b = Nat.add m m` |
| `exists &m.` | `forsome n : Nat, Nat.add n 1 = Nat.Successor m` | `Nat.add m 1 = Nat.Successor m` |
| `exists m.` | `forsome z : Integer, z = z`, with `m : Nat` | `Integer.Positive m = Integer.Positive m` |

- **A value that is an application stands in parentheses.**
- **Several values are separated by commas.** They are given in the order of the variables. `exists &m, &m.` is the same as `exists &m.` two times.
- **`exists` does not compute.** It writes the value for the variable and changes nothing else: `Nat.add m 1` stays as it is.
- **`&m` is `m` with the type that it has.** In the last line the goal needs an `Integer`, and `m` is a `Nat`. Without `&`, Rocq converts `m` into an `Integer`. With `&`, the line is an error.

---

## Errors

In the state `m : Nat`, with the goal `forsome n : Nat, n = m`, unless the cause gives another goal. A message that does not start with `exists:` is Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| `exists true.` | `true` is a `Bool`, and `n` is a `Nat` | `exists: true has type Bool, but the goal quantifies over Nat` |
| `exists &m, &m.` | Two values for one variable. After the first value the goal is `m = m` | `exists: the goal is not forsome x, P x: (m = m)` |
| `exists &k.` | `k` is not in the context | `Hypothesis "k" not found` |
| `exists _.` | Nothing says which value `_` is | `Cannot infer this placeholder of type "Nat" in environment: m : Nat` |
| `exists Nat.Successor &m.` | The goal is `forsome n : Nat, n = Nat.Successor m`. The application has no parentheses | `This expression has type unit. It is not a function and cannot be applied.` |
| `exists &m.` | The goal is `forsome z : Integer, z = z`. `&m` is a `Nat` | `exists: m has type Nat, but the goal quantifies over Integer` |
| `exists &m.` | The goal is `Reached m`, with `Definition Reached (m : \Nat) : \Prop := \forsome (n : \Nat), n = m.` The goal is not written as `forsome` | `exists: the goal is not forsome x, P x: (Reached m)` |
| `exists Nat.One.` | The goal is `forall m : Nat, forsome n : Nat, n = m`. The `forall` is before the `forsome` | `exists: the goal is not forsome x, P x: (forall m : Nat, forsome n : Nat, n = m)` |

---

## Limits

- The goal must be written as `forsome`. `exists` does not read a definition: on the goal `Reached m`, write `unfold Reached in |- *.` first. The goal is then `forsome n : Nat, n = m`.
- `exists` works on the goal. To use a hypothesis `h : forsome n : Nat, P n`, take it apart with [`match`](match.md): `match &h with | w p end.` gives `w : Nat` and `p : P w`.

---

## Grammar

The header of [`theories/Core/Tactic/EXISTS.v`](../../theories/Core/Tactic/EXISTS.v).

---

*Last revision: 2026-12-12*
