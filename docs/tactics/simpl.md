<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `simpl`

`simpl` computes. It does not change what the statement says. In Rocq: `simpl`, and it computes as far as Rocq's does. To write the body of a definition for its name, use [`unfold`](unfold.md).

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example next : \forall (m : \Nat), (1 \add m)%n = Nat.Successor m.
Proof.
  intros m.
```

```
  m : Nat
  ============================
  Nat.add 1 m = Nat.Successor m
```

After `simpl.`, `Nat.add 1 m` is computed:

```
  m : Nat
  ============================
  Nat.Successor m = Nat.Successor m
```

---

## The place

`simpl` alone computes in the goal. The examples start from this state:

```
  m, k : Nat
  h : Nat.add 1 m = k
  ============================
  k = Nat.add 1 m
```

| Line | Result |
|:---|:---|
| `simpl.` | The goal is `k = Nat.Successor m`. `h` does not change. |
| `simpl &h.` | `h : Nat.Successor m = k`. The goal does not change. |
| <code>simpl &amp;h &#124;- *.</code> | `h : Nat.Successor m = k`, and the goal is `k = Nat.Successor m`. |
| `simpl *.` | The same as the line before. |

Several hypotheses are separated by commas: `simpl &h1, &h2.`

---

## What it computes

`simpl` is Rocq's own `simpl`. It computes every call that can compute, to the end. It does not compute a call that cannot compute as it stands.

| Goal | `simpl.` | Reason |
|:---|:---|:---|
| `Nat.add 1 m = Nat.Successor m` | `Nat.Successor m = Nat.Successor m` | `Nat.add` looks at its first argument. The first argument is `1`. |
| `Nat.add 3 m = m` | `Nat.Successor (Nat.Successor (Nat.Successor m)) = m` | `simpl` does all three steps of `Nat.add` in one line. |
| `Nat.add (Nat.add 1 1) (Nat.add 1 m) = m` | `Nat.Successor (Nat.Successor (Nat.Successor m)) = m` | `simpl` also computes a call inside a call. |
| `Nat.add m 1 = Nat.add m 1` | Error | The first argument is the variable `m`. |
| `double m = Nat.add m m` | Error | `simpl` does not unfold `double`, with `Definition double (n : Nat) : Nat := Nat.add n n.` Write [`unfold double in`](unfold.md). |

---

## `simpl &h` as a term

`simpl &h` is the proof `h` with its statement computed. It stands where a proof stands.

```
  m, k : Nat
  h : Nat.add 1 m = k
  ============================
  k = Nat.Successor m
```

After `let proof e := simpl &h.`, `e` has the computed statement and `h` does not change:

```
  m, k : Nat
  h : Nat.add 1 m = k
  e : Nat.Successor m = k
  ============================
  k = Nat.Successor m
```

---

## Errors

In the state `m, k : Nat`, `h : m = k`, with the goal `k = Nat.add 1 m`, unless the cause gives another state.

| Line | Cause | Message |
|:---|:---|:---|
| `simpl &h.` | `h` has nothing to compute | `simpl: h has nothing to reduce` |
| <code>simpl &amp;h &#124;- *.</code> | The goal has `Nat.add 1 m`, but `h` has nothing to compute | `simpl: h has nothing to reduce` |
| `let proof e := simpl &h.` | `h` has nothing to compute | `simpl: h has nothing to reduce` |
| `simpl &j.` | `j` is not in the context | `simpl: j is not in the context` |
| `simpl in &h.` | `simpl` takes no `in` | `Syntax error: [ltac2_use_default] expected after [ltac2_expr] (in [ltac2_command]).` |
| <code>simpl &#124;- *.</code> | `simpl` alone is the goal, and <code>&#124;- *</code> follows a hypothesis | `Syntax error: [ltac2_use_default] expected after [ltac2_expr] (in [ltac2_command]).` |
| <code>simpl double in &#124;- *.</code> | `simpl` takes no definition | `Syntax error: [ltac2_use_default] expected after [ltac2_expr] (in [ltac2_command]).` |
| `simpl.` | The goal is `Nat.add m 1 = Nat.add m 1` | `simpl: the goal has nothing to reduce` |
| `simpl *.` | The goal is `k = m` | `simpl: nothing to reduce, neither in the context nor in the goal` |

---

## Limits

- A place that the line names must change. Only `*` accepts places that do not change, and it gives an error when no place changes.

---

## Grammar

The header of [`theories/Tactic/SIMPL.v`](../../theories/Tactic/SIMPL.v).

---

*Last revision: 2026-12-12*
