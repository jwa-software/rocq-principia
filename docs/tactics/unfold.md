<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `unfold`

`unfold <definition> in <place>` writes the body of a definition for its name. It does not change what the statement says. In Rocq: `unfold <definition> in <place>`. To compute, use [`simpl`](simpl.md).

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Definition double (n : \Nat) : \Nat := n \add n.

Example doubled : \forall (m : \Nat), double m = m \add m.
Proof.
  intros m.
```

```
  m : Nat
  ============================
  double m = Nat.add m m
```

After `unfold double in |- *.`, the body of `double` is written for `double m`:

```
  m : Nat
  ============================
  Nat.add m m = Nat.add m m
```

---

## The place

The place is always written. The examples start from this state:

```
  m, k : Nat
  h : double m = k
  j : double k = k
  ============================
  k = double m
```

| Line | Result |
|:---|:---|
| `unfold double in &h.` | `h : Nat.add m m = k`. `j` and the goal do not change. |
| `unfold double in &h, &j.` | `h : Nat.add m m = k` and `j : Nat.add k k = k`. The goal does not change. |
| <code>unfold double in &#124;- *.</code> | The goal is `k = Nat.add m m`. `h` and `j` do not change. |
| <code>unfold double in &amp;h &#124;- *.</code> | `h : Nat.add m m = k`, and the goal is `k = Nat.add m m`. `j` does not change. |
| `unfold double in *.` | `h`, `j` and the goal all change. |

`in *` changes every place that contains the definition. It does not stop at a place that does not contain it.

`unfold` unfolds only the definitions of the line. With `Definition triple (n : \Nat) : \Nat := n \add (double n).` and the goal `triple m = m`, `unfold triple in |- *.` gives `Nat.add m (double m) = m`. `double` stays.

---

## Several definitions

Definitions are separated by commas. `unfold` unfolds them in the order of the line.

```
  m : Nat
  ============================
  triple m = Nat.add m (Nat.add m m)
```

After `unfold triple, double in |- *.`:

```
  m : Nat
  ============================
  Nat.add m (Nat.add m m) = Nat.add m (Nat.add m m)
```

`unfold double, triple in |- *.` is an error. The goal contains no `double` before `triple` is unfolded.

---

## `at <n>`

`at <n>` unfolds only the occurrence with the number `n`. The first occurrence has the number 1.

```
  m : Nat
  ============================
  double m = double m
```

After `unfold double at 2 in |- *.`:

```
  m : Nat
  ============================
  double m = Nat.add m m
```

`at <n>` takes one definition and one place: one hypothesis, or the goal.

---

## A notation

A notation is written with `_` for each of its arguments. `\neg A` is the notation of `Negation A`:

```
  A : Prop
  ============================
  ~ (A /\ ~ A)
```

After `unfold (\neg _) in |- *.`, both negations are unfolded:

```
  A : Prop
  ============================
  A /\ (A -> Falsum) -> Falsum
```

`unfold Negation in |- *.` gives the same goal. `unfold (\neg _) at 1 in |- *.` unfolds the first negation only, and the goal is `A /\ ~ A -> Falsum`.

---

## A local definition

A definition of the library or of the file is written as it is. A local definition of the context is written with `&`:

```
  m, n : Nat
  s := Nat.add m n : Nat
  ============================
  Nat.add s s = Nat.add s s
```

After `unfold &s in |- *.`:

```
  m, n : Nat
  s := Nat.add m n : Nat
  ============================
  Nat.add (Nat.add m n) (Nat.add m n) = Nat.add (Nat.add m n) (Nat.add m n)
```

---

## Errors

In the state `m, k : Nat`, `h : m = k`, with the goal `k = double m`, unless the cause gives another state.

| Line | Cause | Message |
|:---|:---|:---|
| `unfold double in &h.` | `h` does not contain `double` | `unfold: double does not occur in h` |
| <code>unfold double in &amp;h &#124;- *.</code> | The goal contains `double`, and `h` does not | `unfold: double does not occur in h` |
| <code>unfold double at 2 in &#124;- *.</code> | The goal contains `double` one time | `unfold: double has no occurrence 2 in the goal` |
| <code>unfold &amp;m in &#124;- *.</code> | `m` is a variable and has no body | `unfold: &m is a hypothesis, not a definition; it has nothing to unfold` |
| <code>unfold &amp;double in &#124;- *.</code> | `double` is not a local definition | `unfold: double is a global definition; write it without &` |
| `unfold double in &j.` | `j` is not in the context | `unfold: j is not in the context` |
| `unfold double.` | No place | `Syntax error: ',' or 'at' or 'in' expected (in [ltac2_expr]).` |
| `unfold double in.` | No place after `in` | <code>unfold: a place must follow in, such as in &#124;- * for the goal</code> |
| <code>unfold double in * &#124;- *.</code> | `in *` already contains the goal | `Syntax error: [ltac2_use_default] expected after [ltac2_expr] (in [ltac2_command]).` |
| <code>unfold double in &#124;- *.</code> | `h : double m = k`, and the goal is `k = k` | `unfold: double does not occur in the goal` |
| `unfold double in *.` | `h : m = k`, and the goal is `k = m` | `unfold: double occurs nowhere, neither in the context nor in the goal` |
| <code>unfold double at 1 in &amp;h &#124;- *.</code> | `h : double m = k`. `at` with two places | <code>unfold: at &lt;n&gt; acts in one hypothesis or in &#124;- *</code> |
| <code>unfold triple, double at 1 in &#124;- *.</code> | The goal is `triple m = double m`. `at` with two definitions | `unfold: at <n> takes one definition` |
| <code>unfold s in &#124;- *.</code> | `s := Nat.add m n : Nat` is a local definition | `unfold: s is a local definition; write &s to unfold it` |
| <code>unfold Nat.Successor in &#124;- *.</code> | The goal is `Nat.Successor m = Nat.Successor m`. `Nat.Successor` is a constructor | `unfold: Nat.Successor is not a definition; it has nothing to unfold` |

---

## Limits

- A place that the line names must change. Only `in *` accepts places that do not change, and it gives an error when no place changes.
- When `unfold` unfolds a `Fixpoint` that cannot compute, the place shows the whole body. On the goal `Nat.add m 1 = Nat.add m 1`, `unfold Nat.add in |- *.` writes the whole body of `Nat.add`, from `fix add` to `end`, on each side of the equation.

---

## Grammar

The header of [`theories/Tactic/UNFOLD.v`](../../theories/Tactic/UNFOLD.v).

---

*Last revision: 2026-12-12*
