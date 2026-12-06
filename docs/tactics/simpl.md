<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `simpl`

`simpl` has two uses. Neither changes what the statement says.

- **`simpl <definition> in <place>` writes the body of a definition for its name.** It is Rocq's `unfold <definition> in <place>`.
- **`simpl in <place>` computes.** It is Rocq's `simpl in <place>`, and it computes as far as Rocq's does.

Back to [The tactic language](../tactic.md).

---

## Before and after

With a definition:

```
Definition double (n : Nat) : Nat := (n + n)%n.

Example doubled : forall (m : Nat), double m = (m + m)%n.
Proof.
  intros m.
```

```
  m : Nat
  ============================
  double m = Nat.add m m
```

After `simpl double in |- *.`, the body of `double` is written for `double m`:

```
  m : Nat
  ============================
  Nat.add m m = Nat.add m m
```

Without a definition:

```
Example next : forall (m : Nat), (1 + m)%n = Nat.Successor m.
Proof.
  intros m.
```

```
  m : Nat
  ============================
  Nat.add 1 m = Nat.Successor m
```

After `simpl in |- *.`, `Nat.add 1 m` is computed:

```
  m : Nat
  ============================
  Nat.Successor m = Nat.Successor m
```

---

## `simpl <definitions> in <place>`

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
| `simpl double in &h.` | `h : Nat.add m m = k`. `j` and the goal do not change. |
| `simpl double in &h, &j.` | `h : Nat.add m m = k` and `j : Nat.add k k = k`. The goal does not change. |
| <code>simpl double in &#124;- *.</code> | The goal is `k = Nat.add m m`. `h` and `j` do not change. |
| <code>simpl double in &amp;h &#124;- *.</code> | `h : Nat.add m m = k`, and the goal is `k = Nat.add m m`. `j` does not change. |
| `simpl double in *.` | `h`, `j` and the goal all change. |

`in *` changes every place that contains the definition. It does not stop at a place that does not contain it.

`simpl <definitions> in` unfolds only the definitions of the line. With `Definition triple (n : Nat) : Nat := (n + double n)%n.` and the goal `triple m = m`, `simpl triple in |- *.` gives `Nat.add m (double m) = m`. `double` stays.

### Several definitions

Definitions are separated by commas. `simpl` unfolds them in the order of the line.

```
  m : Nat
  ============================
  triple m = Nat.add m (Nat.add m m)
```

After `simpl triple, double in |- *.`:

```
  m : Nat
  ============================
  Nat.add m (Nat.add m m) = Nat.add m (Nat.add m m)
```

`simpl double, triple in |- *.` is an error. The goal contains no `double` before `triple` is unfolded.

### `at <n>`

`at <n>` unfolds only the occurrence with the number `n`. The first occurrence has the number 1.

```
  m : Nat
  ============================
  double m = double m
```

After `simpl double at 2 in |- *.`:

```
  m : Nat
  ============================
  double m = Nat.add m m
```

`at <n>` takes one definition and one place: one hypothesis, or the goal.

### A notation

A notation is written with `_` for each of its arguments. `~ A` is the notation of `Negation A`:

```
  A : Prop
  ============================
  ~ (A /\ ~ A)
```

After `simpl (~ _) in |- *.`, both negations are unfolded:

```
  A : Prop
  ============================
  A /\ (A -> Falsum) -> Falsum
```

`simpl Negation in |- *.` gives the same goal. `simpl (~ _) at 1 in |- *.` unfolds the first negation only, and the goal is `A /\ ~ A -> Falsum`.

### A local definition

A definition of the library or of the file is written as it is. A local definition of the context is written with `&`:

```
  m, n : Nat
  s := Nat.add m n : Nat
  ============================
  Nat.add s s = Nat.add s s
```

After `simpl &s in |- *.`:

```
  m, n : Nat
  s := Nat.add m n : Nat
  ============================
  Nat.add (Nat.add m n) (Nat.add m n) = Nat.add (Nat.add m n) (Nat.add m n)
```

---

## `simpl in <place>`

The examples start from this state:

```
  m, k : Nat
  h : Nat.add 1 m = k
  ============================
  k = Nat.add 1 m
```

| Line | Result |
|:---|:---|
| `simpl in &h.` | `h : Nat.Successor m = k`. The goal does not change. |
| <code>simpl in &#124;- *.</code> | The goal is `k = Nat.Successor m`. `h` does not change. |
| <code>simpl in &amp;h &#124;- *.</code> | `h : Nat.Successor m = k`, and the goal is `k = Nat.Successor m`. |
| `simpl in *.` | The same as the line before. |

`simpl in` is Rocq's own `simpl`. It computes every call that can compute, to the end. It does not compute a call that cannot compute as it stands.

| Goal | <code>simpl in &#124;- *.</code> | Reason |
|:---|:---|:---|
| `Nat.add 1 m = Nat.Successor m` | `Nat.Successor m = Nat.Successor m` | `Nat.add` looks at its first argument. The first argument is `1`. |
| `Nat.add 3 m = m` | `Nat.Successor (Nat.Successor (Nat.Successor m)) = m` | `simpl in` does all three steps of `Nat.add` in one line. |
| `Nat.add (Nat.add 1 1) (Nat.add 1 m) = m` | `Nat.Successor (Nat.Successor (Nat.Successor m)) = m` | `simpl in` also computes a call inside a call. |
| `Nat.add m 1 = Nat.add m 1` | Error | The first argument is the variable `m`. |
| `double m = Nat.add m m` | Error | `simpl in` does not unfold `double`. Write `simpl double in`. |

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

### With a definition

In the state `m, k : Nat`, `h : m = k`, with the goal `k = double m`, unless the cause gives another state.

| Line | Cause | Message |
|:---|:---|:---|
| `simpl double in &h.` | `h` does not contain `double` | `simpl: double does not occur in h` |
| <code>simpl double in &amp;h &#124;- *.</code> | The goal contains `double`, and `h` does not | `simpl: double does not occur in h` |
| <code>simpl double at 2 in &#124;- *.</code> | The goal contains `double` one time | `simpl: double has no occurrence 2 in the goal` |
| <code>simpl &amp;m in &#124;- *.</code> | `m` is a variable and has no body | `simpl: &m is a hypothesis, not a definition; it has nothing to unfold` |
| <code>simpl &amp;double in &#124;- *.</code> | `double` is not a local definition | `simpl: double is a global definition; write it without &` |
| `simpl double in &j.` | `j` is not in the context | `simpl: j is not in the context` |
| `simpl double.` | No place | `Syntax error: ',' or 'at' or 'in' expected (in [ltac2_expr]).` |
| <code>simpl double in * &#124;- *.</code> | `in *` already contains the goal | `Syntax error: [ltac2_use_default] expected after [ltac2_expr] (in [ltac2_command]).` |
| <code>simpl double in &#124;- *.</code> | `h : double m = k`, and the goal is `k = k` | `simpl: double does not occur in the goal` |
| `simpl double in *.` | `h : m = k`, and the goal is `k = m` | `simpl: double occurs nowhere, neither in the context nor in the goal` |
| <code>simpl double at 1 in &amp;h &#124;- *.</code> | `h : double m = k`. `at` with two places | <code>simpl: at &lt;n&gt; acts in one hypothesis or in &#124;- *</code> |
| <code>simpl triple, double at 1 in &#124;- *.</code> | The goal is `triple m = double m`. `at` with two definitions | `simpl: at <n> takes one definition` |
| <code>simpl s in &#124;- *.</code> | `s := Nat.add m n : Nat` is a local definition | `simpl: s is a local definition; write &s to unfold it` |
| <code>simpl Nat.Successor in &#124;- *.</code> | The goal is `Nat.Successor m = Nat.Successor m`. `Nat.Successor` is a constructor | `simpl: Nat.Successor is not a definition; it has nothing to unfold` |

### Without a definition

In the state `m, k : Nat`, `h : m = k`, with the goal `k = Nat.add 1 m`, unless the cause gives another state.

| Line | Cause | Message |
|:---|:---|:---|
| `simpl in &h.` | `h` has nothing to compute | `simpl: h has nothing to reduce` |
| <code>simpl in &amp;h &#124;- *.</code> | The goal has `Nat.add 1 m`, but `h` has nothing to compute | `simpl: h has nothing to reduce` |
| `let proof e := simpl &h.` | `h` has nothing to compute | `simpl: h has nothing to reduce` |
| `simpl.` | No place | `Syntax error: 'in' or '&' or [constr] expected after 'simpl' (in [ltac2_expr]).` |
| <code>simpl in &#124;- *.</code> | The goal is `Nat.add m 1 = Nat.add m 1` | `simpl: the goal has nothing to reduce` |
| `simpl in *.` | The goal is `k = m` | `simpl: nothing to reduce, neither in the context nor in the goal` |

---

## Limits

- A place that the line names must change. Only `in *` accepts places that do not change, and it gives an error when no place changes.
- When `simpl <definition> in` unfolds a `Fixpoint` that cannot compute, the place shows the whole body. On the goal `Nat.add m 1 = Nat.add m 1`, `simpl Nat.add in |- *.` writes the whole body of `Nat.add`, from `fix add` to `end`, on each side of the equation.
- Rocq's own `simpl <definition> in <place>` computes the calls of the definition and does not unfold a call that cannot compute. Here the same line unfolds the definition in every case.

---

## Grammar

The header of [`theories/Tactic/SIMPL.v`](../../theories/Tactic/SIMPL.v).

---

*Last revision: 2026-12-06*
