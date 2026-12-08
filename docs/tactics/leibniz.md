<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `leibniz`

`leibniz <e> in <place>` rewrites by an equation. With `e : a = b`, it writes `b` for every `a` in the place. `leibniz?` selects the direction itself. In Rocq: `rewrite`. The tactic has its name from Leibniz's law ([Name](#name)).

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example exchanged : forall (m : Nat) (n : Nat) (k : Nat), (m + n = k -> n + m = k)%n.
Proof.
  intros m n k h.
```

```
  m, n, k : Nat
  h : Nat.add m n = k
  ============================
  Nat.add n m = k
```

`Nat.Law.addition.commutativity &n &m` proves `Nat.add n m = Nat.add m n`. After `leibniz (Nat.Law.addition.commutativity &n &m) in |- *.`, `Nat.add m n` is written for `Nat.add n m` in the goal:

```
  m, n, k : Nat
  h : Nat.add m n = k
  ============================
  Nat.add m n = k
```

---

## The equation

The equation is a hypothesis, or a law with all its arguments.

| Line | The equation |
|:---|:---|
| <code>leibniz &amp;e in &#124;- *.</code> | The hypothesis `e : m = n`. |
| <code>leibniz (Nat.Law.addition.commutativity &amp;n &amp;m) in &#124;- *.</code> | The law, with `n` and `m`. It proves `Nat.add n m = Nat.add m n`. |
| <code>leibniz (simpl &amp;e) in &#124;- *.</code> | `e` with its statement computed ([`simpl`](simpl.md)). |
| <code>leibniz (symm &amp;e) in &#124;- *.</code> | `e` with its sides exchanged ([`symm`](equality.md)). |

`leibniz` finds the left side as it is written. It does not compute:

```
  m, k : Nat
  e : Nat.add 1 m = k
  ============================
  Nat.Successor m = k
```

Here `leibniz &e in |- *.` is an error, because the goal does not contain `Nat.add 1 m` as written. `leibniz (simpl &e) in |- *.` rewrites by `Nat.Successor m = k`, and the goal is `k = k`.

---

## The place

The place is always written. The examples start from this state:

```
  m, n, k : Nat
  e : m = n
  h : Nat.add m k = k
  ============================
  Nat.add k m = m
```

| Line | Result |
|:---|:---|
| <code>leibniz &amp;e in &#124;- *.</code> | The goal is `Nat.add k n = n`. `h` does not change. |
| `leibniz &e in &h.` | `h : Nat.add n k = k`. The goal does not change. |
| <code>leibniz &amp;e in &amp;h &#124;- *.</code> | `h : Nat.add n k = k`, and the goal is `Nat.add k n = n`. |
| `leibniz &e in *.` | The same as the line before. `e : m = n` does not change. |

Several hypotheses are separated by commas: `leibniz &e in &h1, &h2.`

`in *` changes every place that contains the left side. It does not stop at a place that does not contain it.

---

## `->` and `<-`

`->` before the equation writes the right side for the left side. It is the direction of a line with no arrow. `<-` writes the left side for the right side.

```
  m, n : Nat
  e : m = n
  ============================
  Nat.add m n = Nat.add n m
```

| Line | The goal after |
|:---|:---|
| <code>leibniz &amp;e in &#124;- *.</code> | `Nat.add n n = Nat.add n n` |
| <code>leibniz -> &amp;e in &#124;- *.</code> | `Nat.add n n = Nat.add n n` |
| <code>leibniz &lt;- &amp;e in &#124;- *.</code> | `Nat.add m m = Nat.add m m` |

---

## Several equations

Equations are separated by commas. Each has its own arrow. `leibniz` uses them in the order of the line.

```
  m, n, k : Nat
  e1 : m = n
  e2 : k = n
  ============================
  Nat.add m m = Nat.add n k
```

After `leibniz &e1, <- &e2 in |- *.`:

```
  m, n, k : Nat
  e1 : m = n
  e2 : k = n
  ============================
  Nat.add k k = Nat.add k k
```

`&e1` writes `n` for `m`, and the goal is `Nat.add n n = Nat.add n k`. Then `<- &e2` writes `k` for every `n`.

---

## `leibniz?`

`leibniz?` takes no arrow. With `e : a = b`, it writes `b` for `a` if every place of the line contains `a`. If not, it writes `a` for `b` if every place contains `b`.

```
  m, n, k : Nat
  e : m = n
  ============================
  Nat.add n k = Nat.add k n
```

The goal contains no `m`, and it contains `n`. After `leibniz? &e in |- *.`:

```
  m, n, k : Nat
  e : m = n
  ============================
  Nat.add m k = Nat.add k m
```

| The goal | <code>leibniz? &amp;e in &#124;- *.</code> with `e : m = n` | Reason |
|:---|:---|:---|
| `Nat.add n k = Nat.add k n` | `Nat.add m k = Nat.add k m` | The goal contains only `n`. |
| `Nat.add m n = Nat.add n m` | `Nat.add n n = Nat.add n n` | The goal contains `m` and `n`. `leibniz?` then writes the right side for the left side. |

With `in *`, `leibniz?` needs the side in one place only. In a list, each equation gets its own direction.

---

## Errors

In the state `m, n, k : Nat`, `e : m = n`, `h : Nat.add n k = k`, with the goal `Nat.add k n = n`, unless the cause gives another state. A message that does not start with `leibniz` is Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| <code>leibniz &amp;e in &#124;- *.</code> | The goal contains `n`, and no `m` | `leibniz: m does not occur in the goal` |
| `leibniz &e in &h.` | `h` contains `n`, and no `m` | `leibniz: m does not occur in h` |
| `leibniz &e in *.` | Only `e` contains `m` | `leibniz: m occurs nowhere, neither in the context nor in the goal` |
| <code>leibniz Nat.Law.addition.commutativity in &#124;- *.</code> | The law has no arguments | `leibniz: Nat.Law.addition.commutativity proves (forall m n : Nat, Nat.add m n = Nat.add n m), a law still waiting for arguments; write (Nat.Law.addition.commutativity <arguments>)` |
| <code>leibniz (Nat.Law.addition.commutativity _ _) in &#124;- *.</code> | `leibniz` does not fill a `_` | `Cannot infer this placeholder of type "Nat" in environment: m, n, k : Nat e : m = n h : Nat.add n k = k` |
| <code>leibniz &amp;f in &#124;- *.</code> | `f` is not in the context | `Hypothesis "f" not found` |
| `leibniz <- &e in &j.` | `j` is not in the context | `leibniz: j is not in the context` |
| `leibniz <- &e in &k.` | `k : Nat` is a variable, not a statement | `leibniz: k is not a proposition` |
| `leibniz <- &e in &s.` | `s := Nat.add n n : Nat` is a local definition | `leibniz: s is a local definition, which leibniz does not rewrite` |
| `leibniz <- &e.` | No place | `Syntax error: ',' or 'in' expected (in [ltac2_expr]).` |
| <code>leibniz &lt;- &amp;e at 1 in &#124;- *.</code> | `leibniz` has no `at` | `Syntax error: ',' or 'in' expected (in [ltac2_expr]).` |
| <code>leibniz &amp;l in &#124;- *.</code> | `l : Nat.LessThan m n` | `leibniz: l proves (Nat.LessThan m n), which is not an equation` |
| <code>leibniz &amp;e in &#124;- *.</code> | `P : Nat -> Type`, `Q : forall k : Nat, P k -> Prop`, `p : P m`, and the goal is `Q m p`. `Q n p` is not a statement, because `p` is not a `P n` | `leibniz: putting n for m in the goal does not give a well-typed statement` |
| <code>leibniz? &amp;e in &#124;- *.</code> | The goal is `Nat.add k k = k` | `leibniz?: neither m nor n occurs in the goal` |
| <code>leibniz? &amp;e in &amp;h &#124;- *.</code> | The goal is `Nat.add k m = m`. `h` contains only `n`, and the goal contains only `m` | `leibniz?: m does not occur in h, and n does not occur in the goal` |

---

## Limits

- `leibniz` rewrites every occurrence in the place. It has no `at <n>`.
- `leibniz` takes the equation in the direction of the line. With `e : n = m` and a goal that contains only `m`, `leibniz &e in |- *.` is an error. Write `leibniz <- &e`, or `leibniz? &e`.
- `in *` does not rewrite the hypothesis of the equation itself. `leibniz &e in &e.` does: `e : m = n` becomes `e : n = n`.

---

## Name

Gottfried Wilhelm Leibniz (1646-1716) wrote this definition in Latin:

> Eadem sunt quorum unum potest substitui alteri salva veritate.

In English: "Things are the same when one can be put in the place of the other and the truth is kept." The sentence is in C. I. Gerhardt (ed.), *Die philosophischen Schriften von Gottfried Wilhelm Leibniz*, volume 7 (1890), page 228.

Logic calls the rule **Leibniz's law**: if `a = b`, then a statement that is true of `a` is true of `b`. The tactic applies this rule. With `e : a = b`, `leibniz &e` writes `b` for `a` in a statement, and the statement stays true.

---

## Grammar

The header of [`theories/Tactic/LEIBNIZ.v`](../../theories/Tactic/LEIBNIZ.v).

---

*Last revision: 2026-12-08*
