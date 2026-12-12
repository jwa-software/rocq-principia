<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `refl`, `symm`, `trans` and `congru`

These are the four rules of `=`. `refl` proves `x = x`. `symm` exchanges the sides of an equation. `trans` joins `a = b` and `b = c` into `a = c`. `congru` applies a function to the two sides of an equation. Each rule gives a new equation and does not change a statement. To rewrite a statement by an equation, use [`leibniz`](leibniz.md). In Rocq: the terms `eq_refl`, `eq_sym`, `eq_trans` and `f_equal`, and the tactic `symmetry`.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example joined : \forall (a : \Nat) (b : \Nat) (c : \Nat), a = b -> b = c -> a = c.
Proof.
  intros a b c e1 e2.
```

```
  a, b, c : Nat
  e1 : a = b
  e2 : b = c
  ============================
  a = c
```

After `trans &e1, &e2 |- e.`, the new equation is in the context with the name `e`:

```
  a, b, c : Nat
  e1 : a = b
  e2 : b = c
  e : a = c
  ============================
  a = c
```

---

## The rules

| Rule | From | Gives |
|:---|:---|:---|
| `refl &x` | A value `x` | `x = x` |
| `symm &e` | `e : a = b` | `b = a` |
| `trans &e1, &e2` | `e1 : a = b`, `e2 : b = c` | `a = c` |
| `congru f, &e` | A function `f`, and `e : a = b` | `f a = f b` |

- **`trans` takes the equations in their order.** The right side of the first is the left side of the second.
- **`congru` takes the function first.**

---

## The two forms

**With `|- <name>` a rule is a tactic.** It adds the new equation to the context. The name must be new.

| Line | State before | Adds |
|:---|:---|:---|
| <code>refl &amp;n &#124;- e.</code> | `n : Nat` | `e : n = n` |
| <code>symm &amp;e &#124;- f.</code> | `e : m = n` | `f : n = m` |
| <code>trans &amp;e1, &amp;e2 &#124;- e.</code> | `e1 : a = b`, `e2 : b = c` | `e : a = c` |
| <code>congru Nat.Successor, &amp;e &#124;- f.</code> | `e : m = n` | `f : Nat.Successor m = Nat.Successor n` |

**Without `|-` a rule is a term.** It is a proof of the new equation, and it stands where a proof stands:

| Line | Effect |
|:---|:---|
| `ipso (symm &e).` | With `e : m = n`, closes the goal `n = m`. |
| `ipso (trans &e1, &e2).` | Closes the goal `a = c`. |
| `ipso (trans (trans &e1, &e2), &e3).` | With `e3 : c = d`, closes the goal `a = d`. A rule can be a premise of another rule. |
| `ipso (trans &e1, (symm &e2)).` | With `e1 : a = b`, `e2 : c = b`, closes the goal `a = c`. |
| `ipso (congru Nat.Successor, &e).` | With `e : m = n`, closes the goal `Nat.Successor m = Nat.Successor n`. |
| `ipso (f (refl &n)).` | With `f : n = n -> A`, closes the goal `A`. |

---

## `symm in <place>`

`symm` also exchanges the sides of an equation where it stands. The examples start from this state:

```
  m, n : Nat
  e : m = n
  ============================
  n = m
```

| Line | Result |
|:---|:---|
| `symm in &e.` | `e : n = m`. The goal does not change. |
| <code>symm in &#124;- *.</code> | The goal is `m = n`. `e` does not change. |
| <code>symm in &amp;e &#124;- *.</code> | `e : n = m`, and the goal is `m = n`. |

Several hypotheses are separated by commas: `symm in &e1, &e2.`

---

## A function for `congru`

The function is a name, or a function that is written in the line. With `e : m = n`, `congru (\fun (x : \Nat) . x \add &k), &e |- f.` adds:

```
  f : (fun x : Nat . Nat.add x k) m = (fun x : Nat . Nat.add x k) n
```

The line does not compute the two sides. `ipso` accepts the term for the goal `Nat.add m k = Nat.add n k`, because the statement of the term computes to that goal:

```
  let g := \fun (x : \Nat) . x \add &k.
  ipso (congru &g, &e).
```

---

## Errors

A message that does not start with the name of a rule is Rocq's.

| Line | State | Message |
|:---|:---|:---|
| <code>trans &amp;e1, &amp;e2 &#124;- e.</code> | `e1 : a = b`, `e2 : c = b`. `b` is not the left side of `e2` | `trans: (a = b) and (c = b) do not chain, the right side of the first not being the left side of the second` |
| `ipso (trans &e1, &e2).` | The same state, with the goal `a = c` | `The term "e2" has type "c = b" while it is expected to have type "b = ?z" (cannot unify "c" and "b").` |
| <code>trans &amp;e1, &amp;l &#124;- e.</code> | `e1 : a = b`, `l : Nat.LessThan b c` | `trans: l proves (Nat.LessThan b c), which is not an equation` |
| <code>trans &amp;e1, &amp;e2 &#124;- e1.</code> | `e1 : a = b`, `e2 : b = c`. `e1` is in the context | `trans: e1 is already in the context` |
| <code>symm &amp;l &#124;- f.</code> | `l : Nat.LessThan m n` | `symm: l proves (Nat.LessThan m n), which is not an equation` |
| `symm in &h.` | `h : ~ m = n`. The equation is below `~` | `symm: h proves (~ m = n), which is not an equation` |
| <code>symm in &#124;- *.</code> | The goal is `Nat.LessThan n m` | `symm: the goal is not an equation` |
| `symm in &z.` | `z` is not in the context | `symm: z is not in the context` |
| <code>symm &amp;e &#124;- e.</code> | `e : m = n` is in the context | `symm: e is already in the context` |
| <code>congru Nat0.successor, &amp;e &#124;- f.</code> | `e : m = n`, with `m, n : Nat`. `Nat0.successor` takes a `Nat0` | `congru: Nat0.successor has type (Nat0 -> Nat), which does not take the sides of (m = n)` |
| <code>congru &amp;e, Nat.Successor &#124;- f.</code> | The function and the equation are exchanged | `congru: Nat.Successor proves (Nat -> Nat), which is not an equation` |
| <code>congru Nat.Successor, &amp;l &#124;- f.</code> | `l : Nat.LessThan m n` | `congru: l proves (Nat.LessThan m n), which is not an equation` |
| <code>refl &amp;n &#124;- f.</code> | `f` is in the context | `refl: f is already in the context` |
| `refl &n.` | Without <code>&#124;-</code> a rule is a term, and a term is not a line of a proof | <code>Syntax error: '&#124;-' expected after [constr] (in [ltac2_expr]).</code> |

---

## Limits

- A goal `x = x` needs no rule. [`quod idem est`](quod-idem-est.md) closes it.
- `trans` does not exchange the sides of a premise. Write `symm` on the premise: `trans &e1, (symm &e2)`.
- To join three equations or more, a chain of [`euclid`](euclid.md) shows each formula.
- `refl`, `symm`, `trans` and `congru` are keywords. No variable, hypothesis or definition can have one of these names.

---

## Name

The names are short forms of the names of the four properties of `=`:

| Tactic | Property | Statement |
|:---|:---|:---|
| `refl` | Reflexivity | `x = x` |
| `symm` | Symmetry | `x = y -> y = x` |
| `trans` | Transitivity | `x = y -> y = z -> x = z` |
| `congru` | Congruence | `x = y -> f x = f y` |

---

## Grammar

The headers of [`REFL.v`](../../theories/Core/Tactic/REFL.v), [`SYMM.v`](../../theories/Core/Tactic/SYMM.v), [`TRANS.v`](../../theories/Core/Tactic/TRANS.v) and [`CONGRU.v`](../../theories/Core/Tactic/CONGRU.v) in `theories/Core/Tactic/`.

---

*Last revision: 2026-12-12*
