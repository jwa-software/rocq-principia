<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `exue`

`exue <proof> |- <names>` takes the outermost constructor off an equation. From a proof of `C a = C b`, with `C` a constructor, it adds `a = b` to the context. A constructor with several arguments gives one equation for each argument. In Rocq: `injection`. The [name](#name) is Latin for "take off".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example injective : \forall (a : \Nat) (b : \Nat), Nat.Successor a = Nat.Successor b -> a = b.
Proof.
  intros a b e.
```

```
  a, b : Nat
  e : Nat.Successor a = Nat.Successor b
  ============================
  a = b
```

After `exue &e |- facto.`:

```
  a, b : Nat
  e : Nat.Successor a = Nat.Successor b
  facto : a = b
  ============================
  a = b
```

`Nat.Successor` is off both sides, and `facto` is new. The goal stays as it was. `ipso facto.` closes it.

---

## One equation for each argument

The constructor `::` of a list has two arguments, the head and the tail.

```
  a, b : Nat
  l, m : List Nat
  e : (a :: l)%list = (b :: m)%list
  ============================
  a = b /\ l = m
```

After `exue &e |- head tail.`:

```
  a, b : Nat
  l, m : List Nat
  e : (a :: l)%list = (b :: m)%list
  head : a = b
  tail : l = m
  ============================
  a = b /\ l = m
```

| Premise | Line | New in the context |
|:---|:---|:---|
| `e : Nat.Successor a = Nat.Successor b` | <code>exue &amp;e &#124;- k.</code> | `k : a = b` |
| `e : Some a = Some b` | <code>exue &amp;e &#124;- k.</code> | `k : a = b` |
| `e : (a :: l)%list = (b :: m)%list` | <code>exue &amp;e &#124;- head tail.</code> | `head : a = b`, `tail : l = m` |
| `e : (a :: l)%list = (b :: l)%list` | <code>exue &amp;e &#124;- head tail.</code> | `head : a = b`, `tail : l = l` |

- **The names are as many as the constructor has arguments.** `::` takes two names, `Nat.Successor` one.
- **The names go from left to right.** The first name is the equation of the first arguments.
- **Equal arguments give an equation too.** In the last row the two tails are the same `l`, and `tail` is `l = l`.

---

## One layer at a line

`exue` takes off the outermost constructor only. An argument that is built by a constructor gives an equation for another line.

```
  a, b, c, d : Nat
  l, m : List Nat
  e : (a :: b :: l)%list = (c :: d :: m)%list
  ============================
  l = m
```

After `exue &e |- k1 k2.`:

```
  a, b, c, d : Nat
  l, m : List Nat
  e : (a :: b :: l)%list = (c :: d :: m)%list
  k1 : a = c
  k2 : (b :: l)%list = (d :: m)%list
  ============================
  l = m
```

After `exue &k2 |- k3 k4.`:

```
  a, b, c, d : Nat
  l, m : List Nat
  e : (a :: b :: l)%list = (c :: d :: m)%list
  k1 : a = c
  k2 : (b :: l)%list = (d :: m)%list
  k3 : b = d
  k4 : l = m
  ============================
  l = m
```

---

## It computes

`exue` computes each side until a constructor stands at its head. `Nat.add 1 a` computes to `Nat.Successor a`, and `Nat.add 1 b` to `Nat.Successor b`:

```
  a, b : Nat
  e : Nat.add 1 a = Nat.add 1 b
  ============================
  a = b
```

After `exue &e |- facto.`:

```
  a, b : Nat
  e : Nat.add 1 a = Nat.add 1 b
  facto : a = b
  ============================
  a = b
```

---

## The proof

| Line | The proof | Reason |
|:---|:---|:---|
| <code>exue &amp;e &#124;- k.</code> | `e : Nat.Successor a = Nat.Successor b` | A hypothesis. |
| <code>exue (&amp;f \verum) &#124;- k.</code> | `f : Verum -> Nat.Successor a = Nat.Successor b` | `f \verum` proves the equation. A proof that is an application stands in parentheses. |

---

## Errors

| Line | Cause | Message |
|:---|:---|:---|
| <code>exue &amp;a &#124;- k.</code> | `a : A`, which is not an equation | `exue: the premise is not an identity` |
| <code>exue &amp;e &#124;- k.</code> | `e : a = b`, two variables | `exue: a side is not built by a constructor` |
| <code>exue &amp;e &#124;- k.</code> | `e : Nat.Successor a = b`, a variable on the right | `exue: a side is not built by a constructor` |
| <code>exue &amp;e &#124;- k.</code> | `e : Nat.Successor a = Nat.One`, two constructors | `exue: the two sides are not built by the same constructor` |
| <code>exue &amp;e &#124;- k.</code> | `e : Nat.One = Nat.One`, and `Nat.One` has no argument | `exue: the constructor takes no argument` |
| <code>exue &amp;e &#124;- k.</code> | `e : (a :: l)%list = (b :: m)%list`, and `::` has two arguments | `exue: the constructor takes 2 arguments where 1 name is written` |
| <code>exue &amp;e &#124;- k1 k2.</code> | `e : Nat.Successor a = Nat.Successor b`, and `Nat.Successor` has one argument | `exue: the constructor takes 1 argument where 2 names are written` |
| <code>exue &amp;e &#124;- e.</code> | `e` is a name of the context | `exue: e is already in the context` |
| <code>exue &amp;c &#124;- k.</code> | `c` is not in the context | Rocq's `Hypothesis "c" not found` |

---

## Limits

- `exue` adds equations to the context. It does not close a goal, and it is not a term: it does not stand inside `ipso (...)` or after `let proof k :=`.
- A constructor is refused when the type of one argument depends on another argument. `Sigma.introduction a p` is such a constructor: the type of `p` depends on `a`. The message is `exue: the type of an argument depends on another argument`.

---

## Name

`exue` is Latin, the imperative of *exuere*: "take off", as one takes off a garment. Virgil has the form in the *Aeneid*, book 4: "exue mentem", put that purpose off.

---

## Grammar

The header of [`theories/Core/Tactic/EXUE.v`](../../theories/Core/Tactic/EXUE.v).

---

*Last revision: 2026-12-12*
