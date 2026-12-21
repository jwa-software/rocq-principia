<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `per reflexionem`

`per reflexionem` proves a statement by computing the test that decides it. It uses a law of reflection, which the line names: a theorem that says that the test holds exactly when the statement holds. Any type can give such laws. Rocq has no one tactic for this. The [name](#name) is Latin for "by reflection".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example prime : Nat0.Proposition.Prime 97%n0.
Proof.
```

```
  ============================
  Nat0.Proposition.Prime 97
```

Without the tactic, the proof names the law, its argument and the proof of the test:

```
  ipso (Biconditional.Law.forward.elimination (Nat0.Law.primality.reflection 97%n0) (refl true)).
```

With the tactic, the proof names only the law:

```
  per reflexionem Nat0.Fast.Law.conversion.primality.reflection.
```

The goal is closed. The law is:

```
Nat0.Fast.Law.conversion.primality.reflection
     : forall n : Nat0,
       Nat0.Fast.test.prime (n \into Nat0.Fast.T) = true <-> Nat0.Proposition.Prime n
```

- The right side of the law, `Nat0.Proposition.Prime n`, is the goal for `n` = 97.
- The left side is then the test of 97. It converts 97 into a binary number and tests that number, and it computes to `true`.

---

## A negation

```
  ============================
  ~ Nat0.Proposition.Prime 91
```

Without the tactic:

```
  intros h.
  let proof e := Biconditional.Law.backward.elimination (Nat0.Law.primality.reflection 91%n0) h.
  ex e quodlibet.
```

`per reflexionem Nat0.Fast.Law.conversion.primality.reflection.` closes this goal in one line. The test of 91 computes to `false`. From `Nat0.Proposition.Prime 91` the law gives `false = true`, which is impossible.

---

## The law

A law of reflection is a biconditional. Its left side is the test, and its right side is the statement:

| Left side | Example |
|:---|:---|
| `f x = true` | `Nat0.Law.primality.reflection : forall n : Nat0, Nat0.test.prime n = true <-> Nat0.Proposition.Prime n` |
| `Assert (f x)` | `List.Law.membership.reflection : forall (A : Type) (C : Comparable A) (a : A) (l : List A), Assert (List.belongs_to a l) <-> List.Proposition.BelongsTo a l` |

The tactic computes the left side:

| Left side | The test holds | The test fails |
|:---|:---|:---|
| An equation | The two sides compute to the same term. | The two sides compute to two different constructors. |
| Another proposition | It computes to `Verum`. | It computes to `Falsum`. |

So `true` is not the only value that a test can give. A law `(m <=> n) = Comparison.Less \Biconditional R m n` is a law of reflection too.

---

## Naming the law

A line names the law in one of these forms:

| Line | Goal | The law |
|:---|:---|:---|
| `per reflexionem Nat0.Law.primality.reflection.` | `Nat0.Proposition.Prime 97` | A law by its name. The goal gives the values of its variables. |
| `per reflexionem (Nat0.Law.primality.reflection 97%n0).` | `Nat0.Proposition.Prime 97` | A law with its arguments, in parentheses. |
| <code>per reflexionem r.</code> | `P 7%n0`, with `r : forall n : Nat0, Nat0.test.prime n = true <-> P n` in the context | An item of the context. |
| `per reflexionem (Ordered.reflection (A := Nat0)).` | `Nat0.Proposition.LessThan 3 5` | A law for each type with an instance of `Ordered`, with the type named, since its right side `R m n` does not tell it. The tactic finds the instance of `Nat0`. |
| `per reflexionem Tree.Avl.Law.order.reflection.` | `Tree.Avl.Proposition.Ordered R Tree.Avl.Leaf`, with `o : Ordered R` in the context | A law that takes an instance of a class. The tactic finds `o` in the context. |
| `per reflexionem Nat0.Law.divisibility.reflection.` | `Nat0.Proposition.Even 90` | The right side of the law is `Nat0.Proposition.Divides d n`. `Nat0.Proposition.Even 90` computes to `Nat0.Proposition.Divides 2 90`. |

The laws of the library are named `reflection`: the tests of the numbers, the membership of each collection, etc. Some of them:

| Law | Goals that it closes |
|:---|:---|
| `Nat0.Fast.Law.conversion.primality.reflection` | `Nat0.Proposition.Prime 97`, `\neg Nat0.Proposition.Prime 91` |
| `Nat0.Law.divisibility.reflection` | `Nat0.Proposition.Divides 7 91`, `\neg Nat0.Proposition.Divides 7 90` |
| `Nat0.Law.coprimality.reflection` | `Nat0.Proposition.Coprime 9 10` |
| `Nat0.Law.parity.even.reflection` | `Nat0.Proposition.Even 90` |
| `List.Law.membership.reflection` | `List.Proposition.BelongsTo 2%n0 (1%n0 :: 2%n0 :: 3%n0 :: [])%list`, `\neg (List.Proposition.BelongsTo 5%n0 (1%n0 :: 2%n0 :: 3%n0 :: [])%list)` |
| `Comparable.Law.equality.reflection` | `Comparison.Less = Comparison.Less`, `\neg (Comparison.Less = Comparison.Equal)` |
| `Sized.Law.empty.reflection` | `\cardinality ([] : \List[Nat0])%list = 0%nat0_fast` |
| `Tree.Avl.Law.order.reflection` | `Tree.Avl.Proposition.Ordered Nat0.Proposition.LessThan (Tree.Avl.insert 2%n0 Tree.Avl.Leaf)` |

- `Comparable.Law.equality.reflection` reflects the equality of every type with an instance of `Comparable`.
- `Nat0.Proposition.Prime` has two laws. `Nat0.Fast.Law.conversion.primality.reflection` tests on a binary number; `Nat0.Law.primality.reflection` tests in `Nat0`, which is unary. See [Limits](#limits).
- A law that takes an instance of a class needs one: for `List.Proposition.BelongsTo a (a :: [])%list` with `a : A` and `A` a variable, `per reflexionem List.Law.membership.reflection.` gives `per reflexionem: the law does not reflect the goal`.
- After a `;`, the tactic treats each goal by itself: `divide et impera; per reflexionem Nat0.Fast.Law.conversion.primality.reflection.` closes `Nat0.Proposition.Prime 5 \Conjunction (\neg Nat0.Proposition.Prime 6)`.

---

## `per reflexionem?`

`per reflexionem? <law>` closes the goal in the same way. Where `per reflexionem <law>` gives an error, the goal stays as it was, and there is no error. On these goals, with `per reflexionem? Nat0.Fast.Law.conversion.primality.reflection.`:

| Goal | After the line | Reason |
|:---|:---|:---|
| `Nat0.Proposition.Prime 97` | The goal is closed. | The test computes to `true`. |
| `Nat0.Proposition.Prime 91` | The goal stays. | The statement is false. |
| `Nat0.Proposition.Prime n`, with `n : Nat0` in the context | The goal stays. | The test does not compute to `true` or to `false`. |
| `Nat0.Proposition.Prime 5 /\ Nat0.Proposition.Prime 7` | The goal stays. | The law does not reflect the goal. |

After a `;`, the tactic treats each goal by itself: `divide et impera; per reflexionem? Nat0.Fast.Law.conversion.primality.reflection.` on `Nat0.Proposition.Prime 5 \Conjunction Nat0.Proposition.Prime n` closes `Nat0.Proposition.Prime 5` and leaves `Nat0.Proposition.Prime n`.

---

## A law of your own

A statement is proved by the tactic in two steps. The example is a type with two values:

```
Inductive Switch : \Universe :=
  | Off : Switch
  | On  : Switch.
```

### Step 1: the statement and the test

The statement is a proposition. The test is a function into `Bool` that computes:

```
Definition Lit (s : Switch) : \Prop := s = On.

Definition lit (s : Switch) : \Bool :=
  match s with
  | Off => false
  | On  => true
  end.
```

### Step 2: the law

The law says that the test gives `true` exactly when the statement holds. You prove it once, for every `s`:

```
Theorem reflection : \forall (s : Switch), lit s = true \Biconditional Lit s.
Proof.
  intros s.
  unfold Lit in |- *.
  match s with | | end; divide et impera; intro e; try [quod idem est | ex e quodlibet].
Qed.
```

### The tactic at work

| Goal | `per reflexionem reflection.` |
|:---|:---|
| `Lit On` | The goal is closed. `lit On` computes to `true`. |
| `~ Lit Off` | The goal is closed. `lit Off` computes to `false`. |

---

## Errors

| Line | Goal | Message |
|:---|:---|:---|
| `per reflexionem Nat0.Fast.Law.conversion.primality.reflection.` | `Nat0.Proposition.Prime 91` | `per reflexionem: the statement is false` |
| `per reflexionem Nat0.Fast.Law.conversion.primality.reflection.` | `~ Nat0.Proposition.Prime 97` | `per reflexionem: the statement is true, so its negation is not provable` |
| `per reflexionem Nat0.Fast.Law.conversion.primality.reflection.` | `Nat0.Proposition.Prime n`, with `n : Nat0` in the context | `per reflexionem: the test does not compute to true or to false` |
| `per reflexionem Nat0.Law.coprimality.reflection.` | `Nat0.Proposition.Prime 97` | `per reflexionem: the law does not reflect the goal` |
| `per reflexionem Nat0.Law.addition.commutativity.` | `Nat0.Proposition.Prime 97` | `per reflexionem: the law is not a biconditional` |

---

## Limits

- **The time is the time of the test.** The tactic computes the test once, and `Qed` computes it once more. `Nat0.Fast.Law.conversion.primality.reflection` tests on a binary number and tries only the divisors `d` with `d \mul d <= n`: on `Nat0.Proposition.Prime 65537%n0` the tactic takes less than half a second. `Nat0.Law.primality.reflection` tests in `Nat0`, which is unary, and tries every divisor: with it, `Nat0.Proposition.Prime 97%n0` takes a part of a second, and `Nat0.Proposition.Prime 997%n0` does not end in a minute.
- **A test on a variable does not compute.** For `Nat0.Proposition.Prime n` with `n` a variable, the test stays as it is. Give `n` its values first, by `match`.
- **The goal is one statement, or one statement under one `~`.** The tactic does not take `Nat0.Proposition.Prime 5 \Conjunction Nat0.Proposition.Prime 7` or `\neg \neg Nat0.Proposition.Prime 5` apart. For both the message is `per reflexionem: the law does not reflect the goal`.
- **The goal may be written with another name.** With `Definition Dozens (n : \Nat0) : \Prop := Nat0.Proposition.Divides 12%n0 n.`, `per reflexionem Nat0.Law.divisibility.reflection.` closes `Dozens 144`, which computes to `Nat0.Proposition.Divides 12 144`.

---

## Name

`per reflexionem` is Latin: "by reflection". `per` means "through" and "by means of". `reflexio` means "turning away or back" and "reflection".

---

## Grammar

The header of [`theories/Core/Tactic/PER_REFLEXIONEM.v`](../../theories/Core/Tactic/PER_REFLEXIONEM.v).

---

*Last revision: 2026-12-21*
