<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `per reflexionem`

`per reflexionem` proves a statement by computing the test that decides it. It needs a law of reflection: a theorem that says that the test holds exactly when the statement holds. Any type can give such laws to the tactic. Rocq has no one tactic for this. The [name](#name) is Latin for "by reflection".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example prime : Nat0.Prime 97%n0.
Proof.
```

```
  ============================
  Nat0.Prime 97
```

Without the tactic, the proof names the law, its argument and the proof of the test:

```
  ipso (Biconditional.Law.forward.elimination (Nat0.Law.primality.reflection 97%n0) (refl true)).
```

With the tactic:

```
  per reflexionem.
```

The goal is closed. The tactic uses the registered law of `Nat0.Prime`:

```
Nat0.Fast.Law.conversion.primality.reflection
     : forall n : Nat0,
       Nat0.Fast.test.prime (Nat0.Fast.convert.from.nat0 n) = true <->
       Nat0.Prime n
```

- The right side of the law, `Nat0.Prime n`, is the goal for `n` = 97.
- The left side is then the test of 97. It converts 97 into a binary number and tests that number, and it computes to `true`.

---

## A negation

```
  ============================
  ~ Nat0.Prime 91
```

Without the tactic:

```
  intros h.
  let proof e := Biconditional.Law.backward.elimination (Nat0.Law.primality.reflection 91%n0) &h.
  ex &e quodlibet.
```

`per reflexionem.` closes this goal in one line. The test of 91 computes to `false`. From `Nat0.Prime 91` the law gives `false = true`, which is impossible.

---

## The law

A law of reflection is a biconditional. Its left side is the test, and its right side is the statement:

| Left side | Example |
|:---|:---|
| `f x = true` | `Nat0.Law.primality.reflection : forall n : Nat0, Nat0.test.prime n = true <-> Nat0.Prime n` |
| `Assert (f x)` | `List.Law.membership.reflection : forall (A : Type) (C : Comparable A) (a : A) (l : List A), Assert (List.test.member a l) <-> (l contains_member a)%container` |

The tactic computes the left side:

| Left side | The test holds | The test fails |
|:---|:---|:---|
| An equation | The two sides compute to the same term. | The two sides compute to two different constructors. |
| Another proposition | It computes to `Verum`. | It computes to `Falsum`. |

So `true` is not the only value that a test can give. A law `Nat0.compare m n = Comparison.Less <-> Below m n` is a law of reflection too.

---

## The registered laws

`per reflexionem.` looks for the law among the registered laws. A law fits when its right side is the goal, or the statement under `~`, for some values of its variables. The library registers its laws named `reflection`: the tests of the numbers, the equality of each type, the membership of each collection, etc. For example:

| Law | Goals that it closes |
|:---|:---|
| `Nat0.Fast.Law.conversion.primality.reflection` | `Nat0.Prime 97`, `~ Nat0.Prime 91` |
| `Nat0.Law.divisibility.reflection` | `Nat0.Divides 7 91`, `~ Nat0.Divides 7 90` |
| `Nat0.Law.coprimality.reflection` | `Nat0.Coprime 9 10` |
| `Nat0.Law.parity.even.reflection` | `Nat0.Even 90` |
| `List.Law.membership.reflection` | `((1%n0 :: 2%n0 :: 3%n0 :: [])%list contains_member 2%n0)%container`, `((1%n0 :: 2%n0 :: 3%n0 :: [])%list does_not_contain_member 5%n0)%container` |
| `Comparison.Law.equality.reflection` | `Comparison.Less = Comparison.Less`, `~ Comparison.Less = Comparison.Equal` |
| `Tree.Avl.Law.order.reflection` | `Tree.Avl.Ordered Nat0.LessThan (Tree.Avl.insert Nat0.compare 2%n0 Tree.Avl.Leaf)` |

- A registered law has a line `Ltac2 Set PER_REFLEXIONEM.laws` after it in its file.
- `Nat0.Prime` has two laws, and one of them is registered. `Nat0.Fast.Law.conversion.primality.reflection` tests on a binary number and is registered. `Nat0.Law.primality.reflection` tests in `Nat0` and is used by name.
- A law can take an instance of a class before its statement. `Tree.Avl.Law.order.reflection` takes `Ordered compare lt`, and the tactic finds the instance of `Nat0`. A type with no instance has no such law: for `((a :: [])%list contains_member a)%container` with `a : A` and `A` a variable, the message is `per reflexionem: no registered law reflects the goal`.
- After a `;`, the tactic treats each goal by itself: `divide et impera; per reflexionem.` closes `Nat0.Prime 5 /\ ~ Nat0.Prime 6`.

---

## `per reflexionem <law>`

`per reflexionem <law>.` uses the law that the line names. Name the law when it is not registered, and when more than one registered law fits.

| Line | Goal | The law |
|:---|:---|:---|
| `per reflexionem Nat0.Law.primality.reflection.` | `Nat0.Prime 97` | A law by its name. The goal gives the values of its variables. |
| `per reflexionem (Nat0.Law.primality.reflection 97%n0).` | `Nat0.Prime 97` | A law with its arguments, in parentheses. |
| <code>per reflexionem &amp;r.</code> | `P 7%n0`, with `r : forall n : Nat0, Nat0.test.prime n = true <-> P n` in the context | An item of the context. |
| `per reflexionem Ordered.Law.order.strict.reflection.` | `Nat0.LessThan 3 5` | A law for each type with an instance of `Ordered`. The tactic finds the instance of `Nat0`. |
| <code>per reflexionem (Tree.Avl.Law.order.reflection &amp;o).</code> | `Tree.Avl.Ordered lt Tree.Avl.Leaf`, with `o : Ordered compare lt` in the context | A law that takes a proof before its statement, with that proof. |
| `per reflexionem Nat0.Law.divisibility.reflection.` | `Nat0.Even 90` | The right side of the law is `Nat0.Divides d n`. `Nat0.Even 90` computes to `Nat0.Divides 2 90`. |

---

## `per reflexionem?`

`per reflexionem?` closes the goal in the same way. Where `per reflexionem.` gives an error, the goal stays as it was, and there is no error.

| Goal | After `per reflexionem?.` | Reason |
|:---|:---|:---|
| `Nat0.Prime 97` | The goal is closed. | The test computes to `true`. |
| `Nat0.Prime 91` | The goal stays. | The statement is false. |
| `Nat0.Prime n`, with `n : Nat0` in the context | The goal stays. | The test does not compute to `true` or to `false`. |
| `Nat0.LessThan 3 5` | The goal stays. | No registered law reflects the goal. |
| `(1%n0 :: [])%list = (1%n0 :: [])%list` | The goal stays. | More than one registered law reflects the goal. |

After a `;`, the tactic treats each goal by itself: `divide et impera; per reflexionem?.` on `Nat0.Prime 5 /\ Nat0.Prime n` closes `Nat0.Prime 5` and leaves `Nat0.Prime n`.

---

## `sed fusius`

With `, sed fusius` after it, the tactic prints the registered law that closes the goal. The comma can be left out.

| Line | Goal | Rocq prints |
|:---|:---|:---|
| `per reflexionem, sed fusius.` | `Nat0.Prime 97` | ``per reflexionem: `Nat0.Fast.Law.conversion.primality.reflection` closes the goal`` |
| `per reflexionem sed fusius.` | `~ Nat0.Divides 7 90` | ``per reflexionem: `Nat0.Law.divisibility.reflection` closes the goal`` |
| `per reflexionem? sed fusius.` | `Nat0.Prime 91` | `per reflexionem: the statement is false`. The goal stays, and there is no error. |
| `divide et impera; per reflexionem?, sed fusius.` | `Nat0.Prime 5 /\ Nat0.Prime n`, with `n : Nat0` in the context | ``per reflexionem: `Nat0.Fast.Law.conversion.primality.reflection` closes the goal``, then `per reflexionem: the test does not compute to true or to false`. The second goal stays. |

- For a goal that `per reflexionem?` leaves, the line is the error that `per reflexionem.` gives.
- `per reflexionem <law>` has no `sed fusius`: the line already names the law.
- A line with `sed fusius` prints in every build. It is for the time of writing: the proof that is kept has `per reflexionem.`, or the printed law named, as `per reflexionem Nat0.Law.divisibility.reflection.`

---

## A law of your own

A statement joins the tactic in three steps. The example is a type with two values:

```
Inductive Switch : Type :=
  | Off : Switch
  | On  : Switch.
```

### Step 1: the statement and the test

The statement is a proposition. The test is a function into `Bool` that computes:

```
Definition Lit (s : Switch) : Prop := s = On.

Definition lit (s : Switch) : Bool :=
  match s with
  | Off => false
  | On  => true
  end.
```

### Step 2: the law

The law says that the test gives `true` exactly when the statement holds. You prove it once, for every `s`:

```
Theorem reflection : forall (s : Switch), lit s = true <-> Lit s.
Proof.
  intros s.
  simpl Lit in |- *.
  match &s with | | end; divide et impera; intro e; try [quod idem est | ex &e quodlibet].
Qed.
```

### Step 3: the line that registers

The tactic has one list, `PER_REFLEXIONEM.laws`. The line puts one new entry in front of it. `known ()` is the list as it was before the line.

```
Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@reflection) :: known ().
```

- The line stands after the theorem that it names.
- With `#[global]` before `Ltac2 Set`, the line holds in every file that loads this one. [`theories/Types/Number/Nat0.v`](../../theories/Types/Number/Nat0.v) does this after `Nat0.Law.divisibility.reflection`.
- The tactic tries a registered law only when the head of its right side is the head of the goal. The right side of `reflection` is `Lit s`, and its head is `Lit`.

### The tactic at work

| Goal | `per reflexionem.` |
|:---|:---|
| `Lit On` | The goal is closed. `lit On` computes to `true`. |
| `~ Lit Off` | The goal is closed. `lit Off` computes to `false`. |

What each step gives, on the goal `Lit On`:

| Done | `per reflexionem.` | `per reflexionem reflection.` |
|:---|:---|:---|
| Steps 1 and 2 | Error: `per reflexionem: no registered law reflects the goal` | The goal is closed. |
| Steps 1, 2 and 3 | The goal is closed. | The goal is closed. |

---

## Errors

| Line | Goal | Message |
|:---|:---|:---|
| `per reflexionem.` | `Nat0.Prime 91` | `per reflexionem: the statement is false` |
| `per reflexionem.` | `~ Nat0.Prime 97` | `per reflexionem: the statement is true, so its negation is not provable` |
| `per reflexionem.` | `Nat0.Prime n`, with `n : Nat0` in the context | `per reflexionem: the test does not compute to true or to false` |
| `per reflexionem.` | `Nat0.LessThan 3 5` | `per reflexionem: no registered law reflects the goal` |
| `per reflexionem.` | `(1%n0 :: [])%list = (1%n0 :: [])%list` | `per reflexionem: more than one registered law reflects the goal; name one` |
| `per reflexionem Nat0.Law.coprimality.reflection.` | `Nat0.Prime 97` | `per reflexionem: the law does not reflect the goal` |
| `per reflexionem Nat0.Law.addition.commutativity.` | `Nat0.Prime 97` | `per reflexionem: the law is not a biconditional` |

With a law named, the first three errors are the same.

---

## Limits

- **The time is the time of the test.** The tactic computes the test once, and `Qed` computes it once more. The registered law of `Nat0.Prime` tests on a binary number and tries only the divisors `d` with `d * d <= n`: on `Nat0.Prime 65537%n0` the tactic takes less than half a second. `Nat0.Law.primality.reflection` tests in `Nat0`, which is unary, and tries every divisor: with `per reflexionem Nat0.Law.primality.reflection.`, `Nat0.Prime 97%n0` takes a part of a second, and `Nat0.Prime 997%n0` does not end in a minute.
- **A test on a variable does not compute.** For `Nat0.Prime n` with `n` a variable, the test stays as it is. Give `n` its values first, by `match`.
- **The goal is one statement, or one statement under one `~`.** The tactic does not take `Nat0.Prime 5 /\ Nat0.Prime 7` or `~ ~ Nat0.Prime 5` apart. For both the message is `per reflexionem: no registered law reflects the goal`.
- **Some goals have two registered laws.** `(1%n0 :: [])%list = (1%n0 :: [])%list` has `List.Law.equality.reflection` and `Ordered.Law.comparison.equality.reflection`, since lists of numbers have an order. `per reflexionem List.Law.equality.reflection.` closes it. The same holds for an equation of two pairs, for `Sized.cardinality x = 0%nat0_fast` and for its negation.
- **Some laws are used only by name.** The tactic finds a registered law by the head of its right side. The right side of `Ordered.Law.order.strict.reflection` is `lt m n`, and `lt` is a variable. The right sides of `Bag.Sorted.Law.inclusion.reflection` and `Menge.Sorted.Law.inclusion.reflection` begin with `forall`. A law that takes a proof before its statement, such as `Range.Law.membership.reflection`, needs that proof in the line.
- **A registered law is found by the name that the goal is written with.** With `Definition Dozens (n : Nat0) : Prop := Nat0.Divides 12%n0 n.`, the goal `Dozens 144` has no registered law. `per reflexionem Nat0.Law.divisibility.reflection.` closes it, and so does `simpl Dozens in |- *.` before `per reflexionem.`

---

## Name

`per reflexionem` is Latin: "by reflection". `per` means "through" and "by means of". `reflexio` means "turning away or back" and "reflection". `sed fusius` is "but more fully": `sed` is "but", and `fusius` is the comparative of `fuse`, "in greater detail".

---

## Grammar

The header of [`theories/Core/Tactic/PER_REFLEXIONEM.v`](../../theories/Core/Tactic/PER_REFLEXIONEM.v).

---

*Last revision: 2026-12-08*
