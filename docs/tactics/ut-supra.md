<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `ut supra`

`ut supra` closes the goal with an item of the context. It tries the items from the top of the context to its bottom, each as `ipso` takes it, and uses the first that closes the goal. When no item proves the goal, it moves the premises of the goal into the context one at a time and tries again after each. In Rocq: `assumption`, after one `intro` for each premise of the goal. The [name](#name) is Latin for "as above".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example above : \forall (A : \Prop) (B : \Prop), A -> B -> A.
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

After `ut supra.` the goal is closed. The item `a` proves it.

---

## After `;`

After a `;`, `ut supra` treats each goal by itself.

```
Example each : \forall (A : \Prop) (B : \Prop), A -> B -> A \Conjunction B.
Proof.
  intros A B a b.
```

`divide et impera.` gives two goals:

```
2 goals
  A, B : Prop
  a : A
  b : B
  ============================
  A

goal 2 is:
 B
```

`divide et impera; ut supra.` closes both in one line. The first goal is closed by `a`, the second by `b`.

---

## The premises of the goal

When no item of the context proves the goal, `ut supra` moves the premises of the goal into the context one at a time, as `intro` moves them, and tries the items again after each. The premises come last.

```
Example premises : \forall (A : \Prop) (B : \Prop), A -> B -> A.
Proof.
```

```
  ============================
  forall A B : Prop, A -> B -> A
```

After `ut supra.` the goal is closed. The context holds no item, so `ut supra` moves `A`, `B` and the two premises into it. The premise `H : A` proves the goal `A`.

- A premise goes in as `intro` puts it. The head of the goal is computed to find it, so the goal `~ A` gives the premise `A` and the goal `Falsum`.
- When no item proves the goal then either, the premises go back out of the context, and the goal stays as it was.

---

## What it takes

| Context | Goal | Item used | Reason |
|:---|:---|:---|:---|
| `a : A`, `b : B` | `A` | `a` | The statement of `a` is the goal. |
| `e : m = n` | `n = m` | `e` | The goal is the equation of `e` with its sides exchanged. |
| `h : Nat.Successor n = Nat.Successor n` | `Nat.add 1 n = Nat.Successor n` | `h` | `Nat.add 1 n` computes to `Nat.Successor n`. |
| `n : Nat` | `Nat` | `n` | A variable is an item of the context too. |
| `first : A`, `second : A` | `A` | `first` | Both prove the goal. `first` stands above `second`. |
| An empty context | `forall A B : Prop, A -> B -> A` | The premise `H : A` | No item proves the goal, so its premises go into the context. |
| `a : A` | `B -> A` | `a` | `a` does not prove `B -> A`. With the premise of type `B` in the context, the goal is `A`. |
| An empty context | `Falsum -> ~ A` | The premise `H : Falsum` | `~ A` computes to `A -> Falsum`, so `A` is a premise too, and the goal is `Falsum`. |

---

## `ut supra?`

`ut supra?` closes the goal in the same way. When no item proves the goal, the goal stays as it was, and there is no error. Premises that it moved into the context go back out.

```
  A, B : Prop
  a : A
  f : A -> B
  ============================
  B
```

After `ut supra?.` the state is the same.

---

## `sed fusius`

With `, sed fusius` after it, the tactic prints the item that closes the goal. The comma can be left out.

| Line | Context and goal | Rocq prints |
|:---|:---|:---|
| `ut supra, sed fusius.` | `first : A`, `second : A`, goal `A` | ``ut supra: `first : A` closes the goal`` |
| `ut supra sed fusius.` | `n : Nat`, goal `Nat` | ``ut supra: `n : Nat` closes the goal`` |
| `ut supra, sed fusius.` | An empty context, goal `forall A B : Prop, A -> B -> A` | ``ut supra: the premise `H : A` closes the goal`` |
| `divide et impera; ut supra, sed fusius.` | `a : A`, `b : B`, goal `A /\ B` | ``ut supra: `a : A` closes the goal``, then ``ut supra: `b : B` closes the goal`` |
| `ut supra? sed fusius.` | `e : m = n`, goal `n = m` | ``ut supra: `e : (m = n)` closes the goal`` |
| `ut supra?, sed fusius.` | `a : A`, `f : A -> B`, goal `B` | `ut supra: the context holds no proof of the goal`. The goal stays, and there is no error. |

- Rocq prints a statement that is not one name in parentheses.
- A line with `sed fusius` prints in every build. It is for the time of writing: the proof that is kept has `ut supra.`, or `ipso &first.` with the item named.

---

## Errors

| Line | Context and goal | Message |
|:---|:---|:---|
| `ut supra.` | `a : A`, goal `B` | `ut supra: the context holds no proof of the goal` |
| `ut supra.` | `a : A`, `f : A -> B`, goal `B` | `ut supra: the context holds no proof of the goal` |
| `ut supra.` | An empty context, goal `Verum` | `ut supra: the context holds no proof of the goal` |
| `ut supra.` | An empty context, goal `forall A B : Prop, A -> (A -> B) -> B` | `ut supra: the context holds no proof of the goal`. The premises go back out of the context. |

---

## Limits

- An item is tried as it stands. `ut supra` does not put `f : A -> B` to `a : A`. Write `ipso (f &a).`
- The line does not name the item that it uses. `sed fusius` shows it.

---

## Name

`ut supra` is Latin for "as above". A Latin text points back with it at what was written before: "ut supra diximus", as we said above. Here the context stands above the goal. `sed fusius` is "but more fully": `sed` is "but", and `fusius` is the comparative of `fuse`, "in greater detail".

---

## Grammar

The header of [`theories/Tactic/UT_SUPRA.v`](../../theories/Tactic/UT_SUPRA.v).

---

*Last revision: 2026-12-12*
