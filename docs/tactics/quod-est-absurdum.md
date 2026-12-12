<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `quod est absurdum`

`quod est absurdum` closes any goal with an item of the context that proves something impossible. It tries the items from the top of the context to its bottom, each as `ex ... quodlibet` takes it, and uses the first that closes the goal. When no item is impossible, it moves the premises of the goal into the context one at a time and tries again after each. In Rocq: `contradiction` and `discriminate`, with no hypothesis named, after one `intro` for each premise of the goal. The [name](#name) is Latin for "which is absurd".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example impossible : \forall (A : \Prop), 1%n = 2%n -> \Falsum -> A.
Proof.
  intros A e f.
```

```
  A : Prop
  e : 1%n = 2%n
  f : Falsum
  ============================
  A
```

After `quod est absurdum.` the goal is closed. The tactic tries `A`, which is not impossible, and then `e`, which is. It does not come to `f`.

---

## After `;`

After a `;`, `quod est absurdum` treats each goal by itself.

```
  A : Prop
  h : 1%n = 2%n \/ Falsum
  ============================
  A
```

`match &h with | e | f end.` gives two goals:

```
2 goals
  A : Prop
  e : 1%n = 2%n
  ============================
  A

goal 2 is:
  A : Prop
  f : Falsum
  ============================
  A
```

`match &h with | e | f end; quod est absurdum.` closes both in one line. The first goal is closed by `e`, the second by `f`.

---

## The premises of the goal

When no item of the context is impossible, `quod est absurdum` moves the premises of the goal into the context one at a time, as `intro` moves them, and tries the items again after each. The premises come last.

```
Example different : \neg (1%n = 2%n).
Proof.
```

```
  ============================
  ~ 1%n = 2%n
```

After `quod est absurdum.` the goal is closed. The goal `~ 1%n = 2%n` computes to `1%n = 2%n -> Falsum`, so `quod est absurdum` moves the premise `H : 1%n = 2%n` into the context, and that premise is impossible.

When no item is impossible then either, the premises go back out of the context, and the goal stays as it was.

---

## What it takes

| Context | Item used | Reason |
|:---|:---|:---|
| `a : A`, `f : Falsum` | `f` | `Falsum` has no proof. |
| `e : 1%n = 2%n` | `e` | Different constructors build the two sides. |
| `e : 5%n = 6%n` | `e` | The constructors differ below the head. |
| `h : Assert false` | `h` | `Assert false` computes to `Falsum`. |
| `e : 1%n = 2%n`, `f : Falsum` | `e` | Both are impossible. `e` stands above `f`. |
| An empty context, goal `forall A : Prop, Falsum -> A` | The premise `H : Falsum` | No item is impossible, so the premises of the goal go into the context. |
| An empty context, goal `~ 1%n = 2%n` | The premise `H : 1%n = 2%n` | `~ 1%n = 2%n` computes to `1%n = 2%n -> Falsum`. |

---

## An application is named first

Of `a : A` and `n : ~ A`, neither is impossible by itself:

```
  A, B : Prop
  a : A
  n : ~ A
  ============================
  B
```

`quod est absurdum.` stops with an error. After `let proof falso := &n &a.`:

```
  A, B : Prop
  a : A
  n : ~ A
  falso : Falsum
  ============================
  B
```

`quod est absurdum.` now closes the goal, by `falso`.

The same holds for the premises of a goal. Of the goal `forall A B : Prop, A -> ~ A -> B`, `quod est absurdum` moves the premises into the context, finds no impossible item, and takes them back out.

---

## `quod est absurdum?`

`quod est absurdum?` closes the goal in the same way. When no item is impossible, the goal stays as it was, and there is no error. Premises that it moved into the context go back out.

```
Example december : \forall (m : Month), Month.next m = Month.January -> m = Month.December.
Proof.
  intros m e.
  match &m with | | | | | | | | | | | | end; quod est absurdum?.
```

Eleven of the twelve goals are closed. One goal is left, for the lines below:

```
  e : Month.next Month.December = Month.January
  ============================
  Month.December = Month.December
```

---

## `sed fusius`

With `, sed fusius` after it, the tactic prints one line for each goal. The comma can be left out.

| Line | Context | Rocq prints |
|:---|:---|:---|
| `quod est absurdum, sed fusius.` | `e : 1%n = 2%n`, `f : Falsum` | ``quod est absurdum: `e : (1%n = 2%n)` is absurd`` |
| `quod est absurdum sed fusius.` | `a : A`, `f : Falsum` | ``quod est absurdum: `f : Falsum` is absurd`` |
| `quod est absurdum sed fusius.` | `h : Assert false` | ``quod est absurdum: `h : (Assert false)` is absurd`` |
| `quod est absurdum, sed fusius.` | An empty context, goal `~ 1%n = 2%n` | ``quod est absurdum: the premise `H : (1%n = 2%n)` is absurd`` |
| <code>match &amp;h with &#124; e &#124; f end; quod est absurdum sed fusius.</code> | `h : 1%n = 2%n \/ Falsum` | ``quod est absurdum: `e : (1%n = 2%n)` is absurd``, then ``quod est absurdum: `f : Falsum` is absurd`` |
| `quod est absurdum? sed fusius.` | `a : A`, `f : A -> B` | `quod est absurdum: the context holds no absurdity`. The goal stays, and there is no error. |

- Rocq prints a statement that is not one name in parentheses.
- A line with `sed fusius` prints in every build. It is for the time of writing: the proof that is kept has `quod est absurdum.`, or `ex &e quodlibet.` with the item named.

---

## Errors

| Line | Context | Message |
|:---|:---|:---|
| `quod est absurdum.` | `a : A` | `quod est absurdum: the context holds no absurdity` |
| `quod est absurdum.` | `a : A`, `n : ~ A` | `quod est absurdum: the context holds no absurdity` |
| `quod est absurdum.` | An empty context, goal `forall A B : Prop, A -> ~ A -> B` | `quod est absurdum: the context holds no absurdity`. The premises go back out of the context. |
| `quod est absurdum, sed fusius.` | `a : A` | `quod est absurdum: the context holds no absurdity` |

---

## Limits

- An item is tried as it stands. `quod est absurdum` does not put `n : ~ A` to `a : A`.
- An equation that is impossible only after a case analysis is not found. `e : Nat.add n 1 = 1%n` needs `match &n` first.
- The line does not name the item that it uses. `sed fusius` shows it.

---

## Name

`quod est absurdum` is Latin: "which is absurd". `absurdum` is said of what is "incongruous, inconsistent, illogical".

---

## Grammar

The header of [`theories/Tactic/QUOD_EST_ABSURDUM.v`](../../theories/Tactic/QUOD_EST_ABSURDUM.v).

---

*Last revision: 2026-12-12*
