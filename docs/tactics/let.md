<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `let` and `let proof`

`let` names a term. `let proof` names a proof. In Rocq: `pose`, `set` and `pose proof`.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example written : \forall (m : \Nat) (n : \Nat), (m \add n) \add (m \add n) = (m \add n) \add (m \add n).
Proof.
  intros m n.
```

The goal contains `m \add n` four times:

```
  m, n : Nat
  ============================
  Nat.add (Nat.add m n) (Nat.add m n) = Nat.add (Nat.add m n) (Nat.add m n)
```

After `let s := m \add n in |- *.`:

```
  m, n : Nat
  s := Nat.add m n : Nat
  ============================
  Nat.add s s = Nat.add s s
```

---

## `let`

`let` adds a local definition. The context shows its name, value and type: `s := Nat.add m n : Nat`. The value stays, so later lines can read it.

| Line | Effect |
|:---|:---|
| `let s := m \add n.` | Adds `s`. The goal does not change. |
| <code>let s := m \add n in &#124;- *.</code> | Adds `s` and writes `s` for every `m \add n` in the goal. |
| `let s := m \add n in &h.` | Adds `s` and writes `s` for every `m \add n` in `h`. |
| <code>let s := m \add n at 1 in &#124;- *.</code> | Adds `s` and writes `s` for the first `m \add n` in the goal. |
| <code>let &amp;s in &#124;- *.</code> | `s` exists. Writes `s` for every occurrence of its value in the goal. |
| `let s : \Nat := m \add n.` | As the first line, with the type stated. |

Places after `in`: `in &h`, `in &h1, &h2`, `in |- *` (the goal), `in &h |- *`, `in *` (everywhere).

### `at <n>`

The goal contains `m \add n` four times:

```
  m, n : Nat
  ============================
  Nat.add (Nat.add m n) (Nat.add m n) = Nat.add (Nat.add m n) (Nat.add m n)
```

After `let s := m \add n at 1 in |- *.`, only the first one is written `s`:

```
  m, n : Nat
  s := Nat.add m n : Nat
  ============================
  Nat.add s (Nat.add m n) = Nat.add (Nat.add m n) (Nat.add m n)
```

### `let &s`

From the same goal, after `let s := m \add n.`, the context has `s` and the goal is unchanged:

```
  m, n : Nat
  s := Nat.add m n : Nat
  ============================
  Nat.add (Nat.add m n) (Nat.add m n) = Nat.add (Nat.add m n) (Nat.add m n)
```

After `let &s in |- *.`, every `m \add n` in the goal is written `s`:

```
  m, n : Nat
  s := Nat.add m n : Nat
  ============================
  Nat.add s s = Nat.add s s
```

---

## `let proof`

`let proof` adds a proved fact to the context. The context shows its name and what it proves.

```
Example fact : \forall (m : \Nat) (n : \Nat), m \add n = n \add m.
Proof.
  intros m n.
  let proof c := Nat.Law.addition.commutativity &m &n.
```

```
  m, n : Nat
  c : Nat.add m n = Nat.add n m
  ============================
  Nat.add m n = Nat.add n m
```

| Line | Effect |
|:---|:---|
| `let proof c := Nat.Law.addition.commutativity &m &n.` | Adds `c : Nat.add m n = Nat.add n m`. |
| `let proof h : A \Disjunction B := &a \disj _.` | States what `h` proves. Rocq fills the `_` from it. |
| `let proof [a b] := &h.` | With `h : A /\ B`, adds `a : A` and `b : B`. |
| `let proof h := f &h.` | `h` exists. The new `h` replaces it. |
| `let proof d := &d.` | `d := Nat.add m m : Nat` becomes `d : Nat`: its value is removed. |

---

## Which one

| | `let` | `let proof` |
|:---|:---|:---|
| Names | A term: a number, a list, a function | A proof |
| The context shows | `s := Nat.add m n : Nat` | `c : Nat.add m n = Nat.add n m` |
| The value | Kept | Not kept |

---

## Errors

In the state `m, n : Nat` with the goal `Nat.add m n = Nat.add n m`:

| Line | Cause | Message |
|:---|:---|:---|
| `let c := Nat.Law.addition.commutativity &m &n.` | The term is a proof | `let: (Nat.Law.addition.commutativity m n) proves (Nat.add m n = Nat.add n m); name a proof with let proof, or with let ... in where the goal holds it` |
| <code>let s := m \add m in &#124;- *.</code> | The goal has no `m \add m` | `let: (Nat.add m m) does not occur in the goal` |
| <code>let s := m \add n at 2 in &#124;- *.</code> | The goal has `m \add n` once | `let: (Nat.add m n) has no occurrence 2 in the goal` |
| <code>let &amp;m in &#124;- *.</code> | `m` is a variable and has no value | `let: m is a hypothesis, not a definition; it has nothing to fold` |
| `let s := (m : \Nat).` | The type is after the value | `let: a type after the value is not taken; write it before :=, as let <x> : <T> := <e>` |

---

## Limits

- A name that is already in the context is replaced, with no error. [`mv`](mv-rm.md) stops with an error instead.
- `let proof` takes a finished proof. To state a fact and prove it in several lines, use [`lemma`](lemma.md).

---

## Grammar

The headers of [`theories/Tactic/LET.v`](../../theories/Tactic/LET.v) and [`theories/Tactic/LET_PROOF.v`](../../theories/Tactic/LET_PROOF.v).

---

*Last revision: 2026-12-12*
