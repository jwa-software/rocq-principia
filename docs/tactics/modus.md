<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `modus`

A mood is a rule of logic with two premises. The first premise is a statement with a connective: `A -> B`, `A \Disjunction B`, `\neg (A \Conjunction B)` or `A \Biconditional B`. The second premise is a statement about one side of it. The rule concludes a statement about the other side. Each mood is written by its Latin name ([Name](#name)). Rocq has no tactics with these names. There, a proof applies a hypothesis or a lemma that states the rule.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example applied : \forall (A : \Prop) (B : \Prop), (A -> B) -> A -> B.
Proof.
  intros A B f a.
```

```
  A, B : Prop
  f : A -> B
  a : A
  ============================
  B
```

After `modus ponens &f, &a |- b.`, the conclusion is in the context with the name `b`:

```
  A, B : Prop
  f : A -> B
  a : A
  b : B
  ============================
  B
```

---

## The moods

| Mood | First premise | Second premise | Conclusion |
|:---|:---|:---|:---|
| `modus ponens` | `A -> B` | `A` | `B` |
| `modus tollens` | `A -> B` | `\neg B` | `\neg A` |
| `modus tollendo ponens` | `A \Disjunction B` | `\neg A` | `B` |
| | `A \Disjunction B` | `\neg B` | `A` |
| `modus ponendo tollens` | `\neg (A \Conjunction B)` | `A` | `\neg B` |
| | `\neg (A \Conjunction B)` | `B` | `\neg A` |
| | `A \Sejunction B` | `A` | `\neg B` |
| `modus aequans` | `A \Biconditional B` | `A` | `B` |
| | `A \Biconditional B` | `B` | `A` |

- **The premises have a fixed order.** The statement with the connective is first.
- **A mood on `\Disjunction`, `\Conjunction` or `\Biconditional` reads the two sides.** The second premise selects the side.
- **Two moods have a longer name.** `modus ponendo ponens` is `modus ponens`, and `modus tollendo tollens` is `modus tollens`.

---

## The two forms

**With `|- <name>` a mood is a tactic.** It adds the conclusion to the context, as in the example above. The name must be new.

**Without `|-` a mood is a term.** It is a proof of the conclusion, and it stands where a proof stands:

| Line | Effect |
|:---|:---|
| `ipso (modus ponens &f, &a).` | Closes the goal `B`. |
| `let proof b := modus ponens &f, &a.` | Adds `b : B`. |
| `ipso (modus ponens &g, (modus ponens &f, &a)).` | With `g : B -> C`, closes the goal `C`. A mood can be a premise of another mood. |

---

## The premises

A premise is a name of the context, a law, or a term.

A law as the first premise:

```
  m, n : Nat
  e : Nat.Successor m = Nat.Successor n
  ============================
  m = n
```

After `modus ponens Nat.Law.successor.injectivity, &e |- f.`:

```
  m, n : Nat
  e : Nat.Successor m = Nat.Successor n
  f : m = n
  ============================
  m = n
```

The second premise can be an equation with its sides exchanged. Here `h` needs `n = m`, and `e` proves `m = n`:

```
  m, n : Nat
  P : Prop
  h : n = m -> P
  e : m = n
  ============================
  P
```

After `modus ponens &h, &e |- p.`:

```
  m, n : Nat
  P : Prop
  h : n = m -> P
  e : m = n
  p : P
  ============================
  P
```

The same holds for an equation below `~`: a second premise `\neg (m = n)` is accepted where the mood needs `\neg (n = m)`.

---

## Errors

In the state `A, B, C : Prop`, `f : A -> B`, `a : A`, `c : C`, with the goal `B`, unless the cause gives another state. A message that does not start with `modus` is Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| <code>modus ponens &amp;a, &amp;f &#124;- b.</code> | The premises are exchanged | `Illegal application (Non-functional construction): The expression "a" of type "A" cannot be applied to the term "f" : "A -> B"` |
| <code>modus ponens &amp;f, &amp;c &#124;- b.</code> | `f` needs a proof of `A`, and `c` proves `C` | `The term "c" has type "C" while it is expected to have type "A".` |
| <code>modus tollens &amp;f, &amp;a &#124;- n.</code> | `modus tollens` needs a proof of `~ B`, and `a` proves `A` | `The term "a" has type "A" while it is expected to have type "~ B".` |
| <code>modus ponens &amp;f, &amp;a &#124;- c.</code> | `c` is in the context | `c is already used.` |
| `modus ponens &f, &a.` | Without <code>&#124;-</code> a mood is a term, and a term is not a line of a proof | <code>Syntax error: '&#124;-' expected after [constr] (in [ltac2_expr]).</code> |
| <code>modus ponens &amp;f, &amp;z &#124;- b.</code> | `z` is not in the context | `Hypothesis "z" not found` |
| <code>modus tollendo ponens &amp;h, &amp;nc &#124;- b.</code> | `h : A \/ B`, `nc : ~ C`. `C` is not a side of `h` | `modus tollendo ponens: h proves (A \/ B) and nc proves (~ C); the rule takes A \/ B with ~ A, or A \/ B with ~ B` |
| <code>modus tollendo ponens &amp;h, &amp;na &#124;- b.</code> | `h : A /\ B`, `na : ~ A`. `h` is not a disjunction | `modus tollendo ponens: h proves (A /\ B) and na proves (~ A); the rule takes A \/ B with ~ A, or A \/ B with ~ B` |
| <code>modus ponendo tollens &amp;h, &amp;c &#124;- nb.</code> | `h : ~ (A /\ B)`, `c : C`. `C` is not a side of `h` | `modus ponendo tollens: h proves (~ (A /\ B)) and c proves C; the rule takes ~ (A /\ B) or A _\/_ B, with A or with B` |
| <code>modus aequans &amp;e, &amp;c &#124;- b.</code> | `e : A <-> B`, `c : C`. `C` is not a side of `e` | `modus aequans: e proves (A <-> B) and c proves C; the rule takes A <-> B with A, or A <-> B with B` |
| <code>modus aequans &amp;f, &amp;a &#124;- b.</code> | `f : A -> B` is not a biconditional | `modus aequans: f proves (A -> B) and a proves A; the rule takes A <-> B with A, or A <-> B with B` |

---

## Limits

- A mood finds no premise. The line gives the two premises.
- `modus`, `ponens`, `tollens`, `ponendo`, `tollendo` and `aequans` are keywords. No variable, hypothesis or definition can have one of these names.

---

## Name

*Modus* is Latin for "way". The names come from two Latin verbs: *ponere*, "to put", used in logic for "to affirm", and *tollere*, "to take away", used for "to deny". A name says what the second premise does and what the conclusion does.

| Name | In English | The second premise | The conclusion |
|:---|:---|:---|:---|
| *modus ponendo ponens* | The way that affirms by affirming | Affirms `A` | Affirms `B` |
| *modus tollendo tollens* | The way that denies by denying | Denies `B` | Denies `A` |
| *modus tollendo ponens* | The way that affirms by denying | Denies `A` | Affirms `B` |
| *modus ponendo tollens* | The way that denies by affirming | Affirms `A` | Denies `B` |
| *modus aequans* | The way that makes equal | Affirms one side of `A \Biconditional B` | Affirms the other side |

The first four are names of traditional logic. *Modus aequans* is a name of this library, made in the same form for the rule of `<->`.

---

## Grammar

The headers of [`MODUS_PONENS.v`](../../theories/Core/Tactic/Modus/MODUS_PONENS.v), [`MODUS_TOLLENS.v`](../../theories/Core/Tactic/Modus/MODUS_TOLLENS.v), [`MODUS_TOLLENDO_PONENS.v`](../../theories/Core/Tactic/Modus/MODUS_TOLLENDO_PONENS.v), [`MODUS_PONENDO_TOLLENS.v`](../../theories/Core/Tactic/Modus/MODUS_PONENDO_TOLLENS.v) and [`MODUS_AEQUANS.v`](../../theories/Core/Tactic/Modus/MODUS_AEQUANS.v) in `theories/Core/Tactic/Modus/`.

---

*Last revision: 2026-12-12*
