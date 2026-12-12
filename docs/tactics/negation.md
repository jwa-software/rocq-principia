<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `dni`, `tnr`, `de morgan` and `dne`

These are the rules of `~`. `dni` adds two negations: from `A`, `~ ~ A`. `tnr` removes two of three negations: from `~ ~ ~ A`, `~ A`. `de morgan` moves a negation into a disjunction: from `~ (A \/ B)`, `~ A /\ ~ B`. `dne` removes two negations: from `~ ~ A`, `A`. `dne` is the only rule of the four that needs an axiom. Rocq has no tactics with these names.

`~ A` can also be written by the name of its connective, `\Negation A`, as the junctions are; it binds as `~` does, so `\Negation A /\ B` is `(~ A) /\ B`. The word `\not` belongs to `Bool` (see [Base types](../base.md)).

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example split : \forall (A : \Prop) (B : \Prop), \neg (A \Disjunction B) -> (\neg A) \Conjunction (\neg B).
Proof.
  intros A B h.
```

```
  A, B : Prop
  h : ~ (A \/ B)
  ============================
  ~ A /\ ~ B
```

After `de morgan &h |- k.`, the result is in the context with the name `k`:

```
  A, B : Prop
  h : ~ (A \/ B)
  k : ~ A /\ ~ B
  ============================
  ~ A /\ ~ B
```

After `de morgan in &h.` in place of that line, `h` itself changes:

```
  A, B : Prop
  h : ~ A /\ ~ B
  ============================
  ~ A /\ ~ B
```

---

## The rules

| Rule | From | Gives | Full name |
|:---|:---|:---|:---|
| `dni &a` | `a : A` | `~ ~ A` | Double negation introduction |
| `tnr &h` | `h : ~ ~ ~ A` | `~ A` | Triple negation reduction |
| `de morgan &h` | `h : ~ (A \/ B)` | `~ A /\ ~ B` | De Morgan's law |
| `de morgan &h` | `h : ~ forsome n : Nat, P n` | `forall n : Nat, ~ P n` | The same law, for `forsome` |
| `dne &h` | `h : ~ ~ A` | `A` | Double negation elimination |

---

## The three forms

**With `|- <name>` a rule is a tactic that adds its result to the context.** The name must be new.

**Without `|-` and without `in`, a rule is a term.** It is a proof of the result, and it stands where a proof stands: `ipso (dni &a).`, `ipso (tnr &h).`, `ipso (de morgan &h).`, `let proof k := de morgan &h.`

**With `in <place>` a rule changes a statement where it stands.** It adds nothing.

| Line | Before | After |
|:---|:---|:---|
| `dni in &a.` | `a : A` | `a : ~ ~ A` |
| `tnr in &h.` | `h : ~ ~ ~ A` | `h : ~ A` |
| `de morgan in &h.` | `h : ~ (A \/ B)` | `h : ~ A /\ ~ B` |
| `dne in &h.` | `h : ~ ~ A` | `h : A` |

Several hypotheses are separated by commas, and <code>&#124;- *</code> is the goal: `dni in &a, &b.`, `de morgan in &h |- *.`

---

## On the goal

On a hypothesis, a rule goes from what you have to what follows from it. On the goal it goes the other way: the new goal is a statement from which the old goal follows by the rule.

| Line | The goal before | The goal after | Reason |
|:---|:---|:---|:---|
| <code>dni in &#124;- *.</code> | `~ ~ A` | `A` | From a proof of `A`, `dni` gives `~ ~ A`. |
| <code>tnr in &#124;- *.</code> | `~ A` | `~ ~ ~ A` | From a proof of `~ ~ ~ A`, `tnr` gives `~ A`. |
| <code>de morgan in &#124;- *.</code> | `~ (A \/ B)` | `~ A /\ ~ B` | The two statements follow from each other. |
| <code>de morgan in &#124;- *.</code> | `~ forsome n : Nat, P n` | `forall n : Nat, ~ P n` | The two statements follow from each other. |
| <code>dne in &#124;- *.</code> | `A` | `~ ~ A` | From a proof of `~ ~ A`, `dne` gives `A`. |

- **<code>dni in &#124;- *</code> gives a goal that is harder to prove.** `\neg \neg (A \Disjunction \neg A)` has a proof without an axiom. `A \Disjunction \neg A` has none.
- **<code>dne in &#124;- *</code> is proof by contradiction.** The new goal `~ ~ A` is `~ A -> Falsum`: assume `~ A`, and prove `Falsum`.

---

## `tnr` and `dne`

`\neg \neg A` says that `A` cannot be false. It does not give a proof of `A`. So the step from `\neg \neg A` to `A` is not a rule of constructive logic.

- **`tnr` is constructive.** It removes two negations only when a third negation stays. It needs no axiom.
- **`dne` is classical.** It exists only after `From Principia Require Import Axioms.All.` A proof that uses it depends on the axiom of the excluded middle. `Print Assumptions` on such a proof prints:

```
Axioms:
Classical.excluded.middle : forall P : Prop, P \/ ~ P
```

Without that import, `ipso (dne &h).` is an error: `Unknown interpretation for notation "dne _".`

---

## `de morgan`

`de morgan` accepts two forms and refuses two forms.

| The statement | `de morgan` | Reason |
|:---|:---|:---|
| `~ (A \/ B)` | Gives `~ A /\ ~ B` | Neither `A` nor `B` holds. |
| `~ forsome n : Nat, P n` | Gives `forall n : Nat, ~ P n` | No `n` has `P`. |
| `~ (A /\ B)` | Refuses | `~ A \/ ~ B` must say which of `A` and `B` is false, and `~ (A /\ B)` does not say it. |
| `~ (forall x, P x)` | Refuses | `forsome x, ~ P x` must give an `x`, and `~ (forall x, P x)` gives none. |

---

## Errors

A message that does not start with the name of a rule is Rocq's.

| Line | State | Message |
|:---|:---|:---|
| `de morgan in &h.` | `h : ~ (A /\ B)` | `de morgan: ~ (A /\ B) does not split constructively, since it does not say which of A and B fails` |
| `de morgan in &h.` | `h : ~ (forall n : Nat, P n)` | `de morgan: ~ (forall x, P x) does not split constructively, since it does not say which x fails` |
| `de morgan in &h.` | `h : ~ (A -> B)` | `de morgan: expects a hypothesis of the shape ~ (A \/ B) or ~ (forsome x, P x)` |
| <code>de morgan in &#124;- *.</code> | The goal is `~ (A /\ B)` | `de morgan: a goal ~ (A /\ B) is left alone, since ~ A \/ ~ B may not be provable where it is` |
| <code>de morgan in &#124;- *.</code> | The goal is `~ (forall n : Nat, P n)` | `de morgan: a goal ~ (forall x, P x) is left alone, since forsome x, ~ P x may not be provable where it is` |
| <code>de morgan in &#124;- *.</code> | The goal is `A \/ B` | `de morgan: expects a goal of the shape ~ (A \/ B) or ~ (forsome x, P x)` |
| <code>dni in &#124;- *.</code> | The goal is `A` | `dni: expects a goal of the shape ~ ~ A` |
| `ipso (dni &a).` | `a : A`, and the goal is `~ ~ B` | `The term "Negation.Law.double.introduction a" has type "~ ~ A" while it is expected to have type "~ ~ B" (cannot unify "A" and "B").` |
| <code>dni &amp;a &#124;- a.</code> | `a` is in the context | `a is already used.` |
| `tnr in &h.` | `h : ~ ~ A` | <code>tnr: expects ~ ~ ~ A, since ~ ~ A &#124;- A in general is not constructive</code> |
| <code>tnr &amp;h &#124;- a.</code> | `h : ~ ~ A` | `The term "h" has type "~ ~ A" while it is expected to have type "~ ~ ~ ?A".` |
| <code>tnr in &#124;- *.</code> | The goal is `A` | `tnr: expects a goal of the shape ~ A` |
| `dne in &h.` | `h : ~ A` | `dne: expects ~ ~ A` |
| <code>dne &amp;h &#124;- a.</code> | `h : ~ A` | `The term "h" has type "~ A" while it is expected to have type "~ ~ ?A".` |

---

## Limits

- `dni`, `tnr`, `dne`, `de` and `morgan` are keywords. No variable, hypothesis or definition can have one of these names.

---

## Name

`dni`, `tnr` and `dne` are the first letters of the full names: **d**ouble **n**egation **i**ntroduction, **t**riple **n**egation **r**eduction, **d**ouble **n**egation **e**limination.

`de morgan` has the name of Augustus De Morgan (1806-1871). He stated the laws in his book *Formal Logic* (1847). In words, the law of this tactic is: the negation of "A or B" is the same as "not A and not B".

---

## Grammar

The headers of [`DNI.v`](../../theories/Core/Tactic/DNI.v), [`TNR.v`](../../theories/Core/Tactic/TNR.v) and [`DE_MORGAN.v`](../../theories/Core/Tactic/DE_MORGAN.v) in `theories/Core/Tactic/`, and of [`theories/Axioms/DNE.v`](../../theories/Axioms/DNE.v).

---

*Last revision: 2026-12-12*
