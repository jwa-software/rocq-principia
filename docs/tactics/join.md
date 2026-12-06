<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `conjoin`, `disjoin`, `sejoin` and `abjoin`

A junction builds a statement with a connective from proofs about its two sides. `conjoin` builds `A /\ B`. `disjoin` builds `A \/ B`. `sejoin` builds `A _\/_ B`, which says that exactly one of `A` and `B` holds. `abjoin` builds `A -/> B`, which says that `A` holds and `B` does not. In Rocq: the constructors `conj`, `or_introl` and `or_intror`. Rocq has no connective for the last two.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example pair : forall (A : Prop) (B : Prop), A -> B -> A /\ B.
Proof.
  intros A B a b.
```

```
  A, B : Prop
  a : A
  b : B
  ============================
  A /\ B
```

After `conjoin &a, &b |- h.`, the conjunction is in the context with the name `h`:

```
  A, B : Prop
  a : A
  b : B
  h : A /\ B
  ============================
  A /\ B
```

---

## The junctions

| Junction | From | Builds | Meaning of the result |
|:---|:---|:---|:---|
| `conjoin &a, &b` | `a : A`, `b : B` | `A /\ B` | `A` and `B`. |
| `disjoin &a, _` | `a : A` | `A \/ B` | `A` or `B`. The `_` is in the place of the side with no proof. |
| `disjoin _, &b` | `b : B` | `A \/ B` | |
| `sejoin &a, &nb` | `a : A`, `nb : ~ B` | `A _\/_ B` | Exactly one of `A` and `B`. |
| `sejoin &na, &b` | `na : ~ A`, `b : B` | `A _\/_ B` | |
| `abjoin &a, &nb` | `a : A`, `nb : ~ B` | `A -/> B` | `A`, and not `B`. |

`sejoin` reads the types of its two proofs and selects the side from them.

---

## The two forms

**Without `|-` a junction is a term.** It is a proof of the statement that it builds, and it stands where a proof stands:

| Line | Effect |
|:---|:---|
| `ipso (conjoin &a, &b).` | Closes the goal `A /\ B`. |
| `ipso (disjoin &a, _).` | Closes the goal `A \/ B`. `ipso` reads `B` from the goal. |
| `ipso (conjoin (conjoin &a, &b), &c).` | Closes the goal `(A /\ B) /\ C`. A junction can be a part of another junction. |
| `let proof h := conjoin &a, &b.` | Adds `h : A /\ B`. |
| `let proof h : &A \/ &B := disjoin &a, _.` | Adds `h : A \/ B`. The type is stated, because `a` does not say what the other side is. |

**With `|- <name>`, `conjoin`, `sejoin` and `abjoin` are tactics.** The line adds the statement to the context. The name must be new. `disjoin` has no such form.

`sejoin`:

```
  A, B : Prop
  a : A
  nb : ~ B
  ============================
  A _\/_ B
```

After `sejoin &a, &nb |- h.`:

```
  A, B : Prop
  a : A
  nb : ~ B
  h : A _\/_ B
  ============================
  A _\/_ B
```

`abjoin`, from the same context with the goal `A -/> B`. After `abjoin &a, &nb |- h.`:

```
  A, B : Prop
  a : A
  nb : ~ B
  h : A -/> B
  ============================
  A -/> B
```

---

## Errors

In the state `A, B : Prop`, `a : A`, `b : B`, with the goal `A /\ B`, unless the cause gives another state. A message that does not start with the name of a junction is Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| `ipso (conjoin &b, &a).` | The term proves `B /\ A`, and the goal is `A /\ B` | `The term "Conjunction.introduction b a" has type "B /\ A" while it is expected to have type "A /\ B".` |
| <code>conjoin &amp;a, &amp;b &#124;- a.</code> | `a` is in the context | `a is already used.` |
| `conjoin &a, &b.` | Without <code>&#124;-</code> a junction is a term, and a term is not a line of a proof | <code>Syntax error: '&#124;-' expected after [constr] (in [ltac2_expr]).</code> |
| <code>sejoin &amp;a, &amp;b &#124;- h.</code> | The goal is `A _\/_ B`. `sejoin` needs a proof of one side and a proof that the other side does not hold | `sejoin: give a proof of one side and a refutation of the other, as in sejoin a, nb or sejoin na, b` |
| `ipso (disjoin &a, &b).` | The goal is `A \/ B`. `disjoin` takes one proof and one `_` | `Syntax error: ',' '_' expected after [term] (in [term]).` |
| `let proof h := disjoin &a, _.` | `A, B : Prop`, `a : A`. Nothing says what the other side is | `Cannot infer the implicit parameter B of Disjunction.introduction_left whose type is "Prop" in environment: A, B : Prop a : A` |
| <code>disjoin &amp;a, _ &#124;- h.</code> | `A, B : Prop`, `a : A`. `disjoin` is a term only | `Syntax error: illegal begin of vernac.` |
| <code>abjoin &amp;nb, &amp;a &#124;- h.</code> | `a : A`, `nb : ~ B`. The proofs are exchanged | `The term "a" has type "A" while it is expected to have type "~ ?B".` |

---

## Limits

- A junction builds a statement. To take a statement apart, use [`match`](match.md): `match &h with | a b end.` gives the two parts of `h : A /\ B`.
- To split a goal `A /\ B` into the goals `A` and `B`, use [`divide et impera`](divide-et-impera.md).
- `conjoin`, `disjoin`, `sejoin` and `abjoin` are keywords. No variable, hypothesis or definition can have one of these names.

---

## Name

The four connectives have names that end in *-junction*, from the Latin *iungere*, "to join". The start of each name is a Latin prefix. Each tactic has the name of its connective with *join* for *-junction*.

| Connective | Prefix | The connective says | Tactic |
|:---|:---|:---|:---|
| Conjunction, `A /\ B` | *con-*, "together" | `A` and `B` hold together. | `conjoin` |
| Disjunction, `A \/ B` | *dis-*, "apart" | `A` holds, or `B` holds. | `disjoin` |
| Sejunction, `A _\/_ B` | *se-*, "aside" | One side holds and the other side does not. Logic also calls it exclusive disjunction. | `sejoin` |
| Abjunction, `A -/> B` | *ab-*, "away" | `A` holds and `B` does not. Logic also calls it material nonimplication. | `abjoin` |

---

## Grammar

The headers of [`CONJOIN.v`](../../theories/Core/Tactic/Join/CONJOIN.v), [`SEJOIN.v`](../../theories/Core/Tactic/Join/SEJOIN.v) and [`ABJOIN.v`](../../theories/Core/Tactic/Join/ABJOIN.v) in `theories/Core/Tactic/Join/`. `disjoin` is defined in [`theories/Core/Deduction/Disjunction.v`](../../theories/Core/Deduction/Disjunction.v).

---

*Last revision: 2026-12-06*
