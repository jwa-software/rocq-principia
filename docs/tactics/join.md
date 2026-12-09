<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `\conj`, `\disj`, `\sej`, `\abj` and `conj`, `disj`, `sej`, `abj`

A junction builds a statement with a connective from proofs about its two sides, and is written between them. `\conj` builds `A /\ B`. `\disj` builds `A \/ B`. `\sej` builds `A _\/_ B`, which says that exactly one of `A` and `B` holds. `\abj` builds `A -/> B`, which says that `A` holds and `B` does not. In Rocq: the constructors `conj`, `or_introl` and `or_intror`. Rocq has no connective for the last two.

`conj`, `disj`, `sej` and `abj` close a goal of each connective from the same proofs. They are tactics of this library: the tactic `conj` is not Rocq's constructor `conj`.

The connectives themselves can also be written by name: `A \Conjunction B` is `A /\ B`, `A \Disjunction B` is `A \/ B`, `A \Sejunction B` is `A _\/_ B` and `A \Abjunction B` is `A -/> B`. So can the others: `\Negation A` is `~ A`, `A \Conditional B` is `A -> B` and `A \Biconditional B` is `A <-> B`.

`<->` has an introduction of the same kind, written between its two directions: from `f : A -> B` and `g : B -> A`, `f \iff g` proves `A <-> B`. `->` and `~` have none, since their proofs are functions; instead `->` has words, `A \implies B` or `A \cond B`. `\Conditional`, `\cond` and `\implies` read each side as a proposition, so `Nat \implies Nat` is refused, while `Nat -> Nat` is the type of functions.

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

After `let proof h := &a \conj &b.`, the conjunction is in the context with the name `h`:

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
| `&a \conj &b` | `a : A`, `b : B` | `A /\ B` | `A` and `B`. |
| `&a \disj _` | `a : A` | `A \/ B` | `A` or `B`. The `_` is in the place of the side with no proof. |
| `_ \disj &b` | `b : B` | `A \/ B` | |
| `&a \sej &nb` | `a : A`, `nb : ~ B` | `A _\/_ B` | Exactly one of `A` and `B`. |
| `&na \sej &b` | `na : ~ A`, `b : B` | `A _\/_ B` | |
| `&a \abj &nb` | `a : A`, `nb : ~ B` | `A -/> B` | `A`, and not `B`. |

`\sej` reads the types of its two proofs and selects the side from them.

---

## Using a junction

**A junction is a term.** It is a proof of the statement that it builds, and it stands where a proof stands:

| Line | Effect |
|:---|:---|
| `ipso (&a \conj &b).` | Closes the goal `A /\ B`. |
| `ipso (&a \disj _).` | Closes the goal `A \/ B`. `ipso` reads `B` from the goal. |
| `ipso (&a \conj &b \conj &c).` | Closes the goal `A /\ B /\ C`. |
| `ipso ((&a \conj &b) \conj &c).` | Closes the goal `(A /\ B) /\ C`. A junction can be a part of another junction. |
| `let proof h := &a \conj &b.` | Adds `h : A /\ B`. |
| `let proof h : &A \/ &B := &a \disj _.` | Adds `h : A \/ B`. The type is stated, because `a` does not say what the other side is. |

**A proof groups as its statement does.** Each junction has the level of its connective, and `\conj`, `\sej` and `\disj` group to the right as `/\`, `_\/_` and `\/` do. So `&a \conj &b \conj &c` is `&a \conj (&b \conj &c)` and proves `A /\ (B /\ C)`, and `&a \conj &b \disj _` is `(&a \conj &b) \disj _` and proves `(A /\ B) \/ C`.

**Rocq prints the proofs this way too.** A message shows `Conjunction.introduction b a` as `b \conj a`.

---

## Closing a goal

A proof of `B \/ A` from `A \/ B`, first with the terms, then with `disj`:

```
Example swap : forall (A : Prop) (B : Prop), A \/ B -> B \/ A.
Proof.
  intros A B h.
  match &h with | a | b end.
  - ipso (_ \disj &a).
  - ipso (&b \disj _).
Qed.
```

```
Example swap : forall (A : Prop) (B : Prop), A \/ B -> B \/ A.
Proof.
  intros A B h.
  match &h with | a | b end.
  - disj &a.
  - disj &b.
Qed.
```

`disj &a` finds the side that `a` proves. The terms need the side written.

| Line | Closes | Reason |
|:---|:---|:---|
| `conj &a, &b.` | `A /\ B` | `a : A`, `b : B`. |
| `disj &c.` | `A \/ B` | `c : A` or `c : B`. The left side is tried first, then the right side. |
| `disj &a, _.` | `A \/ B` | `a : A`. Only the left side is tried. |
| `disj _, &b.` | `A \/ B` | `b : B`. Only the right side is tried. |
| `sej &a, &nb.` | `A _\/_ B` | `a : A`, `nb : ~ B`. |
| `sej &na, &b.` | `A _\/_ B` | `na : ~ A`, `b : B`. |
| `abj &a, &nb.` | `A -/> B` | `a : A`, `nb : ~ B`. |

**Each proof is checked against its side as [`ipso`](ipso.md) checks a goal.** A side that is an equation, beneath any number of `~`, also takes a proof of the equation the other way round. With `e : n = m` and `a : A`:

| Line | Closes |
|:---|:---|
| `ipso ((symm &e) \conj &a).` | `m = n /\ A` |
| `conj &e, &a.` | `m = n /\ A` |

**The goal is a junction once its head is computed.** A definition whose body is a junction is one: with `Closure.Reflexive R x y`, which is `x = y \/ R x y`, and `h : R x y`, `disj _, &h.` closes the goal.

**Each tactic has a form with `?`**: `conj? &a, &b.`, `disj? &c.`, `disj? &a, _.`, `disj? _, &b.`, `sej? &a, &nb.`, `abj? &a, &nb.` The form with `?` closes the goal as the form without it does. When it cannot close the goal, it leaves the goal as it was and gives no error. After `;` it closes the goals that it can and leaves the others for the next lines:

```
Example swap : forall (A : Prop) (B : Prop), A \/ B -> B \/ A.
Proof.
  intros A B h.
  match &h with | a | b end; disj? _, &a; disj &b, _.
Qed.
```

`disj? _, &a` closes the goal that has `a : A`. It leaves the goal that has `b : B`, and `disj &b, _` closes it.

---

## Errors

In the state `A, B : Prop`, `a : A`, `b : B`, with the goal `A /\ B`, unless the cause gives another state. A message that does not start with the name of a junction is Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| `ipso (&b \conj &a).` | The term proves `B /\ A`, and the goal is `A /\ B` | `The term "b \conj a" has type "B /\ A" while it is expected to have type "A /\ B".` |
| `ipso (&a \sej &b).` | The goal is `A _\/_ B`. `\sej` needs a proof of one side and a proof that the other side does not hold | `\sej: give a proof of one side and a refutation of the other, as in a \sej nb or na \sej b` |
| `ipso (&a \disj &b).` | The goal is `A \/ B`. `\disj` takes one proof and one `_` | `Syntax error: ',' or ')' expected after [term level 200] (in [term]).` |
| `let proof h := &a \disj _.` | `A, B : Prop`, `a : A`. Nothing says what the other side is | `Cannot infer the implicit parameter B of Disjunction.introduction_left whose type is "Prop" in environment: A, B : Prop a : A` |
| `let proof h := &a \abj &b.` | `a : A`, `b : B`. The right proof must refute `B` | `The term "b" has type "B" while it is expected to have type "~ ?B".` |
| `conj &b, &a.` | The proofs are exchanged: `b` is checked against the left side `A` | `The term "b" has type "B" while it is expected to have type "A".` |
| `disj &a.` | The goal `A /\ B` is not a disjunction | `disj: the goal is not a disjunction` |
| `disj &c.` | The goal is `A \/ B`, and `c : C` proves neither side | `disj: the proof fits neither side of the disjunction` |
| `disj _, &a.` | The goal is `A \/ B`. Only the right side `B` is tried | `The term "a" has type "A" while it is expected to have type "B".` |
| `sej &a, &b.` | The goal is `A _\/_ B`. `sej` needs a proof of one side and a proof that the other side does not hold | `sej: the two proofs fit neither introduction of the sejunction` |

---

## Limits

- A junction builds a statement. To take a statement apart, use [`match`](match.md): `match &h with | a b end.` gives the two parts of `h : A /\ B`.
- To split a goal `A /\ B` into the goals `A` and `B`, use [`divide et impera`](divide-et-impera.md).
- `conj`, `disj`, `sej` and `abj` are not keywords: a variable can have one of these names. The terms carry a backslash, `\conj`, and no name can.
- A junction has the level of its connective, so as an argument it needs parentheses: `f (&a \conj &b)`, `congru f, (&a \conj &b)`.
- A form with `?` gives no error. A wrong proof in it leaves the goal open, and the error comes at a later line.

---

## Name

The four connectives have names that end in *-junction*, from the Latin *iungere*, "to join". The start of each name is a Latin prefix. The term and the tactic of each connective have the start of its name.

| Connective | Prefix | The connective says | Term | Tactic |
|:---|:---|:---|:---|:---|
| Conjunction, `A /\ B` | *con-*, "together" | `A` and `B` hold together. | `\conj` | `conj` |
| Disjunction, `A \/ B` | *dis-*, "apart" | `A` holds, or `B` holds. | `\disj` | `disj` |
| Sejunction, `A _\/_ B` | *se-*, "aside" | One side holds and the other side does not. Logic also calls it exclusive disjunction. | `\sej` | `sej` |
| Abjunction, `A -/> B` | *ab-*, "away" | `A` holds and `B` does not. Logic also calls it material nonimplication. | `\abj` | `abj` |

The backslash marks the term, as it does in `a \product b`; the connective spelled in full and capitalised, `A \Conjunction B`, is the statement, as `A \Product B` is the type. `f \iff g` is a term in the same way. The words `\cond` and `\implies` are statements: they spell `->`, whose proofs are functions and need no term of their own. The words `\not`, `\and`, `\or` and the like belong to `Bool`, not to propositions (see [Base types](../base.md)).

---

## Grammar

The terms are defined beside their connectives in [`Conjunction.v`](../../theories/Core/Deduction/Conjunction.v), [`Disjunction.v`](../../theories/Core/Deduction/Disjunction.v), [`Sejunction.v`](../../theories/Core/Deduction/Sejunction.v) and [`Abjunction.v`](../../theories/Core/Deduction/Abjunction.v) in `theories/Core/Deduction/`, and their levels are reserved in [`theories/Core/Notations.v`](../../theories/Core/Notations.v).

The headers of [`CONJ.v`](../../theories/Core/Tactic/Join/CONJ.v), [`DISJ.v`](../../theories/Core/Tactic/Join/DISJ.v), [`SEJ.v`](../../theories/Core/Tactic/Join/SEJ.v) and [`ABJ.v`](../../theories/Core/Tactic/Join/ABJ.v) in `theories/Core/Tactic/Join/`.

---

*Last revision: 2026-12-09*
