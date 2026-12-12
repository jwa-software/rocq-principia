<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `divide et impera`

`divide et impera` works on a goal whose type has one constructor. It gives one goal for each argument of that constructor. `A \Conjunction B` gives `A` and `B`. `P \Biconditional Q` gives `P -> Q` and `Q -> P`. A class gives one goal for each of its fields. In Rocq: `split`. The words are Latin for "divide and rule".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example pair : \forall (A : \Prop) (B : \Prop), A -> B -> A \Conjunction B.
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

After `divide et impera.` there are two goals. The context is the same in both:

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

A biconditional:

```
Example exchanged
  : \forall (A : \Prop) (B : \Prop), A \Conjunction B \Biconditional B \Conjunction A.
Proof.
  intros A B.
```

```
  A, B : Prop
  ============================
  A /\ B <-> B /\ A
```

After `divide et impera.` there is one goal for each direction:

```
2 goals
  A, B : Prop
  ============================
  A /\ B -> B /\ A

goal 2 is:
 B /\ A -> A /\ B
```

A class. `Monoid` has two fields, `semi_group` and `identity`:

```
Example monoid : Monoid (\and) true.
Proof.
```

After `divide et impera.` there is one goal for each field:

```
2 goals
  ============================
  Semi.Group.T (\and)

goal 2 is:
 forall x : Bool, true \and x = x /\ x \and true = x
```

---

## Use

The constructor of `/\` has two arguments, a proof of `A` and a proof of `B`. The constructor of `<->` has two arguments, a proof of each direction. The constructor of a class has one argument for each field.

| Goal | Goals after `divide et impera.` | Reason |
|:---|:---|:---|
| `A /\ B` | `A` and `B` | The two arguments of the constructor of `/\`. |
| `A /\ B <-> B /\ A` | `A /\ B -> B /\ A` and `B /\ A -> A /\ B` | The two arguments of the constructor of `<->`. |
| `Monoid (\and) true` | `Semi.Group.T (\and)` and `forall x : Bool, true \and x = x /\ x \and true = x` | The two fields of `Monoid`. |
| `Commutative (\and)` | `forall x y : Bool, x \and y = y \and x` | `Commutative` has one field. |
| `Three A B C`, with <code>Inductive Three (A : \Prop) (B : \Prop) (C : \Prop) : \Prop := &#124; introduction : A -> B -> C -> Three A B C.</code> | `A`, `B` and `C` | The three arguments of `introduction`. A type of your own with one constructor is split in the same way. |
| `Nat \Product Bool` | `Nat` and `Bool` | The two arguments of the constructor of a pair. Each goal asks for a value. |
| `A /\ B /\ C` | `A` and `B /\ C` | The line splits the first `/\` only. |
| `(A /\ B) /\ (B /\ A)` | `A /\ B` and `B /\ A` | The same. |
| `Both A B`, with `Definition Both (A : \Prop) (B : \Prop) : \Prop := A \Conjunction B.` | `A` and `B` | `divide et impera` reads the definition of `Both`. |
| `Verum` | No goal | The constructor of `Verum` has no argument. |

After `;` the line splits each goal. On `(A /\ B) /\ (B /\ A)`, `divide et impera; divide et impera.` gives four goals:

```
4 goals
  A, B : Prop
  a : A
  b : B
  ============================
  A

goal 2 is:
 B
goal 3 is:
 B
goal 4 is:
 A
```

---

## Errors

The messages are Rocq's.

| Goal | Cause | Message |
|:---|:---|:---|
| `A \/ B` | `\/` has two constructors. `divide et impera` splits a type with one | `Not an inductive goal with 1 constructor.` |
| `~ (A /\ ~ A)` | The goal is a negation. The `/\` is inside it | `Not an inductive goal with 1 constructor.` |
| `A`, with `A : Prop` | `A` is a variable and has no constructors | `Not an inductive definition.` |
| `forsome m : Nat, m = n` | The goal needs a value for `m`. Give it with [`exists`](exists.md) | `Unable to find an instance for the variable x.` |

---

## Limits

- `divide et impera` moves the premises of the goal into the context, with names that Rocq selects. On the goal `A -> B -> A \Conjunction B` it gives `H : A` and `H0 : B`, and the goals `A` and `B`. Write `intros` first to state the names.
- `divide et impera` closes a goal `n = n`. An equation has one constructor, and that constructor has no argument.
- `divide et impera` works on the goal. To prove `A \Conjunction B` in one line from `a : A` and `b : B`, write `conj &a, &b.` ([`conj`](join.md)).

---

## Grammar

The header of [`theories/Tactic/DIVIDE_ET_IMPERA.v`](../../theories/Tactic/DIVIDE_ET_IMPERA.v).

---

*Last revision: 2026-12-12*
