<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `match`

`match` splits a proof into cases. It takes a variable or a hypothesis and gives one goal for each constructor of its type. With `per <eliminator>` the cases are an induction. In Rocq: `destruct` and `induction`.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example swapped : forall (A : Prop) (B : Prop), A \/ B -> B \/ A.
Proof.
  intros A B h.
```

```
  A, B : Prop
  h : A \/ B
  ============================
  B \/ A
```

`A \/ B` has two constructors. The first holds a proof of `A`, the second a proof of `B`. After `match &h with | a | b end.` there are two goals. In the first goal, `a : A` stands in the place of `h`:

```
2 goals
  A, B : Prop
  a : A
  ============================
  B \/ A

goal 2 is:
 B \/ A
```

In the second goal, `b : B` stands in the place of `h`:

```
  A, B : Prop
  b : B
  ============================
  B \/ A
```

---

## Branches

`match <term> with | <branch> | <branch> end` has one branch for each constructor, in the order in which the type declares them. A branch gives a name to each argument of its constructor.

| Line | The term | Result |
|:---|:---|:---|
| <code>match &amp;h with &#124; a &#124; b end.</code> | `h : A \/ B` | Two goals. The first has `a : A`, the second has `b : B`. |
| <code>match &amp;h with &#124; a b end.</code> | `h : A /\ B` | One goal, with `a : A` and `b : B`. |
| <code>match &amp;h with &#124; w p end.</code> | `h : forsome n : Nat, P n` | One goal, with `w : Nat` and `p : P w`. |
| <code>match &amp;h with &#124; _ b end.</code> | `h : A /\ B` | One goal, with `b : B`. `_` gives no name to the proof of `A`, and the context does not show it. |
| <code>match &amp;n with &#124; &#124; n' end.</code> | `n : Nat` | Two goals. `One` has no argument, so the first branch is empty. The second goal has `n' : Nat`. |
| <code>match &amp;n with &#124; One &#124; Successor n' end.</code> | `n : Nat` | The same two goals. Each branch starts with the name of its constructor. |
| <code>match &amp;h with &#124; introduction_left a &#124; introduction_right b end.</code> | `h : A \/ B` | The same goals as the first line. The constructors of `\/` are `introduction_left` and `introduction_right`. |
| <code>match &amp;h with &#124; a end.</code> | `h : A /\ B` | One goal, with `a : A` and `H : B`. Rocq selects the name that the branch does not give. |
| `match &h with end.` | `h : A \/ B` | Two goals. Rocq selects all the names: `H : A` in the first goal, `H : B` in the second. |
| `match &f with end.` | `f : Falsum` | No goal. `Falsum` has no constructor. |

If one branch starts with the name of its constructor, every branch does.

---

## `: <T>`

`: <T>` after the term states its type. A branch names a constructor by its short name, and many types share a short name: `introduction` is the constructor of `Exists`, `Conjunction`, `Product` and other types. `: <T>` says which type the constructors belong to. `<T>` is the name of the type, with or without its arguments. `: <T>` is optional: write it where the names of the constructors do not tell the type, and leave it out where they do, as in `| One | Successor n'`.

| Line | The term | Result |
|:---|:---|:---|
| <code>match &amp;h : Exists with &#124; introduction w p end.</code> | `h : forsome n : Nat, P n` | One goal, with `w : Nat` and `p : P w`. |
| <code>match &amp;h : Disjunction with &#124; introduction_left a &#124; introduction_right b end.</code> | `h : A \/ B` | Two goals. The first has `a : A`, the second has `b : B`. |
| <code>match &amp;b : Bool with &#124; true &#124; false end &#124;- e.</code> | `b : Bool` | Two goals. The first has `e : b = true`, the second has `e : b = false`. |
| <code>match &amp;n : Nat with &#124; One &#124; Successor (n' by IH) end per Nat.induction.</code> | `n : Nat` | The two goals of an induction on `n`. |

A line with `: <T>` gives the same goals as the line without it. When `<T>` is not the type of the term, `match` refuses the line.

---

## A variable

The state before. `e` uses `b`, and the goal uses `b`:

```
  b, c : Bool
  e : b = c
  ============================
  c = b
```

After `match &b with | | end.` there is one goal for `true` and one for `false`. In the first goal, `true` is written for `b` in `e` and in the goal. `b` is not in the context:

```
2 goals
  c : Bool
  e : true = c
  ============================
  c = true

goal 2 is:
 c = false
```

In the second goal, `false` is written for `b`:

```
  c : Bool
  e : false = c
  ============================
  c = false
```

---

## `|- <e>`

`|- <e>` after `end` adds an equation with the name `e` to each goal. The equation says which constructor the goal is for.

```
  b : Bool
  ============================
  Bool.negate (Bool.negate b) = b
```

After `match &b with | | end |- e.`, the first goal has `e : b = true`, and `b` stays in the context:

```
2 goals
  b : Bool
  e : b = true
  ============================
  Bool.negate (Bool.negate true) = true

goal 2 is:
 Bool.negate (Bool.negate false) = false
```

The second goal has `e : b = false`:

```
  b : Bool
  e : b = false
  ============================
  Bool.negate (Bool.negate false) = false
```

---

## A term that is not a name

`match` also takes a term that is built from names. An application stands in parentheses. `h` and the goal contain `Bool.negate b`:

```
  b, c : Bool
  h : Bool.negate b = c
  ============================
  c = Bool.negate b
```

After `match (Bool.negate &b) with | | end |- e.`, `true` is written for `Bool.negate b` in `h` and in the goal. `e` keeps the fact that `Bool.negate b` is `true`:

```
2 goals
  b, c : Bool
  e : Bool.negate b = true
  h : true = c
  ============================
  c = true

goal 2 is:
 c = false
```

The second goal:

```
  b, c : Bool
  e : Bool.negate b = false
  h : false = c
  ============================
  c = false
```

Without `|- e`, the two goals have `h : true = c` and `h : false = c`, and nothing in the context says what `Bool.negate b` is.

---

## Induction

`per <eliminator>` after `end` makes the cases an induction on a variable. The eliminator of a type of this library is named `induction`: `Nat.induction`, `List.induction`.

```
Example associativity : forall (l : Nat) (m : Nat) (n : Nat), ((l + m) + n = l + (m + n))%n.
Proof.
  intros l m n.
```

```
  l, m, n : Nat
  ============================
  Nat.add (Nat.add l m) n = Nat.add l (Nat.add m n)
```

After `match &l with | | l' by IH end per Nat.induction.`, the first goal is the goal for `1`:

```
2 goals
  m, n : Nat
  ============================
  Nat.add (Nat.add 1 m) n = Nat.add 1 (Nat.add m n)

goal 2 is:
 Nat.add (Nat.add (Nat.Successor l') m) n =
 Nat.add (Nat.Successor l') (Nat.add m n)
```

The second goal is the goal for `Nat.Successor l'`. `IH` is the induction hypothesis: the old goal, with `l'` in the place of `l`:

```
  l', m, n : Nat
  IH : Nat.add (Nat.add l' m) n = Nat.add l' (Nat.add m n)
  ============================
  Nat.add (Nat.add (Nat.Successor l') m) n =
  Nat.add (Nat.Successor l') (Nat.add m n)
```

### `by`

An argument of a constructor is recursive when its type is the type of the variable. `l'` in `Successor l'` is a `Nat`, so it is recursive. Each recursive argument is written with `by`.

| Branch | Effect |
|:---|:---|
| `l' by IH` | Names the induction hypothesis of `l'` `IH`. |
| `(l' by IH)` | The same, in parentheses. |
| `l' by _` | Gives the induction hypothesis no name. The context has `l'` and no `IH`. |
| `Cons a (l' by IH)` | With `l : List Nat` and `per List.induction`. `a : Nat` is not recursive and takes no `by`. `l' : List Nat` is recursive. |

The branches can start with the names of the constructors:

```
  match &l with
  | One
  | Successor (l' by IH)
  end per Nat.induction.
```

### A hypothesis that uses the variable

The state before. `e` uses `n`:

```
  n, m : Nat
  e : n = m
  ============================
  m = n
```

After `match &n with | | n' by IH end per Nat.induction.`, the first goal has `e` for `1`:

```
2 goals
  m : Nat
  e : 1%n = m
  ============================
  m = 1%n

goal 2 is:
 m = Nat.Successor n'
```

The second goal has `e` for `Nat.Successor n'`. `IH` has the statement of `e` for `n'` as its premise:

```
  n', m : Nat
  e : Nat.Successor n' = m
  IH : n' = m -> m = n'
  ============================
  m = Nat.Successor n'
```

### `for <P>`

`for <P>` after the eliminator states the property that the induction proves, as a function. `<P>` applied to the variable must be the goal as it is written. On the goal of `associativity`:

```
  match &l with | | l' by IH end per Nat.induction
    for (fun (k : Nat) . ((k + &m) + &n = k + (&m + &n))%n).
```

The two goals are the same as without `for`.

---

## Errors

### Cases

In the state `A, B : Prop`, `h : A \/ B`, with the goal `B \/ A`, unless the cause gives another state. A message that does not start with `match:` is Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| <code>match &amp;h with &#124; a end.</code> | One branch, and `\/` has two constructors | `Expects a disjunctive pattern with 2 branches.` |
| <code>match &amp;h with &#124; introduction_left a end.</code> | The same, with the name of the constructor | `match: one branch per constructor, 2 of them, not 1` |
| <code>match &amp;h with &#124; a a' &#124; b end.</code> | The first branch has two names, and `introduction_left` has one argument | `match: the branch of introduction_left names 2 where it takes 1` |
| <code>match &amp;h with &#124; introduction_right b &#124; introduction_left a end.</code> | The branches are not in the order of the constructors | `match: the branches follow the constructors in order, so this one opens with introduction_left, not introduction_right` |
| <code>match &amp;h with &#124; introduction_left a &#124; b end.</code> | The first branch starts with the name of its constructor, so `match` reads `b` as the name of a constructor | `match: the branches follow the constructors in order, so this one opens with introduction_right, not b` |
| <code>match &amp;h with &#124; introduction_left a &#124; _ end.</code> | The first branch starts with the name of its constructor, the second with `_` | `match: every branch opens with its constructor's name, or none does; this one needs introduction_right` |
| <code>match &amp;h : Conjunction with &#124; a b end.</code> | `h` is a disjunction, not a conjunction | `match: the term is not of the type written` |
| <code>match &amp;h : Nat.LessThan with &#124; a &#124; b end.</code> | `Nat.LessThan` is a relation, not an inductive type | `match: the type written is not an inductive type` |
| <code>match &amp;h with &#124; A &#124; b end.</code> | `A` is in the context | `A is already used.` |
| <code>match &amp;h with &#124; a &#124; b end &#124;- h.</code> | `h` is in the context | `h is already used.` |
| <code>match &amp;k with &#124; a &#124; b end.</code> | `k` is not in the context | `Hypothesis "k" not found` |
| <code>match &amp;h with &#124; [a b] &#124; c end.</code> | `h : (A /\ B) \/ C`. The first branch splits its argument | `match: a branch takes names and _ only; name the part and match it again` |
| <code>match &amp;f with &#124; x end.</code> | `f : A -> B`. The type of `f` has no constructors | `Not an inductive definition.` |
| <code>match Bool.negate &amp;b with &#124; &#124; end.</code> | `b : Bool`. The application has no parentheses | `Syntax error: 'with' expected after [constr] (in [ltac2_expr]).` |
| <code>match &amp;n with &#124; &#124; n' by IH end.</code> | `n : Nat`. `by` without `per` | `match: n' by names an induction hypothesis; add per <eliminator> after end` |

### Induction

In the state `n : Nat`, with the goal `n = n`, unless the cause gives another state.

| Line | Cause | Message |
|:---|:---|:---|
| <code>match &amp;n with &#124; &#124; n' end per Nat.induction.</code> | `n'` is recursive and has no `by` | `match: n' is recursive; name its induction hypothesis, n' by <IH>, or drop it, n' by _` |
| `match &n with end per Nat.induction.` | No branches | `match: name the branches, and each induction hypothesis with by` |
| <code>match &amp;n with &#124; n' by IH end per Nat.induction.</code> | One branch, and `Nat` has two constructors | `match: one branch per constructor, 2 of them, not 1` |
| <code>match &amp;n with &#124; &#124; (n' by IH) k end per Nat.induction.</code> | Two names, and `Successor` has one argument | `match: the branch of Successor names 2 where it takes 1` |
| <code>match &amp;l with &#124; &#124; (a by IH) (l' by IH') end per List.induction.</code> | `l : List Nat`. `a : Nat` is not recursive | `match: a is not recursive, so it has no induction hypothesis to name` |
| <code>match &amp;n with &#124; &#124; n' by IH end per Nat.Law.addition.commutativity.</code> | The law is not an eliminator | `match: Nat.Law.addition.commutativity is no eliminator: none of its premises is a motive` |
| <code>match &amp;n with &#124; &#124; n' by IH end per Nat.induction for (fun (m : Nat) . m = Nat.One).</code> | The function applied to `n` is `n = Nat.One`, and the goal is `n = n` | `match: the motive applied to n is (n = 1%n), not the goal (n = n)` |
| <code>match &amp;n with &#124; &#124; n' by IH end per Nat.induction &#124;- e.</code> | `per` and <code>&#124;- e</code> in one line | <code>match: an induction takes no equation; drop &#124;- e</code> |
| <code>match (Nat.Successor &amp;n) with &#124; &#124; n' by IH end per Nat.induction.</code> | The term is not a variable | `match: per takes apart a variable, and (Nat.Successor n) is not one; state the law for a variable, then apply it` |

---

## Limits

- A branch does not split an argument. Give the argument a name, and write a second `match` for it.
- A term that the hypotheses and the goal do not contain is not an error. With the goal `c = c`, `match (Bool.negate &b) with | | end.` gives the goal `c = c` twice.
- In a proof, and in a file that imports the tactics, Ltac2's own `match ... with ... end` does not parse. This `match` is in its place.

---

## Grammar

The header of [`theories/Tactic/MATCH.v`](../../theories/Tactic/MATCH.v).

---

*Last revision: 2026-12-08*
