<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `mutatis mutandis`

`mutatis mutandis in <place>` moves a statement about one type into a statement about another type. It needs a conversion between the two types and the laws of that conversion. Any type can give them to the tactic. So far the library gives them only for its fast number types: a statement about `Nat.Fast` moves into `Nat`, where the laws of the library are. Rocq has no tactic for this. The words are Latin for "with the necessary changes made".

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example moved : forall (a : Nat.Fast) (b : Nat.Fast) (c : Nat.Fast), (a + b = c -> b + a = c)%nat_fast.
Proof.
  intros a b c e.
```

`e` and the goal are statements about `Nat.Fast`. The law `Nat.Law.addition.commutativity` takes two arguments of the type `Nat`, so it does not take `a` and `b`:

```
  a, b, c : Nat.Fast.T
  e : Nat.Fast.add a b = c
  ============================
  Nat.Fast.add b a = c
```

After `mutatis mutandis in &e |- *.`, `e` and the goal are statements about `Nat`. `Nat.Fast.convert.into.nat` is the conversion from `Nat.Fast` into `Nat`, and it stands on each variable:

```
  a, b, c : Nat.Fast.T
  e :
    Nat.add (Nat.Fast.convert.into.nat a) (Nat.Fast.convert.into.nat b) =
    Nat.Fast.convert.into.nat c
  ============================
  Nat.add (Nat.Fast.convert.into.nat b) (Nat.Fast.convert.into.nat a) =
  Nat.Fast.convert.into.nat c
```

The law of `Nat` now applies: `leibniz (Nat.Law.addition.commutativity (Nat.Fast.convert.into.nat &b) (Nat.Fast.convert.into.nat &a)) in |- *.`

---

## What moves

The tactic knows a list of conversions. For a conversion `into : A -> B` it has two kinds of law:

- **The injectivity law**: `into x = into y -> x = y`. With it, an equation of `A` moves.
- **A law for an operation or a relation of `A`**: `into (f x) = g (into x)`, or `R x y <-> R' (into x) (into y)`. With it, `f` becomes `g`, and `R` becomes `R'`.

| Before | After | Rule |
|:---|:---|:---|
| `x = y` | `into x = into y` | An equation gets the conversion on each side. |
| `R x y` | `R' (into x) (into y)` | A relation with a law becomes the relation of `B`. |
| `~ x = y` | `~ into x = into y` | An equation or a relation can be below one `~` or more. |
| `f x` | `g (into x)` | An operation with a law becomes the operation of `B`. The conversion moves to its arguments. |
| A constructor of `A` | Its value in `B` | The conversion is computed on a constructor. |
| `h x`, where `h` has no law | `into (h x)` | A term with no law keeps the conversion on it. |

---

## The conversions of the library

So far the library has these conversions only:

| From | Into | The conversion |
|:---|:---|:---|
| `Nat.Fast` | `Nat` | `Nat.Fast.convert.into.nat` |
| `Nat0.Fast` | `Nat0` | `Nat0.Fast.convert.into.nat0` |
| `Bin.Signed` | `Integer` | `Bin.Signed.convert.into.integer` |
| `Rational.Fast` | `Rational` | `Rational.Fast.convert.into.rational` |

With these, where `into` is the conversion of the type:

| Before | After | Rule |
|:---|:---|:---|
| `Nat0.Fast.LessThan m n` | `Nat0.LessThan (into m) (into n)` | A relation with a law. |
| `~ m = 0%nat0_fast` | `~ into m = 0%n0` | An equation below `~`. |
| `Nat0.Fast.add k m` | `Nat0.add (into k) (into m)` | An operation with a law. |
| `Bin.Signed.negate y` | `Integer.negate (into y)` | An operation with a law. |
| `10%nat0_fast` | `Nat0.Positive (Nat.append.bit false 1)` | A literal is made of constructors, so it is computed. `10%nat0_fast` is the number two in binary digits. |
| `f a`, with `f : Nat0.Fast.T -> Nat0.Fast.T` | `into (f a)` | A term with no law. |

Two of these lines in one state. Before:

```
  m, n, k : Nat0.Fast.T
  h : Nat0.Fast.LessThan m n
  ============================
  Nat0.Fast.LessThan (Nat0.Fast.add k m) (Nat0.Fast.add k n)
```

After `mutatis mutandis in &h |- *.`:

```
  m, n, k : Nat0.Fast.T
  h :
    Nat0.LessThan (Nat0.Fast.convert.into.nat0 m)
      (Nat0.Fast.convert.into.nat0 n)
  ============================
  Nat0.LessThan
    (Nat0.add (Nat0.Fast.convert.into.nat0 k) (Nat0.Fast.convert.into.nat0 m))
    (Nat0.add (Nat0.Fast.convert.into.nat0 k) (Nat0.Fast.convert.into.nat0 n))
```

---

## A type of your own

A type joins the tactic in four steps. The example is a type with two values and one operation. `flip` exchanges `Off` and `On`:

```
Inductive Switch : Type :=
  | Off : Switch
  | On  : Switch.

Definition flip (s : Switch) : Switch :=
  match s with
  | Off => On
  | On  => Off
  end.
```

### Step 1: the conversion

The conversion is a function from your type into a type that has the laws that you need. Here it is a function from `Switch` into `Bool`:

```
Definition into (s : Switch) : Bool :=
  match s with
  | Off => false
  | On  => true
  end.
```

### Step 2: the injectivity law

The injectivity law says that two values with the same conversion are the same value. The tactic uses it for an equation: to prove `s = t`, it is enough to prove `into s = into t`.

```
Theorem injectivity : forall {s : Switch} {t : Switch}, into s = into t -> s = t.
Proof.
  intros s t e.
  match &s with | | end; match &t with | | end; try [quod idem est | ex &e quodlibet].
Qed.
```

### Step 3: a law for each operation

`flip` is an operation of `Switch`. `Bool.negate` is an operation of `Bool`: it exchanges `false` and `true`. The two do the same thing, each in its own type. The table shows it for the two values of `Switch`:

| `s` | `flip s` | `into (flip s)` | `into s` | `Bool.negate (into s)` |
|:---|:---|:---|:---|:---|
| `Off` | `On` | `true` | `false` | `true` |
| `On` | `Off` | `false` | `true` | `false` |

The third column is "flip, then convert". The fifth column is "convert, then negate". They are equal in each row. The law states this equation:

```
Theorem flipping : forall (s : Switch), into (flip s) = Bool.negate (into s).
Proof.
  intros s.
  match &s with | | end; quod idem est.
Qed.
```

The tactic does not find that `Bool.negate` is the operation for `flip`. You find it, and you prove the law. The tactic reads the law: where it sees the left side, `into (flip ...)`, it writes the right side, `Bool.negate (into ...)`.

A law has one of two shapes:

| For | Shape | Example |
|:---|:---|:---|
| An operation | `into (f x) = g (into x)` | `into (flip s) = Bool.negate (into s)` |
| A relation | `R x y <-> R' (into x) (into y)` | `Nat.Fast.Law.conversion.order`: `LessThan a b <-> Nat.LessThan (convert.into.nat a) (convert.into.nat b)` |

### Step 4: the two lines that register

The tactic has two lists, `MUTATIS_MUTANDIS.conversions` and `MUTATIS_MUTANDIS.laws`. Each line below puts one new entry in front of a list. `known ()` is the list as it was before the line.

```
Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () => (constr:(@into), constr:(@injectivity)) :: known ().

Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () => constr:(@flipping) :: known ().
```

| Part | Meaning |
|:---|:---|
| `(constr:(@into), constr:(@injectivity))` | An entry of `conversions` is a pair: the conversion, and its injectivity law. |
| `constr:(@flipping)` | An entry of `laws` is one law. For several laws, write `constr:(@law1) :: constr:(@law2) :: known ()`. |
| `constr:(@...)` | The name of a definition or a theorem, with `@` before it. |

- The two lines stand after the theorems that they name. Each proof after them can use the tactic.
- With `#[global]` before `Ltac2 Set`, the lines hold in every file that loads this one. [`theories/Types/Number/Nat/Fast.v`](../../theories/Types/Number/Nat/Fast.v) does this for `Nat.Fast`, at the end of its `Module conversion`.
- The tactic tries a law only at a term that has the head of the law's left side. The left side of `flipping` is `into (flip s)`, and its head is `into`.

### The tactic at work

```
Example twice : forall (s : Switch), flip (flip s) = s.
Proof.
  intros s.
```

```
  s : Switch
  ============================
  flip (flip s) = s
```

After `mutatis mutandis in |- *.`:

```
  s : Switch
  ============================
  Bool.negate (Bool.negate (into s)) = into s
```

The new goal follows from the old goal in three steps, one for each use of a registered law:

| Step | The goal | By |
|:---|:---|:---|
| | `flip (flip s) = s` | |
| 1 | `into (flip (flip s)) = into s` | The injectivity law. |
| 2 | `Bool.negate (into (flip s)) = into s` | `flipping (flip s)` |
| 3 | `Bool.negate (Bool.negate (into s)) = into s` | `flipping s` |

`into s` stays, because `s` is a variable. A law of `Bool` proves the last goal: `ipso (Bool.Law.negation.involution (into &s)).`

What each step of the registration gives:

| Registered | `mutatis mutandis in` <code>&#124;- *.</code> on `flip (flip s) = s` |
|:---|:---|
| Nothing | Error: `mutatis mutandis: the goal has nothing to move` |
| The conversion only | `into (flip (flip s)) = into s`. The tactic has no law for `flip`, so the conversion stays on `flip (flip s)`. |
| The conversion and `flipping` | `Bool.negate (Bool.negate (into s)) = into s` |

The conversion is computed on a constructor. With `e : flip s = On` and the goal `s = Off`, `mutatis mutandis in &e |- *.` gives:

```
  s : Switch
  e : Bool.negate (into s) = true
  ============================
  into s = false
```

---

## The place

The place is always written. The examples start from this state:

```
  m, n : Nat0.Fast.T
  e : m = n
  ============================
  n = m
```

| Line | Result |
|:---|:---|
| <code>mutatis mutandis in &#124;- *.</code> | The goal is `Nat0.Fast.convert.into.nat0 n = Nat0.Fast.convert.into.nat0 m`. `e` does not change. |
| `mutatis mutandis in &e.` | `e : Nat0.Fast.convert.into.nat0 m = Nat0.Fast.convert.into.nat0 n`. The goal does not change. |
| <code>mutatis mutandis in &amp;e &#124;- *.</code> | `e` and the goal both change. |
| `mutatis mutandis in *.` | The same as the line before. |

Several hypotheses are separated by commas: `mutatis mutandis in &h1, &h2.`

`in *` moves every place that has something to move. It does not stop at a place that has nothing to move.

---

## Errors

In the state `m : Nat0.Fast.T`, `x : Nat0`, `e : x = x`, with the goal `m = m`, unless the cause gives another state.

| Line | Cause | Message |
|:---|:---|:---|
| `mutatis mutandis in &e.` | `e` is a statement about `Nat0`, and the tactic has no conversion from `Nat0` | `mutatis mutandis: e has nothing to move` |
| <code>mutatis mutandis in &amp;e &#124;- *.</code> | The goal has something to move, and `e` has nothing | `mutatis mutandis: e has nothing to move` |
| `mutatis mutandis in &z.` | `z` is not in the context | `mutatis mutandis: z is not in the context` |
| `mutatis mutandis in &m.` | `m` is a variable, not a statement | `mutatis mutandis: m is not a proposition` |
| `mutatis mutandis in &y.` | `y := Nat0.add x x : Nat0` is a local definition | `mutatis mutandis: y is a local definition, which mutatis mutandis does not move` |
| <code>mutatis mutandis in &#124;- *.</code> | The goal is `Nat0.Fast.convert.into.nat0 m = Nat0.Fast.convert.into.nat0 m`: it has moved already | `mutatis mutandis: the goal has nothing to move` |
| `mutatis mutandis in *.` | The goal is `x = x` | `mutatis mutandis: nothing moves, neither in the context nor in the goal` |
| <code>mutatis mutandis in &#124;- *.</code> | `m, n : Nat0.Fast.T`, and the goal is `n = m /\ m = n` | `mutatis mutandis: the goal has nothing to move` |
| <code>mutatis mutandis in &#124;- *.</code> | `m, n : Nat0.Fast.T`, and the goal is `m = n -> n = m` | `mutatis mutandis: the goal has nothing to move` |

---

## Limits

- `mutatis mutandis` moves an equation or a relation, also below `~`. It does not move a statement below `/\`, `->` or a quantifier. Take the statement apart first: on the goal `n = m /\ m = n`, `divide et impera; mutatis mutandis in |- *.` moves both goals.
- A literal of `Nat.Fast`, `Nat0.Fast` or `Bin.Signed` moves one binary digit at a step, into one `Nat.append.bit` for each digit. A literal of 64 digits takes 64 steps.
- A named constant does not move. `Time.nanoseconds.in'.day` stays below the conversion, as `Nat.Fast.convert.into.nat Time.nanoseconds.in'.day`.
- `mutatis` and `mutandis` are keywords. No variable, hypothesis or definition can have one of these names.

---

## Grammar

The header of [`theories/Core/Tactic/MUTATIS_MUTANDIS.v`](../../theories/Core/Tactic/MUTATIS_MUTANDIS.v).

---

*Last revision: 2026-12-08*
