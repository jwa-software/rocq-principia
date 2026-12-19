<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `apply β-reduction`, `apply δ-reduction`, `apply ι-reduction`, `apply ζ-reduction`, `apply η-expansion`

**Read this page with the Greek letters concealed.** The code types each rule as a backslash word -- `\beta`, `\delta`, `\iota`, `\zeta`, `\eta` -- so that a file stays plain ASCII, and an editor that conceals text draws them as β, δ, ι, ζ and η (see [Reading the words as symbols](../notation.md#reading-the-words-as-symbols)). This page writes the concealed form: where it shows `apply β-reduction to |- *.`, the file holds `apply \beta-reduction to |- *.`.

Rocq has five rules that turn a term into an equal one, each named by a Greek letter: four reductions, β, δ, ι and ζ, which bring a term closer to its value, and one expansion, η, which writes it otherwise. Each of these five tactics applies one rule and nothing else, so that a proof shows which rule each step takes. `simpl` and `unfold` apply several rules at once and stay for the places where that is wanted: `unfold` is δ followed by β, ι and ζ, and `simpl` computes and writes the names of the functions back.

In Rocq: `cbv beta`, `cbv delta [f]`, `cbv iota`, `cbv zeta`; Rocq has no tactic for η, which `change` writes by hand.

Back to [The tactic language](../tactic.md).

---

## The five rules

| Rule | What it does | Before | After |
|:---|:---|:---|:---|
| **β** | A `fun` applied to an argument: the argument is put into the body, and the `fun` is gone. **Repeated to the end**: no `fun` applied to an argument is left. | `(fun x : Nat0 . x + 1) 2` | `2 + 1` |
| **δ** | A name is replaced by its definition. | `double 3` | `(fun n : Nat0 . n + n) 3` |
| **ι** | A `match` whose object is a constructor written out becomes the branch of that constructor. A `fix` or a `cofix` applied to a constructor is **unfolded one layer**. | <code>match true with &#124; true =&gt; 1 &#124; false =&gt; 0 end</code> | `1` |
| **ζ** | The value of a `let` is put into the term after it, and the `let` is gone. | `let y := 2 in y + y` | `2 + 2` |
| **η** | A function `f` is written as `fun x . f x`. Both are the same function; this is an expansion, not a computation. | `f` | `fun x : A . f x` |

None of them computes further than its rule: `2 + 1` stays `2 + 1`, which `simpl` would make `3`.

---

## The place

```
<places>      ::=  |- *  |  <hypotheses>  |  <hypotheses> |- *  |  *
<hypotheses>  ::=  h, h2, ...
```

After `to`, write the names of the hypotheses, `|- *` for the goal or `*` for all of them. A hypothesis takes `&` only if a global of the same name is in scope. With

```
  m, k : Nat0
  h : (fun x : Nat0 . x + 1) m = k
  j : (fun x : Nat0 . x * 2) k = m
  ============================
  (fun y : Nat0 . y + y) m = k
```

| Line | Result |
|:---|:---|
| `apply β-reduction to h.` | `h : m + 1 = k`. `j` and the goal do not change. |
| `apply β-reduction to h, j.` | `h : m + 1 = k` and `j : k * 2 = m`. The goal does not change. |
| <code>apply β-reduction to &#124;- *.</code> | The goal is `m + m = k`. `h` and `j` do not change. |
| <code>apply β-reduction to h &#124;- *.</code> | `h : m + 1 = k`, and the goal is `m + m = k`. `j` does not change. |
| `apply β-reduction to *.` | `h`, `j` and the goal all change. |

---

## `apply β-reduction`

```
apply β-reduction to <places>.
apply β-reduction? to <places>.
```

**β-reduction goes to the end, not one step**: every `fun` applied to an argument in the places named is reduced, the ones the reduction itself makes included, until none is left.

```
  ============================
  (fun f : Nat0 -> Nat0 . f 3) (fun x : Nat0 . x + 1) = 4
```

After `apply β-reduction to |- *.`, the first reduction gives `(fun x : Nat0 . x + 1) 3`, which is reduced too:

```
  ============================
  3 + 1 = 4
```

---

## `apply δ-reduction`

```
apply δ-reduction <definitions> to <places>.
apply δ-reduction <definition> to <place> at <n>, <place> at <n>, ...
apply δ-reduction? <definitions> to <places>.

<definitions>  ::=  <definition>, <definition>, ...
<definition>   ::=  a name (double)  |  a local definition (&x)  |  a notation head ((\neg _))
<place> at <n> ::=  h at <n>  |  |- * at <n>, the at <n> left out where every occurrence is meant
```

The definitions named after the rule are replaced by their bodies in the places named, and nothing else changes. With `Definition double := fun (n : Nat0) . n + n`:

```
  ============================
  double 3 = 6
```

After `apply δ-reduction double to |- *.`:

```
  ============================
  (fun n : Nat0 . n + n) 3 = 6
```

`unfold double in |- *` would give `3 + 3 = 6`, since it applies β too. Here `apply β-reduction to |- *.` takes that step.

- **Several definitions**: `apply δ-reduction double, triple to h.` replaces both.
- **One occurrence**: an occurrence, counted from one, follows its place: `apply δ-reduction double to h at 2.` replaces only the second `double` in `h`, and `apply δ-reduction double to h1 at 3, h2 at 1, h3 |- * at 2.` the third in `h1`, the first in `h2`, every one in `h3` and the second in the goal. An occurrence can follow a place only when one definition is named, since with several, "the third" names none.
- **A notation**: the head of a notation is written with holes, `apply δ-reduction (\neg _) to |- *.`, as with `unfold`.
- **A local definition**: a definition of the context, such as the one `let x := e in |- *.` makes, is named by `&x`: `apply δ-reduction &x to |- *.` writes `e` back for `x`.

---

## `apply ι-reduction`

```
apply ι-reduction to <places>.
apply ι-reduction? to <places>.
```

Every `match` in the places named whose object is a constructor written out becomes the branch of that constructor, its fields put in:

```
  h : match Some 5 with | Some x => x + 1 | None => 0 end = n
```

After `apply ι-reduction to h.`:

```
  h : 5 + 1 = n
```

A `match` whose object is a variable stays: which branch to take is not known. A `fix` applied to a constructor is **unfolded one layer**, into a `fun` applied to the constructor, which is β's to reduce; so a recursive function is computed by ι and β in turn:

```
  ============================
  length (1 :: 2 :: []) = 2
```

| Line | Goal after it |
|:---|:---|
| <code>apply δ-reduction length to &#124;- *.</code> | `(fix length (l : List Nat0) : Nat0 := match l with ... end) (1 :: 2 :: []) = 2` |
| <code>apply ι-reduction to &#124;- *.</code> | `(fun l : List Nat0 . match l with ... end) (1 :: 2 :: []) = 2` |
| <code>apply β-reduction to &#124;- *.</code> | `match 1 :: 2 :: [] with ... end = 2` |
| <code>apply ι-reduction to &#124;- *.</code> | `\increment ((fix length ...) (2 :: [])) = 2` |

and so on, until the goal is `\increment \increment 0 = 2`. The names do not come back: the goal shows the `fix`, not `length`. `simpl` writes them back, and is the tactic for a goal that a law about `length` rewrites next.

---

## `apply ζ-reduction`

```
apply ζ-reduction to <places>.
apply ζ-reduction? to <places>.
```

Every `let` written in a term of the places named is replaced by the term after it, its value put in for its name:

```
  ============================
  (let y := 2 in y + y) = 4
```

After `apply ζ-reduction to |- *.`:

```
  ============================
  2 + 2 = 4
```

A `let` appears in a goal when δ unfolds a definition whose body has one; `unfold` and `simpl` remove it at once, so it is seen only after `apply δ-reduction`. A local definition of the context (`x := e`) is not a `let` in a term: δ writes its value back.

---

## `apply η-expansion`

```
apply η-expansion <function> to <places>.
apply η-expansion <function> to <place> at <n>, <place> at <n>, ...
apply η-expansion? <function> to <places>.
```

The function named is written as a `fun` around it, in the places named:

```
  ============================
  map f l = map g l
```

After `apply η-expansion f to |- *.`:

```
  ============================
  map (fun x : A . f x) l = map g l
```

It serves where a law is stated with a `fun` and the goal holds the bare function, so that the goal takes the form the law rewrites. The function is named, and an occurrence may follow its place, as with `apply δ-reduction`: `apply η-expansion f to h at 2.`

---

## The `?` forms

`apply β-reduction? to ...`, `apply δ-reduction? ... to ...`, `apply ι-reduction? to ...`, `apply ζ-reduction? to ...` and `apply η-expansion? ... to ...` act where they can and pass the places where there is nothing to do, without an error, as `try?` and `conj?` do. They serve after `;`, where some branches have something to reduce and others do not.

---

## Errors

Each tactic fails when a place named has nothing for its rule, so that a line never stands where it changes nothing; `to *` fails only when no place has anything. A message names its rule in letters, since Rocq prints it as it stands in the file.

| Line | Cause | Message |
|:---|:---|:---|
| `apply β-reduction to h.` | `h` holds no `fun` applied to an argument | `beta-reduction: no beta-redex occurs in h` |
| `apply δ-reduction double to h.` | `h` does not contain `double` | `delta-reduction: double does not occur in h` |
| `apply δ-reduction double, triple to h at 2.` | an occurrence with two definitions | `delta-reduction: an occurrence needs one definition` |
| `apply ι-reduction to h.` | no `match` or `fix` in `h` has a constructor as its object | `iota-reduction: no iota-redex occurs in h` |
| `apply ζ-reduction to h.` | `h` holds no `let` | `zeta-reduction: no let occurs in h` |
| `apply η-expansion f to h.` | `h` does not contain `f` | `eta-expansion: f does not occur in h` |
| <code>apply η-expansion n to &#124;- *.</code> | `n` is no function | `eta-expansion: n is no function` |

---

*Last revision: 2026-12-19*
