<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# The lambda calculus

`theories/Language/Lambda.v` holds `Lambda`, the terms of the lambda calculus without types, and the substitution of terms for their variables. `theories/Language/Binding.v` holds `Binding.De.Bruijn`, the part that is about variables alone. `From Principia Require Import Language.All` brings both.

Back to [Language](../language.md).

---

## The problem

A term of the lambda calculus is a variable, an application `f u`, or an abstraction `fun x . t`. Computing replaces a variable by a term: `(fun x . fun y . x) u` becomes `fun y . u`. With names, this goes wrong when `u` is itself the variable `y`: `fun y . y` is a different function, since the `y` that came in is now bound by the `fun y`. A proof with names has to rename the inner `y` first, and every law about substitution has to say that no name clashes.

## Variables as numbers

`Lambda` names no variable. `Index n` is the variable bound `n` binders out, `0` for the nearest:

| With names | With indices | `Lambda` |
|:---|:---|:---|
| `fun x . x` | `lambda . 0` | `Abstraction (Index 0)` |
| `fun y . y` | `lambda . 0` | `Abstraction (Index 0)` |
| `fun x . fun y . x` | `lambda . lambda . 1` | `Abstraction (Abstraction (Index 1))` |
| `fun x . fun y . x y` | `lambda . lambda . 1 0` | `Abstraction (Abstraction (Application (Index 1) (Index 0)))` |

- Two terms that differ only in the names of their bound variables are the same value, so no law has to rename.
- An index larger than the number of binders around it is a free variable: in `Abstraction (Index 3)`, the `3` stands for the free variable `2`.

## Renaming and substitution

| Operation | What it does |
|:---|:---|
| `Lambda.rename r t` | Each free variable `n` of `t` becomes `r n`. |
| `Lambda.substitute s t` | Each free variable `n` of `t` is replaced by the term `s n`, all at once. |
| `Binding.De.Bruijn.extend a s` | `a` at `0`, and `s n` at `n + 1`. |

Under a binder, both move their function one place: the bound variable `0` stays, and every term put in has its free variables raised by one, so a free variable is never captured.

```
From Principia Require Import Language.All.

Compute Lambda.rename Nat0.increment
  (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0))).
(* Lambda.Abstraction (Lambda.Application (Lambda.Index 0) (Lambda.Index 2)) *)

Compute Lambda.substitute (Binding.De.Bruijn.extend (Lambda.Index 7%n0) Lambda.Index)
  (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0))).
(* Lambda.Abstraction (Lambda.Application (Lambda.Index 0) (Lambda.Index 8)) *)
```

In the second line, the free variable `0` of the term is `Index 1` under its binder; it is replaced by `Index 7`, raised to `Index 8` under the binder, and the bound `Index 0` stays.

## The laws

The laws are stated for every renaming `r`, substitution `s` and term `t`, under `Lambda.renaming` and `Lambda.substitution`:

- **`extensionality`**: two renamings, or two substitutions, that agree at every index give the same term. A law between two of them is stated at every index, since no layer but `Axioms` has the extensionality of functions.
- **`identity`**: `rename (fun n . n) t = t` and `substitute Index t = t`.
- **`composition`**: two renamings, or two substitutions, done one after the other are one: `substitute s (substitute s' t) = substitute (fun n . substitute s (s' n)) t`. `renaming.composition.substitution` and `substitution.composition.renaming` do the same for a renaming and a substitution.

## What it does not say

- **No computation.** Nothing here reduces a term: `(fun x . x) u` and `u` are two different values of `Lambda`.
- **No types.** Every term is accepted, including one that applies a variable to itself.

---

*Last revision: 2026-12-07*
