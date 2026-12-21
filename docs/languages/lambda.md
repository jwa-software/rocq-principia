<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# The lambda calculus

`theories/Language/Lambda.v` holds `Lambda`, the terms of the lambda calculus without types, the substitution of terms for their variables, computation with its Church-Rosser theorem, and `Lambda.Simple`, the simple types with the laws that make them safe and the proof that a term with a type stops computing. `theories/Language/Binding.v` holds `Binding.De.Bruijn`, the part that is about variables alone. `From Principia Require Import Language.All` brings both.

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

## Notations

A term can be written between `\lambda<{` and `}>` with indices, as in the middle column above, with no space between `lambda` and `<{`. Each row is one form:

| Notation | Textbook | `Lambda` |
|:---|:---|:---|
| `n` | a variable | `Index n` |
| `f u` | `f u` | `Application f u` |
| `lambda . b` | `fun x . b` | `Abstraction b` |

- **An application groups to the left**: `2 1 0` is `(2 1) 0`.
- **The body of `lambda .` reaches as far right as it can**: `lambda . 0 0` is `lambda . (0 0)`, so an abstraction applied to a term stands in parentheses, `(lambda . 0) 1`.

The combinator `fun x . fun y . fun z . x z (y z)` with the notation and with the constructors. Rocq checks that the two are one value:

```
From Principia Require Import Language.All.

Example s_combinator
  : \lambda<{ lambda . lambda . lambda . 2 0 (1 0) }>
    = Lambda.Abstraction
        (Lambda.Abstraction
          (Lambda.Abstraction
            (Lambda.Application
              (Lambda.Application (Lambda.Index 2%n0) (Lambda.Index 0%n0))
              (Lambda.Application (Lambda.Index 1%n0) (Lambda.Index 0%n0)))))
  := Identity.reflexivity _.
```

Rocq also prints a term with the notation when the term holds no Rocq variable, as the result of `Compute` under [Computing](#computing) shows. The notations have these limits:

- **Indices only.** A Rocq variable `t : Lambda` cannot stand between the brackets, so a law about any term is written with the constructors.
- **A new keyword.** `lambda` is a keyword wherever `Lambda` is imported, so it cannot name a variable.

## Renaming and substitution

| Operation | What it does |
|:---|:---|
| `Lambda.rename r t` | Each free variable `n` of `t` becomes `r n`. |
| `Lambda.substitute s t` | Each free variable `n` of `t` is replaced by the term `s n`, all at once. |
| `Binding.De.Bruijn.extend a s` | `a` at `0`, and `s n` at `n \add 1`. |

Under a binder, both move their function one place: the bound variable `0` stays, and every term put in has its free variables raised by one, so a free variable is never captured.

```
From Principia Require Import Language.All.

Compute Lambda.rename (\increment)
  (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0))).
(* Lambda.Abstraction (Lambda.Application (Lambda.Index 0) (Lambda.Index 2)) *)

Compute Lambda.substitute (Binding.De.Bruijn.extend (Lambda.Index 7%n0) Lambda.Index)
  (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0))).
(* Lambda.Abstraction (Lambda.Application (Lambda.Index 0) (Lambda.Index 8)) *)
```

In the second line, the free variable `0` of the term is `Index 1` under its binder; it is replaced by `Index 7`, raised to `Index 8` under the binder, and the bound `Index 0` stays.

## The laws

The laws are stated for every renaming `r`, substitution `s` and term `t`, under `Lambda.Law.renaming` and `Lambda.Law.substitution`:

- **`extensionality`**: two renamings, or two substitutions, that agree at every index give the same term. A law between two of them is stated at every index, since no layer but `Axioms` has the extensionality of functions.
- **`identity`**: `rename (\identity) t = t` and `substitute Index t = t`.
- **`composition`**: two renamings, or two substitutions, done one after the other are one: `substitute s (substitute s' t) = substitute (substitute s \compose s') t`. `renaming.composition.substitution` and `substitution.composition.renaming` do the same for a renaming and a substitution.

## Computing

A term computes by contracting a redex, an abstraction applied to an argument: `(fun . b) u` becomes `b` with `u` put for its variable `0`. That result is `Lambda.instantiate u b`.

| Name | What it is |
|:---|:---|
| `Lambda.Step t u` | One contraction, anywhere in `t`: at the top, or inside a function, an argument or a body. |
| `Lambda.Proposition.Reduction t u` | Zero steps or more: `Closure.Reflexive (Closure.Transitive Step)`. |
| `Lambda.Parallel t u` | Any of the redexes `t` has contracted at once, each in its own place. |
| `Lambda.develop t` | Every redex of `t` contracted at once. |

```
From Principia Require Import Language.All.

Compute Lambda.develop \lambda<{ (lambda . 0) ((lambda . 0) 0) }>.
(* \lambda<{ 0 }> *)
```

The term is `(fun x . x) ((fun y . y) z)`, with `z` the free variable `0`. It has two redexes, and `develop` contracts both.

**The Church-Rosser theorem** is `Lambda.Law.reduction.confluence`: two reductions from one term can always be joined again.

```
Lambda.Law.reduction.confluence
  : \forall (t : Lambda) (u : Lambda) (v : Lambda),
      Reduction t u -> Reduction t v -> \forsome (w : Lambda), Reduction u w \Conjunction Reduction v w
```

So the order in which a term is computed never decides where it can still go. A step can copy a redex, as in `(fun x . x x) ((fun y . y) z)`, so two single steps do not always join in one more step each. The proof follows Takahashi: a parallel step `Parallel t u` can always be followed by one to `develop t` (`parallel.triangle`), so two parallel steps always join (`parallel.diamond`); and `Step` lies between `Parallel` and `Reduction` (`parallel.inclusion`, `reduction.parallel`).

## Types

A simple type is a base type or the type of a function. `Lambda.Simple.Base n` is the base type numbered `n`, and `Lambda.Simple.Arrow a b` is the type of a function from `a` to `b`. A type can be written between `\simple<{` and `}>`, each base type as its number, and `->` groups to the right as in the textbook. With `o` for the base type `0`:

| Textbook | Notation | `Lambda.Simple` |
|:---|:---|:---|
| `o` | `\simple<{ 0 }>` | `Base 0` |
| `o -> o` | `\simple<{ 0 -> 0 }>` | `Arrow (Base 0) (Base 0)` |
| `(o -> o) -> o -> o` | `\simple<{ (0 -> 0) -> 0 -> 0 }>` | `Arrow (Arrow (Base 0) (Base 0)) (Arrow (Base 0) (Base 0))` |

A term does not carry its type. `Lambda.Simple.Typing c t a` says that the term `t` has the type `a`. The context `c : Lambda.Simple.Context` gives the type of each free index, or `None` for an index without one. `Typing` has three rules:

| Rule | `Typing c t a` holds when |
|:---|:---|
| `Typing.Index` | `t` is `Index n` and `c n = Some a`. |
| `Typing.Application` | `t` is `Application f u`, `f` has the type `Arrow b a` and `u` has the type `b`. |
| `Typing.Abstraction` | `t` is `Abstraction u`, `a` is `Arrow a1 a2`, and `u` has the type `a2` in the context `Binding.De.Bruijn.extend (Some a1) c`, where its index `0` has the type `a1`. |

```
From Principia Require Import Language.All.

Example identity
  : Lambda.Simple.Typing (\fun (n : \Nat0) . None) \lambda<{ lambda . 0 }> \simple<{ 0 -> 0 }>
  := Lambda.Simple.Typing.Abstraction _ _ _ _
       (Lambda.Simple.Typing.Index _ 0%n0 _ (Identity.reflexivity _)).
```

`fun x . x` has the type `o -> o`. Its body `Index 0` has the type `o`, since the abstraction gives its index `0` the type `o`.

**Type safety** is two laws under `Lambda.Simple.Law.typing`:

- **`preservation.step`** and **`preservation.reduction`**: a step, or a reduction, keeps the type of a term. This is also called subject reduction.
- **`progress`**: a term with a type in the context `\fun n . None`, where no index has a type, is an abstraction or takes a step. A term with a type in that context is closed.

The proofs rest on `typing.substitution`: a substitution that puts a term of the right type for each index keeps the type of a term.

## Strong normalization

A term with a type always stops computing: every reduction from it ends, whatever redex each step contracts. `Lambda.Normalizing.Proposition.Strong t` says this of `t`, and `Lambda.Simple.Law.typing.normalization.strong` proves it for every term with a type:

```
Lambda.Simple.Law.typing.normalization.strong
  : \forall (c : Context) (t : Lambda) (a : Simple), Typing c t a -> Lambda.Normalizing.Proposition.Strong t
```

An induction on the typing alone does not prove it: the step from `(fun x . b) u` puts `u` into `b`, and the result can be larger than the term before. The proof follows Tait and proves a stronger statement, chosen by the type, `Lambda.Simple.Proposition.Reducible a t`:

| Type | `Reducible a t` holds when |
|:---|:---|
| `Base n` | `t` is strongly normalizing. |
| `Arrow a b` | `t` applied to any term reducible at `a` is reducible at `b`. |

The laws under `Lambda.Simple.Law.reducibility`:

- **`normalization`**: a reducible term is strongly normalizing.
- **`step`**: a step from a reducible term ends at a reducible term.
- **`neutrality`**: a term that is not an abstraction, `Lambda.Proposition.Neutral t`, is reducible when every step from it ends at a reducible term.

With them, every term with a type is reducible at its type, and so strongly normalizing.

## What it does not say

- **No type in a term.** `Lambda` holds every term, with a type or without one; a type is a statement about a term, `Lambda.Simple.Typing`.
- **Progress needs no types here.** Every closed term, with a type or without one, is an abstraction or takes a step, since the calculus has no constant that a term can stop on. `(fun x . x x) (fun x . x x)` takes a step, and has no type, since its part `fun x . x x` has none (`Lambda.Simple.Law.typing.self.application.untypability`). The type gives `progress` only that the term is closed.
- **No end for a term without a type.** `(fun x . x x) (fun x . x x)` steps to itself for ever; strong normalization holds only for a term with a type.
- **No evaluator.** Strong normalization says that every reduction ends; no function here computes the normal form, and no law bounds the number of steps.

---

*Last revision: 2026-12-21*
