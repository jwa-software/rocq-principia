<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Option

`Option A` is a value of `A`, or none: the answer of an operation that has no value for some of its inputs. It stands in `theories/Types/Former/Option.v`, and `From Principia Require Import Types.All` brings it.

- **The problem.** The character at a position of a string exists only when the position is inside the string. A function that answers for every position needs an answer for the others too. A default character would be a lie, and a proof that the position is inside would have to be carried by every caller.
- **The type.** `Some a` holds the value `a`, and `None` holds nothing. Both are written bare, without `Option.` in front.
- **What it does not say.** Why there is no value. An operation that fails for a reason answers with a [Result](result.md).

---

## Working with an option

```
From Principia Require Import Coding.All.

Compute Ascii.String.get "abc" 1%nat0_fast_decimal.       (* Some "b"%ac *)
Compute Ascii.String.get "abc" 3%nat0_fast_decimal.       (* None *)

Compute (\not) \map (Some true).                          (* Some false *)
Compute (\not) \map None.                                 (* None *)
Compute Option.unwrap.or false None.                      (* false *)
Compute Option.test.some (Some true).                     (* true *)
Compute Option.adjoin (\add) (Some 2%n0) (Some 3%n0).     (* Some 5%n0 *)
Compute Option.adjoin (\add) (Some 2%n0) None.            (* Some 2%n0 *)
```

- **`f \map o`** applies `f` to the value, and `None` stays `None`.
- **`o \bind f`** hands the value to `f`, which may answer `None` in turn, so a chain of `\bind` stops at the first `None`.
- **`Option.unwrap.or d o`** is the value, or `d` when there is none. `Option.unwrap o h` needs no `d`: it takes a proof `h` of `\neg (o = None)`.

The other operations, `Option.test.some`, `Option.adjoin`, etc., stand in the same file.

---

## The classes it is an instance of

- **`Functor`, `Applicative` and `Monad`.** `Option.map`, `Option.ap` and `Option.bind` are their operations and `Some` their `\pure`, by the instances `Option.Option_functor`, `Option.Option_applicative` and `Option.Option_monad`; outside `Option.v` they are written `f \map o`, `fs \ap o` and `o \bind f`.
- **`Comparable`.** Where the values have a `Comparable` instance, so have the options: `Some true == None` is `false`.
- **`Monoid`.** `Option.adjoin op` makes a monoid of any semigroup `op`, with `None` as its identity. See [Algebra](algebra.md#monoid).

---

## The laws

The laws of each operation stand in `theories/Types/Former/Option.v`, in the module `Law`, under the noun of the operation: those of `map` under `Option.Law.mapping`, those of `bind` under `Option.Law.binding`. `Search _ inside Option.Law.` lists them.

---

*Last revision: 2026-12-15*
