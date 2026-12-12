<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Result

`Result E A` is the outcome of a computation that may fail: a value of `A`, or an error of `E` that says why there is none. It stands in `theories/Types/Former/Result.v`, and `From Principia Require Import Types.All` brings it.

- **The problem.** An [Option](option.md) says that there is no value, and not why. A reader that refuses a text has to say where it stopped and for what reason, so that the caller can report it or decide what to do.
- **The type.** `Ok a` holds the value `a`, and `Error e` holds the error `e`. Both are written bare, without `Result.` in front. The type of the error comes first, so that `Result E` takes the type of the value as `Option` does and is a `Functor`, an `Applicative` and a `Monad`; it extracts to OCaml's own `result`, whose parameters come the other way round.
- **A type of its own.** `E \Coproduct A` holds the same values, but `Ok` and `Error` say which side is the answer, and `\map` acts on the value alone.
- **What it does not say.** More than one error. A chain of `\bind` stops at its first error and reports that one only.

---

## Working with a result

```
From Principia Require Import Types.All.

Definition good : Result \Nat0 \Bool := Ok true.
Definition bad : Result \Nat0 \Bool := Error 3%n0.

Compute (\not) \map good.                            (* Ok false *)
Compute (\not) \map bad.                             (* Error 3%n0 *)
Compute Result.map.error ((\add) 1%n0) bad.         (* Error 4%n0 *)
Compute Result.unwrap.or false bad.                 (* false *)
Compute Result.test.ok good.                        (* true *)
Compute Result.convert.into.option bad.             (* None *)
Compute Result.convert.from.option 3%n0 (Some true).  (* Ok true *)
```

- **`f \map r`** applies `f` to the value, and an error stays as it is. `Result.map.error g r` does the same to the error.
- **`r \bind f`** hands the value to `f`, which may fail in turn, so a chain of `\bind` stops at its first error.
- **`Result.unwrap.or d r`** is the value, or `d` when there is an error.

The other operations, `Result.test.ok`, `Result.equal_to`, etc., stand in the same file.

---

## To and from an option

- **`Result.convert.into.option r`** is `Some` of the value, or `None` for an error, which is dropped.
- **`Result.convert.from.option e o`** is `Ok` of the value that `o` holds, or `Error e` when it holds none.
- **The two do not undo each other both ways.** An option turned into a result and back is itself. A result turned into an option and back has lost its error: it comes back with `e` in its place.

---

## The classes it is an instance of

- **`Functor`, `Applicative` and `Monad`**, for every type `E` of errors. `Result.map`, `Result.ap` and `Result.bind` are their operations and `Ok` their `\pure`, by the instances `Result_functor`, `Result_applicative` and `Result_monad`; outside `Result.v` they are written `f \map r`, `fs \ap r` and `r \bind f`; `fs \ap r` gives the error of `fs` first, then the one of `r`.
- **`Comparable`.** Where the values and the errors each have a `Comparable` instance, so have the results.

---

## The laws

The laws of each operation stand in `theories/Types/Former/Result.v`, in the module `Law`, under the noun of the operation: those of `map` under `Result.Law.mapping`, those of `bind` under `Result.Law.binding`. `Search _ inside Result.Law.` lists them.

---

*Last revision: 2026-12-12*
