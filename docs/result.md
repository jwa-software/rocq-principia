<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Result

`Result A E` is the outcome of a computation that may fail: a value of `A`, or an error of `E` that says why there is none. It stands in `theories/Types/Former/Result.v`, and `From Principia Require Import Types.All` brings it.

- **The problem.** An [Option](option.md) says that there is no value, and not why. A reader that refuses a text has to say where it stopped and for what reason, so that the caller can report it or decide what to do.
- **The type.** `Result.Ok a` holds the value `a`, and `Result.Error e` holds the error `e`. The type of the value comes first, as in OCaml's `('a, 'e) result`, so that the type extracts to OCaml's own.
- **A type of its own.** `Coproduct E A` holds the same values, but `Ok` and `Error` say which side is the answer, and `map` acts on the value alone.
- **What it does not say.** More than one error. A chain of `bind` stops at its first error and reports that one only.

---

## Working with a result

```
From Principia Require Import Types.All.

Definition good : Result Bool Nat0 := Result.Ok true.
Definition bad : Result Bool Nat0 := Result.Error 3%n0.

Compute Result.map Bool.negate good.                (* Result.Ok false *)
Compute Result.map Bool.negate bad.                 (* Result.Error 3%n0 *)
Compute Result.map.error (Nat0.add 1%n0) bad.       (* Result.Error 4%n0 *)
Compute Result.unwrap.or false bad.                 (* false *)
Compute Result.test.ok good.                        (* true *)
Compute Result.convert.into.option bad.             (* None *)
Compute Result.convert.from.option 3%n0 (Some true).  (* Result.Ok true *)
```

- **`Result.map f r`** applies `f` to the value, and an error stays as it is. `Result.map.error g r` does the same to the error.
- **`Result.bind r f`** hands the value to `f`, which may fail in turn, so a chain of `bind` stops at its first error.
- **`Result.unwrap.or d r`** is the value, or `d` when there is an error.

The other operations, `Result.test.ok`, `Result.equal_to`, etc., stand in the same file.

---

## To and from an option

- **`Result.convert.into.option r`** is `Some` of the value, or `None` for an error, which is dropped.
- **`Result.convert.from.option e o`** is `Ok` of the value that `o` holds, or `Error e` when it holds none.
- **The two do not undo each other both ways.** An option turned into a result and back is itself. A result turned into an option and back has lost its error: it comes back with `e` in its place.

---

## The classes it is an instance of

- **`Functor` and `Monad`**, for every type `E` of errors. `Result.map` and `Result.bind` are their operations, by the instances `Result_functor` and `Result_monad`.
- **`Comparable`.** Where the values and the errors each have a `Comparable` instance, so have the results.

---

## The laws

The laws of each operation stand in `theories/Types/Former/Result.v`, in the module `Law`, under the noun of the operation: those of `map` under `Result.Law.mapping`, those of `bind` under `Result.Law.binding`. `Search _ inside Result.Law.` lists them.

---

*Last revision: 2026-12-08*
