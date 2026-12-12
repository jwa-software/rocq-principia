<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Type formers

A type former builds a type from other types: a pair of two, a choice between two, a value that may be absent. `theories/Types/Former/` holds them, one file each, and `From Principia Require Import Types.All` brings them.

- **Each type lives in a module of its name**, with its constructors behind it: `Product.introduction`, `Coproduct.introduction_left`.
- **The laws of a type stand in its file**, in its module `Law`, under the noun of each operation: those of `Product.swap` under `Product.Law.swapping`. `Search _ inside Product.Law.` lists them.
- **`Option` and `Result` have a guide of their own**, linked at the end of this page.

```
From Principia Require Import Types.All.

Compute Product.first (2%n0 \product true).                (* 2%n0 *)
Compute Product.swap (2%n0 \product true).                 (* true \product 2%n0 *)

Definition left : Bool \Coproduct Nat0 := true \coproduct _.
Compute Coproduct.copair (\not) (fun (n : Nat0) . true) left.   (* false *)

Compute Assert.guard true (fun (_ : Assert true) . 3%n0).  (* Some 3%n0 *)
Compute Assert.guard false (fun (_ : Assert false) . 3%n0).  (* None *)

Definition constant : Bool -> Bool := fun (_ : Bool) . true.
Compute Assignment.McCarthy.store constant [true := false] true.   (* false *)
Compute Assignment.McCarthy.store constant [true := false] false.  (* true *)
```

---

## Product

- **The problem.** A function gives one answer, and some answers have two parts: a quotient with its remainder, a key with its value. The two parts need one type.
- **The type.** `Product A B`, written `A \Product B`, has one constructor, `Product.introduction a b`, written `a \product b`.
- **The operations.** `Product.first` and `Product.second` give the two parts, also written `\pi_1` and `\pi_2`, and `Product.swap` exchanges them. `Product.map f g` applies `f` to the first part and `g` to the second, which makes `Product` a `Bifunctor` (`Bifunctor.map f g`). `Product.curry`, `Product.map.first`, etc., stand in the same file.
- **What it does not say.** Which part is the answer. A pair of a value and its key says so by a type of its own, as `Assignment` does below.

---

## Coproduct

- **The problem.** Some values are one of two kinds: a number or a text, a result or the reason there is none. One type has to hold either, and say which it holds.
- **The type.** `Coproduct A B`, written `A \Coproduct B`, has two constructors: `Coproduct.introduction_left a`, written `a \coproduct _`, and `Coproduct.introduction_right b`, written `_ \coproduct b`. The `_` stands for the side that holds nothing, and `_ \coproduct _` reads as the right one.
- **The operations.** `Coproduct.copair f g c` answers with `f` on a left value and with `g` on a right one, which is how a value of either kind is used. `Coproduct.map f g` applies `f` to a left value and `g` to a right one, which makes `Coproduct` a `Bifunctor` (`Bifunctor.map f g`). `Coproduct.swap`, `Coproduct.map.left`, etc., stand in the same file.
- **What it does not say.** What the two sides mean. Where one side is the answer and the other an error, the type is [Result](result.md).

---

## Sigma

- **The problem.** An answer sometimes comes with a proof about itself: a text read from a longer one, with the evidence that it is a part of it. The type of the proof depends on the answer, which a `Product` cannot express.
- **The type.** `\Sigma (a : A), B a` is the dependent sum, where `B a` is a type for each value `a` of `A`. `Sigma.introduction a b` holds a witness `a : A` and the evidence `b : B a`.
- **The operations.** `Sigma.witness` and `Sigma.evidence` give the two parts.

---

## Assert

- **The problem.** A test answers a `Bool`, and a law is a proposition. A statement about a test needs the proposition "this test answers `true`".
- **The definition.** `Assert b` is that proposition: it is `Verum` for `true` and `Falsum` for `false`, by computation. A proof of `Assert true` is `I`, and there is no proof of `Assert false`.
- **A guard.** `Assert.guard b f` runs `f` with a proof of `Assert b` where `b` is `true`, and answers `None` where it is `false`. A value that exists only under a condition is built so.

---

## Assignment

- **The problem.** A program changes one entry of a table and leaves the others as they were. A proof about it needs the key and the new value as one thing, and the two operations of McCarthy's theory of arrays: read at a key, and write at a key.
- **The type.** `Assignment K V` is a key of `K` given a value of `V`. `Assignment.introduction k v` is written `[k := v]`, the brackets of substitution in the lambda calculus. `Assignment.key` and `Assignment.value` give the two parts.
- **Why brackets.** A bare `k := v` cannot be a notation: Rocq would read the `:=` of every definition as one. Inside the brackets `:=` means the assignment and nothing else. The notation lives under the key `%assignment`, and an argument that takes an assignment needs no key.
- **`select` and `store`.** They stand under `Assignment.McCarthy`, after the theory they come from, and act on a function:
  - `Assignment.McCarthy.select f k` is `f k`, the value of `f` at `k`.
  - `Assignment.McCarthy.store f [k := v]` is `f` with `v` at `k` and every other key left as it was. Whether a key is `k` is decided by the `Comparable` instance of the keys.
- **What it does not say.** That two functions are equal. Two functions that agree at every key are not thereby equal in Rocq, so the laws of `store` compare the two sides at a key.

---

## Extended

- **The problem.** An interval may run without end on one side, as the dates from today on do. Its end on that side has to be a value below or above every value of the type.
- **The type.** `Extended A` holds each value `a` of `A` as `Finite a`, and two more values: `\ninf` below every other value and `\pinf` above every other value. `Finite` is written bare, as `Some` is. `\ninf` and `\pinf` are written so in every scope, patterns included.
- **The order.** `Extended.precedes` puts `\ninf` first and `\pinf` last, and orders two finite values as the type does. Where the type is `Ordered`, the instance `Extended_ordered` makes `Extended A` `Ordered` too, so every law of `Ordered` holds for it. `Finite` keeps the order of the type and adds no other (`Extended.Law.order.embedding`).
- **The structures of the two ends.** `\pinf` is the identity of `min` and `\ninf` the identity of `max`, so each is a commutative monoid. Under the order, `\ninf` is the bottom and `\pinf` the top of the lattice of `min` and `max`, a bounded lattice. `Search _ inside Extended.Law.` lists the laws.
- **Without an order.** `Extended.map f` applies `f` to a finite value and leaves the infinities, which makes `Extended` a `Functor`, written `f \map e` outside `Extended.v`. Extended values can be told apart where the values of the type can (`Comparable`).
- **What it does not say.** Arithmetic. `Extended` adds the two infinities to the order of a type, and `\ninf + \pinf` has no value.

```
From Principia Require Import Types.All.

Compute \ninf <=> Finite 0%n0.                  (* Comparison.Less *)
Compute Finite 3%n0 <=> \pinf.                  (* Comparison.Less *)
Compute Finite 5%n0 <=> Finite 2%n0.            (* Comparison.Greater *)

Definition depth : Extended Nat0 -> Nat0 :=
  fun (e : Extended Nat0) . match e with | \ninf => 0%n0 | Finite n => n | \pinf => 100%n0 end.
Compute depth \pinf.                                               (* 100%n0 *)
```

---

## Option and Result

Two formers have a guide of their own:

- **[Option](option.md)**: a value or none, the answer of an operation that has no value for some of its inputs.
- **[Result](result.md)**: a value or an error, the outcome of a computation that says why it failed.

---

*Last revision: 2026-12-11*
