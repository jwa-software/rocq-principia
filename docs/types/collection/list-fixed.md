<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# List.Fixed

A `List.Fixed` is a list whose length is part of its type. `theories/Types/Collection/List/Fixed.v` holds it, and `From Principia Require Import Types.Collection.All` brings it.

**This page writes the words of the code drawn as symbols**, as an editor shows them ([Reading the words as symbols](../../notation.md#reading-the-words-as-symbols)): where it shows `ℒⁿ[A]`, the file holds `\List.Fixed[n, A]`, and `ℒ³[ℕ₀]` is `\List.Fixed[3, \Nat0]`.

Back to [Lists](list.md), which sets the lists side by side.

- **The problem.** The coordinates of a point in three dimensions, a row of a table of fixed width: a list whose length is part of its type, so that a function on it never meets a list of another length.
- **What it does not say.** That the list holds an element: `ℒ⁰[A]` is the empty one, and `List.Plus` is the list that is never empty. Nor can the length change: there is no `++`, no `filter`, nothing that adds or takes an element. `x ▷ ℒ[A]` gives the elements as a `List`, which has those operations, and `l ▷ Option ℒⁿ[A]` brings a list back where it has `n` elements.
- **`Array`** is its name in `theories/Coding/Structure/Array.v`, which names `List.Fixed.repeat` `Array.make` and adds `Array.set i b x`.

## Inductive

A list of length `n` is empty where `n` is `0`, and where `n` is positive it is one element in front of a list of one element fewer:

```
ℒⁿ[A]  =  ( )                 List.Fixed.Nil, where n is 0
       |  a before x          List.Fixed.Cons, where n is positive, with a : A and x of length n - 1
```

Each constructor carries the proof that `n` fits it, `Nat0.Proposition.Zero n` or `Nat0.Proposition.Positive n`, so a list of another length cannot be built: `(5, 6)%list_fixed` is refused as an `ℒ³[ℕ₀]`. The list `(5, 6, 7)` of `ℒ³[ℕ₀]` is three `List.Fixed.Cons` around the empty list, each of a length one less:

```
 Cons                    of length 3
 ├── 5
 └── Cons                of length 2
     ├── 6
     └── Cons            of length 1
         ├── 7
         └── Nil         of length 0
```

A value is written as a tuple under the key `%list_fixed`: `(5, 6, 7)`, one element with a comma after it, `(5, )`, and none, `( )`; the type fixes the length. Rocq prints a value by its constructors, `List.Fixed.Cons \verum 5 (...)`, and its type by the name `Array 3 Nat0`.

A proof by `match x with | m B e | m B c a (x' by IH) end by List.Fixed.induction` goes through a list of any length: it answers for the empty list of a length `m`, with `e` the proof that `m` is zero, and for `a` in front of `x'`, with `c` the proof that `m` is positive and `IH`, what holds of `x'`. A plain `match` takes apart a list of a given length without solving for it.

## Operations

Each operation walks the list from its head, once or twice, handing on what is left to do, so none deepens the stack of an extracted program. The length `n` is a unary number (`Nat0`), which the type computes with; an index and a count are binary numbers (`Nat0.Fast`). An editor draws both `ℕ₀`, so each row says which one it takes.

The table of each group names the operation, the notation that writes it and the symbol an editor draws for that notation, with `N/A` where there is none: an operation without a notation, a notation that is drawn as it is written, or a notation that stands for no operation of its own. A notation of the scope is written with its key, `( ... )%list_fixed` for a tuple; a notation written without a key reads everywhere. An operation named after a class (`Ordered.compare`, `Sized.cardinality`) is one a list of a fixed length has by its instance of that class.

**Building.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| N/A | `\List.Fixed[n, A]` | `ℒⁿ[A]` | `∀ (n : ℕ₀) (A : 𝒰), 𝒰` | the type of the lists of exactly `n` elements of `A`, `n` a `Nat0` |
| N/A | `( )%list_fixed` | N/A | `∀ (A : 𝒰), ℒ⁰[A]` | the empty list, the constructor `List.Fixed.Nil` |
| N/A | `(a, )%list_fixed` | N/A | `∀ (A : 𝒰) (a : A), ℒ¹[A]` | the list of `a` alone |
| N/A | `(a1, a2, ..., an)%list_fixed` | N/A | `∀ (A : 𝒰) (a1 : A) (a2 : A) ... (an : A), ℒⁿ[A]` | the list of those `n` elements, a `List.Fixed.Cons` for each |
| `Emptiable.empty` | `\empty` | `ε` | `∀ (A : 𝒰), ℒ⁰[A]` | the empty list, at the length `0` only (`Emptiable`) |
| `List.Fixed.repeat` | `\pure a` | `η a` | `∀ (n : ℕ₀) (A : 𝒰) (a : A), ℒⁿ[A]` | `n` copies of `a`, `n` a `Nat0`: `(7, 7, 7)` for `n = 3` and `a = 7`; `η a` is `List.Fixed.repeat n a` at the length the type gives (`Applicative`) |
| `List.Fixed.repeat.nat` | N/A | N/A | `∀ (A : 𝒰) (k : ℕ) (a : A), List.Fixed (k ▷ ℕ₀) A` | `k` copies of `a`, `k` a unary number that has no zero (`Nat`) |

**Changing the elements.** Each keeps the length.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.map` | `f \map x` | `f ⊙ x` | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (f : A -> B) (x : ℒⁿ[A]), ℒⁿ[B]` | `f` applied to every element of `x`: `(4, 2, 3)` for `f` adding one and `x = (3, 1, 2)` |
| `List.Fixed.ap` | `fs \ap x` | `fs ⊛ x` | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (fs : ℒⁿ[A -> B]) (x : ℒⁿ[A]), ℒⁿ[B]` | the function at each place of `fs` applied to the element at the same place of `x`: `(4, 2, 2)` for `fs` adding one, then doubling, then leaving as it is, and `x = (3, 1, 2)` |

**Places.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.get` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (i : ℕ₀) (x : ℒⁿ[A]), Option A` | the element `i` places from the front of `x`, the first at `0`, `i` a `Nat0.Fast`: `Some 6` for `i = 1` and `x = (5, 6, 7)`; `None` past the end |

**Counting.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `Sized.cardinality` | `\cardinality x` | `ξ x` | `∀ (n : ℕ₀) (A : 𝒰) (x : ℒⁿ[A]), ℕ₀` | `n` itself, as a `Nat0.Fast`; it reads the type and not the list (`Sized`) |

**Order.** Two lists of one length are ordered as the lists of their elements are.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.precedes` | `x1 \precedes x2` | `x1 ≺ x2` | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | whether `x1` comes before `x2`, by the first place where they differ: `true` for `x1 = (3, 1, 2)` and `x2 = (5, 6, 7)` |
| `Ordered.precedes_or_equal_to` | `x1 \precedes_or_equal_to x2` | `x1 ⪯ x2` | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | whether `x1` comes before `x2` or is equal to it (`Ordered`) |
| `Ordered.succeeds` | `x1 \succeeds x2` | `x1 ≻ x2` | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | whether `x2` comes before `x1` (`Ordered`) |
| `Ordered.succeeds_or_equal_to` | `x1 \succeeds_or_equal_to x2` | `x1 ⪰ x2` | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | whether `x2` comes before `x1` or is equal to it (`Ordered`) |
| `Ordered.compare` | `x1 <=> x2` | `x1 ⇔ x2` | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), Comparison` | `Comparison.Less` where `x1` comes before `x2`, `Comparison.Equal` where the two are equal, `Comparison.Greater` otherwise (`Ordered`) |
| N/A | `\min x1 ... xk` | `⨅ x1 ... xk` | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x1 : ℒⁿ[A]) ... (xk : ℒⁿ[A]), ℒⁿ[A]` | the one of two lists or more that comes first (`Ordered`): `\min x1 x2 x3` is `\min x1 (\min x2 x3)` |
| N/A | `\max x1 ... xk` | `⨆ x1 ... xk` | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x1 : ℒⁿ[A]) ... (xk : ℒⁿ[A]), ℒⁿ[A]` | the one of two lists or more that comes last (`Ordered`): `\max x1 x2 x3` is `\max x1 (\max x2 x3)` |

**Tests.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.belongs_to` | `a \belongs_to x` | `a ∈ x` | `∀ (n : ℕ₀) (A : 𝒰) (E : Comparable A) (a : A) (x : ℒⁿ[A]), 𝔹` | whether `a` is an element of `x`, each element compared with `a` by `==` (`Membership`): `true` for `a = 6` and `x = (5, 6, 7)`, `false` for `a = 9` |

**What the instances are built from.** These fill the instances behind the notations of the classes.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.equal_to` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (tester : A -> A -> 𝔹) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | whether `tester` passes the elements of `x1` and `x2` at each place: `==` on lists of a fixed length |
| `Setoid.Decidable.equal_to` | `x1 == x2` | `x1 ≡ x2` | `∀ (n : ℕ₀) (A : 𝒰) (E : Comparable A) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | whether the two lists hold equal elements at each place, where the elements have `==`: `List.Fixed.equal_to` with `==` for `tester` (`Comparable`) |
| `Setoid.Decidable.not_equal_to` | `x1 =/= x2` | `x1 ≢ x2` | `∀ (n : ℕ₀) (A : 𝒰) (E : Comparable A) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | whether the two lists differ at some place (`Comparable`) |
| `List.Fixed.hash.absorb` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (S : 𝒰) (Code : 𝒰) (H : Hasher S Code) (absorber : A -> S -> S) (x : ℒⁿ[A]) (s : S), S` | the elements of `x` read into the state `s` by `absorber`, as `List.hash.absorb` reads the list of them: `Hash` on lists of a fixed length |
| `Hash.digest` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (S : 𝒰) (Code : 𝒰) (H : Hash A) (hasher : Hasher S Code) (x : ℒⁿ[A]), Code` | the code that the hasher of state `S` gives `x` (`Hash`) |
| `Into.into` | `x \into \List[A]` | `x ▷ ℒ[A]` | `∀ (n : ℕ₀) (A : 𝒰) (x : ℒⁿ[A]), ℒ[A]` | the elements of `x` as a `List`: `5 :: 6 :: 7 :: []` for `x = (5, 6, 7)` (`Into`) |
| `Into.into` | `l \into Option \List.Fixed[n, A]` | `l ▷ Option ℒⁿ[A]` | `∀ (n : ℕ₀) (A : 𝒰) (l : ℒ[A]), Option ℒⁿ[A]` | `l` as a list of the length `n` that the type names: `Some` of it where `l` has `n` elements, `None` for any other length: `Some (5, 6)` at `n = 2` and `None` at `n = 3` for `l = 5 :: 6 :: []` (`Into`) |

## Propositions

A proposition is a statement about a list. It computes nothing: a law proves it, or a hypothesis assumes it, and nothing of it is left in the extracted code. The propositions of the lists of a fixed length stand in `List.Fixed.Proposition`, each name in capitals, and the test that answers it with a `𝔹` is named beside it.

| Proposition | Type | What it states | Its test |
|:---|:---|:---|:---|
| `List.Fixed.Proposition.BelongsTo` | `∀ (n : ℕ₀) (A : 𝒰) (a : A) (x : ℒⁿ[A]), 𝒰ₚ` | `a` is equal to some element of `x` | `List.Fixed.belongs_to` |
| `List.Fixed.Proposition.Precedes` | `∀ (n : ℕ₀) (A : 𝒰) (R : A -> A -> 𝒰ₚ) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝒰ₚ` | `x1` comes before `x2` in the order `R`, as the lists of their elements do: `List.Proposition.Precedes R (x1 ▷ ℒ[A]) (x2 ▷ ℒ[A])` | `List.Fixed.precedes` |

## Instances

**The classes.** Each is declared in `theories/Types/Collection/List/Fixed.v`.

| Instance | Type | What it gives |
|:---|:---|:---|
| `List_Fixed_emptiable` | `∀ (A : 𝒰), Emptiable ℒ⁰[A]` | `ε` is `( )`, at the length `0` only |
| `List_Fixed_sized` | `∀ (n : ℕ₀) (A : 𝒰), Sized ℒⁿ[A]` | `ξ x` is `n` as a `Nat0.Fast` |
| `List_Fixed_into_list` | `∀ (n : ℕ₀) (A : 𝒰), ℒⁿ[A] ⇀ ℒ[A]` | `x ▷ ℒ[A]`, the elements as a `List` |
| `List_into_option_list_fixed` | `∀ (n : ℕ₀) (A : 𝒰), ℒ[A] ⇀ Option ℒⁿ[A]` | `l ▷ Option ℒⁿ[A]`, `None` for a list of any other length |
| `List_Fixed_membership` | `∀ (n : ℕ₀) (A : 𝒰) (C : Comparable A), Membership ℒⁿ[A] A` | `a ∈ x` is `List.Fixed.belongs_to a x` |
| `List_Fixed_iterable` | `∀ (n : ℕ₀) (A : 𝒰), Iterable ℒⁿ[A] A` | a list of a fixed length walked as the list `x ▷ ℒ[A]` |
| `List_Fixed_functor` | `∀ (n : ℕ₀), Functor (List.Fixed n)` | `⊙` is `List.Fixed.map` |
| `List_Fixed_applicative` | `∀ (n : ℕ₀), Applicative (List.Fixed n)` | `η a` is `List.Fixed.repeat n a`, and `⊛` is `List.Fixed.ap`, place by place |
| `List_Fixed_comparable` | `∀ (n : ℕ₀) (A : 𝒰) (E : Comparable A), Comparable ℒⁿ[A]` | `==` by `List.Fixed.equal_to` |
| `List_Fixed_hash` | `∀ (n : ℕ₀) (A : 𝒰) (H : Hash A), Hash ℒⁿ[A]` | the hash by `List.Fixed.hash.absorb` |
| `List_Fixed_ordered` | `∀ (n : ℕ₀) (A : 𝒰) (R : A -> A -> 𝒰ₚ) (O : Ordered A), Ordered (List.Fixed.Proposition.Precedes R)` | `≺` by `List.Fixed.precedes`, its relation `List.Fixed.Proposition.Precedes R` |

```
From Principia Require Import All.

Local Open Scope principia_nat0_scope.

Definition x : ℒ³[ℕ₀] := (5, 6, 7)%list_fixed.

Compute List.Fixed.get 1%nat0_fast_decimal x.   (* Some 6 *)
Compute x ▷ ℒ[ℕ₀].                              (* 5 :: 6 :: 7 :: [] *)
Compute (1 :: 2 :: [])%list ▷ Option ℒ²[ℕ₀].    (* Some of the list 1, 2 *)
Compute (1 :: 2 :: [])%list ▷ Option ℒ³[ℕ₀].    (* None *)
```

---

*Last revision: 2026-12-23*
