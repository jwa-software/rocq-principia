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
- **`Array`** is its name in `theories/Coding/Structure/Array.v`, which gives `List.Fixed.map`, `.get`, `.set` and `.equal_to` again under `Array` and names `List.Fixed.repeat` `Array.make`.

## Inductive

A list of length `n` holds exactly `n` elements, no more and no fewer:

```
ℒ⁰[A]    ( )              no element
ℒ¹[A]    (a1, )           one element
ℒ²[A]    (a1, a2)         two elements
ℒ³[A]    (a1, a2, a3)     three elements
```

There are two ways to build one, and the length says which of them applies:

```
a list of length 0        is  List.Fixed.Nil
a list of length n + 1    is  List.Fixed.Cons a x,  with a : A and x a list of length n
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

Each operation walks the list from its head, a few times at most, handing on what is left to do, so none deepens the stack of an extracted program.

**An operation that `List` has too gives what `List`'s gives on the same elements.** One whose result is a value is `List`'s on `x ▷ ℒ[A]` by its definition. For one whose result is a list of the same length, `List.Fixed.Law.conversion` holds the law that says so: `(List.Fixed.reverse x) ▷ ℒ[A] = List.reverse (x ▷ ℒ[A])` is `List.Fixed.Law.conversion.reverse`. A law of `List` so carries over. The length `n` is a unary number (`Nat0`), which the type computes with; an index and a count are binary numbers (`Nat0.Fast`). An editor draws both `ℕ₀`, so each row says which one it takes.

The table of each group names the operation, the notation that writes it and the symbol an editor draws for that notation, with `N/A` where there is none: an operation without a notation, a notation that is drawn as it is written, or a notation that stands for no operation of its own. A notation of the scope is written with its key, `( ... )%list_fixed` for a tuple; a notation written without a key reads everywhere. An operation named after a class (`Ordered.compare`, `Sized.cardinality`) is one a list of a fixed length has by its instance of that class.

**Folding.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.fold.left` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (f : B -> A -> B) (z : B) (x : ℒⁿ[A]), B` | `f` applied from the left, starting at `z`: `f (f z a1) a2` for `x = (a1, a2)` |
| `List.Fixed.fold.right` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (f : A -> B -> B) (z : B) (x : ℒⁿ[A]), B` | `f` applied from the right, ending at `z`: `f a1 (f a2 z)` for `x = (a1, a2)` |
| `List.Fixed.fold.left.map` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (plus : B -> B -> B) (z : B) (g : A -> B) (x : ℒⁿ[A]), B` | `g` applied to each element, the results combined by `plus` from the left, starting at `z`: `plus (plus z (g a1)) (g a2)` for `x = (a1, a2)` |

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
| `List.Fixed.reverse` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (x : ℒⁿ[A]), ℒⁿ[A]` | the elements of `x` in the opposite order: `(7, 6, 5)` for `x = (5, 6, 7)` |

**Changing the elements.** Each keeps the length.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.map` | `f \map x` | `f ⊙ x` | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (f : A -> B) (x : ℒⁿ[A]), ℒⁿ[B]` | `f` applied to every element of `x`: `(4, 2, 3)` for `f` adding one and `x = (3, 1, 2)` |
| `List.Fixed.ap` | `fs \ap x` | `fs ⊛ x` | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (fs : ℒⁿ[A -> B]) (x : ℒⁿ[A]), ℒⁿ[B]` | the function at each place of `fs` applied to the element at the same place of `x`: `(4, 2, 2)` for `fs` adding one, then doubling, then leaving as it is, and `x = (3, 1, 2)` |
| `List.Fixed.zip` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[B]), ℒⁿ[A ∏ B]` | the elements of `x1` and `x2` paired place by place: `(5 × true, 6 × false)` for `x1 = (5, 6)` and `x2 = (true, false)` |
| `List.Fixed.zip.f` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (C : 𝒰) (f : A -> B -> C) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[B]), ℒⁿ[C]` | `f` applied to the elements of `x1` and `x2` place by place: `(8, 7, 9)` for `f` the sum, `x1 = (5, 6, 7)` and `x2 = (3, 1, 2)` |
| `List.Fixed.unzip` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (B : 𝒰) (x : ℒⁿ[A ∏ B]), ℒⁿ[A] ∏ ℒⁿ[B]` | the first components of the pairs of `x`, and their second components |

**Places.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.get` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (i : ℕ₀) (x : ℒⁿ[A]), Option A` | the element `i` places from the front of `x`, the first at `0`, `i` a `Nat0.Fast`: `Some 6` for `i = 1` and `x = (5, 6, 7)`; `None` past the end |
| `List.Fixed.set` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (i : ℕ₀) (b : A) (x : ℒⁿ[A]), ℒⁿ[A]` | `x` with the element `i` places from the front made `b`, `i` a `Nat0.Fast`: `(5, 9, 7)` for `i = 1`, `b = 9` and `x = (5, 6, 7)`; `x` itself where `i` is past the end |

**Counting.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `Sized.cardinality` | `\cardinality x` | `ξ x` | `∀ (n : ℕ₀) (A : 𝒰) (x : ℒⁿ[A]), ℕ₀` | `n` itself, as a `Nat0.Fast`; it reads the type and not the list (`Sized`) |
| `List.Fixed.count` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (p : A -> 𝔹) (x : ℒⁿ[A]), ℕ₀` | how many elements of `x` `p` answers `true` on, a `Nat0.Fast` |
| `List.Fixed.sum` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (I : Add A) (zero : A) (M : Monoid (+) zero) (x : ℒⁿ[A]), A` | the sum of the elements of `x`, the identity `zero` of `+` at the length `0` |
| `List.Fixed.product` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (I : Mul A) (one : A) (M : Monoid (*) one) (x : ℒⁿ[A]), A` | the product of the elements of `x`, the identity `one` of `*` at the length `0` |

**Order.** Two lists of one length are ordered as the lists of their elements are. Each definition here orders by the `Ordered` instance of the elements; its `.under` sibling orders by a test `ordering : A -> A -> 𝔹` given to it, which answers whether its first argument may come first.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Fixed.sort.insertion` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x : ℒⁿ[A]), ℒⁿ[A]` | the elements of `x`, which may stand in any order, put in order by insertion sort: `(1, 2, 3)` for `x = (3, 1, 2)` |
| `List.Fixed.sort.insertion.under` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒⁿ[A]), ℒⁿ[A]` | the same, with `ordering` for the order |
| `List.Fixed.sort.merge` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x : ℒⁿ[A]), ℒⁿ[A]` | the elements of `x`, which may stand in any order, put in order by merge sort; faster than insertion sort |
| `List.Fixed.sort.merge.under` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒⁿ[A]), ℒⁿ[A]` | the same, with `ordering` for the order |
| `List.Fixed.get.maximum` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x : ℒⁿ[A]), Option A` | the greatest element of `x`: `Some 3` for `x = (3, 1, 2)`; `None` at the length `0` |
| `List.Fixed.get.maximum.under` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒⁿ[A]), Option A` | the same, with `ordering` for the order |
| `List.Fixed.get.minimum` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x : ℒⁿ[A]), Option A` | the least element of `x`: `Some 1` for `x = (3, 1, 2)`; `None` at the length `0` |
| `List.Fixed.get.minimum.under` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒⁿ[A]), Option A` | the same, with `ordering` for the order |
| `List.Fixed.precedes` | `x1 \precedes x2` | `x1 ≺ x2` | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | whether `x1` comes before `x2`, by the first place where they differ: `true` for `x1 = (3, 1, 2)` and `x2 = (5, 6, 7)` |
| `List.Fixed.precedes.under` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (ordering : A -> A -> 𝔹) (x1 : ℒⁿ[A]) (x2 : ℒⁿ[A]), 𝔹` | the same, with `ordering` for the order |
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
| `List.Fixed.test.any` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (p : A -> 𝔹) (x : ℒⁿ[A]), 𝔹` | whether some element of `x` passes `p` |
| `List.Fixed.test.all` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (p : A -> 𝔹) (x : ℒⁿ[A]), 𝔹` | whether every element of `x` passes `p` |
| `List.Fixed.test.distinct` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (D : 𝕊ᵈ A) (x : ℒⁿ[A]), 𝔹` | whether no two elements of `x` are related by the equivalence that `==` decides |
| `List.Fixed.test.sorted` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (O : Ordered A) (x : ℒⁿ[A]), 𝔹` | whether no element of `x` precedes the element before it, in the order of the elements: `true` on `(5, 6, 6)`, `false` on `(3, 1, 2)` |
| `List.Fixed.test.sorted.under` | N/A | N/A | `∀ (n : ℕ₀) (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒⁿ[A]), 𝔹` | whether each element of `x` passes `ordering` with the element after it: with `≺` it asks for a strictly increasing list, so it is `false` on `(5, 6, 6)` |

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
| `List.Fixed.Proposition.Any` | `∀ (n : ℕ₀) (A : 𝒰) (P : A -> 𝒰ₚ) (x : ℒⁿ[A]), 𝒰ₚ` | some element of `x` has the property `P` | `List.Fixed.test.any` |
| `List.Fixed.Proposition.All` | `∀ (n : ℕ₀) (A : 𝒰) (P : A -> 𝒰ₚ) (x : ℒⁿ[A]), 𝒰ₚ` | every element of `x` has the property `P` | `List.Fixed.test.all` |
| `List.Fixed.Proposition.Sorted` | `∀ (n : ℕ₀) (A : 𝒰) (R : A -> A -> 𝒰ₚ) (x : ℒⁿ[A]), 𝒰ₚ` | every element of `x` stands in `R` to each element after it: strictly increasing for the relation of an order, non-decreasing for its reflexive closure | `List.Fixed.test.sorted` for the non-decreasing list, `List.Fixed.test.sorted.under` for an order given as a test |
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
