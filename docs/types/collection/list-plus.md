<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# List.Plus

A `List.Plus` is a list that holds one element or more. `theories/Types/Collection/List/Plus.v` holds it, and `From Principia Require Import Types.Collection.All` brings it.

**This page writes the words of the code drawn as symbols**, as an editor shows them ([Reading the words as symbols](../../notation.md#reading-the-words-as-symbols)): where it shows `ℒ⁺[A]`, the file holds `\List.Plus[A]`.

Back to [Lists](list.md), which sets the lists side by side.

- **The problem.** The greatest element of a list exists only when the list is not empty, so on a `List` it is an `Option`. Where a sequence is known to hold something, that `Option` is noise in every proof that uses it.
- **What it does not say.** How many elements it holds; that is `List.Fixed`. Nor is there an empty value: it has no `ε`, and an operation that may leave nothing answers a `List`, as `List.Plus.filter`, `List.Plus.tail` and `List.Plus.take` do.

## Inductive

A non-empty list is one element, or one element in front of a non-empty list:

```
ℒ⁺[A]  =  [a]                 List.Plus.Singleton, with a : A
       |  a :: x              List.Plus.Cons, with a : A and x : ℒ⁺[A]
```

So it ends in an element where a `List` ends in `[]`: `1 :: 2 :: [3]` against `1 :: 2 :: 3 :: []`. The list `1 :: 2 :: [3]` is two `::` around its last element, the first element outermost:

```
 ::
 ├── 1
 └── ::
     ├── 2
     └── [3]
```

The name is that of the Kleene plus: over an alphabet `A`, `A*` is every word of zero letters or more, and `A+` every word of one letter or more. `List+ A` is a second spelling of `ℒ⁺[A]`.

A proof by `match x with | Singleton a | Cons a (x' by IH) end by List.Plus.induction` answers for `[a]`, and for `a :: x'` with `IH`, what holds of `x'`.

## Operations

`List.Plus.head` reads the first element alone. Every other operation walks the list from its head, a few times at most, carrying what it has built so far, so none deepens the stack of an extracted program.

**An operation that `List` has too gives what `List`'s gives on the same elements**, and `List.Plus.Law.conversion` holds the law that says so for each one whose result is a non-empty list or a value: `(List.Plus.zip x1 x2) ▷ ℒ[A ∏ B] = List.zip (x1 ▷ ℒ[A]) (x2 ▷ ℒ[B])` is `List.Plus.Law.conversion.zip`. A law of `List` so carries over to the non-empty list. An operation whose result is a `List` is `List`'s on `x ▷ ℒ[A]` by its definition.

The table of each group names the operation, the notation that writes it and the symbol an editor draws for that notation, with `N/A` where there is none: an operation without a notation, a notation that is drawn as it is written, or a notation that stands for no operation of its own. A notation of the scope is written with its key, `( ... )%list_plus` for `[a]`, `::` and `++`, as in `((5 :: [6]) ++ [7])%list_plus`; a notation written without a key reads everywhere. An operation named after a class (`Ordered.compare`, `Sized.cardinality`) is one a non-empty list has by its instance of that class.

**Folding.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.fold.left` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (f : B -> A -> B) (z : B) (x : ℒ⁺[A]), B` | `f` applied from the left, starting at `z`: `f (f z a) b` for `x = a :: [b]` |
| `List.Plus.fold.right` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (f : A -> B -> B) (z : B) (x : ℒ⁺[A]), B` | `f` applied from the right, ending at `z`: `f a (f b z)` for `x = a :: [b]` |
| `List.Plus.fold.left.map` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (plus : B -> B -> B) (z : B) (g : A -> B) (x : ℒ⁺[A]), B` | `g` applied to each element, the results combined by `plus` from the left, starting at `z`: `plus (plus z (g a)) (g b)` for `x = a :: [b]` |

**Building.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| N/A | `\List.Plus[A]` | `ℒ⁺[A]` | `∀ (A : 𝒰), 𝒰` | the type of the non-empty lists of elements of `A` |
| N/A | `([a])%list_plus` | N/A | `∀ (A : 𝒰) (a : A), ℒ⁺[A]` | the list of `a` alone, the constructor `List.Plus.Singleton a` |
| N/A | `(a :: x)%list_plus` | N/A | `∀ (A : 𝒰) (a : A) (x : ℒ⁺[A]), ℒ⁺[A]` | `a` in front of `x`, the constructor `List.Plus.Cons a x`; `(::)` is the constructor by itself |
| `Applicative.pure` | `\pure a` | `η a` | `∀ (A : 𝒰) (a : A), ℒ⁺[A]` | the list of `a` alone, `[a]` (`Applicative`) |
| `List.Plus.concat` | `(x1 ++ x2)%list_plus` | N/A | `∀ (A : 𝒰) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), ℒ⁺[A]` | the elements of `x1`, then those of `x2`: `5 :: 6 :: 7 :: 3 :: 1 :: [2]` for `x1 = 5 :: 6 :: [7]` and `x2 = 3 :: 1 :: [2]`; it cancels on either side (`List.Plus.Law.concatenation.cancellativity`); `(++)` is the function by itself |
| `List.Plus.reverse` | N/A | N/A | `∀ (A : 𝒰) (x : ℒ⁺[A]), ℒ⁺[A]` | the elements of `x` in the opposite order: `7 :: 6 :: [5]` for `x = 5 :: 6 :: [7]` |
| `List.Plus.prepend` | N/A | N/A | `∀ (A : 𝒰) (a : A) (x : ℒ⁺[A]), ℒ⁺[A]` | `a :: x`, as a function |
| `List.Plus.append` | N/A | N/A | `∀ (A : 𝒰) (a : A) (x : ℒ⁺[A]), ℒ⁺[A]` | `x` with `a` added at its end: `5 :: 6 :: [7]` for `a = 7` and `x = 5 :: [6]` |
| `List.Plus.repeat` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ) (a : A), ℒ⁺[A]` | `n` copies of `a`, `n` a binary number that has no zero (`Nat.Fast`), so there is one copy at least: `7 :: 7 :: [7]` for `n` three and `a = 7` |

**Changing the elements.** Each gives a non-empty list again.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.map` | `f \map x` | `f ⊙ x` | `∀ (A : 𝒰) (B : 𝒰) (f : A -> B) (x : ℒ⁺[A]), ℒ⁺[B]` | `f` applied to every element of `x`: `4 :: 2 :: [3]` for `f` adding one and `x = 3 :: 1 :: [2]` |
| `List.Plus.bind` | `x \bind f` | `x ⊚ f` | `∀ (A : 𝒰) (B : 𝒰) (x : ℒ⁺[A]) (f : A -> ℒ⁺[B]), ℒ⁺[B]` | the non-empty lists `f` gives on the elements of `x`, joined in order: `3 :: 3 :: 1 :: 1 :: 2 :: [2]` for `f a = a :: [a]` and `x = 3 :: 1 :: [2]` |
| `List.Plus.ap` | `fs \ap x` | `fs ⊛ x` | `∀ (A : 𝒰) (B : 𝒰) (fs : ℒ⁺[A -> B]) (x : ℒ⁺[A]), ℒ⁺[B]` | each function of `fs` applied to every element of `x`, the results joined in the order of `fs`: `4 :: 2 :: 3 :: 6 :: 2 :: [4]` for `fs` adding one, then doubling, and `x = 3 :: 1 :: [2]` |
| `List.Plus.zip` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[B]), ℒ⁺[A ∏ B]` | the elements of `x1` and `x2` paired place by place, up to the shorter list: `(5 × true) :: [6 × false]` for `x1 = 5 :: 6 :: [7]` and `x2 = true :: [false]` |
| `List.Plus.zip.f` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (C : 𝒰) (f : A -> B -> C) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[B]), ℒ⁺[C]` | `f` applied to the elements of `x1` and `x2` place by place, up to the shorter list: `8 :: 7 :: [9]` for `f` the sum, `x1 = 5 :: 6 :: [7]` and `x2 = 3 :: 1 :: [2]` |
| `List.Plus.unzip` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (x : ℒ⁺[A ∏ B]), ℒ⁺[A] ∏ ℒ⁺[B]` | the first components of the pairs of `x`, and their second components |

**Ends and places.** A non-empty list has both ends, so `List.Plus.head` and `List.Plus.last` answer no `Option`; what is left without an end may be empty, so it is a `List`.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.head` | N/A | N/A | `∀ (A : 𝒰) (x : ℒ⁺[A]), A` | the first element of `x`: `5` for `x = 5 :: 6 :: [7]` |
| `List.Plus.last` | N/A | N/A | `∀ (A : 𝒰) (x : ℒ⁺[A]), A` | the last element of `x`: `7` for `x = 5 :: 6 :: [7]` |
| `List.Plus.tail` | N/A | N/A | `∀ (A : 𝒰) (x : ℒ⁺[A]), ℒ[A]` | `x` without its first element, a list: `6 :: 7 :: []` for `x = 5 :: 6 :: [7]`, `[]` for `x = [5]` |
| `List.Plus.initial` | N/A | N/A | `∀ (A : 𝒰) (x : ℒ⁺[A]), ℒ[A]` | `x` without its last element, a list: `5 :: 6 :: []` for `x = 5 :: 6 :: [7]`, `[]` for `x = [5]` |
| `List.Plus.get` | N/A | N/A | `∀ (A : 𝒰) (i : ℕ₀) (x : ℒ⁺[A]), Option A` | the element `i` places from the front of `x`, the first at `0`; `None` past the end |
| `List.Plus.set` | N/A | N/A | `∀ (A : 𝒰) (i : ℕ₀) (b : A) (x : ℒ⁺[A]), ℒ⁺[A]` | `x` with the element `i` places from the front made `b`: `5 :: 9 :: [7]` for `i = 1`, `b = 9` and `x = 5 :: 6 :: [7]`; the elements of `x` where `i` is past the end |

**Parts that may be empty.** Each answers a `List`, since it may leave no element.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.filter` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (x : ℒ⁺[A]), ℒ[A]` | the elements of `x` that `p` answers `true` on, in their order |
| `List.Plus.partition` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (x : ℒ⁺[A]), ℒ[A] ∏ ℒ[A]` | `x` split in two by `p`, a pair of lists: first the elements `p` answers `true` on, then those it answers `false` on |
| `List.Plus.remove` | N/A | N/A | `∀ (A : 𝒰) (i : ℕ₀) (x : ℒ⁺[A]), ℒ[A]` | `x` without the element `i` places from the front: `5 :: 7 :: []` for `i = 1` and `x = 5 :: 6 :: [7]` |
| `List.Plus.take` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (x : ℒ⁺[A]), ℒ[A]` | the first `n` elements of `x`, `[]` at `n = 0` |
| `List.Plus.take.while` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (x : ℒ⁺[A]), ℒ[A]` | the elements of `x` before its first element that `p` answers `false` on |
| `List.Plus.drop` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (x : ℒ⁺[A]), ℒ[A]` | `x` without its first `n` elements |
| `List.Plus.drop.while` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (x : ℒ⁺[A]), ℒ[A]` | `x` from its first element that `p` answers `false` on |
| `List.Plus.split` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (x : ℒ⁺[A]), ℒ[A] ∏ ℒ[A]` | `take n x` and `drop n x`: `(5 :: []) × (6 :: 7 :: [])` for `n = 1` and `x = 5 :: 6 :: [7]` |

**Counting.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.length` | N/A | N/A | `∀ (A : 𝒰) (x : ℒ⁺[A]), ℕ` | the number of elements of `x`, a binary number that has no zero (`Nat.Fast`), since no non-empty list holds nothing |
| `Sized.cardinality` | `\cardinality x` | `ξ x` | `∀ (A : 𝒰) (x : ℒ⁺[A]), ℕ₀` | the same number as a `Nat0.Fast`: `List.Plus.length x` converted (`Sized`) |
| `List.Plus.count` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (x : ℒ⁺[A]), ℕ₀` | how many elements of `x` `p` answers `true` on, a `Nat0.Fast`, since it may be none |
| `List.Plus.sum` | N/A | N/A | `∀ (A : 𝒰) (I : Add A) (x : ℒ⁺[A]), A` | the sum of the elements of `x`, from its first element: no identity of `+` is asked, where `List.sum` asks a `Monoid` |
| `List.Plus.product` | N/A | N/A | `∀ (A : 𝒰) (I : Mul A) (x : ℒ⁺[A]), A` | the product of the elements of `x`, from its first element: no identity of `*` is asked |

**Order.** Each definition here orders by the `Ordered` instance of the elements. Its `.under` sibling orders by a test `ordering : A -> A -> 𝔹` given to it, which answers whether its first argument may come first, for an order that is not the instance's (descending, by a key).

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.sorted.insert` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (a : A) (x : ℒ⁺[A]), ℒ⁺[A]` | `a` put into the sorted `x` in front of the first element above it, also where `x` holds `a` already: `5 :: 6 :: 6 :: [7]` for `a = 6` and `x = 5 :: 6 :: [7]` |
| `List.Plus.sorted.insert.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (a : A) (x : ℒ⁺[A]), ℒ⁺[A]` | the same, with `ordering` for the order |
| `List.Plus.sorted.merge` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), ℒ⁺[A]` | `x1` and `x2`, both sorted, merged into one sorted list; of two equal elements the one of `x1` first: `1 :: 2 :: 3 :: [4]` for `x1 = 1 :: [4]` and `x2 = 2 :: [3]` |
| `List.Plus.sorted.merge.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), ℒ⁺[A]` | the same, with `ordering` for the order |
| `List.Plus.sort.insertion` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x : ℒ⁺[A]), ℒ⁺[A]` | the elements of `x`, which may stand in any order, put in order by insertion sort: `1 :: 2 :: [3]` for `x = 3 :: 1 :: [2]` |
| `List.Plus.sort.insertion.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒ⁺[A]), ℒ⁺[A]` | the same, with `ordering` for the order |
| `List.Plus.sort.merge` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x : ℒ⁺[A]), ℒ⁺[A]` | the elements of `x`, which may stand in any order, put in order by merge sort; faster than insertion sort |
| `List.Plus.sort.merge.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒ⁺[A]), ℒ⁺[A]` | the same, with `ordering` for the order |
| `List.Plus.get.maximum` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x : ℒ⁺[A]), A` | the greatest element of `x`, with no `Option`: `3` for `x = 3 :: 1 :: [2]` |
| `List.Plus.get.maximum.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒ⁺[A]), A` | the same, with `ordering` for the order |
| `List.Plus.get.minimum` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x : ℒ⁺[A]), A` | the least element of `x`, with no `Option`: `1` for `x = 3 :: 1 :: [2]` |
| `List.Plus.get.minimum.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒ⁺[A]), A` | the same, with `ordering` for the order |
| `List.Plus.precedes` | `x1 \precedes x2` | `x1 ≺ x2` | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝔹` | whether `x1` comes before `x2`, as the lists of their elements do: by the first elements, the rests compared only where the first elements are equal, and a list before each longer list that begins with it: `true` for `x1 = 1 :: [2]` and `x2 = 1 :: 2 :: [0]` |
| `List.Plus.precedes.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝔹` | the same, with `ordering` for the order: the rests are compared only where `ordering` answers `true` on the first elements both ways |
| `Ordered.precedes_or_equal_to` | `x1 \precedes_or_equal_to x2` | `x1 ⪯ x2` | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝔹` | whether `x1` comes before `x2` or is equal to it (`Ordered`) |
| `Ordered.succeeds` | `x1 \succeeds x2` | `x1 ≻ x2` | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝔹` | whether `x2` comes before `x1` (`Ordered`) |
| `Ordered.succeeds_or_equal_to` | `x1 \succeeds_or_equal_to x2` | `x1 ⪰ x2` | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝔹` | whether `x2` comes before `x1` or is equal to it (`Ordered`) |
| `Ordered.compare` | `x1 <=> x2` | `x1 ⇔ x2` | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), Comparison` | `Comparison.Less` where `x1` comes before `x2`, `Comparison.Equal` where the two are equal, `Comparison.Greater` otherwise (`Ordered`) |
| N/A | `\min x1 ... xn` | `⨅ x1 ... xn` | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) ... (xn : ℒ⁺[A]), ℒ⁺[A]` | the one of two lists or more that comes first (`Ordered`): `\min x1 x2 x3` is `\min x1 (\min x2 x3)` |
| N/A | `\max x1 ... xn` | `⨆ x1 ... xn` | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) ... (xn : ℒ⁺[A]), ℒ⁺[A]` | the one of two lists or more that comes last (`Ordered`): `\max x1 x2 x3` is `\max x1 (\max x2 x3)` |

**A sorted list as a set.** Each takes lists sorted strictly by the order of the elements. One that may leave nothing answers a `List`.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.sorted.insert_if_absent` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (a : A) (x : ℒ⁺[A]), ℒ⁺[A]` | `a` put in its place in the strictly increasing `x`, and `x` itself where it holds `a`: `4 :: 5 :: [6]` for `a = 4` and `x = 5 :: [6]`, `5 :: 6 :: [7]` for `a = 6` and `x = 5 :: 6 :: [7]` |
| `List.Plus.sorted.remove` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (a : A) (x : ℒ⁺[A]), ℒ[A]` | `x` without `a`, a list |
| `List.Plus.sorted.union` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), ℒ⁺[A]` | the elements of `x1` or of `x2`: `1 :: 2 :: [3]` for `x1 = 1 :: [3]` and `x2 = 2 :: [3]` |
| `List.Plus.sorted.intersection` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), ℒ[A]` | the elements of both `x1` and `x2`, a list: `3 :: []` for `x1 = 1 :: [3]` and `x2 = 2 :: [3]` |
| `List.Plus.sorted.difference` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), ℒ[A]` | the elements of `x1` that are not in `x2`, a list: `1 :: []` for `x1 = 1 :: [3]` and `x2 = 2 :: [3]` |
| `List.Plus.sorted.deduplicate` | N/A | N/A | `∀ (A : 𝒰) (E : Comparable A) (x : ℒ⁺[A]), ℒ⁺[A]` | `x` with each run of equal neighbors kept once: `1 :: [2]` for `x = 1 :: 1 :: 2 :: [2]` |

**Tests.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.belongs_to` | `a \belongs_to x` | `a ∈ x` | `∀ (A : 𝒰) (E : Comparable A) (a : A) (x : ℒ⁺[A]), 𝔹` | whether `a` is an element of `x`, each element compared with `a` by `==` (`Membership`): `true` for `a = 6` and `x = 5 :: 6 :: [7]`, `false` for `a = 9` |
| `List.Plus.test.any` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (x : ℒ⁺[A]), 𝔹` | whether some element of `x` passes `p` |
| `List.Plus.test.all` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (x : ℒ⁺[A]), 𝔹` | whether every element of `x` passes `p` |
| `List.Plus.test.distinct` | N/A | N/A | `∀ (A : 𝒰) (D : 𝕊ᵈ A) (x : ℒ⁺[A]), 𝔹` | whether no two elements of `x` are related by the equivalence that `==` decides |
| `List.Plus.test.bounded` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (x : ℒ⁺[A]), 𝔹` | whether `x` has at most `n` elements, `n` a binary number (`Nat0.Fast`) |
| `List.Plus.test.sorted` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (x : ℒ⁺[A]), 𝔹` | whether no element of `x` precedes the element before it, in the order of the elements: `true` on `5 :: 6 :: [6]`, `false` on `3 :: 1 :: [2]` |
| `List.Plus.test.sorted.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (x : ℒ⁺[A]), 𝔹` | whether each element of `x` passes `ordering` with the element after it: with `≺` it asks for a strictly increasing list, so it is `false` on `5 :: 6 :: [6]` |
| `List.Plus.distinct.insert` | N/A | N/A | `∀ (A : 𝒰) (D : 𝕊ᵈ A) (a : A) (x : ℒ⁺[A]), ℒ⁺[A]` | `a :: x`, in whatever order `x` is, or `x` itself where it holds an element related to `a`: `9 :: 5 :: [6]` for `a = 9` and `x = 5 :: [6]` |

**What the instances are built from.** These fill the instances behind the notations of the classes.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Plus.equal_to` | N/A | N/A | `∀ (A : 𝒰) (tester : A -> A -> 𝔹) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝔹` | whether `x1` and `x2` are as long as each other and `tester` passes the elements at each place: `==` on non-empty lists |
| `Setoid.Decidable.equal_to` | `x1 == x2` | `x1 ≡ x2` | `∀ (A : 𝒰) (E : Comparable A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝔹` | whether the two lists hold equal elements at each place, where the elements have `==`: `List.Plus.equal_to` with `==` for `tester` (`Comparable`) |
| `Setoid.Decidable.not_equal_to` | `x1 =/= x2` | `x1 ≢ x2` | `∀ (A : 𝒰) (E : Comparable A) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝔹` | whether the two lists differ in length or at some place (`Comparable`) |
| `List.Plus.hash.absorb` | N/A | N/A | `∀ (A : 𝒰) (S : 𝒰) (Code : 𝒰) (H : Hasher S Code) (absorber : A -> S -> S) (x : ℒ⁺[A]) (s : S), S` | the elements of `x` read into the state `s` by `absorber`, each after a `1` and the end marked by a `0`, as `List.hash.absorb` reads them: `Hash` on non-empty lists |
| `Hash.digest` | N/A | N/A | `∀ (A : 𝒰) (S : 𝒰) (Code : 𝒰) (H : Hash A) (hasher : Hasher S Code) (x : ℒ⁺[A]), Code` | the code that the hasher of state `S` gives `x` (`Hash`) |
| `Into.into` | `x \into \List[A]` | `x ▷ ℒ[A]` | `∀ (A : 𝒰) (x : ℒ⁺[A]), ℒ[A]` | the same elements as a `List`: `5 :: 6 :: 7 :: []` for `x = 5 :: 6 :: [7]` (`Into`) |

## Propositions

A proposition is a statement about a list. It computes nothing: a law proves it, or a hypothesis assumes it, and nothing of it is left in the extracted code. The propositions of the non-empty lists stand in `List.Plus.Proposition`, each name in capitals, and the test that answers it with a `𝔹` is named beside it.

| Proposition | Type | What it states | Its test |
|:---|:---|:---|:---|
| `List.Plus.Proposition.BelongsTo` | `∀ (A : 𝒰) (a : A) (x : ℒ⁺[A]), 𝒰ₚ` | `a` is equal to some element of `x` | `List.Plus.belongs_to` |
| `List.Plus.Proposition.Bounded` | `∀ (A : 𝒰) (n : ℕ₀) (x : ℒ⁺[A]), 𝒰ₚ` | `x` has at most `n` elements | `List.Plus.test.bounded` |
| `List.Plus.Proposition.Any` | `∀ (A : 𝒰) (P : A -> 𝒰ₚ) (x : ℒ⁺[A]), 𝒰ₚ` | some element of `x` has the property `P` | `List.Plus.test.any` |
| `List.Plus.Proposition.All` | `∀ (A : 𝒰) (P : A -> 𝒰ₚ) (x : ℒ⁺[A]), 𝒰ₚ` | every element of `x` has the property `P` | `List.Plus.test.all` |
| `List.Plus.Proposition.Sorted` | `∀ (A : 𝒰) (R : A -> A -> 𝒰ₚ) (x : ℒ⁺[A]), 𝒰ₚ` | every element of `x` stands in `R` to each element after it: strictly increasing for the relation of an order, non-decreasing for its reflexive closure | `List.Plus.test.sorted` for the non-decreasing list, `List.Plus.test.sorted.under` for an order given as a test |
| `List.Plus.Proposition.Precedes` | `∀ (A : 𝒰) (R : A -> A -> 𝒰ₚ) (x1 : ℒ⁺[A]) (x2 : ℒ⁺[A]), 𝒰ₚ` | `x1` comes before `x2` in the order `R`, as the lists of their elements do: `List.Proposition.Precedes R (x1 ▷ ℒ[A]) (x2 ▷ ℒ[A])` | `List.Plus.precedes` |

## Instances

**The classes.** Each is declared in `theories/Types/Collection/List/Plus.v`.

| Instance | Type | What it gives |
|:---|:---|:---|
| `List_Plus_sized` | `∀ (A : 𝒰), Sized ℒ⁺[A]` | `ξ x` is `List.Plus.length x` as a `Nat0.Fast` |
| `List_Plus_into_list` | `∀ (A : 𝒰), ℒ⁺[A] ⇀ ℒ[A]` | `x ▷ ℒ[A]`, the same elements as a `List` |
| `List_Plus_membership` | `∀ (A : 𝒰) (C : Comparable A), Membership ℒ⁺[A] A` | `a ∈ x` is `List.Plus.belongs_to a x` |
| `List_Plus_iterable` | `∀ (A : 𝒰), Iterable ℒ⁺[A] A` | a non-empty list walked as the list `x ▷ ℒ[A]` |
| `List_Plus_functor` | `Functor List.Plus` | `⊙` is `List.Plus.map` |
| `List_Plus_applicative` | `Applicative List.Plus` | `η a` is `[a]`, and `⊛` is `List.Plus.ap` |
| `List_Plus_monad` | `Monad List.Plus` | `⊚` is `List.Plus.bind` |
| `List_Plus_comparable` | `∀ (A : 𝒰) (E : Comparable A), Comparable ℒ⁺[A]` | `==` by `List.Plus.equal_to` |
| `List_Plus_hash` | `∀ (A : 𝒰) (H : Hash A), Hash ℒ⁺[A]` | the hash by `List.Plus.hash.absorb` |
| `List_Plus_ordered` | `∀ (A : 𝒰) (R : A -> A -> 𝒰ₚ) (O : Ordered A), Ordered (List.Plus.Proposition.Precedes R)` | `≺` by `List.Plus.precedes`, its relation `List.Plus.Proposition.Precedes R` |

```
From Principia Require Import All.

Local Open Scope principia_nat0_scope.

Compute List.Plus.head (5 :: 6 :: [7])%list_plus.          (* 5 *)
Compute List.Plus.get.maximum (3 :: 1 :: [2])%list_plus.   (* 3 *)
Compute ((5 :: [6]) ++ [7])%list_plus.                     (* 5 :: 6 :: [7] *)
Compute (5 :: 6 :: [7])%list_plus ▷ ℒ[ℕ₀].                 (* 5 :: 6 :: 7 :: [] *)
```

---

*Last revision: 2026-12-23*
