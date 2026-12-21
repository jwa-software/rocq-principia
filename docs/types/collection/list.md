<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Lists

A list holds elements in an order and may hold one element twice: the digits of a number, the characters of a text, the steps of a path. `theories/Types/Collection/List.v` and `theories/Types/Collection/List/` hold the lists, and `From Principia Require Import Types.Collection.All` brings them.

**This page writes the words of the code drawn as symbols**, as an editor shows them ([Reading the words as symbols](../../notation.md#reading-the-words-as-symbols)): where it shows `ℒ[A]`, the file holds `\List[A]`.

Back to [Collections](../../collections.md).

- **The problem.** A use of a sequence often knows more about it: that it is not empty, that it has exactly `n` elements, or that each place holds a value of its own type. A plain list cannot say so, and every proof that uses it pays with an `Option` or a length checked by hand.
- **The lists.** `ℒ[A]` is any sequence, `ℒ⁺[A]` one of one element or more, `ℒⁿ[A]` one of exactly `n` elements, and `[A × B × ...]` one whose places each have a type of their own. Each has a section of its own below, and the table at the end of this page sets them side by side.

---

## List

- **The problem.** A program often holds values of one type whose number it learns only as it runs: the digits of a number, the characters of a text, the steps of a path. A pair or a tuple fixes that number in its type, so it cannot hold them.
- **What it does not say.** That a list has at least one element; that is `List.Plus`. Nor that its elements are distinct or in order; those are the sets and the sorted collections.

### Inductive

A list is empty, or one element in front of a list:

```
ℒ[A]  =  []                  List.Nil
      |  a :: l              List.Cons, with a : A and l : ℒ[A]
```

So every list ends in `[]`. The list `1 :: 2 :: 3 :: []` is three `::` around it, the first element outermost:

```
 ::
 ├── 1
 └── ::
     ├── 2
     └── ::
         ├── 3
         └── []
```

A proof by `match l with | Nil | Cons a (l' by IH) end by List.induction` answers for `[]`, and for `a :: l'` with `IH`, what holds of `l'`.

### Operations

The folds, `++`, `List.reverse`, `List.map`, `List.filter`, `List.get`, `List.take` and their kin walk the list from its head, once or twice, carrying what they have built so far: each takes time in proportion to the length, `List.reverse` included, and none deepens the stack of an extracted program.

The table of each group names the operation, the notation that writes it and the symbol an editor draws for that notation, with `N/A` where there is none: an operation without a notation, a notation that is drawn as it is written, or a notation that stands for no operation of its own. A notation of a scope is written with its key, `( ... )%list` for `[]`, `::` and `++`, as in `((1 :: []) ++ (2 :: []))%list`; a notation written without a key reads everywhere. An operation named after a class (`Ordered.compare`, `Membership.BelongsTo`) is one a list has by its instance of that class.

**Folding.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.fold.left` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (f : B -> A -> B) (z : B) (l : ℒ[A]), B` | `f` applied from the left, starting at `z`: `f (f z a) b` for `l = a :: b :: []` |
| `List.fold.right` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (f : A -> B -> B) (z : B) (l : ℒ[A]), B` | `f` applied from the right, ending at `z`: `f a (f b z)` for `l = a :: b :: []` |
| `List.fold.left.map` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (plus : B -> B -> B) (z : B) (g : A -> B) (l : ℒ[A]), B` | `g` applied to each element, the results combined by `plus` from the left, starting at `z`: `plus (plus z (g a)) (g b)` for `l = a :: b :: []`; its laws ask `plus` and `z` to be a `Monoid` |

**Building.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| N/A | `\List[A]` | `ℒ[A]` | `∀ (A : 𝒰), 𝒰` | the type of the lists of elements of `A` |
| N/A | `([])%list` | N/A | `∀ (A : 𝒰), ℒ[A]` | the empty list, the constructor `List.Nil` |
| N/A | `(a :: l)%list` | N/A | `∀ (A : 𝒰) (a : A) (l : ℒ[A]), ℒ[A]` | `a` in front of `l`, the constructor `List.Cons a l`; `(::)` is the constructor by itself |
| `Emptiable.empty` | `\empty` | `ε` | `∀ (A : 𝒰), ℒ[A]` | the empty list, `[]` (`Emptiable`) |
| `Applicative.pure` | `\pure a` | `η a` | `∀ (A : 𝒰) (a : A), ℒ[A]` | the list of `a` alone, `a :: []` (`Applicative`) |
| `List.prepend` | N/A | N/A | `∀ (A : 𝒰) (a : A) (l : ℒ[A]), ℒ[A]` | `a :: l`, as a function |
| `List.append` | N/A | N/A | `∀ (A : 𝒰) (a : A) (l : ℒ[A]), ℒ[A]` | `l` with `a` added at its end |
| `List.concat` | `(l1 ++ l2)%list` | N/A | `∀ (A : 𝒰) (l1 : ℒ[A]) (l2 : ℒ[A]), ℒ[A]` | the elements of `l1`, then those of `l2`; it cancels on either side (`List.Law.concatenation.cancellativity`); `(++)` is the function by itself |
| `List.reverse` | N/A | N/A | `∀ (A : 𝒰) (l : ℒ[A]), ℒ[A]` | the elements of `l` in the opposite order |
| `List.repeat` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (a : A), ℒ[A]` | `n` copies of `a`, `n` a binary number (`Nat0.Fast`) |
| `List.repeat.nat` | N/A | N/A | `∀ (A : 𝒰) (k : ℕ) (a : A), ℒ[A]` | `k` copies of `a`, `k` a unary number (`Nat`) |
| `List.range` | N/A | N/A | `∀ (start : ℕ₀) (stop : ℕ₀), ℒ[ℕ₀]` | the numbers from `start` up to `stop`, `stop` left out |
| `List.range.inclusive` | N/A | N/A | `∀ (start : ℕ₀) (stop : ℕ₀), ℒ[ℕ₀]` | the numbers from `start` up to `stop`, `stop` included |
| `List.collect` | N/A | N/A | `∀ (S : 𝒰) (A : 𝒰) (I : Iterator S A) (s : S), ℒ[A]` | the elements the iterator yields from `s`, in that order |

**Changing the elements.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.map` | `f \map l` | `f ⊙ l` | `∀ (A : 𝒰) (B : 𝒰) (f : A -> B) (l : ℒ[A]), ℒ[B]` | `f` applied to every element of `l` |
| `List.bind` | `l \bind f` | `l ⊚ f` | `∀ (A : 𝒰) (B : 𝒰) (l : ℒ[A]) (f : A -> ℒ[B]), ℒ[B]` | the lists `f` gives on the elements of `l`, joined in order |
| `List.ap` | `fs \ap l` | `fs ⊛ l` | `∀ (A : 𝒰) (B : 𝒰) (fs : ℒ[A -> B]) (l : ℒ[A]), ℒ[B]` | each function of `fs` applied to every element of `l` |
| `List.filter` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (l : ℒ[A]), ℒ[A]` | the elements of `l` that `p` answers `true` on, in their order |
| `List.partition` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (l : ℒ[A]), ℒ[A] ∏ ℒ[A]` | `l` split in two by `p`, a pair of lists: first the elements `p` answers `true` on, then those it answers `false` on, each kept in the order of `l`: `(2 :: 4 :: []) × (1 :: 3 :: [])` for `p` the test of evenness and `l = 1 :: 2 :: 3 :: 4 :: []` |
| `List.zip` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (l1 : ℒ[A]) (l2 : ℒ[B]), ℒ[A ∏ B]` | the elements of `l1` and `l2` paired place by place, up to the shorter list |
| `List.zip.f` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (C : 𝒰) (f : A -> B -> C) (l1 : ℒ[A]) (l2 : ℒ[B]), ℒ[C]` | `f` applied to the elements of `l1` and `l2` place by place, up to the shorter list |
| `List.unzip` | N/A | N/A | `∀ (A : 𝒰) (B : 𝒰) (l : ℒ[A ∏ B]), ℒ[A] ∏ ℒ[B]` | the first components of the pairs of `l`, and their second components |

**Ends and places.** An end of the empty list does not exist, so each answers `None` there.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.head` | N/A | N/A | `∀ (A : 𝒰) (l : ℒ[A]), Option A` | the first element of `l`, `None` on `[]` |
| `List.last` | N/A | N/A | `∀ (A : 𝒰) (l : ℒ[A]), Option A` | the last element of `l`, `None` on `[]` |
| `List.tail` | N/A | N/A | `∀ (A : 𝒰) (l : ℒ[A]), Option ℒ[A]` | `l` without its first element, `None` on `[]` |
| `List.initial` | N/A | N/A | `∀ (A : 𝒰) (l : ℒ[A]), Option ℒ[A]` | `l` without its last element, `None` on `[]` |
| `List.pop` | N/A | N/A | `∀ (A : 𝒰) (l : ℒ[A]), ℒ[A]` | `l` without its first element, and `[]` on `[]`; the element itself is `List.head l` |
| `List.get` | N/A | N/A | `∀ (A : 𝒰) (i : ℕ₀) (l : ℒ[A]), Option A` | the element `i` places from the front of `l`, the first at `0`; `None` past the end |
| `List.set` | N/A | N/A | `∀ (A : 𝒰) (i : ℕ₀) (b : A) (l : ℒ[A]), ℒ[A]` | `l` with the element `i` places from the front made `b`; `l` itself where `i` is past the end |
| `List.remove` | N/A | N/A | `∀ (A : 𝒰) (i : ℕ₀) (l : ℒ[A]), ℒ[A]` | `l` without the element `i` places from the front, the first at `0`; `l` itself where `i` is past the end |
| `List.take` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (l : ℒ[A]), ℒ[A]` | the first `n` elements of `l`, all of `l` when it has fewer |
| `List.take.while` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (l : ℒ[A]), ℒ[A]` | the elements of `l` before its first element that `p` answers `false` on |
| `List.drop` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (l : ℒ[A]), ℒ[A]` | `l` without its first `n` elements |
| `List.drop.while` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (l : ℒ[A]), ℒ[A]` | `l` from its first element that `p` answers `false` on |
| `List.split` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (l : ℒ[A]), ℒ[A] ∏ ℒ[A]` | `take n l` and `drop n l` |

**Counting.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.length` | `\cardinality l` | `ξ l` | `∀ (A : 𝒰) (l : ℒ[A]), ℕ₀` | the number of elements of `l` |
| `List.count` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (l : ℒ[A]), ℕ₀` | how many elements of `l` `p` answers `true` on |
| `List.sum` | N/A | N/A | `∀ (A : 𝒰) (I : Add A) (zero : A) (M : Monoid (+) zero) (l : ℒ[A]), A` | the sum of the elements of `l`, the identity `zero` of `+` on `[]` |
| `List.product` | N/A | N/A | `∀ (A : 𝒰) (I : Mul A) (one : A) (M : Monoid (*) one) (l : ℒ[A]), A` | the product of the elements of `l`, the identity `one` of `*` on `[]` |

**Order.** Each definition here orders by the `Ordered` instance of the elements, and its laws take no premise. Its `.under` sibling orders by a test `ordering : A -> A -> 𝔹` given to it, which answers whether its first argument may come first, for an order that is not the instance's (descending, by a key); the laws of a `.under` take the totality and the transitivity of `ordering` as premises. `List.Proposition.Precedes` and `List.Proposition.Sorted` take their order as an argument.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.sorted.insert` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (a : A) (l : ℒ[A]), ℒ[A]` | `a` put into the sorted `l` in front of the first element above it, also where `l` holds `a` already: `3` into `1 :: 3 :: 5 :: []` gives `1 :: 3 :: 3 :: 5 :: []` |
| `List.sorted.insert.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (a : A) (l : ℒ[A]), ℒ[A]` | the same, with `ordering` for the order |
| `List.sorted.merge` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), ℒ[A]` | `l1` and `l2`, both sorted, merged into one sorted list; of two equal elements the one of `l1` first |
| `List.sorted.merge.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (l1 : ℒ[A]) (l2 : ℒ[A]), ℒ[A]` | the same, with `ordering` for the order |
| `List.sort.insertion` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l : ℒ[A]), ℒ[A]` | the elements of `l`, which may stand in any order, put in order by insertion sort: each is inserted in its place among those sorted before it |
| `List.sort.insertion.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (l : ℒ[A]), ℒ[A]` | the same, with `ordering` for the order |
| `List.sort.merge` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l : ℒ[A]), ℒ[A]` | the elements of `l`, which may stand in any order, put in order by merge sort: sorted runs are merged two by two; faster than insertion sort |
| `List.sort.merge.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (l : ℒ[A]), ℒ[A]` | the same, with `ordering` for the order |
| `List.sort.merge.step` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l : ℒ[A]) (s : ℒ[ℒ[A]]), ℒ[ℒ[A]]` | the step of the merge sort: `l`, a sorted run, added to the stack `s` of runs as a carry to a binary number: an empty place takes it, a full one is merged with it and the merge passed on; `(1 :: [])` added to `(2 :: []) :: []` gives `[] :: (1 :: 2 :: []) :: []` |
| `List.sort.merge.step.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (l : ℒ[A]) (s : ℒ[ℒ[A]]), ℒ[ℒ[A]]` | the same, with `ordering` for the order |
| `List.get.maximum` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l : ℒ[A]), Option A` | the greatest element of `l`, `None` on `[]` |
| `List.get.maximum.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (l : ℒ[A]), Option A` | the same, with `ordering` for the order |
| `List.get.minimum` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l : ℒ[A]), Option A` | the least element of `l`, `None` on `[]` |
| `List.get.minimum.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (l : ℒ[A]), Option A` | the same, with `ordering` for the order |
| `List.precedes` | `l1 \precedes l2` | `l1 ≺ l2` | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝔹` | whether `l1` comes before `l2`: `[]` before any other list, then by the first elements, the rests compared only where the first elements are equal |
| `List.precedes.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝔹` | the same, with `ordering` for the order: the rests are compared only where `ordering` answers `true` on the first elements both ways |
| `Ordered.precedes_or_equal_to` | `l1 \precedes_or_equal_to l2` | `l1 ⪯ l2` | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝔹` | whether `l1` comes before `l2` or is equal to it (`Ordered`) |
| `Ordered.succeeds` | `l1 \succeeds l2` | `l1 ≻ l2` | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝔹` | whether `l2` comes before `l1` (`Ordered`) |
| `Ordered.succeeds_or_equal_to` | `l1 \succeeds_or_equal_to l2` | `l1 ⪰ l2` | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝔹` | whether `l2` comes before `l1` or is equal to it (`Ordered`) |
| `Ordered.compare` | `l1 <=> l2` | `l1 ⇔ l2` | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), Comparison` | `Comparison.Less` where `l1` comes before `l2`, `Comparison.Equal` where the two are equal, `Comparison.Greater` otherwise (`Ordered`) |
| N/A | `\min l1 ... ln` | `⨅ l1 ... ln` | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) ... (ln : ℒ[A]), ℒ[A]` | the one of two lists or more that comes first (`Ordered`): `\min l1 l2 l3` is `\min l1 (\min l2 l3)` |
| N/A | `\max l1 ... ln` | `⨆ l1 ... ln` | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) ... (ln : ℒ[A]), ℒ[A]` | the one of two lists or more that comes last (`Ordered`): `\max l1 l2 l3` is `\max l1 (\max l2 l3)` |

**A sorted list as a set.** Each takes lists sorted by the order of the elements and gives one.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.sorted.insert_if_absent` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (a : A) (l : ℒ[A]), ℒ[A]` | `a` put in its place in the strictly increasing `l`, and `l` itself where it holds `a`: `4` into `1 :: 3 :: 5 :: []` gives `1 :: 3 :: 4 :: 5 :: []`, `3` gives `1 :: 3 :: 5 :: []` |
| `List.sorted.remove` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (a : A) (l : ℒ[A]), ℒ[A]` | `l` without `a` |
| `List.sorted.union` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), ℒ[A]` | the elements of `l1` or of `l2` |
| `List.sorted.intersection` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), ℒ[A]` | the elements of both `l1` and `l2` |
| `List.sorted.difference` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l1 : ℒ[A]) (l2 : ℒ[A]), ℒ[A]` | the elements of `l1` that are not in `l2` |
| `List.sorted.deduplicate` | N/A | N/A | `∀ (A : 𝒰) (E : Comparable A) (l : ℒ[A]), ℒ[A]` | `l` with each run of equal neighbors kept once |

**Tests.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.belongs_to` | N/A | N/A | `∀ (A : 𝒰) (E : Comparable A) (a : A) (l : ℒ[A]), 𝔹` | whether `a ∈ l`, each element compared with `a` by `==` |
| `Membership.BelongsTo` | `a \in l` | `a ∈ l` | `∀ (A : 𝒰) (a : A) (l : ℒ[A]), 𝒰ₚ` | the proposition that `a` is an element of `l` (`Membership`), which `List.belongs_to` decides |
| N/A | `a \notin l` | `a ∉ l` | `∀ (A : 𝒰) (a : A) (l : ℒ[A]), 𝒰ₚ` | the proposition that `a` is no element of `l` |
| `Membership.BelongsTo` | `l \ni a` | `l ∋ a` | `∀ (A : 𝒰) (l : ℒ[A]) (a : A), 𝒰ₚ` | `a ∈ l`, the list written first |
| N/A | `l \notni a` | `l ∌ a` | `∀ (A : 𝒰) (l : ℒ[A]) (a : A), 𝒰ₚ` | `a ∉ l`, the list written first |
| `Sized.test.empty` | N/A | N/A | `∀ (A : 𝒰) (l : ℒ[A]), 𝔹` | whether `l` has no element (`Sized`) |
| `Sized.test.not.empty` | N/A | N/A | `∀ (A : 𝒰) (l : ℒ[A]), 𝔹` | whether `l` has an element (`Sized`) |
| `List.test.any` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (l : ℒ[A]), 𝔹` | whether some element of `l` passes `p` |
| `List.test.all` | N/A | N/A | `∀ (A : 𝒰) (p : A -> 𝔹) (l : ℒ[A]), 𝔹` | whether every element of `l` passes `p` |
| `List.test.distinct` | N/A | N/A | `∀ (A : 𝒰) (D : 𝕊ᵈ A) (l : ℒ[A]), 𝔹` | whether no two elements of `l` are related by the equivalence that `==` decides |
| `List.test.bounded` | N/A | N/A | `∀ (A : 𝒰) (n : ℕ₀) (l : ℒ[A]), 𝔹` | whether `l` has at most `n` elements, `n` a binary number (`Nat0.Fast`); it reads no more than `n + 1` elements |
| `List.test.sorted` | N/A | N/A | `∀ (A : 𝒰) (O : Ordered A) (l : ℒ[A]), 𝔹` | whether no element of `l` precedes the element before it, in the order of the elements: `true` on `1 :: 2 :: 2 :: 5 :: []`, `false` on `1 :: 3 :: 2 :: []`; it compares each element with the next one only |
| `List.test.sorted.under` | N/A | N/A | `∀ (A : 𝒰) (ordering : A -> A -> 𝔹) (l : ℒ[A]), 𝔹` | whether each element of `l` passes `ordering` with the element after it: with `≺` it asks for a strictly increasing list, so it is `false` on `1 :: 2 :: 2 :: 5 :: []` |
| `List.distinct.insert` | N/A | N/A | `∀ (A : 𝒰) (D : 𝕊ᵈ A) (a : A) (l : ℒ[A]), ℒ[A]` | `a :: l`, in whatever order `l` is, or `l` itself where it holds an element related to `a`: `4` into `5 :: 1 :: 3 :: []` gives `4 :: 5 :: 1 :: 3 :: []`, `3` gives `5 :: 1 :: 3 :: []` |

**What the instances are built from.** These fill the instances behind the notations of the classes.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.equal_to` | N/A | N/A | `∀ (A : 𝒰) (tester : A -> A -> 𝔹) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝔹` | whether `l1` and `l2` are as long as each other and `tester` passes the elements at each place: `==` on lists |
| `Setoid.Decidable.equal_to` | `l1 == l2` | `l1 ≡ l2` | `∀ (A : 𝒰) (E : Comparable A) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝔹` | whether the two lists hold equal elements at each place, where the elements have `==`: `List.equal_to` with `==` for `tester` (`Comparable`) |
| `Setoid.Decidable.not_equal_to` | `l1 =/= l2` | `l1 ≢ l2` | `∀ (A : 𝒰) (E : Comparable A) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝔹` | whether the two lists differ in length or at some place (`Comparable`) |
| `List.iterator` | N/A | N/A | `∀ (A : 𝒰), Iterator ℒ[A] A` | the walk of a list by `List.head` and `List.pop` |
| `List.hash.absorb` | N/A | N/A | `∀ (A : 𝒰) (S : 𝒰) (Code : 𝒰) (H : Hasher S Code) (absorber : A -> S -> S) (l : ℒ[A]) (s : S), S` | the elements of `l` read into the state `s` by `absorber`, each after a `1` and the end marked by a `0`: `Hash` on lists |
| `Hash.digest` | N/A | N/A | `∀ (A : 𝒰) (S : 𝒰) (Code : 𝒰) (H : Hash A) (hasher : Hasher S Code) (l : ℒ[A]), Code` | the code that the hasher of state `S` gives `l` (`Hash`) |
| `Into.into` | `l \into B` | `l ▷ B` | `∀ (A : 𝒰) (B : 𝒰) (I : Into ℒ[A] B) (l : ℒ[A]), B` | `l` converted into `B`, for each `B` under "The conversions out of a list" below (`Into`) |

### Propositions

A proposition is a statement about a list. It computes nothing: a law proves it, or a hypothesis assumes it, and nothing of it is left in the extracted code. The propositions of the lists stand in `List.Proposition`, each name in capitals, and the test that answers it with a `𝔹` is named beside it.

| Proposition | Type | What it states | Its test |
|:---|:---|:---|:---|
| `List.Proposition.Bounded` | `∀ (A : 𝒰) (n : ℕ₀) (l : ℒ[A]), 𝒰ₚ` | `l` has at most `n` elements | `List.test.bounded` |
| `List.Proposition.Any` | `∀ (A : 𝒰) (P : A -> 𝒰ₚ) (l : ℒ[A]), 𝒰ₚ` | some element of `l` has the property `P` | `List.test.any` |
| `List.Proposition.All` | `∀ (A : 𝒰) (P : A -> 𝒰ₚ) (l : ℒ[A]), 𝒰ₚ` | every element of `l` has the property `P` | `List.test.all` |
| `List.Proposition.Sorted` | `∀ (A : 𝒰) (R : A -> A -> 𝒰ₚ) (l : ℒ[A]), 𝒰ₚ` | every element of `l` stands in `R` to each element after it: strictly increasing for the relation of an order, non-decreasing for its reflexive closure | `List.test.sorted` for the non-decreasing list, `List.test.sorted.under` for an order given as a test |
| `List.Proposition.Precedes` | `∀ (A : 𝒰) (R : A -> A -> 𝒰ₚ) (l1 : ℒ[A]) (l2 : ℒ[A]), 𝒰ₚ` | `l1` comes before `l2` in the order `R`, read element by element: the statement that `List.precedes` decides | `List.precedes` |

### Instances

**The classes.** Each is declared in `theories/Types/Collection/List.v`.

| Instance | Type | What it gives |
|:---|:---|:---|
| `List_emptiable` | `∀ (A : 𝒰), Emptiable ℒ[A]` | `ε` is `[]` |
| `List_sized` | `∀ (A : 𝒰), Sized ℒ[A]` | `ξ l` is `List.length l` |
| `List_membership` | `∀ (A : 𝒰), Membership ℒ[A] A` | `a ∈ l`: `a` is equal to some element of `l` |
| `List_iterable` | `∀ (A : 𝒰), Iterable ℒ[A] A` | a list walked by `List.iterator` |
| `List_functor` | `Functor List` | `⊙` is `List.map` |
| `List_applicative` | `Applicative List` | `η a` is `a :: []`, and `⊛` is `List.ap` |
| `List_monad` | `Monad List` | `⊚` is `List.bind` |
| `List_comparable` | `∀ (A : 𝒰) (E : Comparable A), Comparable ℒ[A]` | `==` by `List.equal_to` |
| `List_hash` | `∀ (A : 𝒰) [Hash A], Hash ℒ[A]` | the hash by `List.hash.absorb` |
| `List_ordered` | `∀ (A : 𝒰) (R : A -> A -> 𝒰ₚ) (O : Ordered A), Ordered (List.Proposition.Precedes R)` | `≺` by `List.precedes`, its relation `List.Proposition.Precedes R` |
| `List_concat_monoid` | `∀ (A : 𝒰), Monoid (++) []` | `++` is associative, with `[]` on either side changing nothing |
| `List_concat_cancellative` | `∀ (A : 𝒰), Cancellative (++)` | `++` cancels on either side |
| `List_length_homomorphism` | `∀ (A : 𝒰), Monoid.Homomorphism (++) [] (+) 0 List.length` | the length of `l1 ++ l2` is the sum of their lengths |

**The conversions out of a list.** `l ▷ B` converts `l` into `B`; each instance is declared in the file of `B`.

| Instance | Type | What it gives |
|:---|:---|:---|
| `List_into_menge` | `∀ (A : 𝒰) (D : 𝕊ᵈ A), ℒ[A] ⇀ Menge A` | the set of the elements |
| `List_into_menge_ordered` | `∀ (A : 𝒰) (O : Ordered A), ℒ[A] ⇀ Menge.Ordered A` | the same, in a sorted set |
| `List_into_menge_avl` | `∀ (A : 𝒰) (O : Ordered A), ℒ[A] ⇀ Menge.Avl A` | the same, in a balanced tree |
| `List_into_multiset` | `∀ (A : 𝒰) (D : 𝕊ᵈ A), ℒ[A] ⇀ Multiset A` | the elements with their counts |
| `List_into_multiset_ordered` | `∀ (A : 𝒰) (O : Ordered A), ℒ[A] ⇀ Multiset.Ordered A` | the same, in a sorted map |
| `List_into_multiset_avl` | `∀ (A : 𝒰) (O : Ordered A), ℒ[A] ⇀ Multiset.Avl A` | the same, in a balanced tree |
| `List_into_map` | `∀ (K : 𝒰) (V : 𝒰) (D : 𝕊ᵈ K), ℒ[K ∏ V] ⇀ Map K V` | the pairs as a map, of two pairs at one key the later |
| `List_into_map_avl` | `∀ (K : 𝒰) (V : 𝒰) (O : Ordered K), ℒ[K ∏ V] ⇀ Map.Avl K V` | the same, in a balanced tree |
| `List_into_map_ordered` | `∀ (K : 𝒰) (V : 𝒰) (O : Ordered K) (OV : Ordered V), ℒ[K ∏ V] ⇀ Map.Ordered K V` | the same, in a sorted map |
| `List_into_graph_directed` | `∀ (K : 𝒰) (O : Ordered K), ℒ[K ∏ K] ⇀ Graph.Directed K` | the pairs as edges, their ends as vertices |
| `List_into_option_list_fixed` | `∀ (n : ℕ₀) (A : 𝒰), ℒ[A] ⇀ Option ℒⁿ[A]` | the list as one of length `n`, `None` for another length |
| `List_into_ascii_string` | `ℒ[Ascii] ⇀ Ascii.String` | the characters as a text |
| `List_into_utf8_string` | `ℒ[Utf8] ⇀ Utf8.String` | the characters as a text |
| `List_Byte_into_option_utf8` | `ℒ[Byte] ⇀ Option Utf8` | the one character the bytes spell, `None` where they spell no single character |
| `List_Byte_into_option_utf8_string` | `ℒ[Byte] ⇀ Option Utf8.String` | the text the bytes spell, `None` where they spell none |

```
From Principia Require Import All.

Local Open Scope principia_nat0_scope.

Compute ((1 :: 2 :: []) ++ (3 :: []))%list.        (* 1 :: 2 :: 3 :: [] *)
Compute List.head (1 :: 2 :: [])%list.              (* Some 1 *)
Compute List.sort.merge (3 :: 1 :: 2 :: [])%list.   (* 1 :: 2 :: 3 :: [] *)
```

---

## List.Plus

- **The problem.** The greatest element of a list exists only when the list is not empty, so on a `List` it is an `Option`. Where a sequence is known to hold something, that `Option` is noise in every proof that uses it.
- **The type.** `ℒ⁺[A]`, in `theories/Types/Collection/List/Plus.v`, is a list of one element or more: `[a]`, or an element before such a list, `a :: x`, under the key `%list_plus`. The constructors are `List.Plus.Singleton` and `List.Plus.Cons`. The name is that of the Kleene plus.
- **The ends are total.** `List.Plus.head (5 :: 6 :: [7])` is `5`, with no `Option`, and so are `List.Plus.last`, `List.Plus.get.maximum` and `List.Plus.get.minimum`.
- **Its length is a `Nat.Fast`**, the binary number with no zero.
- **As a `List` does,** it is a `Monad`: `η a` is `[a]`, and `fs ⊛ xs` and `m ⊚ f` stay non-empty. It is ordered as the list of its elements, `x ≺ y`, and `++` cancels on either side.
- **`x ▷ ℒ[A]`** gives the same elements as a `List`.

```
From Principia Require Import All.

Local Open Scope principia_nat0_scope.

Compute List.Plus.head (5 :: 6 :: [7])%list_plus.      (* 5 *)
Compute List.Plus.get.maximum (3 :: 1 :: [2])%list_plus.   (* 3 *)
```

---

## List.Fixed

- **The problem.** The coordinates of a point in three dimensions, a row of a table of fixed width: a list whose length is part of its type, so that a function on it never meets a list of another length.
- **The type.** `ℒⁿ[A]`, in `theories/Types/Collection/List/Fixed.v`, is empty, `List.Fixed.Nil`, where `n` is `0`, and otherwise an element before a list of one element fewer, `List.Fixed.Cons`. Each constructor carries the proof that `n` fits it (`Nat0.Proposition.Zero n`, `Nat0.Proposition.Positive n`), so a list of another length cannot be built.
- **The operations.** `f ⊙ x` changes every element and keeps the length. `List.Fixed.get i x` gives the element at place `i`, `None` past the end. `x ▷ ℒ[A]` gives the elements as a `List`, and `l ▷ Option ℒⁿ[A]` answers `None` for a list of any other length. `ξ x` is `n` itself. `==`, `∈`, `Hash` and `≺` read the list of the elements.
- **Written as a tuple.** A value is written `(1, 2, 3)%list_fixed`, one element with a comma after it, `(1, )%list_fixed`, and none `( )%list_fixed`; the type fixes the length.
- **Place by place.** `List.Fixed.repeat n a` holds `n` copies of `a`, and is `η a`: `fs ⊛ xs` applies each function to the element at its place, an `Applicative` that keeps the length.
- **Proofs.** `match ... by List.Fixed.induction` goes through a list of any length; a `match` takes apart a list of a given length without solving for it.
- **`Array`** is its name in `theories/Coding/Structure/Array.v`, which names `List.Fixed.repeat` `Array.make` and adds `Array.set i b x`.

```
From Principia Require Import All.

Local Open Scope principia_nat0_scope.

Compute (1 :: 2 :: [])%list ▷ Option ℒ²[ℕ₀].   (* Some of the list 1, 2 *)
Compute (1 :: 2 :: [])%list ▷ Option ℒ³[ℕ₀].   (* None *)
```

---

## List.Heterogeneous

- **The problem.** A record of a name, an age and a flag holds a fixed number of values of different types. A list cannot hold them, and a nested `Product` has to be written anew for each number of places.
- **The type.** `[A × B × ...]`, in `theories/Types/Collection/List/Heterogeneous.v`, holds one element of each of the types, in order: `[A × ]` with one type, `[]` with none, and `[types]`, with no comma, for a list `types` of types. A value is written as a tuple under the key `%list_heterogeneous`: `(1, true)`, one element with a comma after it, `(1, )`, and none `( )`; `a :: x` puts `a` in front of a heterogeneous list `x`. The constructors are `List.Heterogeneous.Nil` and `List.Heterogeneous.Cons`.
- **The operations.** `List.Heterogeneous.get i x` gives the element at place `i`, of the type `List.Heterogeneous.Element i types`. `ξ x` is the number of types in `types`. `List.Heterogeneous.concat` joins two, and `List.Heterogeneous.split` takes them apart again. `represent.product` and `interpret.product` go between a list of two places and a pair.
- **Nesting and the classes.** A heterogeneous list may hold another one. `==`, `Hash` and `≺` (first elements first) read it when each of its types has them.
- **What it does not say.** That an element is in it: its places have different types, so it has no membership and no `⊙`.
- **`Tuple`** is its name in `theories/Coding/Structure/Tuple.v`, which adds `Tuple.first` and `Tuple.rest`.

```
From Principia Require Import All.

Local Open Scope principia_nat0_scope.

Definition x : [ℕ₀ × 𝔹] := (1, true)%list_heterogeneous.

Compute List.Heterogeneous.get 1 x.   (* Some true *)
Compute (x == x).                     (* true *)
```

---

## The lists side by side

| | `ℒ[A]` | `ℒ⁺[A]` | `ℒⁿ[A]` | `[A × B × ...]` |
|:---|:---|:---|:---|:---|
| Length | any | one or more | exactly `n`, in the type | that of `types`, in the type |
| Elements | of type `A` | of type `A` | of type `A` | each of its own type |
| `⊙` | yes | yes | yes, the length kept | no |
| `ξ` | a `Nat0.Fast` | a `Nat.Fast` | `n`, as a `Nat0.Fast` | the number of types, as a `Nat0.Fast` |
| `∈` | yes | yes | yes | no |
| `==` | when `A` has it | when `A` has it | when `A` has it | when each type has it |
| `Hash`, `≺` | when `A` has it | when `A` has it | when `A` has it | when each type has it |
| `η`, `⊛` | yes | yes | yes, place by place | no |
| `⊚` | yes | yes | no | no |
| `++` cancels | yes | yes | no `++` | no `++` |
| A value written | `(1 :: 2 :: [])%list` | `(1 :: [2])%list_plus` | `(1, 2)%list_fixed` | `(1, true)%list_heterogeneous` |
| Name in `Coding/Structure` | `Stack` (at its head) | none | `Array` | `Tuple` |

---

*Last revision: 2026-12-21*
