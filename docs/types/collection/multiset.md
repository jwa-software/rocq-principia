<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Multisets

A multiset holds each element some number of times: the words of a text with how often each occurs, the prime factors of a number with their powers. `theories/Types/Collection/Multiset.v` and `theories/Types/Collection/Multiset/` hold the multisets, and `From Principia Require Import Types.Collection.All` brings them.

Back to [Collections](../../collections.md).

- **The problem.** A set forgets how often an element occurs, and a list remembers an order nobody asked for: a list with repeats answers "how often" only by walking all of it.
- **What a multiset promises.** `count a x` is how many times `a` occurs, `0` for an element the multiset does not hold. Every operation is stated by what it does to the counts: `insert` adds one occurrence and `remove` takes one away, `union` adds the counts, `intersection` takes the lesser and `supremum` the greater, and `difference` subtracts, down to zero.
- **The same operations everywhere.** The three multisets below have the same operations and the same laws, under their own prefix: `Multiset.count`, `Multiset.Avl.count`, `Multiset.Ordered.count`. Each stores a count as a `Nat.Fast`, so a stored count is never zero, and answers `count` and `size` as a `Nat0.Fast`. Each is written `{ 1, 1, 2 }` under its key, `%multiset`, `%multiset_avl` or `%multiset_ordered`, a repeated element counting once more, and `{}` is the empty one.
- **What a multiset costs.** Each multiset stores its counts in a structure of its own, and the structure decides what is fast and what `==` means. The table at the end of this page sets them side by side.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition x := (1 :: 2 :: 1 :: [])%list \into Multiset.Avl \Nat0.
Compute Multiset.Avl.count 1 x.                           (* 10%nat0_fast, two *)
Compute Multiset.Avl.count 3 x.                           (* 0%nat0_fast *)
Compute \cardinality x.                                   (* 11%nat0_fast, three *)
```

---

## Multiset

- **The problem.** `Multiset.Avl` and `Multiset.Ordered` need elements that can be put in order. Some elements can only be told equal or not: sets, or values read up to an equivalence, such as words compared without regard to case.
- **The type.** `Multiset A`, in `theories/Types/Collection/Multiset.v`, holds a list of pairs, each an element and its count, together with the proof that no two of its elements are related. The elements need a `Setoid.Decidable R` instance: an equivalence `R` that `==` decides.
- **Related elements.** `Multiset.count a x` adds the counts of the elements of `x` related to `a`, so two related elements have one count (`Multiset.Law.counting.respect`). A test given to `Multiset.filter` must give related elements one answer for `Multiset.Law.filtering.specification` to hold.
- **Equality.** `x == y` tests that each multiset is included in the other, and decides `Multiset.Proposition.EquivalentTo x y`, which states that every element has the same count in both (`Multiset.Law.equality.reflection`).
- **What it does not say.** That two multisets with the same counts are equal by `=`: the list keeps the order of the insertions, so one multiset can sit in two lists. The laws of each operation hold up to `Multiset.Proposition.EquivalentTo`, as its `congruence` laws state. And it is not fast: every count walks the list.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition u : Multiset \Nat0 := (3 :: 1 :: 3 :: [])%list \into Multiset \Nat0.
Compute Multiset.count 3 u.                               (* 10%nat0_fast, two *)
Compute (u == ((1 :: 3 :: 3 :: [])%list \into Multiset \Nat0)).
                                                          (* true *)
```

---

## Multiset.Avl

- **The type.** `Multiset.Avl A`, in `theories/Types/Collection/Multiset/Avl.v`, holds a `Map.Avl A \Nat.Fast`: an AVL tree of pairs, each an element and its count. The elements need an `Ordered` instance.
- **The operations.** `Multiset.Avl.count a x` looks `a` up in the tree. `insert` and `remove` change one count. `union`, `supremum` and `intersection` are the union and the intersection of the maps, with `(\add)`, `(\max)` and `(\min)` merging the two counts of an element; `difference` walks the pairs of the first multiset and keeps each element whose count stays positive.
- **Equality.** `x == y` compares the pairs in the order of their elements, not the trees, and decides `Multiset.Avl.Proposition.EquivalentTo x y`: every element has the same count in both (`Multiset.Avl.Law.equality.reflection`).
- **What it does not say.** That two multisets with the same counts are equal by `=`. An AVL tree takes its shape from the order of the insertions, so one multiset can sit in two trees; the laws of each operation hold up to `Multiset.Avl.Proposition.EquivalentTo`.

---

## Multiset.Ordered

- **The problem.** One multiset in two AVL trees is two values, so a proof about `Multiset.Avl` keeps carrying `Multiset.Avl.Proposition.EquivalentTo`. A multiset that is itself a key of a map, or an element of an ordered set, needs `==` to be `=` and needs an order of its own.
- **The type.** `Multiset.Ordered A`, in `theories/Types/Collection/Multiset/Ordered.v`, holds a `Map.Ordered A \Nat.Fast`: the canonical tree of its pairs. The elements need an `Ordered` instance.
- **One multiset, one value.** The shape of a canonical tree depends on the number of its pairs only, so two multisets with the same counts are the same tree: `Multiset.Ordered.Law.equality.extensionality` states that they are equal by `=`. The tree carries proofs, which differ from one construction to another, so the equation is a law and not a computation; `==` decides it (`Multiset.Ordered.Law.equality.reflection`).
- **Equality and order.** `x \precedes y` compares the lists of the pairs lexicographically. `x \included_in y`, every count of `x` at most that of `y`, is a partial order. The multiset is `Comparable`, `Ordered` and `Hash`.
- **What it does not say.** That it is fast to change. `insert` and `remove` build the canonical tree again, at a cost in the number of its elements; `Multiset.Avl` takes the logarithm of it.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition o := (3 :: 1 :: 3 :: [])%list \into Multiset.Ordered \Nat0.
Compute o \into \List[\Nat0].                               (* 1 :: 3 :: 3 :: [] *)
Compute (o == ((3 :: 3 :: 1 :: [])%list \into Multiset.Ordered \Nat0)).
                                                          (* true *)
```

---

## The multisets side by side

With `n` and `m` the numbers of distinct elements of the multisets involved, and `k` the length of a list:

| | `Multiset A` | `Multiset.Avl A` | `Multiset.Ordered A` |
|:---|:---|:---|:---|
| Elements need | `Setoid.Decidable R` | `Ordered` | `Ordered` |
| Inside | a list of pairs, an element and its count | `Map.Avl A \Nat.Fast` | `Map.Ordered A \Nat.Fast`, the canonical tree |
| One multiset, one value | no: the list follows the order of the insertions | no: the shape follows the order of the insertions | yes: the shape follows the number of pairs |
| `count`, `belongs_to` | O(n) | O(log n) | O(log n) |
| `insert`, `remove` | O(n) | O(log n) | O(n), the tree built again |
| `union x y`, `supremum x y` | O(m (n + m)), each pair of `y` put into `x` | O(m log (n + m)), each pair of `y` put into `x` | O(n + m), one merge of the two lists |
| `intersection x y` | O(n (n + m)), each element of `x` counted in both | O(n (log m + log n)) | O(n + m), one merge of the two lists |
| `difference x y` | O(n (n + m)) | O(n (log m + log n)) | O((n + m) log (n + m)) |
| `size`, `m \into \List[A]` | O(n) | O(n) | O(n) |
| `l \into` the multiset | O(k n) | O(k log n) | O(k n) |
| `x == y` | O(n (n + m)), an inclusion each way | O(n + m), on the two lists of pairs | O(n), on the two trees |
| `==` decides | `Multiset.Proposition.EquivalentTo`: the same count for every element | `Multiset.Avl.Proposition.EquivalentTo`: the same count for every element | `=` |
| Ordered itself | no | no | yes, lexicographically on the pairs |
| Laws of the operations | up to `Multiset.Proposition.EquivalentTo` | up to `Multiset.Avl.Proposition.EquivalentTo` | up to `=` |
| Instances | `Setoid.Decidable`, `Setoid`, `Iterable`, `Sized`, `Membership`, `Inclusion`, and the lattices of `intersection` and `supremum` | `Setoid.Decidable`, `Setoid`, `Iterable`, `Sized`, `Membership`, `Inclusion`, and the lattices of `intersection` and `supremum` | `Comparable`, `Ordered`, `Hash`, `Iterable`, `Sized`, `Membership`, `Inclusion`, `Order.Partial` of `\included_in`, and the lattices of `intersection` and `supremum` |

---

*Last revision: 2026-12-21*
