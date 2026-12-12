<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Sets

A set holds each element once, in no order of its own: the vertices a search has visited, the keywords of a language, the divisors of a number. `theories/Types/Collection/Menge.v` and `theories/Types/Collection/Menge/` hold the sets, and `From Principia Require Import Types.Collection.All` brings them. `Menge` is the word Georg Cantor used for a set; `Set` is a keyword of Rocq.

Back to [Collections](../../collections.md).

- **The problem.** A list that stands for a set has to be kept free of repeats by every operation, and it is searched from its head; a search tree finds an element faster, but needs an order and takes a shape that depends on the order of the insertions.
- **The sets.** `Menge A` holds a list, for elements that can only be told equal or not. `Menge.Avl A` holds an AVL tree, for ordered elements, and is the fastest to change. `Menge.Ordered A` holds the canonical tree of its elements, so that one set is one value and the sets are ordered themselves. The three have the operations `empty`, `insert`, `remove`, `filter`, `union`, `intersection`, `difference`, `size`, `fold`, `test.member`, `test.included` and the two conversions with lists, under their own prefix, and the laws of `Menge` with the same names. The table at the end of this page sets them side by side. `\empty` is the empty set of the type the context expects.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition s := Menge.Avl.convert.from.list (3 :: 1 :: 3 :: 2 :: [])%list.
Compute Menge.Avl.convert.into.list s.                     (* (1 :: 2 :: 3 :: [])%list *)
Compute Menge.Avl.test.member 2 s.                         (* true *)
Compute (s == Menge.Avl.convert.from.list (2 :: 1 :: 3 :: [])%list).
                                                           (* true *)
```

---

## Menge

- **The problem.** Some values have no order: sets of sets, or values compared by an equivalence that is not `=`. A search tree needs an order to choose a branch, and with only a test of equality no structure finds an element faster than reading a list.
- **The type.** `Menge A` needs of `A` only a `Setoid.Decidable R`: an equivalence `R` and the test `==` that decides it. It holds a list of which no two elements are related by `R`, together with the proof of it.
- **The operations.** `Menge.empty`, `Menge.insert a s`, `Menge.remove a s`, `Menge.filter p s`, `Menge.union`, `Menge.intersection`, `Menge.difference`, and `Menge.test.member a s`, which asks whether `s` holds an element related to `a`; each reads the list, in time linear in its length. A law about `Menge.filter p s` takes the premise that `p` gives related values the same answer.
- **Writing a set.** The scope `%menge` gives the notations of `%menge_ordered`: `{}`, `{ 3, 1, 3 }`, `s ++ t`, `s ** t`, `s -- t`, and the words `\union`, `\intersection` and `\difference`.
- **Comparing sets.** `s == t` decides whether two sets hold the same elements, which `Menge.Equivalent s t` states, so a `Menge` of `Menge`s holds no two sets with the same elements: `{ { 1, 2 }, { 2, 1 } }` holds one. The inclusion `Menge.Included s t` is a preorder, with the intersection, the union and `{}` as a distributive lattice bounded below: `(s [= t)%lattice` reads it.
- **The sets of `Unit` are `Bool`.** `Unit` has one value, so a set of it is empty or holds that value. `Menge.convert.into.bool` and `Menge.convert.from.bool` turn the one into `false` and the other into `true` and back, and the operations agree: the union of two such sets is `\or`, the intersection `\and`, the difference `\nimplies`, and inclusion `\implies` (`Menge.Law.conversion.bool.union` and its siblings).
- **What it does not say.** That two sets with the same elements are `=`: the list inside keeps the order of the insertions. A `Menge` has no order and no `Hash` of its own, since both would read the order of the list.

---

## Menge.Avl

- **The type.** `Menge.Avl A`, in `theories/Types/Collection/Menge/Avl.v`, holds a `Map.Avl A \Unit`: an AVL tree of its elements, each given the one value of `Unit`. The elements need an `Ordered` instance.
- **The operations.** `Menge.Avl.test.member a s`, `Menge.Avl.insert a s` and `Menge.Avl.remove a s` follow one path of the tree, in time logarithmic in its size. `Menge.Avl.union` and `Menge.Avl.intersection` put the elements of one set into the other, or keep those the other holds; `Menge.Avl.difference` keeps the elements of the first set that the second does not hold. `Menge.Avl.minimum`, `maximum`, `floor` and `ceiling` follow one path, as for `Menge.Ordered`. `Menge.Avl.convert.into.list` gives the elements in increasing order.
- **Comparing sets.** `s == t` compares the elements in increasing order, not the trees, and decides `Menge.Avl.Equivalent s t`: the same elements in both (`Menge.Avl.Law.equality.reflection`). `Hash` reads the elements in increasing order, so two equivalent sets have one hash. The inclusion, the intersection, the union and the empty set make a distributive lattice bounded below.
- **What it does not say.** That two sets with the same elements are `=`. An AVL tree takes its shape from the order of the insertions, so one set can sit in two trees; the laws of each operation hold up to `Menge.Avl.Equivalent`, as its `congruence` laws state. It has no order on the sets. The scope `%menge_avl` gives the notations of `%menge_ordered`: `{}`, `{ 3, 1, 3 }`, `s ++ t`, `s ** t`, `s -- t`, and the words `\union`, `\intersection` and `\difference`.

---

## Menge.Ordered

- **The type.** `Menge.Ordered A` holds the [`Tree.Canonical`](../../collections.md#treecanonical) of its elements, whose shape the elements fix, so two sets with the same elements are `=`.
- **The operations.** `Menge.Ordered.empty` is the set of nothing, `Menge.Ordered.insert a s` and `Menge.Ordered.remove a s` change one element, and `Menge.Ordered.test.member a s` searches along one path of the tree. `Menge.Ordered.union`, `Menge.Ordered.intersection`, `Menge.Ordered.test.included`, etc., stand in the same file. `Menge.Ordered.convert.into.list` gives the elements in order. A change builds the tree again from the list of the elements, in time linear in their number.
- **Writing a set.** The scope `%menge_ordered` gives a set notations of its own. `{}` is the empty set, and `{ 3, 1, 3 }` is the set of `1` and `3`. `s ++ t` is the union, `s ** t` the intersection and `s -- t` the difference. The words `s \union t`, `s \intersection t` and `s \difference t` mean the same, and Rocq prints the symbols. Where a set is expected, the notations need no `%menge_ordered`, and the order of the set comes from the expected type: `Definition s : Menge.Ordered \Nat0 := { 3%n0, 1%n0, 2%n0 }.` Beside `=` and `==`, which expect no type of their own, they do: `({ 1%n0, 2%n0 } == { 2%n0, 1%n0 })%menge_ordered`.
- **Lookups by position.** `Menge.Ordered.floor a s` is the greatest element at or below `a`, and `Menge.Ordered.ceiling a s` the least element at or above `a`. `Menge.Ordered.minimum s` and `Menge.Ordered.maximum s` are the two ends. Each answers `None` where no element fits, and each follows one path of the tree.
- **Comparing sets.** `s == t` decides whether two sets hold the same elements, which is when `s = t`. Two sets are ordered as the lists of their elements, so `\precedes`, `<=>`, `\min` and `\max` compare them. The inclusion `Menge.Ordered.Included s t` is a partial order, with the intersection, the union and `{}` as a distributive lattice bounded below: `(s [= t)%lattice` reads it, see [Lattice](../../lattice.md).
- **What it does not say.** That two sets built from two lists are `=` by computation: each carries the proof of its own build. `Menge.Ordered.Law.extensionality` proves them `=` from their lists, and `==` decides it by computation.
- **A set with no tree.** `Menge.Predicate A` is a set given by the proposition its members satisfy, which may be infinite. It stands in `theories/Types/Collection/Menge/Predicate.v` and is described in [Lattice](../../lattice.md#sets-given-by-a-predicate).

---

## The sets side by side

| | `Menge A` | `Menge.Avl A` | `Menge.Ordered A` |
|:---|:---|:---|:---|
| Elements need | `Setoid.Decidable R` | `Ordered` | `Ordered` |
| Inside | a list with no two related elements | `Map.Avl A \Unit`, an AVL tree | the canonical tree of the elements |
| One set, one value | no: the list follows the order of the insertions | no: the shape follows the order of the insertions | yes |
| `test.member` | linear | logarithmic | logarithmic |
| `insert`, `remove` | linear | logarithmic | linear, the tree built again |
| `==` decides | `Menge.Equivalent` | `Menge.Avl.Equivalent` | `=` |
| Ordered itself | no | no | yes, as the lists of the elements |
| `Hash` | no | yes, on the elements in increasing order | yes |
| Notations | `%menge` | `%menge_avl` | `%menge_ordered` |
| Laws of the operations | up to `Menge.Equivalent` | up to `Menge.Avl.Equivalent` | up to `=` |
| Instances | `Setoid.Decidable`, `Equivalence`, `Iterable`, `Sized`, `Container`, and the lattices of `intersection` and `union` | `Setoid.Decidable`, `Equivalence`, `Iterable`, `Sized`, `Container`, `Hash`, and the lattices of `intersection` and `union` | `Comparable`, `Ordered`, `Hash`, `Iterable`, `Sized`, `Container`, `Order.Partial` of `Included`, and the lattices of `intersection` and `union` |

---

*Last revision: 2026-12-12*
