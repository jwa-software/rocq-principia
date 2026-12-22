<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Collections

A collection holds several values of one type: a list, a tree, a set, a map. `theories/Types/Collection/` holds them, one family per file, and `From Principia Require Import Types.Collection.All` brings them.

- **Membership is a proposition and a test.** `<Type>.Proposition.BelongsTo a c` states that `a` is an element of `c`, each type in its own words: `List.Proposition.BelongsTo a l`, `Menge.Proposition.BelongsTo a s`. `a \belongs_to c` computes the answer, a `Bool`, whatever collection `c` is, where the elements can be compared; it is the method of the class `Membership`, and `<Type>.belongs_to` the function behind it. A law such as `List.Law.membership.reflection` ties the two.
- **Inclusion is stated and tested the same way.** `<Type>.Proposition.IncludedIn s t` states that what `s` holds is in `t`, for the sets, the maps and the multisets: every element, every pair, every count at most that of `t`. `s \included_in t` computes the answer, the method of the class `Inclusion`, with `<Type>.included_in` the function behind it, and `<Type>.Law.inclusion.specification` spells the proposition out.
- **A count or a position is a binary number**, a `Nat0.Fast`, so that no count is walked one unit at a time: `\cardinality c`, `List.get`.
- **An order is the element type's.** A sorted collection reads the `Ordered` instance of the type of its elements or keys, `Menge.Ordered \Nat0`, and a sort takes a test `ordering`.
- **The laws of a type stand in its file**, in its module `Law`, under the noun of each operation: `List.Law.concatenation.associativity` in `theories/Types/Collection/List.v`. `Search _ inside List.Law.concatenation.` lists the laws of one operation.

```
From Principia Require Import Coding.All.

Local Open Scope principia_list_scope.
Local Open Scope principia_nat0_scope.

Definition l : \List[\Nat0] := 3 :: 1 :: 2 :: [].

Compute (\increment) \map l.                               (* 4 :: 2 :: 3 :: [] *)
Compute List.fold.right (\add) 0 l.                          (* 6 *)
Compute List.head l.                                         (* Some 3 *)
Compute List.sort.merge l.                                  (* 1 :: 2 :: 3 :: [] *)

Definition s := l \into Menge.Ordered \Nat0.
Compute s \into \List[\Nat0].                              (* 1 :: 2 :: 3 :: [] *)
Compute (s ++ { 5, 4 })%menge_ordered \into \List[\Nat0].  (* 1 :: 2 :: 3 :: 4 :: 5 :: [] *)
Compute Menge.Ordered.belongs_to 3 s.                       (* true *)
Compute Menge.Ordered.floor 4 s.                             (* Some 3 *)

Definition m : Map.Avl \Nat0 \Bool := { 2 \mapsto false, 1 \mapsto true }%map_avl.
Compute Map.Avl.find 2 m.                                 (* Some false *)
Compute Map.Avl.find 4 m.                                 (* None *)
Compute Map.Avl.floor 4 m.                                (* Some (2 \product false) *)

Definition b := (1 :: 2 :: 1 :: []) \into Multiset.Avl \Nat0.
Compute Multiset.Avl.count 1 b.                              (* 10%nat0_fast, two *)
```

---

## Lists

- **The problem.** Most data is a sequence: the digits of a number, the characters of a text, the steps of a path. A sequence has an order and may repeat an element.
- **The lists.** `\List[A]` holds any sequence, `\List.Plus[A]` one of one element or more, `\List.Fixed[n, A]` one of exactly `n` elements, and `\List.Heterogeneous[types]` one whose places each have a type of their own.
- **Where they are explained.** [Lists](types/collection/list.md) describes each list, its operations and what it promises, and sets them side by side in one table.

---

## Tree.Binary

- **The problem.** A list reaches its last element through every other. A tree branches, so a path from the root to an element can be short.
- **The type.** `Tree.Binary A` is `Tree.Binary.Leaf`, which holds nothing, or `Tree.Binary.Node l a r`, the element `a` between the subtrees `l` and `r`. It has no notation.
- **The operations.** `\cardinality t` counts the elements and `Tree.Binary.height t` the levels. `t \into \List[A]` reads the tree in order: the left subtree, the element, the right subtree. `f \map t` changes every element. `Tree.Binary.mirror`, etc., stand in the same file.
- **What it does not say.** That two trees with the same elements are equal. They may differ in shape, so a statement about what a tree holds goes through `t \into \List[A]` or `Tree.Binary.Proposition.BelongsTo`, not through `=`.

---

## Tree.Bst

- **The problem.** To find an element in a plain tree, a search may have to visit every node. Where the elements stand in order, it follows one path.
- **The rule.** A search tree is a `Tree.Binary` in which, at every node, the left subtree holds what is below the element and the right subtree what is above it. `Tree.Bst` adds no type: it states the rule as the proposition `Tree.Bst.Proposition.Ordered R t`, and tests it with `Tree.Bst.test.ordered`.
- **The operations.** `Tree.Bst.belongs_to a t` searches, `Tree.Bst.insert a t` puts an element at its place, and `Tree.Bst.remove a t` takes one out. Each reads the order from the `Ordered` instance of the elements.
- **What it does not say.** That a tree keeps the rule, or stays low. A `Tree.Binary` put together by hand need not be ordered, so each law that needs the rule has it as a premise. And elements inserted in increasing order make a chain, in which a search goes through every element; `Tree.Avl` keeps its trees balanced.

---

## Tree.Avl

- **The problem.** A search tree is fast only while it is low. A tree that rebalances itself at every change stays low whatever the order of the changes.
- **The type.** An AVL tree keeps the heights of the two subtrees of every node within one of each other. `Tree.Avl A` is a type of its own, since each node stores the height of the subtree there: `Tree.Avl.Node l a r h`.
- **The rules.** `Tree.Avl.Proposition.Measured` states that every stored height is right, `Tree.Avl.Proposition.Balanced` that the heights of two siblings are equal or one apart, and `Tree.Avl.Proposition.Ordered` that the tree is a search tree. `Tree.Avl.test.valid` tests the three at once.
- **The operations.** `Tree.Avl.insert` and `Tree.Avl.remove` rebalance by rotations on the way back up, and `Tree.Avl.belongs_to` follows one path. Each operation keeps each rule.
- **Lookups by position.** `Tree.Avl.get.minimum` and `Tree.Avl.get.maximum` answer the first and the last element, and `Tree.Avl.remove.minimum` and `Tree.Avl.remove.maximum` give back the tree without it. `Tree.Avl.floor key k t` answers the element nearest to `k` from below, and `Tree.Avl.ceiling` the one nearest from above. `key` gives the part of an element that is compared, so a tree of pairs is searched by the first component of each pair.
- **Joining and splitting.** `Tree.Avl.link l a r` builds one tree from the elements of `l`, then `a`, then the elements of `r`, whatever the heights of `l` and `r`: it walks down one side of the higher tree only. `Tree.Avl.split key k t` answers three parts: the elements whose key is below `k`, the element whose key is `k` if there is one, and the elements whose key is above `k`. It walks down the one path that comparing with `k` picks and joins the pieces with `link`.
- **What it does not say.** That a tree keeps the rules by its type. A tree put together by hand may break them, so each law that needs a rule has it as a premise. `Tree.Canonical` and `Map.Avl` carry the proof with the tree.

---

## Tree.Canonical

- **The problem.** A search tree that rebalances itself takes a shape that depends on the order of its changes: inserting `1`, `2`, `3`, `4` and inserting `4`, `3`, `2`, `1` give two AVL trees of the same elements. The two are not `=`, so a collection stored in such a tree cannot use `=` to mean "the same elements".
- **The type.** `Tree.Canonical A` is a search tree whose shape its elements alone fix: the lower middle element at the root, the smaller elements in the left subtree, the greater ones in the right, each subtree built the same way. It holds the tree together with the proof that the tree is canonical, so two values with the same elements are `=`, with no axiom (`Tree.Canonical.Law.extensionality`).
- **Building.** `Tree.Canonical.build l` builds the tree of a list in one pass: `Tree.Canonical.fill` fills the shape of `n` places from left to right with the first `n` elements of the list. `Tree.Canonical.test.canonical t` tests that `t` is ordered and is the tree `build` makes of its elements, and it holds of the tree of every strictly increasing list (`Tree.Canonical.Law.building.canonicity`).
- **The operations.** `Tree.Canonical.belongs_to a t` follows one path, and a tree of `n` elements is at most as high as the base-two logarithm of `2 \mul n \add 1` (`Tree.Canonical.Law.building.height`), so a lookup takes logarithmic time. `t \into \List[A]` gives the elements in order. The type has instances of `Comparable`, `Membership`, `Sized`, `Iterable` and `Hash`; its `==` compares the trees, which is comparing the elements.
- **What it does not say.** How to change a tree. Adding or removing one element moves the shape everywhere, so a change goes through the list of the elements and builds the tree again, in time linear in the number of elements.

---

## Tree.Heap

- **The problem.** A program often needs only the element that comes first, again and again: the next job, the nearest vertex. Keeping everything sorted for that is more work than it takes.
- **The type.** A heap keeps at its root the element that comes first. `Tree.Heap A` is a leftist heap: each node stores its rank, the length of its rightmost path, and the merge of two heaps walks down that path, which stays short.
- **The operations.** `Tree.Heap.Min` keeps the least element at the root and `Tree.Heap.Max` the greatest, each with `push`, `pop` and `merge` by the order of the elements: `Tree.Heap.Min.push a h`. `Tree.Heap.peek h` reads the root, and `pop` gives back the heap without it. Another order is given by `.under`: `Tree.Heap.Min.push.under ordering a h`.
- **What it does not say.** That the other elements are in order: `h \into \List[A]` lists them as the tree holds them, which is not sorted.

---

## Sets

- **The problem.** A set holds each element once, in no order of its own. A list that stands for one has to be kept free of repeats and is searched from its head.
- **The sets.** `Menge A` holds a list, for elements that can only be told equal or not. `Menge.Avl A` holds an AVL tree, for ordered elements. `Menge.Ordered A` holds the canonical tree of its elements, so that one set is one value and the sets are ordered themselves.
- **Where they are explained.** [Sets](types/collection/menge.md) describes each set, what its operations cost and what its `==` means, and sets them side by side in one table.

---

## Maps

- **The problem.** A table gives a value for a key: the age of a person, the successors of a vertex. A list of pairs can hold a key twice and is searched from its head.
- **The maps.** `Map K V` holds the pairs in a list, for keys that can only be told equal or not. `Map.Avl K V` holds the pairs in an AVL tree, with no key twice, and `Map.Avl.Annotated` reads a map whose values lie in a semiring as a function on every key. `Map.Ordered K V` holds them in the canonical tree of its pairs, so that one mapping is one value and the map is ordered itself.
- **Where they are explained.** [Maps](types/collection/map.md) describes each map, what its operations cost and what its `==` means, and sets them side by side in one table.

---

## Multisets

- **The problem.** A set forgets how often an element occurs, and a list remembers an order nobody asked for. Counting needs the first without the second.
- **The multisets.** `Multiset A` holds each element with its count in a list, for elements that can only be told equal or not. `Multiset.Avl A` holds them in an AVL tree, and `Multiset.Ordered A` in the canonical tree of its pairs, so that one multiset is one value and the multiset is ordered itself. The three share their operations and their laws: each operation is stated by what it does to the counts.
- **Where they are explained.** [Multisets](types/collection/multiset.md) describes each multiset, what its operations cost and what its `==` means, and sets them side by side in one table.

---

## Graphs

- **The problem.** Things that depend on each other, tasks, modules, places joined by roads, are vertices with edges between them, and the questions asked are about walks: what is reached from here, in which order to go, how far it is.
- **The graph.** `Graph.Directed K` holds the successors of each vertex, an edge from `u` to `v` not being one from `v` to `u`. A depth-first search (`Graph.Directed.Search.Depth`), a breadth-first search (`Graph.Directed.Search.Breadth`) and a topological sort (`Graph.Directed.Topological`) answer the questions about walks, each with the laws that its answer holds and is the best one.
- **Where it is explained.** [Graphs](types/collection/graph.md) describes the graph and each algorithm, what it answers and which laws state it, and sets the algorithms side by side in one table.

---

## Interval and Range

- **`Interval A`** holds the values between two ends. A closed end, `Interval.Endpoint.Closed a`, holds the value `a`. An open end, `Interval.Endpoint.Open e`, stops short of `e`, a point of [`Extended`](former.md#extended) that may be `\ninf` or `\pinf`, so an end at an infinity is always open. `Interval.introduction (Interval.Endpoint.Closed 2) (Interval.Endpoint.Open (Finite 5))` holds `2` and not `5`, and with `Interval.Endpoint.Open \pinf` as its superior end it holds every value from `2` up. It tests membership, `Interval.belongs_to`, and is not walked, since it knows no step from one value to the next. `Interval.start i` and `Interval.finish i` are the points at which its ends lie, `\ninf` and `\pinf` included. `Interval.Proposition.Bounded i` states that both are values of the type.
- **`Range step steps`** is the interval that is walked: it holds the values from its `inferior` end up to its `superior` end, that end left out, one in every `stride` steps, where `step` gives the value after another. `Range.Inclusive` includes the upper end. `r \into \List[A]` is the walk.

---

## Interval.Allen

- **The problem.** Two intervals stand in one of thirteen ways: one lies before the other, meets it, overlaps it, lies during it, and so on. A program that tells these cases apart compares the ends of the intervals, and such comparisons are easy to get wrong where two ends lie at the same point.
- **The type.** `Interval.Allen` has a constructor for each relation of Allen's interval algebra, named as Allen names it: `before`, `meets`, `overlaps`, `starts`, `during`, `finishes`, `equals`, and the converses `after`, `met_by`, `overlapped_by`, `started_by`, `contains`, `finished_by`. `Interval.Allen.converse r` is the relation `r` read the other way.
- **Reading the relation.** `Interval.Allen.relate i j` is the relation in which `i` stands to `j`, read off comparisons of their ends. For `i` closed at `8` and `12` and `j` closed at `12` and `13`, it is `Interval.Allen.meets`. `Interval.Allen.Proposition.Holds r i j` states Allen's condition for `r` on the ends. Between two proper intervals, whose start lies before their finish (`Interval.Allen.Proposition.Proper`), `Holds` is true of the relation that `relate` gives and of no other.
- **The composition table.** `Interval.Allen.compose r s` is the set of the relations that `i` can have to `k` when `i` stands in relation `r` to `j` and `j` in relation `s` to `k`. It is a `Menge.Ordered`: for `meets` and `during` it is `{ Interval.Allen.overlaps, Interval.Allen.starts, Interval.Allen.during }`. The laws prove the table right in both directions. Three proper intervals always have a relation from the table, and each relation in the table is had by some three intervals, wherever six points of the type stand in a row. `Search _ inside Interval.Allen.Law.` lists the laws.
- **What it does not say.** Whether an end is open or closed. A relation reads only the point at which an end lies, so the interval closed at `0` and open at `1` meets the interval closed at `1` and `2`, as the interval closed at `0` and `1` does. The laws say nothing of an interval that is not proper, such as a single point. `Interval.Allen.precedes` orders the relations as they are declared, so that a set of relations can be kept, and means nothing more.

---

## Stack and Queue

`theories/Coding/Structure/` holds the structures that a program takes its elements from at an end. Each converts into a `List` by `q \into \List[A]`, and its laws state each operation against `List`.

- **`Stack`** is `List` reached at its head: `Stack.push`, `Stack.top`, `Stack.pop`.
- **`Queue`** takes from the front what was put at the rear, and `Queue.DE`, the double-ended queue, pushes and pops at both ends. Each is held as two lists.
- **`Queue.Priority`** is `Tree.Heap` under the name a program knows.

---

## The interfaces

A class lets one name serve every collection that has an instance of it:

| Class | Gives | Example |
|:---|:---|:---|
| `Sized C` | The number of elements, with the notation `\cardinality` | `\cardinality l` is three, for a list as for a set |
| `Membership C A` | The test of membership, with the word `\belongs_to` | `3 \belongs_to l` |
| `Inclusion C` | The test that one collection lies within another, with the word `\included_in` | `s \included_in t` |
| `Emptiable C` | The empty collection, with the notation `\empty` | `(\empty : Menge.Avl \Nat0)`, the empty set |
| `Iterable C A` | A walk through the elements, one at a time | `Iterable.seed c` starts it |
| `Functor F` | One change applied to every element, with the notation `\map` | `(\increment) \map (Some 1)` is `Some 2` |
| `Bifunctor F` | Two changes, one applied to each side | `Bifunctor.map f g (a \product b)` is `(f a) \product (g b)` |
| `Applicative F` | A `Functor` that also applies the functions it holds to the values it holds, with the notations `\pure` and `\ap` | `(\pure true : Option \Bool)` is `Some true`, `(Some (\not)) \ap (Some true)` is `Some false` |
| `Monad F` | An `Applicative` whose steps are chained, each of which may fail, with the notation `\bind` | `m \bind f`, `\pure a` |

- **`Sized`, `Membership` and `Inclusion` are classes over the collection's own type**, so that a type whose parameters do not show its elements, such as `Range step steps`, has an instance too.
- **`Functor`, `Applicative` and `Monad` are classes over a container `F : \Universe -> \Universe`**, such as `List` and `Option`, and each states its laws as fields; a `Monad` holds its `Applicative`, which holds its `Functor`. A `Functor` also states that two functions equal at every value map alike (`Functor.extensionality`), which each type proves, since the library assumes no function extensionality. The laws that follow from the fields hold for every instance, in `Functor.Law`, `Applicative.Law`, `Monad.Law` and `Bifunctor.Law`: for example `Monad.Law.binding.mapping`, `f \map m = m \bind ((\pure) \compose f)`.
- **`Bifunctor` is a class over a former of two types `F : \Universe -> \Universe -> \Universe`**, such as `Product` and `Coproduct`, and states its laws as fields too.
- **The operations are written by their notations**: `\cardinality c`, `f \map x`, `\pure a`, `fs \ap xs` and `m \bind f`, and `(\cardinality)`, `(\map)`, `(\pure)`, `(\ap)` and `(\bind)` for an operation by itself. `Bifunctor.map` has no notation.
- **What they do not say.** `Sized`, `Membership` and `Inclusion` state no law: a count alone, or a relation alone, constrains nothing. And a `Functor` does not say how many elements there are, or in which order.

---

*Last revision: 2026-12-23*
