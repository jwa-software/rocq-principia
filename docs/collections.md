<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Collections

A collection holds several values of one type: a list, a tree, a set, a map. `theories/Types/Collection/` holds them, one family per file, and `From Principia Require Import Types.Collection.All` brings them.

- **Membership is a proposition and a test.** Every collection states `<Type>.Contains a c`, and decides it with `<Type>.test.member`, which answers a `Bool`. One notation serves them all: `a \in c`, and `a \notin c` for its negation. `c \ni a` and `c \notni a` read the same, with the collection first.
- **A count or a position is a binary number**, a `Nat0.Fast`, so that no count is walked one unit at a time: `\cardinality c`, `List.nth`.
- **An order is the element type's.** A sorted collection reads the `Ordered` instance of the type of its elements or keys, `Menge.Ordered Nat0`, and a sort takes a test `ordering`.
- **The laws of a type stand in its file**, in its module `Law`, under the noun of each operation: `List.Law.concatenation.associativity` in `theories/Types/Collection/List.v`. `Search _ inside List.Law.concatenation.` lists the laws of one operation.

```
From Principia Require Import Coding.All.

Local Open Scope principia_list_scope.
Local Open Scope principia_nat0_scope.

Definition l : \List[Nat0] := 3 :: 1 :: 2 :: [].

Compute (\increment) \map l.                               (* 4 :: 2 :: 3 :: [] *)
Compute List.fold.right Nat0.add 0 l.                        (* 6 *)
Compute List.head l.                                         (* Some 3 *)
Compute List.sort.merge l.                                  (* 1 :: 2 :: 3 :: [] *)

Definition s := Menge.Ordered.convert.from.list l.
Compute Menge.Ordered.convert.into.list s.                   (* 1 :: 2 :: 3 :: [] *)
Compute Menge.Ordered.convert.into.list (s ++ { 5, 4 }).     (* 1 :: 2 :: 3 :: 4 :: 5 :: [] *)
Compute Menge.Ordered.test.member 3 s.                       (* true *)
Compute Menge.Ordered.floor 4 s.                             (* Some 3 *)

Definition m : Map.Avl Nat0 Bool := { 2 \mapsto false, 1 \mapsto true }%map_avl.
Compute Map.Avl.find 2 m.                                 (* Some false *)
Compute Map.Avl.find 4 m.                                 (* None *)
Compute Map.Avl.floor 4 m.                                (* Some (2 \product false) *)

Definition b := Multiset.Avl.convert.from.list (1 :: 2 :: 1 :: []).
Compute Multiset.Avl.count 1 b.                              (* 10%nat0_fast, two *)
```

---

## List

- **The problem.** Most data is a sequence: the digits of a number, the characters of a text, the steps of a path. A sequence has an order and may repeat an element.
- **The type.** `\List[A]` is empty, `[]`, or an element before a list, `a :: l`, both under the key `%list`. The constructors are `List.Nil` and `List.Cons`.
- **The operations.** `l1 ++ l2` joins two lists, `f \map l` changes every element, `List.filter p l` keeps the elements that pass, and `List.fold.right f z l` combines them into one value. `\cardinality l` counts the elements. `List.reverse`, `List.nth`, `List.take`, etc., stand in the same file.
- **An end is an `Option`.** `List.head`, `List.last` and `List.tail` answer `None` on the empty list, since it has no end.
- **Sorting follows the order of the elements.** `List.sort.merge l` sorts by the `Ordered` instance of the element type, and `List.sort.insertion l` does the same more slowly; their laws take no premise. `List.insert`, `List.merge`, `List.maximum` and `List.minimum` go the same way.
- **Another order is given by `.by'`.** `List.sort.merge.by' ordering l` sorts by a test `ordering : A -> A -> Bool`, for an order that is not the instance's (descending, by a key), and so do `List.insert.by'` and its kin. Their laws take the totality and the transitivity of `ordering` as premises. The prime is there because `by` is a keyword of Rocq.
- **What it does not say.** That a list has an element; that is `List.Plus`. Nor that its elements are distinct or in order; those are the sorted collections below.

---

## List.Plus

- **The problem.** The greatest element of a list exists only when the list is not empty, so on a `List` it is an `Option`. Where a sequence is known to hold something, that `Option` is noise in every proof that uses it.
- **The type.** `\List.Plus[A]`, also written `List.Plus A` or `List+ A`, is a list of one element or more: `[a]`, or an element before such a list, `a :: x`, under the key `%list_plus`. The name is that of the Kleene plus.
- **The ends are total.** `List.Plus.head (5 :: 6 :: [7])` is `5`, with no `Option`, and so are `List.Plus.last`, `List.Plus.maximum` and `List.Plus.minimum`.
- **Its length is a `Nat.Fast`**, the binary number with no zero.
- **`List.Plus.convert.into.list`** gives the same elements as a `List`.

---

## List.Heterogeneous and List.Fixed

- **`List.Heterogeneous types`** holds one element of each type of the list `types`, in order: the product of any number of types. It is written `(1 :: true :: [])%list_heterogeneous`. Its places have different types, so it has no membership.
- **`List.Fixed n A`** holds exactly `n` elements of type `A`. `List.Fixed.convert.from.list n l` answers `None` for a list of any other length.
- **`Tuple` and `Array`** are the names a program knows for these two. They stand in `theories/Coding/Structure/`, repeat the names of their type, and add operations of their own, such as `Array.set`.

---

## Tree.Binary

- **The problem.** A list reaches its last element through every other. A tree branches, so a path from the root to an element can be short.
- **The type.** `Tree.Binary A` is `Tree.Binary.Leaf`, which holds nothing, or `Tree.Binary.Node l a r`, the element `a` between the subtrees `l` and `r`. It has no notation.
- **The operations.** `\cardinality t` counts the elements and `Tree.Binary.height t` the levels. `Tree.Binary.convert.into.list` reads the tree in order: the left subtree, the element, the right subtree. `f \map t` changes every element. `Tree.Binary.mirror`, etc., stand in the same file.
- **What it does not say.** That two trees with the same elements are equal. They may differ in shape, so a statement about what a tree holds goes through `convert.into.list` or `Contains`, not through `=`.

---

## Tree.Bst

- **The problem.** To find an element in a plain tree, a search may have to visit every node. Where the elements stand in order, it follows one path.
- **The rule.** A search tree is a `Tree.Binary` in which, at every node, the left subtree holds what is below the element and the right subtree what is above it. `Tree.Bst` adds no type: it states the rule as the proposition `Tree.Bst.Ordered R t`, and tests it with `Tree.Bst.test.ordered`.
- **The operations.** `Tree.Bst.test.member a t` searches, `Tree.Bst.insert a t` puts an element at its place, and `Tree.Bst.remove a t` takes one out. Each reads the order from the `Ordered` instance of the elements.
- **What it does not say.** That a tree keeps the rule, or stays low. A `Tree.Binary` put together by hand need not be ordered, so each law that needs the rule has it as a premise. And elements inserted in increasing order make a chain, in which a search goes through every element; `Tree.Avl` keeps its trees balanced.

---

## Tree.Avl

- **The problem.** A search tree is fast only while it is low. A tree that rebalances itself at every change stays low whatever the order of the changes.
- **The type.** An AVL tree keeps the heights of the two subtrees of every node within one of each other. `Tree.Avl A` is a type of its own, since each node stores the height of the subtree there: `Tree.Avl.Node l a r h`.
- **The rules.** `Tree.Avl.Measured` states that every stored height is right, `Tree.Avl.Balanced` that the heights of two siblings are equal or one apart, and `Tree.Avl.Ordered` that the tree is a search tree. `Tree.Avl.test.valid` tests the three at once.
- **The operations.** `Tree.Avl.insert` and `Tree.Avl.remove` rebalance by rotations on the way back up, and `Tree.Avl.test.member` follows one path. Each operation keeps each rule.
- **Lookups by position.** `Tree.Avl.minimum` and `Tree.Avl.maximum` answer the first and the last element. `Tree.Avl.floor key k t` answers the element nearest to `k` from below, and `Tree.Avl.ceiling` the one nearest from above. `key` gives the part of an element that is compared, so a tree of pairs is searched by the first component of each pair.
- **Joining and splitting.** `Tree.Avl.link l a r` builds one tree from the elements of `l`, then `a`, then the elements of `r`, whatever the heights of `l` and `r`: it walks down one side of the higher tree only. `Tree.Avl.split key k t` answers three parts: the elements whose key is below `k`, the element whose key is `k` if there is one, and the elements whose key is above `k`. It walks down the one path that comparing with `k` picks and joins the pieces with `link`.
- **What it does not say.** That a tree keeps the rules by its type. A tree put together by hand may break them, so each law that needs a rule has it as a premise. `Tree.Canonical` and `Map.Avl` carry the proof with the tree.

---

## Tree.Canonical

- **The problem.** A search tree that rebalances itself takes a shape that depends on the order of its changes: inserting `1`, `2`, `3`, `4` and inserting `4`, `3`, `2`, `1` give two AVL trees of the same elements. The two are not `=`, so a collection stored in such a tree cannot use `=` to mean "the same elements".
- **The type.** `Tree.Canonical A` is a search tree whose shape its elements alone fix: the lower middle element at the root, the smaller elements in the left subtree, the greater ones in the right, each subtree built the same way. It holds the tree together with the proof that the tree is canonical, so two values with the same elements are `=`, with no axiom (`Tree.Canonical.Law.extensionality`).
- **Building.** `Tree.Canonical.build l` builds the tree of a list in one pass: `Tree.Canonical.fill` fills the shape of `n` places from left to right with the first `n` elements of the list. `Tree.Canonical.test.canonical t` tests that `t` is ordered and is the tree `build` makes of its elements, and it holds of the tree of every strictly increasing list (`Tree.Canonical.Law.building.canonicity`).
- **The operations.** `Tree.Canonical.test.member a t` follows one path, and a tree of `n` elements is at most as high as the base-two logarithm of `2 * n + 1` (`Tree.Canonical.Law.building.height`), so a lookup takes logarithmic time. `Tree.Canonical.convert.into.list` gives the elements in order. The type has instances of `Comparable`, `Container`, `Sized`, `Iterable` and `Hash`; its `==` compares the trees, which is comparing the elements.
- **What it does not say.** How to change a tree. Adding or removing one element moves the shape everywhere, so a change goes through the list of the elements and builds the tree again, in time linear in the number of elements.

---

## Tree.Heap

- **The problem.** A program often needs only the element that comes first, again and again: the next job, the nearest vertex. Keeping everything sorted for that is more work than it takes.
- **The type.** A heap keeps at its root the element that comes first. `Tree.Heap A` is a leftist heap: each node stores its rank, the length of its rightmost path, and the merge of two heaps walks down that path, which stays short.
- **The operations.** `Tree.Heap.Min` keeps the least element at the root and `Tree.Heap.Max` the greatest, each with `push`, `pop` and `merge` by the order of the elements: `Tree.Heap.Min.push a h`. Another order is given by `.by'`: `Tree.Heap.Min.push.by' ordering a h`.
- **What it does not say.** That the other elements are in order: `Tree.Heap.convert.into.list` lists them as the tree holds them, which is not sorted.

---

## Menge

- **The problem.** Some values have no order: sets of sets, or values compared by an equivalence that is not `=`. A search tree needs an order to choose a branch, and with only a test of equality no structure finds an element faster than reading a list.
- **The type.** `Menge A` needs of `A` only a `Setoid.Decidable R`: an equivalence `R` and the test `==` that decides it. It holds a list of which no two elements are related by `R`, together with the proof of it. `Menge` is the word Georg Cantor used for a set; `Set` is a keyword of Rocq.
- **The operations.** `Menge.empty`, `Menge.insert a s`, `Menge.remove a s`, `Menge.filter p s`, `Menge.union`, `Menge.intersection`, `Menge.difference`, and `Menge.test.member a s`, which asks whether `s` holds an element related to `a`; each reads the list, in time linear in its length. A law about `Menge.filter p s` takes the premise that `p` gives related values the same answer.
- **Writing a set.** The scope `%menge` gives the notations of `%menge_ordered`: `{}`, `{ 3, 1, 3 }`, `s ++ t`, `s ** t`, `s -- t`, and the words `\union`, `\intersection` and `\difference`.
- **Comparing sets.** `s == t` decides whether two sets hold the same elements, which `Menge.Equivalent s t` states, so a `Menge` of `Menge`s holds no two sets with the same elements: `{ { 1, 2 }, { 2, 1 } }` holds one. The inclusion `Menge.Included s t` is a preorder, with the intersection, the union and `{}` as a distributive lattice bounded below: `(s [= t)%lattice` reads it.
- **The sets of `Unit` are `Bool`.** `Unit` has one value, so a set of it is empty or holds that value. `Menge.convert.into.bool` and `Menge.convert.from.bool` turn the one into `false` and the other into `true` and back, and the operations agree: the union of two such sets is `\or`, the intersection `\and`, the difference `\nimplies`, and inclusion `\implies` (`Menge.Law.conversion.bool.union` and its siblings).
- **What it does not say.** That two sets with the same elements are `=`: the list inside keeps the order of the insertions. `Menge.Ordered` gives that where the elements are ordered. A `Menge` has no order and no `Hash` of its own, since both would read the order of the list.

## Menge.Ordered

- **The problem.** A set holds each element once, in no order of its own. A list that stands for a set has to be kept free of repeats by every operation, and a search tree built by insertions takes a shape that depends on their order, so two trees of the same elements are two values.
- **The type.** `Menge.Ordered A` holds the [`Tree.Canonical`](#treecanonical) of its elements, whose shape the elements fix, so two sets with the same elements are `=`. `Menge` is the word Georg Cantor used for a set; `Set` is a keyword of Rocq.
- **The operations.** `Menge.Ordered.empty` is the set of nothing, `Menge.Ordered.insert a s` and `Menge.Ordered.remove a s` change one element, and `Menge.Ordered.test.member a s` searches along one path of the tree. `Menge.Ordered.union`, `Menge.Ordered.intersection`, `Menge.Ordered.test.included`, etc., stand in the same file. `Menge.Ordered.convert.into.list` gives the elements in order. A change builds the tree again from the list of the elements, in time linear in their number.
- **Writing a set.** The scope `%menge_ordered` gives a set notations of its own. `{}` is the empty set, and `{ 3, 1, 3 }` is the set of `1` and `3`. `s ++ t` is the union, `s ** t` the intersection and `s -- t` the difference. The words `s \union t`, `s \intersection t` and `s \difference t` mean the same, and Rocq prints the symbols. Where a set is expected, the notations need no `%menge_ordered`, and the order of the set comes from the expected type: `Definition s : Menge.Ordered Nat0 := { 3%n0, 1%n0, 2%n0 }.` Beside `=` and `==`, which expect no type of their own, they do: `({ 1%n0, 2%n0 } == { 2%n0, 1%n0 })%menge_ordered`.
- **Lookups by position.** `Menge.Ordered.floor a s` is the greatest element at or below `a`, and `Menge.Ordered.ceiling a s` the least element at or above `a`. `Menge.Ordered.minimum s` and `Menge.Ordered.maximum s` are the two ends. Each answers `None` where no element fits, and each follows one path of the tree.
- **Comparing sets.** `s == t` decides whether two sets hold the same elements, which is when `s = t`. Two sets are ordered as the lists of their elements, so `\precedes`, `<=>`, `\min` and `\max` compare them. The inclusion `Menge.Ordered.Included s t` is a partial order, with the intersection, the union and `{}` as a distributive lattice bounded below: `(s [= t)%lattice` reads it, see [Lattice](lattice.md).
- **What it does not say.** That two sets built from two lists are `=` by computation: each carries the proof of its own build. `Menge.Ordered.Law.extensionality` proves them `=` from their lists, and `==` decides it by computation.
- **A set with no tree.** `Menge.Predicate A` is a set given by the proposition its members satisfy, which may be infinite. It stands in `theories/Types/Collection/Menge/Predicate.v` and is described in [Lattice](lattice.md#sets-given-by-a-predicate).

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

## Graph.Directed

- **The problem.** Things that depend on each other, tasks, modules, places joined by roads, are vertices with edges between them, and the questions asked are about paths: what is reached from here, in which order to go, how far it is.
- **The type.** `Graph.Directed K` holds a `Map.Ordered` from each vertex to the `Menge.Ordered` of its successors, under its own ctor `Graph.Directed.introduction`, so it is a type of its own and not a map. An edge from `u` to `v` is not one from `v` to `u`.
- **The operations.** `Graph.Directed.insert.vertex` and `Graph.Directed.insert.edge` build a graph, and `Graph.Directed.convert.from.list` builds one from a list of edges. `Graph.Directed.Reachable u v g` states that `v` is reached from `u`. `Graph.Directed.sort.topological g` orders the vertices so that every edge goes forward, and answers `None` where there is a cycle. `Graph.Directed.path.shortest u v g` answers the vertices of a shortest path. `Graph.Directed.distances`, `Graph.Directed.path.longest`, etc., stand in the same file.
- **Equality and order.** Two graphs with the same vertices and the same edges are equal, by `Graph.Directed.Law.extensionality`, and `g1 == g2` decides it. Graphs are ordered as their maps are, so a set of graphs is a `Menge.Ordered`, and a graph is `Hash` when its vertices are.
- **What it does not say.** Anything of weights on the edges.

---

## Interval and Range

- **`Interval A`** holds the values between two ends. A closed end, `Interval.Endpoint.Closed a`, holds the value `a`. An open end, `Interval.Endpoint.Open e`, stops short of `e`, a point of [`Extended`](former.md#extended) that may be `\ninf` or `\pinf`, so an end at an infinity is always open. `Interval.introduction (Interval.Endpoint.Closed 2) (Interval.Endpoint.Open (Finite 5))` holds `2` and not `5`, and with `Interval.Endpoint.Open \pinf` as its superior end it holds every value from `2` up. It tests membership, `Interval.test.member`, and is not walked, since it knows no step from one value to the next. `Interval.start i` and `Interval.finish i` are the points at which its ends lie, `\ninf` and `\pinf` included. `Interval.Bounded i` states that both are values of the type.
- **`Range step steps`** is the interval that is walked: it holds the values from its `inferior` end up to its `superior` end, that end left out, one in every `stride` steps, where `step` gives the value after another. `Range.Inclusive` includes the upper end. `Range.convert.into.list` is the walk.

---

## Interval.Allen

- **The problem.** Two intervals stand in one of thirteen ways: one lies before the other, meets it, overlaps it, lies during it, and so on. A program that tells these cases apart compares the ends of the intervals, and such comparisons are easy to get wrong where two ends lie at the same point.
- **The type.** `Interval.Allen` has a constructor for each relation of Allen's interval algebra, named as Allen names it: `before`, `meets`, `overlaps`, `starts`, `during`, `finishes`, `equals`, and the converses `after`, `met_by`, `overlapped_by`, `started_by`, `contains`, `finished_by`. `Interval.Allen.converse r` is the relation `r` read the other way.
- **Reading the relation.** `Interval.Allen.relate i j` is the relation in which `i` stands to `j`, read off comparisons of their ends. For `i` closed at `8` and `12` and `j` closed at `12` and `13`, it is `Interval.Allen.meets`. `Interval.Allen.Holds r i j` states Allen's condition for `r` on the ends. Between two proper intervals, whose start lies before their finish (`Interval.Allen.Proper`), `Holds` is true of the relation that `relate` gives and of no other.
- **The composition table.** `Interval.Allen.compose r s` is the set of the relations that `i` can have to `k` when `i` stands in relation `r` to `j` and `j` in relation `s` to `k`. It is a `Menge.Ordered`: for `meets` and `during` it is `{ Interval.Allen.overlaps, Interval.Allen.starts, Interval.Allen.during }`. The laws prove the table right in both directions. Three proper intervals always have a relation from the table, and each relation in the table is had by some three intervals, wherever six points of the type stand in a row. `Search _ inside Interval.Allen.Law.` lists the laws.
- **What it does not say.** Whether an end is open or closed. A relation reads only the point at which an end lies, so the interval closed at `0` and open at `1` meets the interval closed at `1` and `2`, as the interval closed at `0` and `1` does. The laws say nothing of an interval that is not proper, such as a single point. `Interval.Allen.precedes` orders the relations as they are declared, so that a set of relations can be kept, and means nothing more.

---

## Stack and Queue

`theories/Coding/Structure/` holds the structures that a program takes its elements from at an end. Each has a `convert.into.list`, and its laws state each operation against `List`.

- **`Stack`** is `List` reached at its head: `Stack.push`, `Stack.top`, `Stack.pop`.
- **`Queue`** takes from the front what was put at the rear, and `Queue.DE`, the double-ended queue, pushes and pops at both ends. Each is held as two lists.
- **`Queue.Priority`** is `Tree.Heap` under the name a program knows.

---

## The interfaces

A class lets one name serve every collection that has an instance of it:

| Class | Gives | Example |
|:---|:---|:---|
| `Sized C` | The number of elements, with the notation `\cardinality` | `\cardinality l` is three, for a list as for a set |
| `Container C A` | Membership, with the notation `\in` | `3 \in l` |
| `Iterable C A` | A walk through the elements, one at a time | `Iterable.seed c` starts it |
| `Functor F` | One change applied to every element, with the notation `\map` | `(\increment) \map (Some 1)` is `Some 2` |
| `Bifunctor F` | Two changes, one applied to each side | `Bifunctor.map f g (a \product b)` is `(f a) \product (g b)` |
| `Applicative F` | A `Functor` that also applies the functions it holds to the values it holds, with the notations `\pure` and `\ap` | `(\pure true : Option Bool)` is `Some true`, `(Some (\not)) \ap (Some true)` is `Some false` |
| `Monad F` | An `Applicative` whose steps are chained, each of which may fail, with the notation `\bind` | `m \bind f`, `\pure a` |

- **`Sized` and `Container` are classes over the collection's own type**, so that a type whose parameters do not show its elements, such as `Range step steps`, has an instance too.
- **`Functor`, `Applicative` and `Monad` are classes over a container `F : Type -> Type`**, such as `List` and `Option`, and each states its laws as fields; a `Monad` holds its `Applicative`, which holds its `Functor`. A `Functor` also states that two functions equal at every value map alike (`Functor.extensionality`), which each type proves, since the library assumes no function extensionality. The laws that follow from the fields hold for every instance, in `Functor.Law`, `Applicative.Law`, `Monad.Law` and `Bifunctor.Law`: for example `Monad.Law.binding.mapping`, `f \map m = m \bind (fun a . \pure (f a))`.
- **`Bifunctor` is a class over a former of two types `F : Type -> Type -> Type`**, such as `Product` and `Coproduct`, and states its laws as fields too.
- **The operations are written by their notations**: `\cardinality c`, `f \map x`, `\pure a`, `fs \ap xs` and `m \bind f`, and `(\cardinality)`, `(\map)`, `(\pure)`, `(\ap)` and `(\bind)` for an operation by itself. `Bifunctor.map` has no notation.
- **What they do not say.** `Sized` and `Container` state no law: a count alone, or a relation alone, constrains nothing. And a `Functor` does not say how many elements there are, or in which order.

---

*Last revision: 2026-12-12*
