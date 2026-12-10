<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Maps

A map gives a value for a key: the age of a person, the successors of a vertex, the integer in a cell of a heap. `theories/Types/Collection/Map/` holds the maps, and `From Principia Require Import Types.Collection.All` brings them.

Back to [Collections](../../collections.md).

- **The problem.** A list of pairs is the first table that comes to mind, and it fails twice: it can hold a key twice, so that "the value at `k`" has no single answer, and it is searched from its head, one pair at a time.
- **What a map promises.** No key occurs twice, so `find k m` answers `Some` of the one value at `k`, or `None`. A pair put in at a key the map already holds replaces the pair there.
- **What a map costs.** Each map below stores its pairs in a structure of its own, and the structure decides what is fast and what `==` means. The table at the end of this page sets them side by side.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition m : Map.Avl Nat0 Bool :=
  Map.Avl.insert 2 false (Map.Avl.insert 1 true Map.Avl.empty).
Compute Map.Avl.find 2 m.                                 (* Some false *)
Compute Map.Avl.find 4 m.                                 (* None *)
Compute Map.Avl.floor 4 m.                                (* Some (2 \product false) *)
Compute (m == Map.Avl.insert 1 true (Map.Avl.insert 2 false Map.Avl.empty)).
                                                          (* true *)
```

---

## Map.Avl

- **The type.** `Map.Avl K V`, in `theories/Types/Collection/Map/Avl.v`, holds an AVL tree of pairs, each a key and its value, together with the proof that the tree of the keys is valid: no key occurs twice. The keys need an `Ordered` instance; the values need nothing.
- **The operations.** `Map.Avl.insert k v m` gives `k` the value `v`, in place of the value it had if it had one. `Map.Avl.find k m` answers `Some` of the value, or `None` for a key the map does not hold. `Map.Avl.remove`, `Map.Avl.keys`, `Map.Avl.values`, `Map.Avl.map`, `Map.Avl.filter`, `Map.Avl.fold`, etc., stand in the same file.
- **Lookups by position.** `Map.Avl.floor k m` is the pair whose key is the greatest at or below `k`, and `Map.Avl.ceiling k m` the pair whose key is the least at or above `k`. `Map.Avl.minimum m` and `Map.Avl.maximum m` are the pairs at the two ends. Each answers `None` where no key fits.
- **Union.** `Map.Avl.union f m1 m2` holds the keys of both maps. At a key of both, `f` merges the value in `m1` with the value in `m2`; a key of one map keeps its value.
- **Restriction.** `Map.Avl.restrict i m` holds the pairs whose key lies in the `Interval` `i`: with `i` the interval `Interval.introduction (Interval.Endpoint.Closed 2) (Interval.Endpoint.Open +inf)`, it keeps the pairs from the key `2` up. It splits the tree at each finite end of `i`.
- **Equality.** `m1 == m2` compares the pairs in the order of their keys, not the trees: two maps with the same keys and the same value at each are `==`, whatever order their keys came in, while a key held by one map only, or a different value at one key, makes them differ. It needs a `Comparable` instance of the values, and it decides `Map.Avl.Equivalent m1 m2`, which states `forall k, find k m1 = find k m2`; `Map.Avl.Law.equality.reflection` links the two.
- **What it does not say.** That two maps with the same pairs are equal by `=`. An AVL tree takes its shape from the order of the insertions, so one mapping can sit in two trees, which are two values: `Map.Avl` is a decidable setoid, `Setoid.Decidable Map.Avl.Equivalent`, and not `Comparable`. A proof cannot put one such map in place of the other where only `Map.Avl.Equivalent` holds.

---

## Map.Avl.Annotated

- **The problem.** A map whose values are numbers is often read as a function on every key: how many times a word occurs, with zero for a word that never does. The map holds only the keys that matter, and the reading has to say what the others are.
- **The reading.** `Map.Avl.Annotated`, in `theories/Types/Collection/Map/Avl/Annotated.v`, adds no type. It reads a `Map.Avl K A` whose values lie in a semiring: the value at a key is its annotation, and a key the map does not hold is annotated with `zero`. `Map.Avl.Annotated.annotation zero k m` reads one key.
- **The operations.** `Map.Avl.Annotated.add` adds two maps key by key, and `Map.Avl.Annotated.sum` adds the annotations of one. The operations of the semiring are arguments, written `plus`, `zero`, `times` and `one`.
- **What it does not say.** That two maps that read the same are equal: one may hold a key at `zero` that the other leaves out. `Map.Avl.Annotated.Coincident` states that they read the same, `Map.Avl.Annotated.normalize` drops the keys at `zero`, and `Map.Avl.Annotated.test.coincident` decides it by `==` on the normal forms.

---

## The maps side by side

With `n` and `m` the numbers of keys of the maps involved:

| | `Map.Avl K V` |
|:---|:---|
| Keys need | `Ordered` |
| Values need | nothing; `Comparable` for `==` |
| Inside | an AVL tree of pairs |
| One mapping, one value | no: the shape follows the order of the insertions |
| `find`, `insert`, `remove` | O(log n) |
| `minimum`, `maximum`, `floor`, `ceiling` | O(log n) |
| `restrict` | O(log n), by splitting the tree |
| `union f m1 m2` | O(m log (n + m)), each pair of `m2` put into `m1` |
| `filter` | O(n log n), each pair that fails removed |
| `map`, `keys`, `values`, `fold`, `size` | O(n) |
| `convert.from.list` | O(n log n); of two pairs with one key the later stands |
| `m1 == m2` | O(n + m), on the two lists of pairs |
| `==` decides | `Map.Avl.Equivalent`: the same value, or none, at every key |
| Walks its keys | in increasing order |
| Instances | `Setoid.Decidable`, `Equivalence`, `Iterable`, `Sized`, `Container` (of its keys) |
| Used by | `Memory.Heap`, `Graph.Directed`, `Multiset.Sorted`, `Json` |

---

*Last revision: 2026-12-10*
