<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Maps

A map gives a value for a key: the age of a person, the successors of a vertex, the integer in a cell of a heap. `theories/Types/Collection/Map/` holds the maps, and `From Principia Require Import Types.Collection.All` brings them.

Back to [Collections](../../collections.md).

- **The problem.** A list of pairs is the first table that comes to mind, and it fails twice: it can hold a key twice, so that "the value at `k`" has no single answer, and it is searched from its head, one pair at a time.
- **What a map promises.** No key occurs twice, so `find k m` answers `Some` of the one value at `k`, or `None`. A pair put in by `insert` at a key the map already holds replaces the pair there; `extend` puts a pair in only where its key is absent and leaves a value that is there.
- **Writing a map.** `{ 1 \mapsto true, 2 \mapsto false }` writes a map in place and `{}` the empty one; of two pairs at one key the later stands. Each map has its own scope: `%map`, `%map_avl` and `%map_ordered`. `k \mapsto v` is the pair `k \product v`, and can be passed to `insert` too.
- **What a map costs.** Each map below stores its pairs in a structure of its own, and the structure decides what is fast and what `==` means. The table at the end of this page sets them side by side.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition m : Map.Avl \Nat0 \Bool := { 2 \mapsto false, 1 \mapsto true }%map_avl.
Compute Map.Avl.find 2 m.                                 (* Some false *)
Compute Map.Avl.find 4 m.                                 (* None *)
Compute Map.Avl.floor 4 m.                                (* Some (2 \product false) *)
Compute (m == Map.Avl.insert (1 \product true) (Map.Avl.insert (2 \product false) Map.Avl.empty)).
                                                          (* true *)
```

---

## Map

- **The problem.** `Map.Avl` and `Map.Ordered` need keys that can be put in order. Some keys can only be told equal or not: sets, or values read up to an equivalence, such as words compared without regard to case.
- **The type.** `Map K V`, in `theories/Types/Collection/Map.v`, holds a list of pairs together with the proof that no two of its keys are related. The keys need a `Setoid.Decidable R` instance: an equivalence `R` that `==` decides. The values need nothing.
- **Related keys.** `Map.find k m` answers the value at the key of `m` related to `k`, so two related keys find the same value (`Map.Law.search.respect`). `Map.insert p m` puts `p` at the front of the list and removes the pair at a key related to that of `p`, its key with it. `Map.extend p m` puts `p` in only where no related key is held.
- **The operations.** `Map.remove`, `Map.keys.list`, `Map.values`, `Map.map`, `Map.filter`, `Map.fold`, `Map.union f` and `Map.intersection f` stand in the same file, with the meaning they have in `Map.Avl`. A test given to `Map.filter` must give related keys one answer for `Map.Law.filtering.retrieval` to hold. There is no `floor`, `minimum` or `restrict`, since the keys have no order.
- **The keys.** `Map.keys.list m` gives the keys of `m` as a list, `Map.keys.menge m` as a `Menge K`. The keys of a union are those of either map and the keys of an intersection those of both, up to `Menge.Proposition.EquivalentTo` (`Map.Law.keys.menge.union`, `Map.Law.keys.menge.intersection`).
- **Equality.** `m1 == m2` tests that each map is a submap of the other. It needs a `Comparable` instance of the values, and it decides `Map.Proposition.EquivalentTo m1 m2`, which states `\forall k, find k m1 = find k m2`.
- **What it does not say.** That two maps with the same pairs are equal by `=`: the list keeps the order of the insertions, so one mapping can sit in two lists. Like `Map.Avl`, `Map` is a `Setoid.Decidable Map.Proposition.EquivalentTo` and not `Comparable`, and the laws of `union f` and `intersection f` hold up to `Map.Proposition.EquivalentTo`. And it is not fast: every lookup walks the list.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition u : Map \Nat0 \Nat0 :=
  ((3 \product 30) :: (1 \product 10) :: (3 \product 33) :: [])%list \into Map \Nat0 \Nat0.
Compute Map.find 3 u.                                     (* Some 33 *)
Compute u \into \List[\Nat0 \Product \Nat0].              (* (3 \product 33) :: (1 \product 10) :: [] *)
Compute (u == Map.insert (1 \product 10) (Map.insert (3 \product 33) Map.empty)).
                                                          (* true *)
```

---

## Map.Avl

- **The type.** `Map.Avl K V`, in `theories/Types/Collection/Map/Avl.v`, holds an AVL tree of pairs, each a key and its value, together with the proof that the tree of the keys is valid: no key occurs twice. The keys need an `Ordered` instance; the values need nothing.
- **The operations.** `Map.Avl.insert (k \product v) m` gives `k` the value `v`, in place of the value it had if it had one. `Map.Avl.find k m` answers `Some` of the value, or `None` for a key the map does not hold. `Map.Avl.remove`, `Map.Avl.keys.list`, `Map.Avl.values`, `Map.Avl.map`, `Map.Avl.filter`, `Map.Avl.fold`, etc., stand in the same file.
- **Lookups by position.** `Map.Avl.floor k m` is the pair whose key is the greatest at or below `k`, and `Map.Avl.ceiling k m` the pair whose key is the least at or above `k`. `Map.Avl.get.minimum m` and `Map.Avl.get.maximum m` are the pairs at the two ends. Each answers `None` where no key fits.
- **Union and intersection.** `Map.Avl.union f m1 m2` holds the keys of both maps. At a key of both, `f` merges the value in `m1` with the value in `m2`; a key of one map keeps its value. `Map.Avl.intersection f m1 m2` holds the keys of both maps only, each with the merge by `f` of its two values. The laws of an algebra, associativity, commutativity, idempotence, the empty map as identity of a union and as annihilator of an intersection, hold where `f` has them, stated up to `Map.Avl.Proposition.EquivalentTo`.
- **Submaps.** `m1 \included_in m2` states that every pair of `m1` is a pair of `m2`, and `Map.Avl.included_in` decides it. It is a preorder: two submaps of each other are only `Map.Avl.Proposition.EquivalentTo`.
- **The keys.** `Map.Avl.keys.list m` gives the keys of `m` in increasing order, `Map.Avl.keys.menge m` as a `Menge.Ordered K`. `keys.menge` carries a union of maps to the union of their keys and an intersection to the intersection, by `=`, whatever `f` merges: an instance of `Monoid.Homomorphism` for `union f` and of `Semi.Group.Homomorphism` for `intersection f`.
- **Restriction.** `Map.Avl.restrict i m` holds the pairs whose key lies in the `Interval` `i`: with `i` the interval `Interval.introduction (Interval.Endpoint.Closed 2) (Interval.Endpoint.Open \pinf)`, it keeps the pairs from the key `2` up. It splits the tree at each finite end of `i`.
- **Equality.** `m1 == m2` compares the pairs in the order of their keys, not the trees: two maps with the same keys and the same value at each are `==`, whatever order their keys came in, while a key held by one map only, or a different value at one key, makes them differ. It needs a `Comparable` instance of the values, and it decides `Map.Avl.Proposition.EquivalentTo m1 m2`, which states `\forall k, find k m1 = find k m2`; `Map.Avl.Law.equality.reflection` links the two.
- **What it does not say.** That two maps with the same pairs are equal by `=`. An AVL tree takes its shape from the order of the insertions, so one mapping can sit in two trees, which are two values: `Map.Avl` is a decidable setoid, `Setoid.Decidable Map.Avl.Proposition.EquivalentTo`, and not `Comparable`. A proof cannot put one such map in place of the other where only `Map.Avl.Proposition.EquivalentTo` holds.

---

## Map.Avl.Annotated

- **The problem.** A map whose values are numbers is often read as a function on every key: how many times a word occurs, with zero for a word that never does. The map holds only the keys that matter, and the reading has to say what the others are.
- **The reading.** `Map.Avl.Annotated`, in `theories/Types/Collection/Map/Avl/Annotated.v`, adds no type. It reads a `Map.Avl K A` whose values lie in a semiring: the value at a key is its annotation, and a key the map does not hold is annotated with `zero`. `Map.Avl.Annotated.annotation zero k m` reads one key.
- **The operations.** `Map.Avl.Annotated.add` adds two maps key by key, and `Map.Avl.Annotated.sum` adds the annotations of one. The operations of the semiring are arguments, written `plus`, `zero`, `times` and `one`.
- **What it does not say.** That two maps that read the same are equal: one may hold a key at `zero` that the other leaves out. `Map.Avl.Annotated.Proposition.Coincident` states that they read the same, `Map.Avl.Annotated.normalize` drops the keys at `zero`, and `Map.Avl.Annotated.test.coincident` decides it by `==` on the normal forms.

---

## Map.Ordered

- **The problem.** One mapping in two AVL trees is two values, so a proof about `Map.Avl` keeps carrying `Map.Avl.Proposition.EquivalentTo` and cannot put one map in place of another. A map that is itself a key of a map, or an element of an ordered set, needs `==` to be `=` and needs an order of its own.
- **The type.** `Map.Ordered K V`, in `theories/Types/Collection/Map/Ordered.v`, holds the canonical tree of its pairs, a `Tree.Canonical (K \Product V)`, together with the proof that the keys of the tree are ordered: no key occurs twice. Both the keys and the values need an `Ordered` instance, so that the map is ordered too.
- **One mapping, one value.** The shape of a canonical tree depends on the number of its pairs only, so two maps with the same pairs are the same tree and the same value. `Map.Ordered.Law.extensionality` states it: two maps that find the same value, or none, at every key are equal by `=`.
- **The operations.** `Map.Ordered.insert p m` takes a pair and replaces the value at its key. `Map.Ordered.find`, `Map.Ordered.floor`, `Map.Ordered.ceiling`, `Map.Ordered.get.minimum` and `Map.Ordered.get.maximum` walk one path down the tree. `insert`, `remove`, `union f`, `intersection f`, `filter`, `restrict` and `map` take the list of the pairs, change it in one pass, and build the canonical tree again.
- **Union and intersection.** `Map.Ordered.union f m1 m2` holds the keys of both maps, `f` merging the values at a key of both; `Map.Ordered.intersection f m1 m2` holds the keys of both maps only, each with the merge by `f` of its two values. `union f` is a monoid with `empty` as its identity where `f` is associative, and commutative or idempotent where `f` is; `intersection f` is a semigroup where `f` is associative, and `empty` annihilates it.
- **The keys.** `Map.Ordered.keys.list m` gives the keys of `m` in increasing order, `Map.Ordered.keys.menge m` as a `Menge.Ordered K`. As for `Map.Avl`, it is a `Monoid.Homomorphism` from `union f` and `empty` to the union and the empty set, and a `Semi.Group.Homomorphism` from `intersection f` to the intersection.
- **Equality and order.** `m1 == m2` compares the two trees, and `Map.Ordered.Law.equality.reflection` states that it decides `m1 = m2`. `m1 \precedes m2` compares the lists of the pairs lexicographically. `m1 \included_in m2`, every pair of `m1` a pair of `m2`, is a partial order, decided by `Map.Ordered.included_in`.
- **What it does not say.** That it is fast to change. Rebuilding the canonical tree costs the whole map, so `insert` and `remove` take time in the number of keys; `Map.Avl` takes the logarithm of it. And it does not take values without an order, such as functions: `Map.Avl` holds those.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition o : Map.Ordered \Nat0 \Nat0 :=
  ((3 \product 30) :: (1 \product 10) :: (3 \product 33) :: [])%list \into Map.Ordered \Nat0 \Nat0.
Compute o \into \List[\Nat0 \Product \Nat0].              (* (1 \product 10) :: (3 \product 33) :: [] *)
Compute Map.Ordered.floor 2 o.                            (* Some (1 \product 10) *)
Compute (o == Map.Ordered.insert (1 \product 10) (Map.Ordered.insert (3 \product 33) Map.Ordered.empty)).
                                                          (* true *)
```

---

## The maps side by side

With `n` and `m` the numbers of keys of the maps involved:

| | `Map K V` | `Map.Avl K V` | `Map.Ordered K V` |
|:---|:---|:---|:---|
| Keys need | `Setoid.Decidable R` | `Ordered` | `Ordered` |
| Written | `{ k \mapsto v, .. }%map` | `{ k \mapsto v, .. }%map_avl` | `{ k \mapsto v, .. }%map_ordered` |
| Values need | nothing; `Comparable` for `==` | nothing; `Comparable` for `==` | `Ordered` |
| Inside | a list of pairs | an AVL tree of pairs | the canonical tree of the pairs |
| One mapping, one value | no: the list follows the order of the insertions | no: the shape follows the order of the insertions | yes: the shape follows the number of pairs |
| `find` | O(n) | O(log n) | O(log n) |
| `insert`, `remove` | O(n) | O(log n) | O(n), the tree built again |
| `extend`: `insert` where the key is absent, nothing where present | O(n) | O(log n) | O(log n) where present, O(n) where absent |
| `minimum`, `maximum`, `floor`, `ceiling` | none: the keys have no order | O(log n) | O(log n) |
| `restrict` | none | O(log n), by splitting the tree | O(n), a filter of the list |
| `union f m1 m2` | O(m (n + m)), each pair of `m2` put into `m1` | O(m log (n + m)), each pair of `m2` put into `m1` | O(n + m), one merge of the two lists |
| `intersection f m1 m2` | O(n (n + m)), each pair of `m1` looked up in `m2` | O(n (log m + log n)), each pair of `m1` looked up in `m2` | O(n + m), one merge of the two lists |
| `filter` | O(n) | O(n log n), each pair that fails removed | O(n) |
| `map`, `keys.list`, `values`, `fold`, `size` | O(n) | O(n) | O(n) |
| `keys.menge`, the keys as a set | O(n^2), a `Menge K` | O(n log n), a `Menge.Ordered K` | O(n log n), a `Menge.Ordered K` |
| `l \into` the map | O(n^2); of two pairs with related keys the later stands | O(n log n); of two pairs with one key the later stands | O(n log n), runs merged as in a merge sort; the later stands |
| `\included_in`, `included_in` | O(n m) | O(n log m) | O(n log m) |
| `m1 == m2` | O(n m), a submap each way | O(n + m), on the two lists of pairs | O(n), on the two trees |
| `==` decides | `Map.Proposition.EquivalentTo`: the same value, or none, at every key | `Map.Avl.Proposition.EquivalentTo`: the same value, or none, at every key | `=` |
| Ordered itself | no | no | yes, lexicographically on the pairs |
| Walks its keys | in the order of its list, the latest insertion first | in increasing order | in increasing order |
| Laws of `union f`, `intersection f` | up to `Map.Proposition.EquivalentTo` | up to `Map.Avl.Proposition.EquivalentTo` | up to `=`, and as instances |
| Instances | `Setoid.Decidable`, `Setoid`, `Iterable`, `Sized`, `Membership` (of its keys), `Inclusion`, `Order.Pre` of `\included_in` | `Setoid.Decidable`, `Setoid`, `Iterable`, `Sized`, `Membership` (of its keys), `Inclusion`, `Order.Pre` of `\included_in`; `Monoid.Homomorphism` and `Semi.Group.Homomorphism` of `keys.menge` | `Comparable`, `Ordered`, `Hash`, `Iterable`, `Sized`, `Membership` (of its keys), `Inclusion`, `Order.Partial` of `\included_in`; `Monoid`, `Commutative`, `Idempotent` of `union f`; `Semi.Group`, `Commutative`, `Idempotent`, `Annihilative` of `intersection f`; `Monoid.Homomorphism` and `Semi.Group.Homomorphism` of `keys.menge` |
| Used by | none yet | `Memory.Heap`, `Multiset.Avl`, `Json`, the tables of `Graph.Directed`'s searches | `Graph.Directed`, `Multiset.Ordered` |

---

*Last revision: 2026-12-21*
