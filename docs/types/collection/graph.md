<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Graphs

A graph is a set of vertices and the edges between them: tasks and the tasks each waits on, modules and the modules each imports, places and the roads between them. `theories/Types/Collection/Graph/Directed.v` holds the directed graph, the files of `theories/Types/Collection/Graph/Directed/` hold the searches and the sort, and `From Principia Require Import Types.Collection.All` brings them.

Back to [Collections](../../collections.md).

- **The problem.** A map from each vertex to its successors stores the edges, but the questions asked of a graph are about walks: what is reached from here, how far it is, in which order to go. An answer found by following edges has to stop on a cycle, and has to be the best one, not just one.
- **What the graph promises.** `Graph.Directed K` is the graph itself. A depth-first search, a breadth-first search and a topological sort, each in a file of its own, answer the questions about walks, and each answer comes with the laws that it holds, that no better one exists, and that it is missing exactly when no answer exists.
- **The predicates.** The laws are stated with the predicates of `Graph.Directed`: `Graph.Directed.Proposition.Edge u v g`, an edge from `u` to `v`; `Graph.Directed.Walk l g`, every vertex of `l` a vertex of `g` with an edge to the next one; `Graph.Directed.Proposition.Reachable u v g`, `v` reached from `u` by zero or more edges; and `Graph.Directed.Proposition.Acyclic g`, no vertex reached from itself by one edge or more.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Definition g :=
  ((1 \product 2) :: (2 \product 3) :: (1 \product 3) :: (3 \product 4) :: [])%list
    \into Graph.Directed \Nat0.
Compute (Graph.Directed.Search.Depth.reachable.vertices 2 g) \into \List[\Nat0].
                                                          (* 2 :: 3 :: 4 :: [] *)
Compute Graph.Directed.Search.Breadth.path.shortest 1 4 g.  (* Some (1 :: 3 :: 4 :: []) *)
Compute Graph.Directed.Topological.sort g.                  (* Some (1 :: 2 :: 3 :: 4 :: []) *)
Compute Graph.Directed.Topological.sort (Graph.Directed.insert.edge 4 1 g).
                                                          (* None, a cycle *)
```

---

## Graph.Directed

- **The type.** `Graph.Directed K`, in `theories/Types/Collection/Graph/Directed.v`, holds a `Map.Ordered` from each vertex to the `Menge.Ordered` of its successors, under its own ctor `Graph.Directed.introduction`, so it is a type of its own and not a map. The vertices need an `Ordered` instance. An edge from `u` to `v` is not one from `v` to `u`.
- **The operations.** `Graph.Directed.insert.vertex`, `insert.edge`, `remove.vertex` and `remove.edge` change a graph, and `l \into Graph.Directed A` builds one from a list of edges. `Graph.Directed.vertices`, `edges`, `count.vertices` and `count.edges` read it; `Graph.Directed.belongs_to` and `test.edge` test a vertex and an edge.
- **Walks backward.** `Graph.Directed.Walk.Reverse r g` reads `r` from its end: `Graph.Directed.Law.walking.reversing` states that `l` is a walk exactly when its reversal is a walk read backward, and `walking.forward` and `walking.backward` carry the two ends of the walk across.
- **Equality and order.** Two graphs with the same vertices and the same edges are equal (`Graph.Directed.Law.extensionality`), and `g1 == g2` decides it (`Graph.Directed.Law.equality.reflection`). Graphs are ordered by their pairs of a vertex and its successors, lexicographically, so a set of graphs is a `Menge.Ordered`, and a graph is `Hash` when its vertices are.
- **What it does not say.** Anything of weights on the edges.

---

## Graph.Directed.Search.Depth

- **The method.** A depth-first search follows the edges from a vertex as deep as they go before it turns back, and marks each vertex it visits, so that a cycle is walked once. It is defined by well-founded recursion on a measure that each of its steps lowers, so it ends on every graph.
- **The operations.** `Graph.Directed.Search.Depth.reachable.vertices u g`, in `theories/Types/Collection/Graph/Directed/Search/Depth.v`, answers the `Menge.Ordered` of the vertices reached from `u`, `u` itself included, and `Graph.Directed.Search.Depth.test.reachable u v g` tests whether `v` is among them.
- **The law.** `Graph.Directed.Search.Depth.Law.reachability.reflection`: the test answers `true` exactly when `Graph.Directed.Proposition.Reachable u v g` holds.

---

## Graph.Directed.Search.Breadth

- **The method.** A breadth-first search visits the vertices in layers: first `u`, then its successors, then theirs, each vertex in the first layer that reaches it. The layer of a vertex is its distance from `u`, the number of edges of a shortest walk to it.
- **The operations.** `Graph.Directed.Search.Breadth.distances u g`, in `theories/Types/Collection/Graph/Directed/Search/Breadth.v`, answers a `Map.Avl` from each vertex reached from `u` to its distance, and `Graph.Directed.Search.Breadth.path.shortest u v g` answers the vertices of a shortest walk from `u` to `v`, `None` where there is none.
- **The laws.** `Graph.Directed.Search.Breadth.Law.distances.soundness`: a distance `d` of `v` comes with a walk from `u` to `v` of `d` edges; `distances.minimality`: no walk from `u` to `v` has fewer; `distances.failure`: `v` has no distance exactly when no walk from `u` to `v` exists. `Graph.Directed.Search.Breadth.Law.paths.shortest.soundness`, `.minimality` and `.failure` state the same of the path.

---

## Graph.Directed.Topological

- **The method.** A topological sort lists the vertices so that every edge goes forward, from a vertex to one listed after it. Such a list exists exactly when the graph has no cycle, and the longest walk of the graph is found along it.
- **The operations.** `Graph.Directed.Topological.sort g`, in `theories/Types/Collection/Graph/Directed/Topological.v`, answers such a list, `None` when `g` has a cycle; `Graph.Directed.Topological.test.acyclic g` tests that it has none; `Graph.Directed.Topological.path.longest g` answers the vertices of a longest walk of `g`, `None` when `g` has a cycle.
- **The laws.** `Graph.Directed.Topological.Law.sorting.soundness`: an answer `l` is a `Graph.Directed.Topological.Proposition.Ordering l g`, which holds every vertex of `g` once, each before its successors; `sorting.failure`: the answer is `None` exactly when `g` is not `Graph.Directed.Proposition.Acyclic`. `Graph.Directed.Topological.Law.acyclicity.reflection` ties `test.acyclic` to `Graph.Directed.Proposition.Acyclic`. `Graph.Directed.Topological.Law.paths.longest.soundness`: an answer is a walk of `g`; `paths.longest.maximality`: no walk of `g` is longer; `paths.longest.failure`: the answer is `None` exactly when `g` has a cycle.

---

## The algorithms side by side

| | `Graph.Directed.Search.Depth` | `Graph.Directed.Search.Breadth` | `Graph.Directed.Topological` |
|:---|:---|:---|:---|
| Question | what is reached from `u` | how far each vertex is from `u`, and a shortest walk | an order of the vertices in which every edge goes forward, and a longest walk |
| Answer | `reachable.vertices u g`, `test.reachable u v g` | `distances u g`, `path.shortest u v g` | `sort g`, `test.acyclic g`, `path.longest g` |
| Missing when | never | no walk from `u` to `v` | `g` has a cycle |
| Stated with | `Graph.Directed.Proposition.Reachable` | `Graph.Directed.Walk` | `Graph.Directed.Topological.Proposition.Ordering`, `Graph.Directed.Walk`, `Graph.Directed.Proposition.Acyclic` |
| Laws | `reachability.reflection` | `distances.soundness`, `.minimality`, `.failure`; `paths.shortest.*` | `sorting.soundness`, `.failure`; `acyclicity.reflection`; `paths.longest.*` |

---

*Last revision: 2026-12-21*
