(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Transitive.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Ordered.
From Principia Require Import Types.Collection.Menge.Ordered.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

(* A graph is a set of vertices and the edges between them. *)
Module Graph. (* Graph *)

(* A graph whose edges have a direction: an edge from [u] to [v] is not one
 * from [v] to [u].
 *)
Module Directed. (* Graph.Directed *)

(* Graph.Directed.T *)
(* [\forall (K : \Universe) {E : Comparable K} {R : K -> K -> \Prop}, Ordered R -> \Universe] *)
Inductive T (K : \Universe) {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} : \Universe :=
  | introduction : Map.Ordered K (Menge.Ordered K) -> T K.

#[global]
Arguments introduction {K} {E} {R} {O} m.

#[export]
Abbreviation Directed := T.

#[local]
Open Scope principia_list_scope.

(* The graph with no vertex. *)
(* Graph.Directed.empty *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K]
 *)
Definition empty := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} .
  @Graph.Directed.introduction K E R O (\empty : Map.Ordered K (Menge.Ordered K)).

#[export]
Instance Graph_Directed_emptiable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R}, Emptiable (Directed K) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Emptiable.empty := @Graph.Directed.empty K E R O |}).

(* The successors of [u], the ends of the edges from it; the empty set where
 * [u] is not a vertex.
 *)
(* Graph.Directed.successors *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Menge.Ordered K]
 *)
Definition successors
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Directed K) .
  match g with
  | Graph.Directed.introduction m => Option.unwrap.or {}%menge_ordered (Map.Ordered.find u m)
  end.

Module insert. (* Graph.Directed.insert *)

(* [v] as a vertex, with its successors where it is one already. *)
(* Graph.Directed.insert.vertex *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Directed K]
 *)
Definition vertex
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (v : K)
      (g : Directed K) .
  match g with
  | Graph.Directed.introduction m =>
      Graph.Directed.introduction (Map.Ordered.insert (v \product (successors v g)) m)
  end.

(* The edge from [u] to [v], both ends inserted as vertices, so that every
 * successor stays a vertex.
 *)
(* Graph.Directed.insert.edge *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Directed K -> Directed K]
 *)
Definition edge
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K)
      (g : Directed K) .
  match vertex v g with
  | Graph.Directed.introduction m =>
      Graph.Directed.introduction
        (Map.Ordered.insert (u \product (Menge.Ordered.insert v (successors u (vertex v g)))) m)
  end.

End insert. (* Graph.Directed.insert *)

Module remove. (* Graph.Directed.remove *)

(* [v] and every edge from or to it. *)
(* Graph.Directed.remove.vertex *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Directed K]
 *)
Definition vertex
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (v : K)
      (g : Directed K) .
  match g with
  | Graph.Directed.introduction m =>
      Graph.Directed.introduction
        (Map.Ordered.map (Menge.Ordered.remove v) (Map.Ordered.remove v m))
  end.

(* The edge from [u] to [v]; both stay vertices, and a [u] that is no vertex
 * is not made one.
 *)
(* Graph.Directed.remove.edge *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Directed K -> Directed K]
 *)
Definition edge
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K)
      (g : Directed K) .
  match g with
  | Graph.Directed.introduction m =>
      match Map.Ordered.find u m with
      | None   => g
      | Some s =>
          Graph.Directed.introduction (Map.Ordered.insert (u \product (Menge.Ordered.remove v s)) m)
      end
  end.

End remove. (* Graph.Directed.remove *)

(* The vertices in increasing order. *)
(* Graph.Directed.vertices *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \List[K]]
 *)
Definition vertices
  :=
    \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  match g with
  | Graph.Directed.introduction m => Map.Ordered.keys.list m
  end.

(* The edges as pairs, those from a smaller vertex first, and from one vertex in
 * the order of their ends.
 *)
(* Graph.Directed.edges *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \List[K \Product K]]
 *)
Definition edges
  :=
    \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  (vertices g)
    \bind (\fun (u : K) .
      ((\product) u) \map ((successors u g) \into \List[K])).

Module count. (* Graph.Directed.count *)

(* The number of vertices, called the order of the graph in graph theory. *)
(* Graph.Directed.count.vertices *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Nat0.Fast]
 *)
Definition vertices
  :=
    \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  match g with
  | Graph.Directed.introduction m => \cardinality m
  end.

(* The number of edges, called the size of the graph in graph theory. *)
(* Graph.Directed.count.edges *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Nat0.Fast]
 *)
Definition edges
  :=
    \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  \cardinality (Graph.Directed.edges g).

End count. (* Graph.Directed.count *)

(* A graph counts its vertices. *)
#[export]
Instance Graph_Directed_sized
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R}, Sized (Directed K) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Sized.cardinality := @count.vertices K E R O |}).

(* The edges of [l] inserted from the left, with their ends as vertices. *)
#[export]
Instance List_into_graph_directed
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R},
      \List[K \Product K] \Into Directed K :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Into.into :=
        \fun (l : \List[K \Product K]) .
          List.fold.left
            (\fun (g : Directed K) (p : K \Product K) .
              insert.edge (\pi_1 p) (\pi_2 p) g)
            \empty l |}).

Module test. (* Graph.Directed.test *)

(* Whether [v] is a vertex of [g]. *)
(* Graph.Directed.test.member *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> \Bool]
 *)
Definition member
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (v : K)
      (g : Directed K) .
  match g with
  | Graph.Directed.introduction m => Map.Ordered.test.member v m
  end.

(* Whether [g] has the edge from [u] to [v]. *)
(* Graph.Directed.test.edge *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Directed K -> \Bool]
 *)
Definition edge
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K)
      (g : Directed K) .
  Menge.Ordered.test.member v (successors u g).

End test. (* Graph.Directed.test *)

(* [v] is a vertex of [g]. *)
(* Graph.Directed.Contains *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> \Prop]
 *)
Definition Contains
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (v : K)
      (g : Directed K) .
  test.member v g = true.

(* [g] has the edge from [u] to [v]. *)
(* Graph.Directed.Edge *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Directed K -> \Prop]
 *)
Definition Edge
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K)
      (g : Directed K) .
  test.edge u v g = true.

(* [v] is reached from [u] by zero or more edges. *)
(* Graph.Directed.Reachable *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Directed K -> \Prop]
 *)
Definition Reachable
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K)
      (g : Directed K) .
  Closure.Reflexive (Closure.Transitive (\fun (x : K) (y : K) . Edge x y g)) u v.

(* No vertex is reached from itself by one edge or more. *)
(* Graph.Directed.Acyclic *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Prop]
 *)
Definition Acyclic
  :=
    \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  \forall (v : K), \neg Closure.Transitive (\fun (x : K) (y : K) . Edge x y g) v v.

(* Every vertex of [l] is a vertex of [g], with an edge to the next one. *)
Module Walk. (* Graph.Directed.Walk *)

(* Graph.Directed.Walk.T *)
Inductive T {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  : \List[K] -> Directed K -> \Prop :=
  | Empty
      : \forall (g : Directed K), T [] g
  | Singleton
      : \forall (x : K) (g : Directed K), Contains x g -> T (x :: []) g
  | Step
      : \forall (x : K) (y : K) (l : \List[K]) (g : Directed K),
          Contains x g -> Edge x y g -> T (y :: l) g -> T (x :: y :: l) g.

#[export]
Abbreviation Walk := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Graph.Directed.Walk.induction *)
Definition induction
  : \forall (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (P : \List[K] -> Directed K -> \Prop),
      (\forall (g : Directed K), P [] g) ->
      (\forall (x : K) (g : Directed K), Contains x g -> P (x :: []) g) ->
      (\forall (x : K) (y : K) (l : \List[K]) (g : Directed K),
        Contains x g -> Edge x y g -> T (y :: l) g -> P (y :: l) g -> P (x :: y :: l) g) ->
      \forall (l : \List[K]) (g : Directed K), T l g -> P l g
  := \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (P : \List[K] -> Directed K -> \Prop)
      (at_empty : \forall (g : Directed K), P [] g)
      (at_singleton : \forall (x : K) (g : Directed K), Contains x g -> P (x :: []) g)
      (at_step : \forall (x : K) (y : K) (l : \List[K]) (g : Directed K),
        Contains x g -> Edge x y g -> T (y :: l) g -> P (y :: l) g -> P (x :: y :: l) g) .
      fix go (l : \List[K]) (g : Directed K) (h : T l g) {struct h} : P l g :=
        match h in T l' g' return P l' g' with
        | Empty g            => at_empty g
        | Singleton x g c    => at_singleton x g c
        | Step x y l g c e t => at_step x y l g c e t (go (y :: l) g t)
        end.

(* [r], read backward, is a walk of [g]. *)
Module Reverse. (* Graph.Directed.Walk.Reverse *)

(* Graph.Directed.Walk.Reverse.T *)
Inductive T {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  : \List[K] -> Directed K -> \Prop :=
  | Empty
      : \forall (g : Directed K), T [] g
  | Singleton
      : \forall (v : K) (g : Directed K), Contains v g -> T (v :: []) g
  | Step
      : \forall (v : K) (w : K) (l : \List[K]) (g : Directed K),
          Contains v g -> Edge w v g -> T (w :: l) g -> T (v :: w :: l) g.

#[export]
Abbreviation Reverse := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Graph.Directed.Walk.Reverse.induction *)
Definition induction
  : \forall (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (P : \List[K] -> Directed K -> \Prop),
      (\forall (g : Directed K), P [] g) ->
      (\forall (v : K) (g : Directed K), Contains v g -> P (v :: []) g) ->
      (\forall (v : K) (w : K) (l : \List[K]) (g : Directed K),
        Contains v g -> Edge w v g -> T (w :: l) g -> P (w :: l) g -> P (v :: w :: l) g) ->
      \forall (l : \List[K]) (g : Directed K), T l g -> P l g
  := \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R)
      (P : \List[K] -> Directed K -> \Prop)
      (at_empty : \forall (g : Directed K), P [] g)
      (at_singleton : \forall (v : K) (g : Directed K), Contains v g -> P (v :: []) g)
      (at_step : \forall (v : K) (w : K) (l : \List[K]) (g : Directed K),
        Contains v g -> Edge w v g -> T (w :: l) g -> P (w :: l) g -> P (v :: w :: l) g) .
      fix go (l : \List[K]) (g : Directed K) (h : T l g) {struct h} : P l g :=
        match h in T l' g' return P l' g' with
        | Empty g            => at_empty g
        | Singleton v g c    => at_singleton v g c
        | Step v w l g c e t => at_step v w l g c e t (go (w :: l) g t)
        end.

End Reverse. (* Graph.Directed.Walk.Reverse *)

#[export]
Abbreviation Reverse := Reverse.T.

End Walk. (* Graph.Directed.Walk *)

#[export]
Abbreviation Walk := Walk.T.

(* Every successor is a vertex: the operations keep it, but a map written by
 * hand need not have it.
 *)
(* Graph.Directed.Valid *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Prop]
 *)
Definition Valid
  :=
    \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  \forall (u : K) (v : K), Edge u v g -> Contains v g.

(* Whether [g1] and [g2] have the same vertices and the same edges. *)
(* Graph.Directed.equal_to *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> Directed K -> \Bool]
 *)
Definition equal_to
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g1 : Directed K)
      (g2 : Directed K) .
  match g1, g2 with
  | Graph.Directed.introduction m1, Graph.Directed.introduction m2 => m1 == m2
  end.

(* The order of graphs by their pairs of a vertex and its successors, lexicographically. *)
(* Graph.Directed.Precedes *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> Directed K -> \Prop]
 *)
Definition Precedes
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g1 : Directed K)
      (g2 : Directed K) .
  match g1, g2 with
  | Graph.Directed.introduction m1, Graph.Directed.introduction m2 => Map.Ordered.Precedes m1 m2
  end.

(* Graph.Directed.precedes *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> Directed K -> \Bool]
 *)
Definition precedes
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g1 : Directed K)
      (g2 : Directed K) .
  match g1, g2 with
  | Graph.Directed.introduction m1, Graph.Directed.introduction m2 => m1 \precedes m2
  end.

Module hash. (* Graph.Directed.hash *)

(* A graph is hashed as its vertices with their successors. *)
(* Graph.Directed.hash.absorb *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall {S : \Universe} {Code : \Universe},
 *   Hasher S Code -> Hash K -> Directed K -> S -> S]
 *)
Definition absorb
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {S : \Universe} {Code : \Universe} {H : Hasher S Code} {X : Hash K} (g : Directed K) .
  match g with
  | Graph.Directed.introduction m => Hash.absorb (H := H) m
  end.

End hash. (* Graph.Directed.hash *)

Module Law. (* Graph.Directed.Law *)

Module membership. (* Graph.Directed.Law.membership *)

(* Graph.Directed.Law.membership.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (v : K)
      (g : Directed K),
      Assert (test.member v g) \Biconditional Contains v g.
Proof.
  intros K E R O v g.
  unfold Contains in |- *.
  ipso (Assert.Law.specification (test.member &v &g)).
Qed.

End membership. (* Graph.Directed.Law.membership *)

Module adjacency. (* Graph.Directed.Law.adjacency *)

(* Graph.Directed.Law.adjacency.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K)
      (g : Directed K),
      Assert (test.edge u v g) \Biconditional Edge u v g.
Proof.
  intros K E R O u v g.
  unfold Edge in |- *.
  ipso (Assert.Law.specification (test.edge &u &v &g)).
Qed.

End adjacency. (* Graph.Directed.Law.adjacency *)

Module empty. (* Graph.Directed.Law.empty *)

(* Graph.Directed.Law.empty.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (v : K),
      test.member v \empty = false.
Proof.
  intros K E R O v.
  quod idem est.
Qed.

(* Graph.Directed.Law.empty.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (v : K),
      test.edge u v \empty = false.
Proof.
  intros K E R O u v.
  quod idem est.
Qed.

(* Graph.Directed.Law.empty.validity *)
Theorem validity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R},
      Valid ((\empty : T K)).
Proof.
  intros K E R O u v h.
  unfold Edge in &h.
  leibniz (empty.adjacency &u &v) in &h.
  ex &h quodlibet.
Qed.

End empty. (* Graph.Directed.Law.empty *)

Module insertion. (* Graph.Directed.Law.insertion *)

Module vertex. (* Graph.Directed.Law.insertion.vertex *)

(* Graph.Directed.Law.insertion.vertex.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (v : K) (x : K) (g : Directed K),
      test.member x (insert.vertex v g) = true
        \Biconditional x = v \Disjunction test.member x g = true.
Proof.
  intros K E R O v x g.
  match &g : Directed with | introduction m end.
  unfold test.member, insert.vertex in |- *.
  ipso
    (Map.Ordered.Law.insertion.membership &x &v (successors &v (Graph.Directed.introduction &m))
      &m).
Qed.

(* The successors of every vertex stay as they are. *)
(* Graph.Directed.Law.insertion.vertex.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (v : K) (x : K) (y : K) (g : Directed K),
      test.edge x y (insert.vertex v g) = test.edge x y g.
Proof.
  intros K E R O v x y g.
  match &g : Directed with | introduction m end.
  unfold test.edge, insert.vertex in |- *.
  match (Bool.Law.dichotomy (&x == &v)) with | e | n end.
  - let proof same := modus aequans (Setoid.Decidable.reflection &x &v), &e.
    leibniz &same in |- *.
    unfold successors in |- *.
    leibniz
      (Map.Ordered.Law.insertion.retrieval &v
        (Option.unwrap.or {}%menge_ordered (Map.Ordered.find &v &m)) &m)
      in |- *.
    quod idem est.
  - let proof different := modus aequans (Setoid.Decidable.Law.equality.refutation &x &v), &n.
    unfold successors in |- *.
    leibniz
      (Map.Ordered.Law.insertion.independence &x &v
        (Option.unwrap.or {}%menge_ordered (Map.Ordered.find &v &m)) &m &different)
      in |- *.
    quod idem est.
Qed.

(* Graph.Directed.Law.insertion.vertex.validity *)
Theorem validity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (v : K) (g : Directed K),
      Valid g -> Valid (insert.vertex v g).
Proof.
  intros K E R O v g valid x y h.
  unfold Edge in &h.
  leibniz (insertion.vertex.adjacency &v &x &y &g) in &h.
  let proof inside
    : Contains &y &g
    := &valid &x &y &h.
  unfold Contains in |- *.
  ipso (modus aequans (insertion.vertex.membership &v &y &g), (_ \disj &inside)).
Qed.

End vertex. (* Graph.Directed.Law.insertion.vertex *)

Module edge. (* Graph.Directed.Law.insertion.edge *)

(* Graph.Directed.Law.insertion.edge.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (x : K) (g : Directed K),
      test.member x (insert.edge u v g) = true
        \Biconditional x = u \Disjunction x = v \Disjunction test.member x g = true.
Proof.
  intros K E R O u v x g.
  match (insert.vertex &v &g) : Directed with | introduction inner end |- f.
  lemma built
    : insert.edge &u &v &g
      = Graph.Directed.introduction
          (Map.Ordered.insert
            (&u \product (Menge.Ordered.insert &v (successors &u (insert.vertex &v &g)))) &inner).
  {
    unfold insert.edge in |- *.
    leibniz &f in |- *.
    quod idem est.
  }
  let proof kept := insertion.vertex.membership &v &x &g.
  leibniz &f in &kept.
  leibniz &built in |- *.
  ipso
    (Biconditional.Law.transitivity
      (Map.Ordered.Law.insertion.membership &x &u
        (Menge.Ordered.insert &v (successors &u (insert.vertex &v &g))) &inner)
      (Disjunction.Law.congruence (Biconditional.Law.reflexivity (&x = &u)) &kept)).
Qed.

(* Graph.Directed.Law.insertion.edge.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (x : K) (y : K) (g : Directed K),
      test.edge x y (insert.edge u v g) = true
        \Biconditional (x = u \Conjunction y = v) \Disjunction test.edge x y g = true.
Proof.
  intros K E R O u v x y g.
  lemma here
    : \forall (w : &K) (s : Menge.Ordered &K) (m : Map.Ordered &K (Menge.Ordered &K)),
        successors w (Graph.Directed.introduction (Map.Ordered.insert (w \product s) m)) = s.
  {
    intros w s m.
    unfold successors in |- *.
    leibniz (Map.Ordered.Law.insertion.retrieval &w &s &m) in |- *.
    quod idem est.
  }
  lemma there
    : \forall (w : &K) (z : &K) (s : Menge.Ordered &K) (m : Map.Ordered &K (Menge.Ordered &K)),
        \neg (w = z) ->
        successors w (Graph.Directed.introduction (Map.Ordered.insert (z \product s) m))
        = successors w (Graph.Directed.introduction m).
  {
    intros w z s m d.
    unfold successors in |- *.
    leibniz (Map.Ordered.Law.insertion.independence &w &z &s &m &d) in |- *.
    quod idem est.
  }
  match (insert.vertex &v &g) : Directed with | introduction inner end |- f.
  lemma built
    : insert.edge &u &v &g
      = Graph.Directed.introduction
          (Map.Ordered.insert
            (&u \product (Menge.Ordered.insert &v (successors &u (insert.vertex &v &g)))) &inner).
  {
    unfold insert.edge in |- *.
    leibniz &f in |- *.
    quod idem est.
  }
  let proof kept := insertion.vertex.adjacency &v &x &y &g.
  unfold test.edge in &kept.
  unfold test.edge in |- *.
  leibniz &built in |- *.
  match (Bool.Law.dichotomy (&x == &u)) with | e | n end.
  - let proof same := modus aequans (Setoid.Decidable.reflection &x &u), &e.
    leibniz &same in |- *.
    leibniz &same in &kept.
    leibniz
      (&here &u (Menge.Ordered.insert &v (successors &u (insert.vertex &v &g))) &inner)
      in |- *.
    let proof m :=
      Menge.Ordered.Law.insertion.membership &v &y (successors &u (insert.vertex &v &g)).
    leibniz &kept in &m.
    divide et impera.
    + intro h.
      modus aequans &m, &h |- d.
      match &d with | ye | found end.
      * ipso (((refl &u) \conj &ye) \disj _).
      * disj _, &found.
    + intro h.
      match &h with | both | found end.
      * match &both with | _ ye end.
        ipso (modus aequans &m, (&ye \disj _)).
      * ipso (modus aequans &m, (_ \disj &found)).
  - let proof different := modus aequans (Setoid.Decidable.Law.equality.refutation &x &u), &n.
    leibniz
      (&there &x &u (Menge.Ordered.insert &v (successors &u (insert.vertex &v &g))) &inner
        &different)
      in |- *.
    leibniz (symm &f) in |- *.
    leibniz &kept in |- *.
    divide et impera.
    + intro h.
      disj _, &h.
    + intro h.
      match &h with | both | found end.
      * match &both with | xu _ end.
        ex (&different &xu) quodlibet.
      * ipso &found.
Qed.

(* Graph.Directed.Law.insertion.edge.validity *)
Theorem validity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K),
      Valid g -> Valid (insert.edge u v g).
Proof.
  intros K E R O u v g valid x y h.
  unfold Edge in &h.
  modus aequans (insertion.edge.adjacency &u &v &x &y &g), &h |- d.
  unfold Contains in |- *.
  match &d with | both | found end.
  - match &both with | _ ye end.
    ipso (modus aequans (insertion.edge.membership &u &v &y &g), (_ \disj (&ye \disj _))).
  - let proof inside
      : Contains &y &g
      := &valid &x &y &found.
    ipso (modus aequans (insertion.edge.membership &u &v &y &g), (_ \disj (_ \disj &inside))).
Qed.

End edge. (* Graph.Directed.Law.insertion.edge *)

End insertion. (* Graph.Directed.Law.insertion *)

Module removal. (* Graph.Directed.Law.removal *)

Module vertex. (* Graph.Directed.Law.removal.vertex *)

(* Graph.Directed.Law.removal.vertex.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (v : K) (x : K) (g : Directed K),
      test.member x (remove.vertex v g) = true
        \Biconditional test.member x g = true \Conjunction (\neg (x = v)).
Proof.
  intros K E R O v x g.
  match &g : Directed with | introduction m end.
  unfold test.member, remove.vertex in |- *.
  leibniz
    (Map.Ordered.Law.mapping.membership (Menge.Ordered.remove &v) &x (Map.Ordered.remove &v &m))
    in |- *.
  ipso (Map.Ordered.Law.removal.membership &x &v &m).
Qed.

(* Graph.Directed.Law.removal.vertex.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (v : K) (x : K) (y : K) (g : Directed K),
      test.edge x y (remove.vertex v g) = true
      \Biconditional test.edge x y g = true \Conjunction (\neg (x = v)) \Conjunction (\neg (y = v)).
Proof.
  intros K E R O v x y g.
  match &g : Directed with | introduction m end.
  unfold test.edge, remove.vertex, successors in |- *.
  leibniz (Map.Ordered.Law.mapping.search (Menge.Ordered.remove &v) &x (Map.Ordered.remove &v &m))
    in |- *.
  match (Bool.Law.dichotomy (&x == &v)) with | e | n end.
  - let proof same := modus aequans (Setoid.Decidable.reflection &x &v), &e.
    leibniz &same in |- *.
    leibniz (Map.Ordered.Law.removal.absence &v &m) in |- *.
    leibniz
      -> (Option.Law.mapping.none (Menge.Ordered.remove &v)),
      -> (Option.Law.unwrapping.or.fallback (\empty : Menge.Ordered &K)),
      -> (Menge.Ordered.Law.empty.membership &y)
      in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match &h with | _ rest end.
      match &rest with | xv _ end.
      ex (&xv (refl &v)) quodlibet.
  - let proof different := modus aequans (Setoid.Decidable.Law.equality.refutation &x &v), &n.
    leibniz (Map.Ordered.Law.removal.independence &x &v &m &different) in |- *.
    match (Map.Ordered.find &x &m) with | | s end.
    + leibniz
        -> (Option.Law.mapping.none (Menge.Ordered.remove &v)),
        -> (Option.Law.unwrapping.or.fallback (\empty : Menge.Ordered &K)),
        -> (Menge.Ordered.Law.empty.membership &y)
        in |- *.
      divide et impera.
      * quod est absurdum.
      * intro h.
        match &h with | f _ end.
        ex &f quodlibet.
    + let proof r := Menge.Ordered.Law.removal.membership &v &y &s.
      divide et impera.
      * intro h.
        modus aequans &r, &h |- p.
        match &p with | found yv end.
        ipso (&found \conj (&different \conj &yv)).
      * intro h.
        match &h with | found rest end.
        match &rest with | _ yv end.
        ipso (modus aequans &r, (&found \conj &yv)).
Qed.

(* Graph.Directed.Law.removal.vertex.validity *)
Theorem validity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (v : K) (g : Directed K),
      Valid g -> Valid (remove.vertex v g).
Proof.
  intros K E R O v g valid x y h.
  unfold Edge in &h.
  modus aequans (removal.vertex.adjacency &v &x &y &g), &h |- p.
  match &p with | found rest end.
  match &rest with | _ yv end.
  let proof inside
    : Contains &y &g
    := &valid &x &y &found.
  unfold Contains in |- *.
  ipso (modus aequans (removal.vertex.membership &v &y &g), (&inside \conj &yv)).
Qed.

End vertex. (* Graph.Directed.Law.removal.vertex *)

Module edge. (* Graph.Directed.Law.removal.edge *)

(* Graph.Directed.Law.removal.edge.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (x : K) (g : Directed K),
      test.member x (remove.edge u v g) = test.member x g.
Proof.
  intros K E R O u v x g.
  match &g : Directed with | introduction m end.
  match (Map.Ordered.find &u &m) with | | s end |- f.
  - lemma built
      : remove.edge &u &v (Graph.Directed.introduction &m) = Graph.Directed.introduction &m.
    {
      unfold remove.edge in |- *.
      leibniz &f in |- *.
      quod idem est.
    }
    leibniz &built in |- *.
    quod idem est.
  - lemma built
      : remove.edge &u &v (Graph.Directed.introduction &m)
        = Graph.Directed.introduction
            (Map.Ordered.insert (&u \product (Menge.Ordered.remove &v &s)) &m).
    {
      unfold remove.edge in |- *.
      leibniz &f in |- *.
      quod idem est.
    }
    leibniz &built in |- *.
    unfold test.member in |- *.
    match (Bool.Law.dichotomy (&x == &u)) with | e | n end.
    + let proof same := modus aequans (Setoid.Decidable.reflection &x &u), &e.
      leibniz &same in |- *.
      unfold Map.Ordered.test.member in |- *.
      leibniz
        -> (Map.Ordered.Law.insertion.retrieval &u (Menge.Ordered.remove &v &s) &m),
        -> &f
        in |- *.
      quod idem est.
    + let proof different := modus aequans (Setoid.Decidable.Law.equality.refutation &x &u), &n.
      unfold Map.Ordered.test.member in |- *.
      leibniz
        (Map.Ordered.Law.insertion.independence &x &u (Menge.Ordered.remove &v &s) &m &different)
        in |- *.
      quod idem est.
Qed.

(* Graph.Directed.Law.removal.edge.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (x : K) (y : K) (g : Directed K),
      test.edge x y (remove.edge u v g) = true
        \Biconditional test.edge x y g = true \Conjunction (\neg (x = u \Conjunction y = v)).
Proof.
  intros K E R O u v x y g.
  lemma here
    : \forall (w : &K) (s : Menge.Ordered &K) (m : Map.Ordered &K (Menge.Ordered &K)),
        successors w (Graph.Directed.introduction (Map.Ordered.insert (w \product s) m)) = s.
  {
    intros w s m.
    unfold successors in |- *.
    leibniz (Map.Ordered.Law.insertion.retrieval &w &s &m) in |- *.
    quod idem est.
  }
  lemma there
    : \forall (w : &K) (z : &K) (s : Menge.Ordered &K) (m : Map.Ordered &K (Menge.Ordered &K)),
        \neg (w = z) ->
        successors w (Graph.Directed.introduction (Map.Ordered.insert (z \product s) m))
        = successors w (Graph.Directed.introduction m).
  {
    intros w z s m d.
    unfold successors in |- *.
    leibniz (Map.Ordered.Law.insertion.independence &w &z &s &m &d) in |- *.
    quod idem est.
  }
  match &g : Directed with | introduction m end.
  unfold test.edge in |- *.
  match (Map.Ordered.find &u &m) with | | s end |- f.
  - lemma built
      : remove.edge &u &v (Graph.Directed.introduction &m) = Graph.Directed.introduction &m.
    {
      unfold remove.edge in |- *.
      leibniz &f in |- *.
      quod idem est.
    }
    leibniz &built in |- *.
    divide et impera.
    + intro h.
      divide et impera.
      * ipso &h.
      * intro both.
        match &both with | xu _ end.
        leibniz &xu in &h.
        unfold successors in &h.
        leibniz &f in &h.
        unfold Option.unwrap.or in &h.
        leibniz (Menge.Ordered.Law.empty.membership &y) in &h.
        ex &h quodlibet.
    + intro h.
      match &h with | found _ end.
      ipso &found.
  - lemma built
      : remove.edge &u &v (Graph.Directed.introduction &m)
        = Graph.Directed.introduction
            (Map.Ordered.insert (&u \product (Menge.Ordered.remove &v &s)) &m).
    {
      unfold remove.edge in |- *.
      leibniz &f in |- *.
      quod idem est.
    }
    leibniz &built in |- *.
    match (Bool.Law.dichotomy (&x == &u)) with | e | n end.
    + let proof same := modus aequans (Setoid.Decidable.reflection &x &u), &e.
      leibniz &same in |- *.
      leibniz (&here &u (Menge.Ordered.remove &v &s) &m) in |- *.
      lemma stored : successors &u (Graph.Directed.introduction &m) = &s.
      {
        unfold successors in |- *.
        leibniz &f in |- *.
        quod idem est.
      }
      leibniz &stored in |- *.
      let proof r := Menge.Ordered.Law.removal.membership &v &y &s.
      divide et impera.
      * intro h.
        modus aequans &r, &h |- p.
        match &p with | found yv end.
        divide et impera.
        -- ipso &found.
        --
          intro both.
          match &both with | _ ye end.
          ex (&yv &ye) quodlibet.
      * intro h.
        match &h with | found other end.
        lemma yv : \neg (&y = &v).
        {
          intro ye.
          ex (&other ((refl &u) \conj &ye)) quodlibet.
        }
        ipso (modus aequans &r, (&found \conj &yv)).
    + let proof different := modus aequans (Setoid.Decidable.Law.equality.refutation &x &u), &n.
      leibniz (&there &x &u (Menge.Ordered.remove &v &s) &m &different) in |- *.
      divide et impera.
      * intro h.
        divide et impera.
        -- ipso &h.
        --
          intro both.
          match &both with | xu _ end.
          ex (&different &xu) quodlibet.
      * intro h.
        match &h with | found _ end.
        ipso &found.
Qed.

(* Graph.Directed.Law.removal.edge.validity *)
Theorem validity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K),
      Valid g -> Valid (remove.edge u v g).
Proof.
  intros K E R O u v g valid x y h.
  unfold Edge in &h.
  modus aequans (removal.edge.adjacency &u &v &x &y &g), &h |- p.
  match &p with | found _ end.
  let proof inside
    : Contains &y &g
    := &valid &x &y &found.
  unfold Contains in |- *.
  leibniz (removal.edge.membership &u &v &y &g) in |- *.
  ipso &inside.
Qed.

End edge. (* Graph.Directed.Law.removal.edge *)

End removal. (* Graph.Directed.Law.removal *)

Module vertices. (* Graph.Directed.Law.vertices *)

(* Graph.Directed.Law.vertices.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (v : K) (g : Directed K),
      test.member v g = true \Biconditional v \in vertices g.
Proof.
  intros K E R O v g.
  match &g : Directed with | introduction m end.
  ipso (Map.Ordered.Law.keys.list.membership &v &m).
Qed.

End vertices. (* Graph.Directed.Law.vertices *)

Module edges. (* Graph.Directed.Law.edges *)

(* Graph.Directed.Law.edges.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K),
      test.edge u v g = true \Biconditional (u \product v) \in edges g.
Proof.
  intros K E R O u v g.
  unfold edges in |- *.
  let proof b
    := List.Law.binding.membership (vertices &g)
        (\fun (w : &K) .
          ((\product) w) \map ((successors w &g) \into \List[&K]))
        (&u \product &v).
  divide et impera.
  - intro h.
    lemma vertex : test.member &u &g = true.
    {
      unfold test.edge in &h.
      match &g : Directed with | introduction inner end.
      unfold test.member, Map.Ordered.test.member in |- *.
      unfold successors in &h.
      match (Map.Ordered.find &u &inner) with | | s end.
      - unfold Option.unwrap.or in &h.
        leibniz (Menge.Ordered.Law.empty.membership &v) in &h.
        ex &h quodlibet.
      - quod idem est.
    }
    let proof listed := modus aequans (vertices.membership &u &g), &vertex.
    let proof inside
      := modus aequans (Menge.Ordered.Law.conversion.membership &v (successors &u &g)), &h.
    let proof mapped
      := List.Law.mapping.preservation.membership ((\product) &u) &v
          ((successors &u &g) \into \List[&K]) &inside.
    ipso (modus aequans &b, (Exists.introduction &u (&listed \conj &mapped))).
  - intro h.
    modus aequans &b, &h |- w.
    match &w with | w' c end.
    match &c with | _ m end.
    modus aequans
      (List.Law.mapping.membership.specification ((\product) &w') (&u \product &v)
        ((successors &w' &g) \into \List[&K])), &m |- z.
    match &z with | z' d end.
    match &d with | inside e end.
    match (Product.Law.injectivity &e) with | uw vz end.
    leibniz
      -> &uw,
      -> &vz
      in |- *.
    ipso (modus aequans (Menge.Ordered.Law.conversion.membership &z' (successors &w' &g)), &inside).
Qed.

End edges. (* Graph.Directed.Law.edges *)

Module counting. (* Graph.Directed.Law.counting *)

Module vertices. (* Graph.Directed.Law.counting.vertices *)

(* Graph.Directed.Law.counting.vertices.specification *)
Theorem specification
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K),
      \cardinality g = \cardinality (vertices g).
Proof.
  intros K E R O g.
  match &g : Directed with | introduction m end.
  ipso (symm (Map.Ordered.Law.keys.list.length &m)).
Qed.

(* Graph.Directed.Law.counting.vertices.empty *)
Theorem empty
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K),
      \cardinality g = Nat0.Fast.Zero \Biconditional \forall (v : K), test.member v g = false.
Proof.
  intros K E R O g.
  leibniz (counting.vertices.specification &g) in |- *.
  lemma listed : \forall (v : &K), test.member v &g = true \Biconditional v \in vertices &g.
  {
    intro v.
    ipso (vertices.membership &v &g).
  }
  match (vertices &g) with | | b l end.
  - divide et impera.
    + intros z v.
      match (Bool.Law.dichotomy (test.member &v &g)) with | t | f end.
      * modus aequans (&listed &v), &t |- c.
        ex &c quodlibet.
      * ipso &f.
    + intro h.
      quod idem est.
  - divide et impera.
    + intro h.
      lemma positive : \forall (n : \Nat0.Fast), \neg ((\increment n) = Nat0.Fast.Zero).
      {
        intro n.
        intro e.
        match &n with | | p end; ex &e quodlibet.
      }
      leibniz (List.Law.length.case.recurrence &b &l) in &h.
      ex (&positive _ &h) quodlibet.
    + intro h.
      lemma first : &b \in (&b :: &l).
      {
        ipso ((refl &b) \disj _).
      }
      modus aequans (&listed &b), &first |- m.
      leibniz (&h &b) in &m.
      ex &m quodlibet.
Qed.

End vertices. (* Graph.Directed.Law.counting.vertices *)

End counting. (* Graph.Directed.Law.counting *)

Module conversion. (* Graph.Directed.Law.conversion *)

Module list. (* Graph.Directed.Law.conversion.list *)

(* Graph.Directed.Law.conversion.list.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (l : \List[K \Product K]) (x : K) (y : K),
      test.edge x y (l \into Directed K) = true
      \Biconditional (x \product y) \in l.
Proof.
  intros K E R O l x y.
  lemma folded
    : \forall (l' : \List[&K \Product &K]) (g0 : Directed &K),
        test.edge &x &y
          (List.fold.left
            (\fun (g : Directed &K) (p : &K \Product &K) .
              insert.edge (\pi_1 p) (\pi_2 p) g)
            g0 l')
        = true
        \Biconditional (&x \product &y) \in l' \Disjunction test.edge &x &y g0 = true.
  {
    intro l'.
    match &l' with | | p l'' by IH end by List.induction.
    - intro g0.
      simpl.
      divide et impera.
      + intro h.
        disj _, &h.
      + intro h.
        match &h with | z | h' end.
        * ex &z quodlibet.
        * ipso &h'.
    - intro g0.
      unfold List.fold.left in |- *.
      match &p with | a c end.
      let proof step := &IH (insert.edge &a &c &g0).
      let proof added := insertion.edge.adjacency &a &c &x &y &g0.
      unfold \pi_1, \pi_2 in |- *.
      divide et impera.
      + intro h.
        modus aequans &step, &h |- d.
        match &d with | later | edge end.
        * ipso ((_ \disj &later) \disj _).
        * modus aequans &added, &edge |- d'.
          match &d' with | both | old end.
          --
            match &both with | xa yc end.
            leibniz
              -> &xa,
              -> &yc
              in |- *.
            ipso (((refl _) \disj _) \disj _).
          -- disj _, &old.
      + intro h.
        match &h with | front | old end.
        * leibniz (List.Law.membership.case.recurrence (&x \product &y) (&a \product &c) &l'') in &front.
          match &front with | e | later end.
          --
            match (Product.Law.injectivity &e) with | xa yc end.
            ipso
              (modus aequans &step,
                (_ \disj (modus aequans &added, ((&xa \conj &yc) \disj _)))).
          -- ipso (modus aequans &step, (&later \disj _)).
        * ipso (modus aequans &step, (_ \disj (modus aequans &added, (_ \disj &old)))).
  }
  let proof f := &folded &l \empty.
  leibniz (empty.adjacency &x &y) in &f.
  divide et impera.
  - intro h.
    modus aequans &f, &h |- d.
    match &d with | inside | z end.
    + ipso &inside.
    + ex &z quodlibet.
  - intro h.
    ipso (modus aequans &f, (&h \disj _)).
Qed.

(* Graph.Directed.Law.conversion.list.validity *)
Theorem validity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (l : \List[K \Product K]),
      Valid (l \into Directed K).
Proof.
  intros K E R O l.
  lemma folded
    : \forall (l' : \List[&K \Product &K]) (g0 : Directed &K),
        Valid g0
        -> Valid
            (List.fold.left
              (\fun (g : Directed &K) (p : &K \Product &K) .
                insert.edge (\pi_1 p) (\pi_2 p) g)
              g0 l').
  {
    intro l'.
    match &l' with | | p l'' by IH end by List.induction.
    - ut supra.
    - intros g0 valid.
      unfold List.fold.left in |- *.
      ipso
        (&IH (insert.edge (\pi_1 &p) (\pi_2 &p) &g0)
          (insertion.edge.validity (\pi_1 &p) (\pi_2 &p) &g0 &valid)).
  }
  ipso (&folded &l \empty (empty.validity)).
Qed.

End list. (* Graph.Directed.Law.conversion.list *)

End conversion. (* Graph.Directed.Law.conversion *)

(* Two graphs with the same vertices and the same edges are the same graph. *)
(* Graph.Directed.Law.extensionality *)
Theorem extensionality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g1 : Directed K) (g2 : Directed K),
      (\forall (v : K), test.member v g1 = test.member v g2)
      -> (\forall (u : K) (v : K), test.edge u v g1 = test.edge u v g2)
      -> g1 = g2.
Proof.
  intros K E R O g1 g2 m e.
  match &g1 : Directed with | introduction m1 end.
  match &g2 : Directed with | introduction m2 end.
  lemma facto : \forall (u : &K), Map.Ordered.find u &m1 = Map.Ordered.find u &m2.
  {
    intro u.
    let proof same
      := Menge.Ordered.Law.membership.extensionality
          (successors &u (Graph.Directed.introduction &m1))
          (successors &u (Graph.Directed.introduction &m2))
          (&e &u).
    let proof member := &m &u.
    unfold successors in &same.
    unfold test.member, Map.Ordered.test.member in &member.
    match (Map.Ordered.find &u &m1) with | | s1 end;
      match (Map.Ordered.find &u &m2) with | | s2 end.
    - quod idem est.
    - ex &member quodlibet.
    - ex &member quodlibet.
    - ipso (congru Some, &same).
  }
  ipso (congru Graph.Directed.introduction, (Map.Ordered.Law.extensionality &m1 &m2 facto)).
Qed.

Module equality. (* Graph.Directed.Law.equality *)

(* Graph.Directed.Law.equality.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g1 : Directed K) (g2 : Directed K),
      equal_to g1 g2 = true \Biconditional g1 = g2.
Proof.
  intros K E R O g1 g2.
  match &g1 : Directed with | introduction m1 end.
  match &g2 : Directed with | introduction m2 end.
  unfold equal_to in |- *.
  let proof r := Comparable.Law.equality.reflection &m1 &m2.
  divide et impera.
  - intro e.
    modus aequans &r, &e |- same.
    ipso (congru Graph.Directed.introduction, &same).
  - intro e.
    exue &e |- same.
    ipso (modus aequans &r, &same).
Qed.

End equality. (* Graph.Directed.Law.equality *)

Module walking. (* Graph.Directed.Law.walking *)

(* Graph.Directed.Law.walking.head *)
#[local]
Lemma head : \forall {K : \Universe} (l : \List[K]), List.last (List.reverse l) = List.head l.
Proof.
  intros K l.
  leibniz
    -> (List.Law.last.reversal (List.reverse &l)),
    -> (List.Law.reversal.involution &l)
    in |- *.
  quod idem est.
Qed.

(* What a walk is made of: its first vertex, the edge to the next one, and the walk after it. *)
(* Graph.Directed.Law.walking.inversion *)
Theorem inversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {l : \List[K]} {g : Directed K},
      Walk l g
      -> match l with
         | []      => \Verum
         | x :: l' =>
             Contains x g
             \Conjunction (match l' with
                           | []     => \Verum
                           | y :: _ => Edge x y g
                           end)
             \Conjunction Walk l' g
         end.
Proof.
  intros K E R O l g h.
  match &h with | Empty g | Singleton x g v | Step x y l' g v e w end.
  - ipso \verum.
  - ipso (&v \conj (\verum \conj (Walk.Empty &g))).
  - ipso (&v \conj (&e \conj &w)).
Qed.

Module reverse. (* Graph.Directed.Law.walking.reverse *)

(* What a walk read backward is made of: its first vertex, the edge from the next one, and the walk
 * after it.
 *)
(* Graph.Directed.Law.walking.reverse.inversion *)
Theorem inversion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      {r : \List[K]} {g : Directed K},
      Walk.Reverse r g
      -> match r with
         | []      => \Verum
         | v :: r' =>
             Contains v g
             \Conjunction (match r' with
                           | []     => \Verum
                           | w :: _ => Edge w v g
                           end)
             \Conjunction Walk.Reverse r' g
         end.
Proof.
  intros K E R O r g h.
  match &h with | Empty g | Singleton v g c | Step v w r' g c e b end.
  - ipso \verum.
  - ipso (&c \conj (\verum \conj (Walk.Reverse.Empty &g))).
  - ipso (&c \conj (&e \conj &b)).
Qed.

End reverse. (* Graph.Directed.Law.walking.reverse *)

(* Graph.Directed.Law.walking.extension *)
#[local]
Lemma extension
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K)
      (r : \List[K]) (x : K),
      Walk.Reverse (r ++ x :: []) g
      \Biconditional Walk.Reverse r g \Conjunction Contains x g
          \Conjunction (match List.last r with
                        | None   => \Verum
                        | Some w => Edge x w g
                        end).
Proof.
  intros K E R O g r x.
  match &r with | | v r' by IH end by List.induction.
  - divide et impera.
    + intro h.
      match (walking.reverse.inversion &h) with | cx _ end.
      ipso ((Walk.Reverse.Empty &g) \conj (&cx \conj \verum)).
    + intro h.
      match &h with | _ rest end.
      match &rest with | cx _ end.
      ipso (Walk.Reverse.Singleton &x &g &cx).
  - match &r' with | | w r'' end.
    + divide et impera.
      * intro h.
        match (walking.reverse.inversion &h) with | cv rest end.
        match &rest with | e bx end.
        match (walking.reverse.inversion &bx) with | cx _ end.
        ipso ((Walk.Reverse.Singleton &v &g &cv) \conj (&cx \conj &e)).
      * intro h.
        match &h with | bv rest end.
        match (walking.reverse.inversion &bv) with | cv _ end.
        match &rest with | cx e end.
        ipso (Walk.Reverse.Step &v &x [] &g &cv &e (Walk.Reverse.Singleton &x &g &cx)).
    + leibniz
        -> (List.Law.last.invariance &v &w &r''),
        -> (List.Law.concatenation.case.recurrence &v (&w :: &r'') (&x :: [])),
        -> (List.Law.concatenation.case.recurrence &w &r'' (&x :: []))
        in |- *.
      leibniz (List.Law.concatenation.case.recurrence &w &r'' (&x :: [])) in &IH.
      divide et impera.
      * intro h.
        match (walking.reverse.inversion &h) with | cv rest end.
        match &rest with | e b end.
        match (modus aequans &IH, &b) with | bw rest' end.
        match &rest' with | cx f end.
        ipso ((Walk.Reverse.Step &v &w &r'' &g &cv &e &bw) \conj (&cx \conj &f)).
      * intro h.
        match &h with | bv rest end.
        match (walking.reverse.inversion &bv) with | cv rest' end.
        match &rest' with | e bw end.
        match &rest with | cx f end.
        ipso
          (Walk.Reverse.Step &v &w (&r'' ++ &x :: []) &g &cv &e
            (modus aequans &IH, (&bw \conj (&cx \conj &f)))).
Qed.

(* Graph.Directed.Law.walking.reversal *)
Theorem reversal
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K)
      (l : \List[K]),
      Walk l g \Biconditional Walk.Reverse (List.reverse l) g.
Proof.
  intros K E R O g l.
  match &l with | | x l' by IH end by List.induction.
  - divide et impera.
    + intro h.
      ipso (Walk.Reverse.Empty &g).
    + intro h.
      ipso (Walk.Empty &g).
  - leibniz (List.Law.reversal.case.recurrence &x &l') in |- *.
    let proof b := walking.extension &g (List.reverse &l') &x.
    leibniz (walking.head &l') in &b.
    match &l' with | | y l'' end.
    + divide et impera.
      * intro h.
        match (walking.inversion &h) with | cx _ end.
        ipso (modus aequans &b, ((Walk.Reverse.Empty &g) \conj (&cx \conj \verum))).
      * intro h.
        match (modus aequans &b, &h) with | _ rest end.
        match &rest with | cx _ end.
        ipso (Walk.Singleton &x &g &cx).
    + divide et impera.
      * intro h.
        match (walking.inversion &h) with | cx rest end.
        match &rest with | f w end.
        ipso (modus aequans &b, ((modus aequans &IH, &w) \conj (&cx \conj &f))).
      * intro h.
        match (modus aequans &b, &h) with | br rest end.
        match &rest with | cx f end.
        ipso (Walk.Step &x &y &l'' &g &cx &f (modus aequans &IH, &br)).
Qed.

(* A walk read backward, turned around, is a walk from its last vertex to its first. *)
(* Graph.Directed.Law.walking.forward *)
Theorem forward
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K)
      (p : \List[K])
      (u : K) (v : K),
      Walk.Reverse p g -> List.head p = Some v -> List.last p = Some u ->
      Walk (List.reverse p) g \Conjunction List.head (List.reverse p) = Some u
      \Conjunction List.last (List.reverse p) = Some v.
Proof.
  intros K E R O g p u v b hp bp.
  divide et impera.
  - lemma b' : Walk.Reverse (List.reverse (List.reverse &p)) &g.
    {
      leibniz (List.Law.reversal.involution &p) in |- *.
      ipso &b.
    }
    ipso (modus aequans (walking.reversal &g (List.reverse &p)), &b').
  - divide et impera.
    + let proof h := walking.head (List.reverse &p).
      leibniz (List.Law.reversal.involution &p) in &h.
      leibniz (symm &h) in |- *.
      ipso &bp.
    + leibniz
        -> (List.Law.last.reversal (List.reverse &p)),
        -> (List.Law.reversal.involution &p)
        in |- *.
      ipso &hp.
Qed.

(* A walk turned around is a walk read backward, from its last vertex to its first. *)
(* Graph.Directed.Law.walking.backward *)
Theorem backward
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K)
      (l : \List[K])
      (u : K) (v : K),
      Walk l g -> List.head l = Some u -> List.last l = Some v ->
      Walk.Reverse (List.reverse l) g \Conjunction List.head (List.reverse l) = Some v
      \Conjunction List.last (List.reverse l) = Some u.
Proof.
  intros K E R O g l u v w hl ll.
  divide et impera.
  - ipso (modus aequans (walking.reversal &g &l), &w).
  - divide et impera.
    + leibniz (symm (List.Law.last.reversal &l)) in |- *.
      ipso &ll.
    + leibniz (walking.head &l) in |- *.
      ipso &hl.
Qed.

End walking. (* Graph.Directed.Law.walking *)

Module order. (* Graph.Directed.Law.order *)

Module strict. (* Graph.Directed.Law.order.strict *)

(* Graph.Directed.Law.order.strict.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g1 : Directed K) (g2 : Directed K),
      precedes g1 g2 = true \Biconditional Precedes g1 g2.
Proof.
  intros K E R O g1 g2.
  match &g1 : Directed with | introduction m1 end.
  match &g2 : Directed with | introduction m2 end.
  ipso (Ordered.reflection &m1 &m2).
Qed.

(* Graph.Directed.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K),
      \neg (Precedes g g).
Proof.
  intros K E R O g.
  match &g : Directed with | introduction m end.
  ipso (Ordered.irreflexivity &m).
Qed.

(* Graph.Directed.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g1 : Directed K) (g2 : Directed K) (g3 : Directed K),
      Precedes g1 g2 -> Precedes g2 g3 -> Precedes g1 g3.
Proof.
  intros K E R O g1 g2 g3.
  match &g1 : Directed with | introduction m1 end.
  match &g2 : Directed with | introduction m2 end.
  match &g3 : Directed with | introduction m3 end.
  ipso (Ordered.transitivity &m1 &m2 &m3).
Qed.

(* Graph.Directed.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g1 : Directed K) (g2 : Directed K),
      Precedes g1 g2 \Disjunction g1 = g2 \Disjunction Precedes g2 g1.
Proof.
  intros K E R O g1 g2.
  match &g1 : Directed with | introduction m1 end.
  match &g2 : Directed with | introduction m2 end.
  match (Ordered.trichotomy &m1 &m2) : Disjunction with
  | introduction_left before
  | introduction_right rest
  end.
  - ipso (&before \disj _).
  - match &rest : Disjunction with | introduction_left e | introduction_right after end.
    + ipso (_ \disj ((congru Graph.Directed.introduction, &e) \disj _)).
    + ipso (_ \disj (_ \disj &after)).
Qed.

End strict. (* Graph.Directed.Law.order.strict *)

End order. (* Graph.Directed.Law.order *)

End Law. (* Graph.Directed.Law *)

End Directed. (* Graph.Directed *)

#[export]
Abbreviation Directed := Directed.T.

End Graph. (* Graph *)

#[export]
Existing Instance Graph.Directed.List_into_graph_directed.

#[export]
Existing Instance Graph.Directed.Graph_Directed_sized.

#[export]
Existing Instance Graph.Directed.Graph_Directed_emptiable.

(* A graph contains its vertices. *)
#[export]
Instance Graph_Directed_container
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R}, Container (Graph.Directed K) K :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Container.Contains := @Graph.Directed.Contains K E R O |}).

(* Two graphs are equal when they have the same vertices and the same edges. *)
#[export]
Instance Graph_Directed_comparable
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R},
      Comparable (Graph.Directed K) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Setoid.Decidable.equal_to := @Graph.Directed.equal_to K E R O
      ; Setoid.Decidable.reflection := @Graph.Directed.Law.equality.reflection K E R O |}).

#[export]
Instance Graph_Directed_hash
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {X : Hash K},
      Hash (Graph.Directed K) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) (X : Hash K) .
    ({| Hash.absorb :=
          \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
            Graph.Directed.hash.absorb |}).

(* Graphs are ordered by their pairs of a vertex and its successors, lexicographically. *)
#[export]
Instance Graph_Directed_ordered
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R},
      Ordered (@Graph.Directed.Precedes K E R O) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Ordered.precedes      := @Graph.Directed.precedes K E R O
      ; Ordered.reflection    := Graph.Directed.Law.order.strict.reflection
      ; Ordered.irreflexivity := Graph.Directed.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := Graph.Directed.Law.order.strict.transitivity
      ; Ordered.trichotomy    := Graph.Directed.Law.order.strict.trichotomy |}).
