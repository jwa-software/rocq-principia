(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.Graph.Directed.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Collection.Menge.Ordered.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Module Graph. (* Graph *)

Module Directed. (* Graph.Directed *)

(* The searches of a graph from a vertex. *)
Module Search. (* Graph.Directed.Search *)

(* Breadth-first search: the vertices are visited one layer at a time, by the
 * fewest edges from the start.
 *)
Module Breadth. (* Graph.Directed.Search.Breadth *)

#[local]
Open Scope principia_list_scope.

(* Each walk [p] of [frontier], read backward, extended by each successor of the
 * vertex it ends at.
 *)
(* Graph.Directed.Search.Breadth.candidates *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \List[\List[K]] -> \List[\List[K]]]
 *)
#[local]
Definition candidates
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (frontier : \List[\List[K]]) .
  frontier
    \bind (\fun (p : \List[K]) .
      match p with
      | []     => []
      | x :: _ =>
          (\fun (y : K) . y :: p)
            \map ((Graph.Directed.successors x g) \into \List[K])
      end).

(* The walks of [c], read backward, that end at a vertex not yet in [table], put
 * into [table] and onto [next]; the first walk to reach a vertex is kept.
 *)
(* Graph.Directed.Search.Breadth.admit *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \List[\List[K]] -> \List[\List[K]] ->
 *   Map.Avl K (\List[K]) -> (\List[\List[K]]) \Product (Map.Avl K (\List[K]))]
 *)
#[local]
Fixpoint admit {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Graph.Directed K) (c : \List[\List[K]]) (next : \List[\List[K]])
  (table : Map.Avl K (\List[K]))
  : (\List[\List[K]]) \Product (Map.Avl K (\List[K])) :=
  match c with
  | []      => (next \product table)
  | q :: c' =>
      match q with
      | []     => admit g c' next table
      | y :: _ =>
          match Graph.Directed.belongs_to y g with
          | false => admit g c' next table
          | true  =>
              match Map.Avl.belongs_to y table with
              | true  => admit g c' next table
              | false => admit g c' (q :: next) (Map.Avl.insert (y \product q) table)
              end
          end
      end
  end.

(* [table] grown one layer of vertices at a time from [frontier], at most [fuel]
 * layers.
 *)
(* Graph.Directed.Search.Breadth.layers *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \Nat0 -> \List[\List[K]] ->
 *   Map.Avl K (\List[K]) -> Map.Avl K (\List[K])]
 *)
#[local]
Definition layers
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Graph.Directed K) (fuel : \Nat0) (frontier : \List[\List[K]])
      (table : Map.Avl K (\List[K])) .
  match fuel with
  | Nat0.Zero       => table
  | Nat0.Positive p =>
      (fix go (fuel : \Nat) (frontier : \List[\List[K]]) (table : Map.Avl K (\List[K]))
          {struct fuel} : Map.Avl K (\List[K]) :=
        match frontier with
        | []     => table
        | _ :: _ =>
            match admit g (candidates g frontier) [] table with
            | next \product table' =>
                match fuel with
                | Nat.One             => table'
                | Nat.Successor fuel' => go fuel' next table'
                end
            end
        end) p frontier table
  end.

(* For each vertex reached from [u], a walk to it from [u] with the fewest edges,
 * read backward.
 *)
(* Graph.Directed.Search.Breadth.reached *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Graph.Directed K -> Map.Avl K (\List[K])]
 *)
#[local]
Definition reached
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (g : Graph.Directed K) .
  match Graph.Directed.belongs_to u g with
  | false => \empty
  | true  =>
      layers g ((\cardinality g) \into \Nat0)
        ((u :: []) :: [])
        (Map.Avl.insert (u \product (u :: [])) \empty)
  end.

(* The number of edges of a walk with the vertices of [p]. *)
(* Graph.Directed.Search.Breadth.stretch *)
(* [\forall {K : \Universe}, \List[K] -> \Nat0.Fast] *)
#[local]
Definition stretch := \fun {K : \Universe} (p : \List[K]) .
  match p with
  | []      => Nat0.Fast.Zero
  | _ :: p' => \cardinality p'
  end.

(* Each vertex reached from [u] with the fewest edges on a walk to it from [u],
 * found by a breadth-first search, one layer of vertices at a time.
 *)
(* Graph.Directed.Search.Breadth.distances *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Graph.Directed K -> Map.Avl K \Nat0.Fast]
 *)
Definition distances
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (g : Graph.Directed K) .
  Map.Avl.map stretch (reached u g).

Module path. (* Graph.Directed.Search.Breadth.path *)

(* A walk from [u] to [v] with the fewest edges, [None] where no walk exists;
 * found by the breadth-first search of [distances].
 *)
(* Graph.Directed.Search.Breadth.path.shortest *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Graph.Directed K -> Option (\List[K])]
 *)
Definition shortest
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (v : K) (g : Graph.Directed K) .
  List.reverse \map (Map.Avl.find v (reached u g)).

End path. (* Graph.Directed.Search.Breadth.path *)

Module Proposition. (* Graph.Directed.Search.Breadth.Proposition *)

(* Every entry of [T] is a walk from [u] to its key, read backward. *)
(* Graph.Directed.Search.Breadth.Proposition.Sound *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Graph.Directed K -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Sound
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Graph.Directed K)
      (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]),
    Map.Avl.find v T = Some p
      -> List.head p = Some v
        \Conjunction Graph.Directed.Walk.Reverse p g
        \Conjunction List.last p = Some u.

(* No walk from [u] to a key of [T] is shorter than the entry of the key. *)
(* Graph.Directed.Search.Breadth.Proposition.Least *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Graph.Directed K -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Least
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Graph.Directed K)
      (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]),
    Map.Avl.find v T = Some p ->
    \forall (r : \List[K]),
      Graph.Directed.Walk.Reverse r g -> List.head r = Some v -> List.last r = Some u ->
      \forall (n : \Nat0), List.Proposition.Bounded n r -> List.Proposition.Bounded n p.

(* Every walk of [F] is the entry of the vertex it ends at, with at most [k]
 * vertices.
 *)
(* Graph.Directed.Search.Breadth.Proposition.Front *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[\List[K]] -> Map.Avl K (\List[K]) -> \Nat0 -> \Prop]
 *)
#[local]
Definition Front
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (k : \Nat0) .
  \forall (q : \List[K]),
    List.Proposition.BelongsTo q F ->
    (\forsome (v : K), List.head q = Some v \Conjunction Map.Avl.find v T = Some q)
      \Conjunction List.Proposition.Bounded k q.

(* Every vertex with a walk to it from [u] of at most [k] vertices is a key of
 * [T].
 *)
(* Graph.Directed.Search.Breadth.Proposition.Near *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Graph.Directed K -> Map.Avl K (\List[K]) -> \Nat0 -> \Prop]
 *)
#[local]
Definition Near
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Graph.Directed K)
      (T : Map.Avl K (\List[K])) (k : \Nat0) .
  \forall (r : \List[K]) (v : K),
    Graph.Directed.Walk.Reverse r g
      -> List.head r = Some v
      -> List.last r = Some u
      -> List.Proposition.Bounded k r ->
    Map.Avl.Proposition.BelongsTo v T.

(* A vertex that a key of [T] has an edge to is a key too, or the key ends a
 * walk of [F].
 *)
(* Graph.Directed.Search.Breadth.Proposition.Open *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \List[\List[K]] -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Open
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (F : \List[\List[K]]) (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]) (y : K),
    Map.Avl.find v T = Some p -> Graph.Directed.Proposition.Edge v y g -> Graph.Directed.Proposition.BelongsTo y g ->
    Map.Avl.Proposition.BelongsTo y T
    \Disjunction \forsome (q : \List[K]), List.Proposition.BelongsTo q F \Conjunction List.head q = Some v.

(* A vertex that a key of [T] has an edge to is a key too. *)
(* Graph.Directed.Search.Breadth.Proposition.Closed *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Closed
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]) (y : K),
    Map.Avl.find v T = Some p -> Graph.Directed.Proposition.Edge v y g -> Graph.Directed.Proposition.BelongsTo y g ->
    Map.Avl.Proposition.BelongsTo y T.

End Proposition. (* Graph.Directed.Search.Breadth.Proposition *)

(* The vertices of [g] that are no keys of [T]. *)
(* Graph.Directed.Search.Breadth.unreached *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> Map.Avl K (\List[K]) -> \List[K]]
 *)
#[local]
Definition unreached
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (T : Map.Avl K (\List[K])) .
  List.filter (\fun (v : K) . \not (Map.Avl.belongs_to v T)) (Graph.Directed.vertices g).

Module Law. (* Graph.Directed.Search.Breadth.Law *)

Module layering. (* Graph.Directed.Search.Breadth.Law.layering *)

Module bounded. (* Graph.Directed.Search.Breadth.Law.layering.bounded *)

(* Graph.Directed.Search.Breadth.Law.layering.bounded.empty *)
#[local]
Lemma empty
  : \forall {K : \Universe} (a : \List[K]) (y : K), List.Proposition.Bounded Nat0.Zero a -> List.Proposition.BelongsTo y a -> \Falsum.
Proof.
  intros K a y b c.
  match a with | | x a' end.
  - ex c quodlibet.
  - ex (List.Law.bounded.absurdity x a' b) quodlibet.
Qed.

(* A list of [x] and what [q] holds fits each bound that [r] meets, where [r]
 * misses [k] and [q] meets it.
 *)
(* Graph.Directed.Search.Breadth.Law.layering.bounded.exchange *)
#[local]
Lemma exchange
  : \forall {K : \Universe} (r : \List[K]) (n : \Nat0) (k : \Nat0) (q : \List[K]) (x : K),
      List.Proposition.Bounded n r -> \neg List.Proposition.Bounded k r -> List.Proposition.Bounded k q -> List.Proposition.Bounded n (x :: q).
Proof.
  intros K r.
  match r with | | y r' by IH end by List.induction.
  - intros n k q x b nb bq.
    ex (nb \verum) quodlibet.
  - intros n k q x b nb bq.
    match (List.Law.bounded.inversion b) with | m rest end.
    match rest with | nm br end.
    leibniz nm in |- *.
    match q with | | z q' end.
    + ipso (List.Law.bounded.ascent m x [] \verum).
    + match (List.Law.bounded.inversion bq) with | j rest' end.
      match rest' with | kj bq' end.
      leibniz kj in nb.
      let proof nb'
        : \neg List.Proposition.Bounded j r'
        := \fun (c : List.Proposition.Bounded j r') . nb (List.Law.bounded.ascent j y r' c).
      ipso (List.Law.bounded.ascent m x (z :: q') (IH m j q' z br nb' bq')).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.bounded.weakening *)
#[local]
Lemma weakening
  : \forall {K : \Universe} (q : K -> \Bool) (q' : K -> \Bool) (l : \List[K]) (n : \Nat0),
      (\forall (x : K), q' x = true -> q x = true) ->
      List.Proposition.Bounded n (List.filter q l) -> List.Proposition.Bounded n (List.filter q' l).
Proof.
  intros K q q' l.
  match l with | | x l' by IH end by List.induction.
  - intros n s h.
    ipso \verum.
  - intros n s h.
    leibniz (List.Law.filtering.case.recurrence q x l') in h.
    leibniz (List.Law.filtering.case.recurrence q' x l') in |- *.
    match (Bool.Law.dichotomy (q' x)) with | t' | f' end.
    + leibniz t' in |- *.
      leibniz (s x t') in h.
      match (List.Law.bounded.inversion h) with | m rest end.
      match rest with | nm b end.
      leibniz nm in |- *.
      ipso (List.Law.bounded.ascent m x (List.filter q' l') (IH m s b)).
    + leibniz f' in |- *.
      match (Bool.Law.dichotomy (q x)) with | t | f end.
      * leibniz t in h.
        match (List.Law.bounded.inversion h) with | m rest end.
        match rest with | nm b end.
        leibniz nm in |- *.
        ipso (List.Law.bounded.extension m (List.filter q' l') (IH m s b)).
      * leibniz f in h.
        ipso (IH n s h).
Qed.

(* A filter that drops a vertex the other keeps is bounded one lower. *)
(* Graph.Directed.Search.Breadth.Law.layering.bounded.shrinking *)
#[local]
Lemma shrinking
  : \forall {K : \Universe} (q : K -> \Bool) (q' : K -> \Bool) (l : \List[K]) (y : K) (n : \Nat0),
      (\forall (x : K), q' x = true -> q x = true) -> List.Proposition.BelongsTo y l -> q y = true ->
      q' y = false -> List.Proposition.Bounded (\increment n) (List.filter q l) ->
      List.Proposition.Bounded n (List.filter q' l).
Proof.
  intros K q q' l y.
  match l with | | x l' by IH end by List.induction.
  - quod est absurdum.
  - intros n s c qy q'y h.
    leibniz (List.Law.filtering.case.recurrence q x l') in h.
    leibniz (List.Law.filtering.case.recurrence q' x l') in |- *.
    match (Bool.Law.dichotomy (q' x)) with | t' | f' end.
    + leibniz t' in |- *.
      leibniz (s x t') in h.
      lemma later : List.Proposition.BelongsTo y l'.
      {
        leibniz (List.Law.membership.case.recurrence y x l') in c.
        match c with | same | later end.
        - leibniz same in q'y.
          leibniz t' in q'y.
          ex q'y quodlibet.
        - ipso later.
      }
      let proof b := List.Law.bounded.descent h.
      lemma inside : List.Proposition.BelongsTo y (List.filter q l').
      {
        ipso (modus aequans (List.Law.filtering.specification q y l'), (later \conj qy)).
      }
      match (List.filter q l') with | | z k end |- e.
      * ex inside quodlibet.
      * match (List.Law.bounded.inversion b) with | m rest end.
        match rest with | nm _ end.
        leibniz nm in b |- *.
        ipso (List.Law.bounded.ascent m x (List.filter q' l') (IH m s later qy q'y b)).
    + leibniz f' in |- *.
      match (Bool.Law.dichotomy (q x)) with | t | f end.
      * leibniz t in h.
        ipso
          (layering.bounded.weakening q q' l' n s
            (List.Law.bounded.descent h)).
      * leibniz f in h.
        lemma later : List.Proposition.BelongsTo y l'.
        {
          leibniz (List.Law.membership.case.recurrence y x l') in c.
          match c with | same | later end.
          - leibniz same in qy.
            leibniz f in qy.
            ex qy quodlibet.
          - ipso later.
        }
        ipso (IH n s later qy q'y h).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.bounded.appending *)
#[local]
Lemma appending
  : \forall {K : \Universe} (a : \List[K]) (x : K) (k : \Nat0),
      List.Proposition.Bounded k a -> List.Proposition.Bounded (\increment k) (a ++ x :: []).
Proof.
  intros K a x.
  match a with | | y a' by IH end by List.induction.
  - intros k h.
    ipso (List.Law.bounded.ascent k x [] \verum).
  - intros k h.
    leibniz (List.Law.concatenation.case.recurrence y a' (x :: [])) in |- *.
    match (List.Law.bounded.inversion h) with | m rest end.
    match rest with | km b end.
    leibniz km in |- *.
    ipso (List.Law.bounded.ascent (\increment m) y (a' ++ x :: []) (IH m b)).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.bounded.reversing *)
#[local]
Lemma reversing
  : \forall {K : \Universe} (l : \List[K]) (n : \Nat0),
      List.Proposition.Bounded n l
      -> List.Proposition.Bounded n (List.reverse l).
Proof.
  intros K l.
  match l with | | x l' by IH end by List.induction.
  - intros n h.
    ipso \verum.
  - intros n h.
    leibniz (List.Law.reversing.case.recurrence x l') in |- *.
    match (List.Law.bounded.inversion h) with | m rest end.
    match rest with | nm b end.
    leibniz nm in |- *.
    ipso (layering.bounded.appending (List.reverse l') x m (IH m b)).
Qed.

End bounded. (* Graph.Directed.Search.Breadth.Law.layering.bounded *)

Module admitting. (* Graph.Directed.Search.Breadth.Law.layering.admitting *)

(* Graph.Directed.Search.Breadth.Law.layering.admitting.step *)
#[local]
Lemma step
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (y : K) (s : \List[K])
      (c : \List[\List[K]]) (N : \List[\List[K]]) (T : Map.Avl K (\List[K])),
      admit g ((y :: s) :: c) N T
      = match Graph.Directed.belongs_to y g with
        | true  =>
            match Map.Avl.belongs_to y T with
            | true  => admit g c N T
            | false => admit g c ((y :: s) :: N) (Map.Avl.insert (y \product (y :: s)) T)
            end
        | false => admit g c N T
        end.
Proof.
  intros K E R O g y s c N T.
  quod idem est.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.insertion *)
#[local]
Lemma insertion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (T : Map.Avl K (\List[K])) (y : K) (q : \List[K]) (v : K)
      (p : \List[K]),
      \neg (Map.Avl.Proposition.BelongsTo y T) -> Map.Avl.find v T = Some p ->
      Map.Avl.find v (Map.Avl.insert (y \product q) T) = Some p.
Proof.
  intros K E R O T y q v p n e.
  match (Bool.Law.dichotomy (v == y)) with | t | f end.
  - let proof same := modus aequans (Setoid.Decidable.reflection v y), t.
    leibniz same in e.
    let proof mem
      := modus aequans (Map.Avl.Law.membership.specification y T), (Exists.introduction p e).
    ex (n mem) quodlibet.
  - let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation v y), f.
    leibniz (Map.Avl.Law.insertion.independence v y q T other) in |- *.
    ipso e.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.persistence *)
#[local]
Lemma persistence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v T = Some p -> Map.Avl.find v (\pi_2 (admit g c N T)) = Some p.
Proof.
  intros K E R O g c.
  match c with | | q c' by IH end by List.induction.
  - ut supra.
  - intros N T v p e.
    match q with | | y s end.
    + ipso (IH N T v p e).
    + leibniz (layering.admitting.step g y s c' N T) in |- *.
      match (Graph.Directed.belongs_to y g) with | | end |- m.
      * match (Map.Avl.belongs_to y T) with | | end |- n.
        -- ipso (IH N T v p e).
        --
          modus aequans (Bool.Law.falsity.specification (Map.Avl.belongs_to y T)), n |- absent.
          ipso
          (IH ((y :: s) :: N) (Map.Avl.insert (y \product (y :: s)) T) v p
            (layering.admitting.insertion T y (y :: s) v p absent e)).
      * ipso (IH N T v p e).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.keeping *)
#[local]
Lemma keeping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K),
      Map.Avl.Proposition.BelongsTo v T -> Map.Avl.Proposition.BelongsTo v (\pi_2 (admit g c N T)).
Proof.
  intros K E R O g c N T v h.
  match (modus aequans (Map.Avl.Law.membership.specification v T), h) with
  | introduction p e
  end.
  ipso
    (modus aequans (Map.Avl.Law.membership.specification v (\pi_2 (admit g c N T))),
      (Exists.introduction p (layering.admitting.persistence g c N T v p e))).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.origin *)
#[local]
Lemma origin
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v (\pi_2 (admit g c N T)) = Some p ->
      Map.Avl.find v T = Some p
      \Disjunction (List.Proposition.BelongsTo p c
        \Conjunction List.head p = Some v
        \Conjunction Graph.Directed.Proposition.BelongsTo v g
                    \Conjunction (\neg (Map.Avl.Proposition.BelongsTo v T))).
Proof.
  intros K E R O g c.
  match c with | | q c' by IH end by List.induction.
  - intros N T v p e.
    disj e, _.
  - intros N T v p e.
    lemma shift
      : (List.Proposition.BelongsTo p c' \Conjunction List.head p = Some v \Conjunction Graph.Directed.Proposition.BelongsTo v g
          \Conjunction (\neg (Map.Avl.Proposition.BelongsTo v T))) ->
        List.Proposition.BelongsTo p (q :: c')
          \Conjunction List.head p = Some v
          \Conjunction Graph.Directed.Proposition.BelongsTo v g
        \Conjunction (\neg (Map.Avl.Proposition.BelongsTo v T)).
    {
      intro h.
      match h with | inside rest end.
      ipso ((_ \disj inside) \conj rest).
    }
    match q with | | y s end.
    + match (IH N T v p e) with | old | new end.
      * disj old, _.
      * ipso (_ \disj (shift new)).
    + leibniz (layering.admitting.step g y s c' N T) in e.
      match (Graph.Directed.belongs_to y g) with | | end |- m.
      * match (Map.Avl.belongs_to y T) with | | end |- n.
        --
          match (IH N T v p e) with | old | new end.
          ++ disj old, _.
          ++ ipso (_ \disj (shift new)).
        --
          match
            (IH ((y :: s) :: N) (Map.Avl.insert (y \product (y :: s)) T) v p e)
          with | old | new end.
          ++
            match (Bool.Law.dichotomy (v == y)) with | t | f end.
            **
              let proof same := modus aequans (Setoid.Decidable.reflection v y), t.
              leibniz same in old |- *.
              leibniz (Map.Avl.Law.insertion.retrieval y (y :: s) T) in old.
              let proof pe := Option.Law.some.injectivity old.
              leibniz (symm pe) in |- *.
              modus aequans (Bool.Law.falsity.specification (Map.Avl.belongs_to y T)), n
                |- absent.
              ipso
                (_ \disj
                  (((refl _) \disj _) \conj
                    ((refl _) \conj (m \conj absent)))).
            **
              let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation v y), f.
              leibniz (Map.Avl.Law.insertion.independence v y (y :: s) T other) in old.
              disj old, _.
          ++
            match new with | inside rest end.
            match rest with | hd rest' end.
            match rest' with | cv nv end.
            lemma nv' : \neg (Map.Avl.Proposition.BelongsTo v T).
            {
              intro t.
              let proof both
                := modus aequans
                    (Map.Avl.Law.insertion.membership v y (y :: s) T), (_ \disj t).
              ex (nv both) quodlibet.
            }
            ipso (_ \disj (shift (inside \conj (hd \conj (cv \conj nv'))))).
      * match (IH N T v p e) with | old | new end.
        -- disj old, _.
        -- ipso (_ \disj (shift new)).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.absence *)
#[local]
Lemma absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (T : Map.Avl K (\List[K])) (y : K) (q : \List[K]) (v : K),
      \neg (Map.Avl.Proposition.BelongsTo v (Map.Avl.insert (y \product q) T)) -> \neg (Map.Avl.Proposition.BelongsTo v T).
Proof.
  intros K E R O T y q v h t.
  let proof both := modus aequans (Map.Avl.Law.insertion.membership v y q T), (_ \disj t).
  ex (h both) quodlibet.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.frontier *)
#[local]
Lemma frontier
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]),
      List.Proposition.BelongsTo q (\pi_1 (admit g c N T)) ->
      List.Proposition.BelongsTo q N
      \Disjunction (List.Proposition.BelongsTo q c
                    \Conjunction \forsome (v : K),
                                    List.head q = Some v \Conjunction Graph.Directed.Proposition.BelongsTo v g
                                    \Conjunction Map.Avl.find v (\pi_2 (admit g c N T)) = Some q
                                    \Conjunction (\neg (Map.Avl.Proposition.BelongsTo v T))).
Proof.
  intros K E R O g c.
  match c with | | q0 c' by IH end by List.induction.
  - intros N T q h.
    disj h, _.
  - intros N T q h.
    match q0 with | | y s end.
    + match (IH N T q h) with | old | new end.
      * disj old, _.
      * match new with | inside rest end.
        ipso (_ \disj ((_ \disj inside) \conj rest)).
    + leibniz (layering.admitting.step g y s c' N T) in h |- *.
      match (Graph.Directed.belongs_to y g) with | | end |- m.
      * match (Map.Avl.belongs_to y T) with | | end |- n.
        --
          match (IH N T q h) with | old | new end.
          ++ disj old, _.
          ++
            match new with | inside rest end.
            ipso (_ \disj ((_ \disj inside) \conj rest)).
        --
          match
            (IH ((y :: s) :: N) (Map.Avl.insert (y \product (y :: s)) T) q h)
          with | old | new end.
          ++
            leibniz (List.Law.membership.case.recurrence q (y :: s) N) in old.
            match old with | same | older end.
            **
              leibniz same in |- *.
              let proof found
                := layering.admitting.persistence g c' ((y :: s) :: N)
                    (Map.Avl.insert (y \product (y :: s)) T) y (y :: s)
                    (Map.Avl.Law.insertion.retrieval y (y :: s) T).
              modus aequans (Bool.Law.falsity.specification (Map.Avl.belongs_to y T)), n
                |- absent.
              ipso
                (_ \disj
                  (((refl _) \disj _) \conj
                    (Exists.introduction y
                      ((refl _) \conj (m \conj (found \conj absent)))))).
            ** disj older, _.
          ++
            match new with | inside rest end.
            match rest with | introduction v h' end.
            match h' with | hd rest' end.
            match rest' with | cv rest'' end.
            match rest'' with | fv nv end.
            let proof nv'
              := layering.admitting.absence T y (y :: s) v nv.
            ipso
              (_ \disj
                ((_ \disj inside) \conj
                  (Exists.introduction v (hd \conj (cv \conj (fv \conj nv')))))).
      * match (IH N T q h) with | old | new end.
        -- disj old, _.
        --
          match new with | inside rest end.
          ipso (_ \disj ((_ \disj inside) \conj rest)).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.coverage *)
#[local]
Lemma coverage
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]) (y : K),
      List.Proposition.BelongsTo q c -> List.head q = Some y -> Graph.Directed.Proposition.BelongsTo y g ->
      Map.Avl.Proposition.BelongsTo y (\pi_2 (admit g c N T)).
Proof.
  intros K E R O g c.
  match c with | | q0 c' by IH end by List.induction.
  - quod est absurdum.
  - intros N T q y h hd cy.
    match q0 with | | z s end.
    + leibniz (List.Law.membership.case.recurrence q [] c') in h.
      match h with | same | later end.
      * leibniz same in hd.
        ex hd quodlibet.
      * ipso (IH N T q y later hd cy).
    + leibniz (layering.admitting.step g z s c' N T) in |- *.
      lemma yz : q = (z :: s) -> y = z.
      {
        intro same.
        leibniz same in hd.
        ipso (symm (Option.Law.some.injectivity hd)).
      }
      leibniz (List.Law.membership.case.recurrence q (z :: s) c') in h.
      match (Graph.Directed.belongs_to z g) with | | end |- m.
      * match (Map.Avl.belongs_to z T) with | | end |- n.
        --
          match h with | same | later end.
          ++
            leibniz (yz same) in |- *.
            ipso (layering.admitting.keeping g c' N T z n).
          ++ ipso (IH N T q y later hd cy).
        --
          match h with | same | later end.
          ++
            leibniz (yz same) in |- *.
            ipso
              (layering.admitting.keeping g c' ((z :: s) :: N)
                (Map.Avl.insert (z \product (z :: s)) T) z
                (modus aequans (Map.Avl.Law.insertion.membership z z (z :: s) T),
                  ((refl z) \disj _))).
          ++
            let proof facto
              := IH ((z :: s) :: N) (Map.Avl.insert (z \product (z :: s)) T) q y
                later hd cy.
            ipso facto.
      * match h with | same | later end.
        --
          let proof e := yz same.
          leibniz e in cy.
          let proof held
            : Graph.Directed.belongs_to z g = true
            := cy.
          leibniz m in held.
          ex held quodlibet.
        -- ipso (IH N T q y later hd cy).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.retention *)
#[local]
Lemma retention
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]),
      List.Proposition.BelongsTo q N -> List.Proposition.BelongsTo q (\pi_1 (admit g c N T)).
Proof.
  intros K E R O g c.
  match c with | | q0 c' by IH end by List.induction.
  - ut supra.
  - intros N T q h.
    match q0 with | | y s end.
    + ipso (IH N T q h).
    + leibniz (layering.admitting.step g y s c' N T) in |- *.
      match (Graph.Directed.belongs_to y g) with | | end |- m.
      * match (Map.Avl.belongs_to y T) with | | end |- n.
        -- ipso (IH N T q h).
        --
          ipso
          (IH ((y :: s) :: N) (Map.Avl.insert (y \product (y :: s)) T) q
            (_ \disj h)).
      * ipso (IH N T q h).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.queue *)
#[local]
Lemma queue
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v (\pi_2 (admit g c N T)) = Some p ->
      \neg (Map.Avl.Proposition.BelongsTo v T) -> List.Proposition.BelongsTo p (\pi_1 (admit g c N T)).
Proof.
  intros K E R O g c.
  match c with | | q0 c' by IH end by List.induction.
  - intros N T v p e n.
    let proof mem
      := modus aequans (Map.Avl.Law.membership.specification v T), (Exists.introduction p e).
    ex (n mem) quodlibet.
  - intros N T v p e n.
    match q0 with | | y s end.
    + ipso (IH N T v p e n).
    + leibniz (layering.admitting.step g y s c' N T) in e |- *.
      match (Graph.Directed.belongs_to y g) with | | end |- m.
      * match (Map.Avl.belongs_to y T) with | | end |- ny.
        -- ipso (IH N T v p e n).
        --
          match (Bool.Law.dichotomy (v == y)) with | t | f end.
          ++
            let proof same := modus aequans (Setoid.Decidable.reflection v y), t.
            leibniz same in e.
            let proof found
              := layering.admitting.persistence g c' ((y :: s) :: N)
                  (Map.Avl.insert (y \product (y :: s)) T) y (y :: s)
                  (Map.Avl.Law.insertion.retrieval y (y :: s) T).
            leibniz found in e.
            let proof pe := Option.Law.some.injectivity e.
            leibniz (symm pe) in |- *.
            ipso
              (layering.admitting.retention g c' ((y :: s) :: N)
                (Map.Avl.insert (y \product (y :: s)) T) (y :: s)
                  ((refl _) \disj _)).
          ++
            let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation v y), f.
            lemma n' : \neg (Map.Avl.Proposition.BelongsTo v (Map.Avl.insert (y \product (y :: s)) T)).
            {
              intro t'.
              modus aequans (Map.Avl.Law.insertion.membership v y (y :: s) T), t' |- d.
              match d with | same | old end.
              - ex (other same) quodlibet.
              - ex (n old) quodlibet.
            }
            ipso
              (IH ((y :: s) :: N) (Map.Avl.insert (y \product (y :: s)) T) v p
                e
                n').
      * ipso (IH N T v p e n).
Qed.

End admitting. (* Graph.Directed.Search.Breadth.Law.layering.admitting *)

(* Graph.Directed.Search.Breadth.Law.layering.candidacy *)
#[local]
Lemma candidacy
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]]) (p : \List[K]),
      List.Proposition.BelongsTo p (candidates g F) ->
      \forsome (q : \List[K]),
        List.Proposition.BelongsTo q F
        \Conjunction \forsome (y : K),
                      p = (y :: q)
                        \Conjunction \forsome (x : K), List.head q = Some x
                        \Conjunction Graph.Directed.Proposition.Edge x y g.
Proof.
  intros K E R O g F p h.
  unfold candidates in h.
  modus aequans
    (List.Law.binding.membership F
      (\fun (q : \List[K]) .
        match q with
        | []     => []
        | x :: _ =>
            (\fun (y : K) . y :: q)
              \map (((Graph.Directed.successors x g) \into \List[K]))
        end)
      p), h |- d.
  match d with | introduction q h' end.
  match h' with | inside m end.
  match q with | | x s end.
  - ex m quodlibet.
  - modus aequans
      (List.Law.mapping.membership.specification (\fun (y : K) . y :: (x :: s)) p
        (((Graph.Directed.successors x g) \into \List[K]))), m |- d'.
    match d' with | introduction y h'' end.
    match h'' with | iny e end.
    exists (x :: s).
    divide et impera.
    + ipso inside.
    + exists y.
      divide et impera.
      * ipso e.
      * exists x.
        divide et impera.
        -- quod idem est.
        --
          unfold Graph.Directed.Proposition.Edge, Graph.Directed.test.edge in |- *.
          ipso
            (modus aequans
              (Menge.Ordered.Law.conversion.membership y (Graph.Directed.successors x g)), iny).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.offering *)
#[local]
Lemma offering
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]]) (q : \List[K]) (x : K)
      (y : K),
      List.Proposition.BelongsTo q F -> List.head q = Some x -> Graph.Directed.Proposition.Edge x y g ->
      List.Proposition.BelongsTo (y :: q) (candidates g F).
Proof.
  intros K E R O g F q x y inside hd f.
  unfold candidates in |- *.
  match q with | | x' s end.
  - ex hd quodlibet.
  - let proof same := Option.Law.some.injectivity hd.
    leibniz same in inside |- *.
    unfold Graph.Directed.Proposition.Edge, Graph.Directed.test.edge in f.
    let proof listed
      := modus aequans
        (Menge.Ordered.Law.conversion.membership y (Graph.Directed.successors x g)), f.
    let proof mapped
      : List.Proposition.BelongsTo (y :: x :: s) ((\fun (z : K) . z :: (x :: s))
            \map (((Graph.Directed.successors x g) \into \List[K])))
      := List.Law.mapping.preservation.membership (\fun (z : K) . z :: (x :: s)) y
          (((Graph.Directed.successors x g) \into \List[K])) listed.
    ipso
      (modus aequans
        (List.Law.binding.membership F
          (\fun (q : \List[K]) .
            match q with
            | []     => []
            | x :: _ =>
                (\fun (y : K) . y :: q)
                  \map (((Graph.Directed.successors x g) \into \List[K]))
            end)
          (y :: x :: s)),
        (Exists.introduction (x :: s) (inside \conj mapped))).
Qed.

(* A walk of a new entry is a walk of [F] extended by one vertex. *)
(* Graph.Directed.Search.Breadth.Law.layering.novelty *)
#[local]
Lemma novelty
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v (\pi_2 (admit g (candidates g F) [] T)) = Some p ->
      \neg (Map.Avl.Proposition.BelongsTo v T) ->
      \forsome (q : \List[K]),
        List.Proposition.BelongsTo q F \Conjunction p = (v :: q)
        \Conjunction \forsome (x : K), List.head q = Some x \Conjunction Graph.Directed.Proposition.Edge x v g.
Proof.
  intros K E R O g F T v p e n.
  match (layering.admitting.origin g (candidates g F) [] T v p e) with | old | new end.
  - let proof mem
      := modus aequans (Map.Avl.Law.membership.specification v T), (Exists.introduction p old).
    ex (n mem) quodlibet.
  - match new with | inside rest end.
    match rest with | hd _ end.
    match (layering.candidacy g F p inside) with | introduction q h end.
    match h with | inq h' end.
    match h' with | introduction y h'' end.
    match h'' with | pe h3 end.
    leibniz pe in hd.
    let proof yv := Option.Law.some.injectivity hd.
    leibniz yv in pe, h3.
    exists q.
    ipso (inq \conj (pe \conj h3)).
Qed.

Module growth. (* Graph.Directed.Search.Breadth.Law.layering.growth *)

(* Graph.Directed.Search.Breadth.Law.layering.growth.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Proposition.Sound u g T -> Proposition.Front F T (Nat0.Positive j) ->
      Proposition.Sound u g (\pi_2 (admit g (candidates g F) [] T)).
Proof.
  intros K E R O u g F T j s f.
  unfold Proposition.Sound in |- *.
  intros v p e.
  match (Bool.Law.dichotomy (Map.Avl.belongs_to v T)) with | t | n end.
  - match (modus aequans (Map.Avl.Law.membership.specification v T), t) with
    | introduction p' e'
    end.
    let proof kept
      := layering.admitting.persistence g (candidates g F) [] T v p' e'.
    leibniz kept in e.
    let proof pe := Option.Law.some.injectivity e.
    leibniz (symm pe) in |- *.
    ipso (s v p' e').
  - match (layering.admitting.origin g (candidates g F) [] T v p e)
      with | old | new end.
    + ipso (s v p old).
    + match new with | _ rest end.
      match rest with | _ rest' end.
      match rest' with | cv absent end.
      match (layering.novelty g F T v p e absent) with | introduction q h end.
      match h with | inq h' end.
      match h' with | pe h3 end.
      match h3 with | introduction x h4 end.
      match h4 with | hq exv end.
      match (f q inq) with | entry _ end.
      match entry with | introduction x' h5 end.
      match h5 with | _ fq end.
      match (s x' q fq) with | _ rest5 end.
      match rest5 with | bq botq end.
      leibniz pe in |- *.
      match q with | | x0 q' end.
      * ex hq quodlibet.
      * let proof xx := Option.Law.some.injectivity hq.
        leibniz (symm xx) in exv.
        leibniz (List.Law.last.invariance v x0 q') in |- *.
        ipso
          ((Identity.reflexivity _) \conj
            ((Graph.Directed.Walk.Reverse.Step v x0 q' g cv exv bq) \conj botq)).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.growth.leastness *)
#[local]
Lemma leastness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Proposition.Least u g T -> Proposition.Front F T (Nat0.Positive j) -> Proposition.Near u g T (Nat0.Positive j) ->
      Proposition.Least u g (\pi_2 (admit g (candidates g F) [] T)).
Proof.
  intros K E R O u g F T j l f near.
  unfold Proposition.Least in |- *.
  intros v p e r br hr botr n bound.
  match (Bool.Law.dichotomy (Map.Avl.belongs_to v T)) with | t | nv end.
  - match (modus aequans (Map.Avl.Law.membership.specification v T), t) with
    | introduction p' e'
    end.
    let proof kept
      := layering.admitting.persistence g (candidates g F) [] T v p' e'.
    leibniz kept in e.
    let proof pe := Option.Law.some.injectivity e.
    leibniz (symm pe) in |- *.
    ipso (l v p' e' r br hr botr n bound).
  - modus aequans (Bool.Law.falsity.specification (Map.Avl.belongs_to v T)), nv |- absent.
    match (layering.novelty g F T v p e absent) with | introduction q h end.
    match h with | inq h' end.
    match h' with | pe _ end.
    leibniz pe in |- *.
    match (f q inq) with | _ bq end.
    lemma missing : \neg List.Proposition.Bounded (Nat0.Positive j) r.
    {
      intro b.
      ex (absent (near r v br hr botr b)) quodlibet.
    }
    ipso (layering.bounded.exchange r n (Nat0.Positive j) q v bound missing bq).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.growth.front *)
#[local]
Lemma front
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Proposition.Front F T (Nat0.Positive j) ->
      Proposition.Front (\pi_1 (admit g (candidates g F) [] T))
        (\pi_2 (admit g (candidates g F) [] T)) (Nat0.Positive (Nat.Successor j)).
Proof.
  intros K E R O g F T j f.
  unfold Proposition.Front in |- *.
  intros q h.
  match (layering.admitting.frontier g (candidates g F) [] T q h) with | old | new end.
  - ex old quodlibet.
  - match new with | inside rest end.
    match rest with | introduction v h' end.
    match h' with | hd rest' end.
    match rest' with | _ rest'' end.
    match rest'' with | fv _ end.
    divide et impera.
    + exists v.
      conj hd, fv.
    + match (layering.candidacy g F q inside) with | introduction q0 h0 end.
      match h0 with | inq h1 end.
      match h1 with | introduction y h2 end.
      match h2 with | qe _ end.
      match (f q0 inq) with | _ bq end.
      leibniz qe in |- *.
      ipso (List.Law.bounded.ascent (Nat0.Positive j) y q0 bq).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.growth.nearness *)
#[local]
Lemma nearness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Proposition.Near u g T (Nat0.Positive j) -> Proposition.Open g F T ->
      Proposition.Near u g (\pi_2 (admit g (candidates g F) [] T))
        (Nat0.Positive (Nat.Successor j)).
Proof.
  intros K E R O u g F T j near open.
  unfold Proposition.Near in |- *.
  intros r v br hr botr bound.
  match r with | | v' r' end.
  - ex hr quodlibet.
  - let proof vv := Option.Law.some.injectivity hr.
    leibniz vv in br, botr, bound.
    match r' with | | w r'' end.
    + let proof uv := Option.Law.some.injectivity botr.
      lemma inside : Map.Avl.Proposition.BelongsTo v T.
      {
        ipso (near (v :: []) v br (Identity.reflexivity _) botr
                (List.Law.bounded.singleton j v)).
      }
      ipso (layering.admitting.keeping g (candidates g F) [] T v inside).
    + match (Graph.Directed.Law.walking.reverse.inversion br) with | cv rest end.
      match rest with | wv bw end.
      leibniz (List.Law.last.invariance v w r'') in botr.
      let proof mw
        := near (w :: r'') w bw (Identity.reflexivity _) botr
            (List.Law.bounded.descent (n := Nat0.Positive j) bound).
      match (modus aequans (Map.Avl.Law.membership.specification w T), mw) with
      | introduction p e
      end.
      match (open w p v e wv cv) with | old | frontal end.
      * ipso (layering.admitting.keeping g (candidates g F) [] T v old).
      * match frontal with | introduction q h end.
        match h with | inq hq end.
        ipso
          (layering.admitting.coverage g (candidates g F) [] T (v :: q) v
            (layering.offering g F q w v inq hq wv) (Identity.reflexivity _) cv).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.growth.openness *)
#[local]
Lemma openness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])),
      Proposition.Open g F T ->
      Proposition.Open g (\pi_1 (admit g (candidates g F) [] T))
        (\pi_2 (admit g (candidates g F) [] T)).
Proof.
  intros K E R O g F T open.
  unfold Proposition.Open in |- *.
  intros v p y e f cy.
  match (Bool.Law.dichotomy (Map.Avl.belongs_to v T)) with | t | nv end.
  - match (modus aequans (Map.Avl.Law.membership.specification v T), t) with
    | introduction p' e'
    end.
    match (open v p' y e' f cy) with | old | frontal end.
    + ipso ((layering.admitting.keeping g (candidates g F) [] T y old) \disj _).
    + match frontal with | introduction q h end.
      match h with | inq hq end.
      ipso
        ((layering.admitting.coverage g (candidates g F) [] T (y :: q) y
            (layering.offering g F q v y inq hq f) (Identity.reflexivity _) cy) \disj
          _).
  - modus aequans (Bool.Law.falsity.specification (Map.Avl.belongs_to v T)), nv |- absent.
    match (layering.novelty g F T v p e absent) with | introduction q h end.
    match h with | _ h' end.
    match h' with | pe _ end.
    let proof inn := layering.admitting.queue g (candidates g F) [] T v p e absent.
    leibniz pe in inn.
    ipso
      (_ \disj (Exists.introduction (v :: q) (inn \conj (Identity.reflexivity _)))).
Qed.

End growth. (* Graph.Directed.Search.Breadth.Law.layering.growth *)

(* A layer that adds a vertex leaves one vertex fewer unreached. *)
(* Graph.Directed.Search.Breadth.Law.layering.shrinkage *)
#[local]
Lemma shrinkage
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]) (n : \Nat0),
      List.Proposition.Bounded (\increment n) (unreached g T) ->
      List.Proposition.BelongsTo q (\pi_1 (admit g (candidates g F) [] T)) ->
      List.Proposition.Bounded n (unreached g (\pi_2 (admit g (candidates g F) [] T))).
Proof.
  intros K E R O g F T q n b inq.
  match (layering.admitting.frontier g (candidates g F) [] T q inq)
    with | none | new end.
  - ex none quodlibet.
  - match new with | _ rest end.
    match rest with | introduction w h end.
    match h with | _ rest' end.
    match rest' with | cw rest'' end.
    match rest'' with | fw nw end.
    lemma sub
      : \forall (x : K),
          \not (Map.Avl.belongs_to x (\pi_2 (admit g (candidates g F) [] T)))
          = true ->
          \not (Map.Avl.belongs_to x T) = true.
    {
      intros x h'.
      match (Bool.Law.dichotomy (Map.Avl.belongs_to x T)) with | t | f end.
      - let proof kept
          : Map.Avl.belongs_to x (\pi_2 (admit g (candidates g F) [] T)) = true
          := layering.admitting.keeping g (candidates g F) [] T x t.
        leibniz kept in h'.
        ex h' quodlibet.
      - leibniz f in |- *.
        quod idem est.
    }
    lemma inw : List.Proposition.BelongsTo w (Graph.Directed.vertices g).
    {
      ipso (modus aequans (Graph.Directed.Law.vertices.membership w g), cw).
    }
    lemma qw : \not (Map.Avl.belongs_to w T) = true.
    {
      modus aequans (Bool.Law.falsity.specification (Map.Avl.belongs_to w T)), nw |- f.
      leibniz f in |- *.
      quod idem est.
    }
    lemma q'w
      : \not (Map.Avl.belongs_to w (\pi_2 (admit g (candidates g F) [] T)))
        = false.
    {
      let proof kept
        : Map.Avl.belongs_to w (\pi_2 (admit g (candidates g F) [] T)) = true
        := modus aequans
            (Map.Avl.Law.membership.specification w (\pi_2 (admit g (candidates g F) [] T))),
            (Exists.introduction q fw).
      leibniz kept in |- *.
      quod idem est.
    }
    ipso
      (layering.bounded.shrinking (\fun (x : K) . \not (Map.Avl.belongs_to x T))
        (\fun (x : K) .
          \not (Map.Avl.belongs_to x (\pi_2 (admit g (candidates g F) [] T))))
        (Graph.Directed.vertices g) w n sub inw qw q'w b).
Qed.

Module case. (* Graph.Directed.Search.Breadth.Law.layering.case *)

(* Graph.Directed.Search.Breadth.Law.layering.case.base *)
#[local]
Lemma base
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (p : \Nat) (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive p) [] T = T.
Proof.
  intros K E R O g p T.
  match p with | | p' end; quod idem est.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.case.last *)
#[local]
Lemma last
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (q : \List[K]) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive Nat.One) (q :: F) T
      = \pi_2 (admit g (candidates g (q :: F)) [] T).
Proof.
  intros K E R O g q F T.
  quod idem est.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.case.recurrence *)
#[local]
Lemma recurrence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (p : \Nat) (q : \List[K])
      (F : \List[\List[K]]) (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive (Nat.Successor p)) (q :: F) T
      = match admit g (candidates g (q :: F)) [] T with
        | N \product T' => layers g (Nat0.Positive p) N T'
        end.
Proof.
  intros K E R O g p q F T.
  quod idem est.
Qed.

End case. (* Graph.Directed.Search.Breadth.Law.layering.case *)

(* What the layers from a sound start end with: sound, least, closed, and
 * holding every key of the start.
 *)
(* Graph.Directed.Search.Breadth.Law.layering.loop *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K) (p : \Nat) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Proposition.Sound u g T -> Proposition.Least u g T -> Proposition.Front F T (Nat0.Positive j) -> Proposition.Near u g T (Nat0.Positive j) ->
      Proposition.Open g F T ->
      (\forall (q : \List[K]), List.Proposition.BelongsTo q F -> List.Proposition.Bounded (Nat0.Positive p) (unreached g T)) ->
      Proposition.Sound u g (layers g (Nat0.Positive p) F T)
      \Conjunction Proposition.Least u g (layers g (Nat0.Positive p) F T)
      \Conjunction Proposition.Closed g (layers g (Nat0.Positive p) F T)
      \Conjunction (\forall (v : K),
                      Map.Avl.Proposition.BelongsTo v T -> Map.Avl.Proposition.BelongsTo v (layers g (Nat0.Positive p) F T)).
Proof.
  intros K E R O u g p.
  match p with | | p' by IH end by Nat.induction.
  - intros F T j s l f near open fuel.
    match F with | | q0 F' end.
    + leibniz (layering.case.base g Nat.One T) in |- *.
      lemma closed : Proposition.Closed g T.
      {
        unfold Proposition.Closed in |- *.
        intros v p y e e' cy.
        match (open v p y e e' cy) with | old | frontal end.
        - ipso old.
        - match frontal with | introduction q h end.
          match h with | inq _ end.
          ex inq quodlibet.
      }
      ipso
        (s \conj
          (l \conj
            (closed \conj
              (\fun (v : K) .
                ((\identity)
                  : Map.Avl.Proposition.BelongsTo v T -> Map.Avl.Proposition.BelongsTo v T))))).
    + leibniz (layering.case.last g q0 F' T) in |- *.
      let proof s' := layering.growth.soundness u g (q0 :: F') T j s f.
      let proof l' := layering.growth.leastness u g (q0 :: F') T j l f near.
      let proof open' := layering.growth.openness g (q0 :: F') T open.
      lemma closed
        : Proposition.Closed g (\pi_2 (admit g (candidates g (q0 :: F')) [] T)).
      {
        unfold Proposition.Closed in |- *.
        intros v p y e e' cy.
        match (open' v p y e e' cy) with | old | frontal end.
        - ipso old.
        - match frontal with | introduction q h end.
          match h with | inq _ end.
          let proof none
            := layering.shrinkage g (q0 :: F') T q Nat0.Zero
                (fuel q0 ((refl q0) \disj _)) inq.
          match (Bool.Law.dichotomy
                  (Map.Avl.belongs_to y
                    (\pi_2 (admit g (candidates g (q0 :: F')) [] T))))
            with | t | nt end.
          + ipso t.
          + lemma iny
              : List.Proposition.BelongsTo y (unreached g
                  (\pi_2 (admit g (candidates g (q0 :: F')) [] T))).
            {
              unfold unreached in |- *.
              lemma kept
                : \not (Map.Avl.belongs_to y
                      (\pi_2 (admit g (candidates g (q0 :: F')) [] T)))
                  = true.
              {
                leibniz nt in |- *.
                quod idem est.
              }
              ipso
                (modus aequans
                  (List.Law.filtering.specification
                    (\fun (x : K) .
                      \not (Map.Avl.belongs_to x
                          (\pi_2
                            (admit g (candidates g (q0 :: F')) [] T))))
                    y (Graph.Directed.vertices g)),
                  ((modus aequans (Graph.Directed.Law.vertices.membership y g), cy)
                    \conj kept)).
            }
            ex
              (layering.bounded.empty
                (unreached g
                  (\pi_2 (admit g (candidates g (q0 :: F')) [] T)))
                y none iny)
              quodlibet.
      }
      ipso
        (s' \conj
          (l' \conj
            (closed \conj
              (\fun (v : K) (h : Map.Avl.Proposition.BelongsTo v T) .
                layering.admitting.keeping g (candidates g (q0 :: F')) [] T v
                  h)))).
  - intros F T j s l f near open fuel.
    match F with | | q0 F' end.
    + leibniz (layering.case.base g (Nat.Successor p') T) in |- *.
      lemma closed : Proposition.Closed g T.
      {
        unfold Proposition.Closed in |- *.
        intros v p y e e' cy.
        match (open v p y e e' cy) with | old | frontal end.
        - ipso old.
        - match frontal with | introduction q h end.
          match h with | inq _ end.
          ex inq quodlibet.
      }
      ipso
        (s \conj
          (l \conj
            (closed \conj
              (\fun (v : K) .
                ((\identity)
                  : Map.Avl.Proposition.BelongsTo v T -> Map.Avl.Proposition.BelongsTo v T))))).
    + leibniz (layering.case.recurrence g p' q0 F' T) in |- *.
      let proof s' := layering.growth.soundness u g (q0 :: F') T j s f.
      let proof l' := layering.growth.leastness u g (q0 :: F') T j l f near.
      let proof f' := layering.growth.front g (q0 :: F') T j f.
      let proof near' := layering.growth.nearness u g (q0 :: F') T j near open.
      let proof open' := layering.growth.openness g (q0 :: F') T open.
      let proof keep := layering.admitting.keeping g (candidates g (q0 :: F')) [] T.
      lemma fuel'
        : \forall (q : \List[K]),
            List.Proposition.BelongsTo q (\pi_1 (admit g (candidates g (q0 :: F')) [] T)) ->
            List.Proposition.Bounded
              (Nat0.Positive p')
              (unreached g
                (\pi_2 (admit g (candidates g (q0 :: F')) [] T))).
      {
        intros q inq.
        ipso
          (layering.shrinkage g (q0 :: F') T q (Nat0.Positive p')
            (fuel q0 ((refl q0) \disj _)) inq).
      }
      match (admit g (candidates g (q0 :: F')) [] T) with | introduction N T' end
        |- e.
      match (IH N T' (Nat.Successor j) s' l' f' near' open' fuel') with | s'' rest end.
      match rest with | l'' rest' end.
      match rest' with | closed keep' end.
      ipso
        (s'' \conj
          (l'' \conj
            (closed \conj
              (\fun (v : K) (h : Map.Avl.Proposition.BelongsTo v T) . keep' v (keep v h))))).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.beginning *)
#[local]
Lemma beginning
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (p : \List[K]),
      Map.Avl.find v (Map.Avl.insert (u \product (u :: [])) \empty) = Some p ->
      v = u \Conjunction p = (u :: []).
Proof.
  intros K E R O u v p e.
  match (Bool.Law.dichotomy (v == u)) with | t | f end.
  - let proof same := modus aequans (Setoid.Decidable.reflection v u), t.
    leibniz same in e |- *.
    leibniz (Map.Avl.Law.insertion.retrieval u (u :: []) \empty) in e.
    ipso ((refl u) \conj (symm (Option.Law.some.injectivity e))).
  - let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation v u), f.
    leibniz
      -> (Map.Avl.Law.insertion.independence v u (u :: []) \empty other),
      -> (Map.Avl.Law.empty.search (\List[K]) v)
      in e.
    ex e quodlibet.
Qed.

(* What the breadth-first search from [u] ends with. *)
(* Graph.Directed.Search.Breadth.Law.layering.result *)
#[local]
Lemma result
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K),
      Proposition.Sound u g (reached u g)
        \Conjunction Proposition.Least u g (reached u g)
        \Conjunction Proposition.Closed g (reached u g)
      \Conjunction (Graph.Directed.Proposition.BelongsTo u g -> Map.Avl.Proposition.BelongsTo u (reached u g)).
Proof.
  intros K E R O u g.
  unfold reached in |- *.
  match (Graph.Directed.belongs_to u g) with | | end |- m.
  - lemma start
      : List.Proposition.Bounded (((\cardinality g) \into \Nat0)) (Graph.Directed.vertices g).
    {
      leibniz (Graph.Directed.Law.counting.vertices.specification g) in |- *.
      ipso (List.Law.bounded.length (Graph.Directed.vertices g)).
    }
    lemma inu : List.Proposition.BelongsTo u (Graph.Directed.vertices g).
    {
      ipso (modus aequans (Graph.Directed.Law.vertices.membership u g), m).
    }
    match (((\cardinality g) \into \Nat0)) with | | p end |- ev.
    + ex (layering.bounded.empty (Graph.Directed.vertices g) u start inu) quodlibet.
    + lemma s0 : Proposition.Sound u g (Map.Avl.insert (u \product (u :: [])) \empty).
      {
        unfold Proposition.Sound in |- *.
        intros v p0 e.
        match (layering.beginning u v p0 e) with | vu pu end.
        leibniz
          -> vu,
          -> pu
          in |- *.
        ipso ((refl _) \conj ((Graph.Directed.Walk.Reverse.Singleton u g m) \conj (refl _))).
      }
      lemma l0 : Proposition.Least u g (Map.Avl.insert (u \product (u :: [])) \empty).
      {
        unfold Proposition.Least in |- *.
        intros v p0 e r br hr botr n b.
        match (layering.beginning u v p0 e) with | _ pu end.
        leibniz pu in |- *.
        match r with | | x r' end.
        - ex hr quodlibet.
        - match (List.Law.bounded.inversion b) with | k rest end.
          match rest with | nk _ end.
          leibniz nk in |- *.
          ipso (List.Law.bounded.ascent k u [] \verum).
      }
      lemma f0
        : Proposition.Front ((u :: []) :: [])
            (Map.Avl.insert (u \product (u :: [])) \empty)
            (Nat0.Positive Nat.One).
      {
        unfold Proposition.Front in |- *.
        intros q inq.
        match inq with | same | none end.
        - leibniz same in |- *.
          divide et impera.
          + exists u.
            ipso
              ((refl _) \conj
                (Map.Avl.Law.insertion.retrieval u (u :: []) \empty)).
          + ipso (List.Law.bounded.singleton Nat.One u).
        - ex none quodlibet.
      }
      lemma n0
        : Proposition.Near u g (Map.Avl.insert (u \product (u :: [])) \empty)
            (Nat0.Positive Nat.One).
      {
        unfold Proposition.Near in |- *.
        intros r v br hr botr b.
        match r with | | x r' end.
        - ex hr quodlibet.
        - match r' with | | w r'' end.
          + let proof xv := Option.Law.some.injectivity hr.
            let proof xu := Option.Law.some.injectivity botr.
            leibniz (symm xv) in |- *.
            leibniz xu in |- *.
            ipso
              (modus aequans
                (Map.Avl.Law.insertion.membership u u (u :: []) \empty),
                ((refl u) \disj _)).
          + ex
              (List.Law.bounded.absurdity w r''
                (List.Law.bounded.descent (n := Nat0.Zero) b))
              quodlibet.
      }
      lemma o0
        : Proposition.Open g ((u :: []) :: [])
            (Map.Avl.insert (u \product (u :: [])) \empty).
      {
        unfold Proposition.Open in |- *.
        intros v p0 y e e' cy.
        match (layering.beginning u v p0 e) with | vu _ end.
        leibniz vu in |- *.
        ipso
          (_ \disj
            (Exists.introduction (u :: []) (((refl _) \disj _) \conj (refl _)))).
      }
      lemma fuel0
        : \forall (q : \List[K]),
            List.Proposition.BelongsTo q ((u :: []) :: []) ->
            List.Proposition.Bounded
              (Nat0.Positive p)
              (unreached g (Map.Avl.insert (u \product (u :: [])) \empty)).
      {
        intros q inq.
        ipso
          (List.Law.bounded.filtering
            (\fun (x : K) .
              \not (Map.Avl.belongs_to x
                  (Map.Avl.insert (u \product (u :: [])) \empty)))
            (Nat0.Positive p) (Graph.Directed.vertices g) start).
      }
      match (layering.loop u g p ((u :: []) :: [])
              (Map.Avl.insert (u \product (u :: [])) \empty) Nat.One
              s0 l0 f0 n0 o0 fuel0)
        with | s rest end.
      match rest with | l rest' end.
      match rest' with | closed keep end.
      lemma inside
        : Map.Avl.Proposition.BelongsTo u (Map.Avl.insert (u \product (u :: [])) \empty).
      {
        ipso
          (modus aequans
            (Map.Avl.Law.insertion.membership u u (u :: []) \empty),
            ((refl u) \disj _)).
      }
      ipso
        (s \conj
          (l \conj (closed \conj (\fun (_ : Graph.Directed.Proposition.BelongsTo u g) . keep u inside)))).
  - lemma nothing
      : \forall (v : K) (p : \List[K]),
          Map.Avl.find v \empty = Some p -> \Falsum.
    {
      intros v p e.
      leibniz (Map.Avl.Law.empty.search (\List[K]) v) in e.
      ex e quodlibet.
    }
    divide et impera.
    + unfold Proposition.Sound in |- *.
      intros v p e.
      ex (nothing v p e) quodlibet.
    + divide et impera.
      * unfold Proposition.Least in |- *.
        intros v p e.
        ex (nothing v p e) quodlibet.
      * divide et impera.
        --
          unfold Proposition.Closed in |- *.
          intros v p y e.
          ex (nothing v p e) quodlibet.
        --
          intro cu.
          let proof held
            : Graph.Directed.belongs_to u g = true
            := cu.
          leibniz m in held.
          ex held quodlibet.
Qed.

(* In a closed table holding [u], every walk from [u] ends at a key. *)
(* Graph.Directed.Search.Breadth.Law.layering.completeness *)
#[local]
Lemma completeness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Graph.Directed K)
      (T : Map.Avl K (\List[K])),
      Proposition.Closed g T -> (Graph.Directed.Proposition.BelongsTo u g -> Map.Avl.Proposition.BelongsTo u T) ->
      \forall (r : \List[K]) (v : K),
        Graph.Directed.Walk.Reverse r g
          -> List.head r = Some v
          -> List.last r = Some u
          -> Map.Avl.Proposition.BelongsTo v T.
Proof.
  intros K E R O u g T closed start r.
  match r with | | x r' by IH end by List.induction.
  - quod est absurdum.
  - intros v b hr br.
    let proof xv := Option.Law.some.injectivity hr.
    leibniz (symm xv) in |- *.
    match (Graph.Directed.Law.walking.reverse.inversion b) with | cx rest end.
    match rest with | e b' end.
    match r' with | | w r'' end.
    + let proof xu := Option.Law.some.injectivity br.
      leibniz xu in cx |- *.
      ipso (start cx).
    + leibniz (List.Law.last.invariance x w r'') in br.
      let proof mw := IH w b' (Identity.reflexivity _) br.
      match (modus aequans (Map.Avl.Law.membership.specification w T), mw) with
      | introduction p f
      end.
      ipso (closed w p x f e cx).
Qed.

End layering. (* Graph.Directed.Search.Breadth.Law.layering *)

Module distances. (* Graph.Directed.Search.Breadth.Law.distances *)

(* Graph.Directed.Search.Breadth.Law.distances.soundness *)
Theorem soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Graph.Directed K) (d : \Nat0.Fast),
      Map.Avl.find v (distances u g) = Some d ->
      \forsome (l : \List[K]),
        Graph.Directed.Walk l g \Conjunction List.head l = Some u \Conjunction List.last l = Some v
        \Conjunction \cardinality l = (\increment d).
Proof.
  intros K E R O u v g d e.
  apply \delta-reduction distances to e.
  apply \beta-reduction to e.
  leibniz (Map.Avl.Law.mapping.search stretch v (reached u g)) in e.
  match (layering.result u g) with | sound _ end.
  match (Map.Avl.find v (reached u g)) with | | p end |- f.
  - ex e quodlibet.
  - let proof dp := Option.Law.some.injectivity e.
    match (sound v p f) with | hp rest end.
    match rest with | bp botp end.
    match (Graph.Directed.Law.walking.forward g p u v bp hp botp) with | w rest' end.
    match rest' with | hl ll end.
    exists (List.reverse p).
    divide et impera.
    + ipso w.
    + divide et impera.
      * ipso hl.
      * divide et impera.
        -- ipso ll.
        --
          leibniz (List.Law.reversing.preservation.length p) in |- *.
          match p with | | x p' end.
          ++ ex hp quodlibet.
          ++
            leibniz (symm dp) in |- *.
            leibniz (List.Law.length.case.recurrence x p') in |- *.
            quod idem est.
Qed.

(* Graph.Directed.Search.Breadth.Law.distances.minimality *)
Theorem minimality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Graph.Directed K) (d : \Nat0.Fast)
      (l : \List[K]),
      Map.Avl.find v (distances u g) = Some d ->
      Graph.Directed.Walk l g -> List.head l = Some u -> List.last l = Some v ->
      (d < \cardinality l)%nat0_fast.
Proof.
  intros K E R O u v g d l e w hl ll.
  apply \delta-reduction distances to e.
  apply \beta-reduction to e.
  leibniz (Map.Avl.Law.mapping.search stretch v (reached u g)) in e.
  match (layering.result u g) with | sound rest end.
  match rest with | least _ end.
  match (Map.Avl.find v (reached u g)) with | | p end |- f.
  - ex e quodlibet.
  - let proof dp := Option.Law.some.injectivity e.
    match (Graph.Directed.Law.walking.backward g l u v w hl ll) with | br rest' end.
    match rest' with | hr botr end.
    let proof bound
      := least v p f (List.reverse l) br hr botr
          (((\cardinality l) \into \Nat0))
          (layering.bounded.reversing l (((\cardinality l) \into \Nat0))
            (List.Law.bounded.length l)).
    let proof order
      := List.Law.bounded.order (((\cardinality l) \into \Nat0)) p bound.
    match (sound v p f) with | hp _ end.
    match p with | | x p' end.
    + ex hp quodlibet.
    + lemma step
        : ((\cardinality (x :: p')) \into \Nat0)
          = \increment ((d \into \Nat0)).
      {
        leibniz (symm dp) in |- *.
        leibniz (List.Law.length.case.recurrence x p') in |- *.
        ipso (Nat0.Fast.Law.conversion.incrementation (\cardinality p')).
      }
      leibniz step in order.
      lemma below
        : ((d \into \Nat0) < ((\cardinality l) \into \Nat0))%n0.
      {
        let proof up := Nat0.Law.incrementation.order.extensivity ((d \into \Nat0)).
        match order with | same | smaller end.
        - leibniz (symm same) in |- *.
          ipso up.
        - ipso (Nat0.Law.order.strict.transitivity up smaller).
      }
      ipso (modus aequans (Nat0.Fast.Law.conversion.order d (\cardinality l)), below).
Qed.

(* Graph.Directed.Search.Breadth.Law.distances.failure *)
Theorem failure
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Graph.Directed K),
      Map.Avl.find v (distances u g) = None
      \Biconditional \neg (\forsome (l : \List[K]), Graph.Directed.Walk l g
        \Conjunction List.head l = Some u
        \Conjunction List.last l = Some v).
Proof.
  intros K E R O u v g.
  unfold distances in |- *.
  leibniz (Map.Avl.Law.mapping.search stretch v (reached u g)) in |- *.
  match (layering.result u g) with | sound rest end.
  match rest with | _ rest' end.
  match rest' with | closed start end.
  match (Map.Avl.find v (reached u g)) with | | p end |- f.
  - divide et impera.
    + intro e.
      intro h.
      match h with | introduction l h' end.
      match h' with | w rest'' end.
      match rest'' with | hl ll end.
      match (Graph.Directed.Law.walking.backward g l u v w hl ll) with | br rest3 end.
      match rest3 with | hr botr end.
      let proof mv
        := layering.completeness u g (reached u g) closed start (List.reverse l) v br
            hr botr.
      match (modus aequans (Map.Avl.Law.membership.specification v (reached u g)), mv)
        with | introduction p e' end.
      leibniz f in e'.
      ex e' quodlibet.
    + intro n.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      match (sound v p f) with | hp rest3 end.
      match rest3 with | bp botp end.
      ex
        (n
          (Exists.introduction (List.reverse p)
            (Graph.Directed.Law.walking.forward g p u v bp hp botp)))
        quodlibet.
Qed.

End distances. (* Graph.Directed.Search.Breadth.Law.distances *)

Module paths. (* Graph.Directed.Search.Breadth.Law.paths *)

Module shortest. (* Graph.Directed.Search.Breadth.Law.paths.shortest *)

(* Graph.Directed.Search.Breadth.Law.paths.shortest.soundness *)
Theorem soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Graph.Directed K) (l : \List[K]),
      path.shortest u v g = Some l ->
      Graph.Directed.Walk l g \Conjunction List.head l = Some u \Conjunction List.last l = Some v.
Proof.
  intros K E R O u v g l e.
  unfold path.shortest in e.
  match (layering.result u g) with | sound _ end.
  match (Map.Avl.find v (reached u g)) with | | p end |- f.
  - ex e quodlibet.
  - leibniz (symm (Option.Law.some.injectivity e)) in |- *.
    match (sound v p f) with | hp rest end.
    match rest with | bp botp end.
    ipso (Graph.Directed.Law.walking.forward g p u v bp hp botp).
Qed.

(* Graph.Directed.Search.Breadth.Law.paths.shortest.minimality *)
Theorem minimality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Graph.Directed K) (l : \List[K])
      (l' : \List[K]),
      path.shortest u v g = Some l ->
      Graph.Directed.Walk l' g -> List.head l' = Some u -> List.last l' = Some v ->
      (\cardinality l <= \cardinality l')%nat0_fast.
Proof.
  intros K E R O u v g l l' e w hl ll.
  unfold path.shortest in e.
  match (layering.result u g) with | _ rest end.
  match rest with | least _ end.
  match (Map.Avl.find v (reached u g)) with | | p end |- f.
  - ex e quodlibet.
  - leibniz (symm (Option.Law.some.injectivity e)) in |- *.
    match (Graph.Directed.Law.walking.backward g l' u v w hl ll) with | br rest' end.
    match rest' with | hr botr end.
    let proof bound
      := least v p f (List.reverse l') br hr botr
          (((\cardinality l') \into \Nat0))
          (layering.bounded.reversing l' (((\cardinality l') \into \Nat0))
            (List.Law.bounded.length l')).
    let proof order
      := List.Law.bounded.order (((\cardinality l') \into \Nat0)) (List.reverse p)
          (layering.bounded.reversing p (((\cardinality l') \into \Nat0)) bound).
    ipso
      (modus aequans
        (Nat0.Fast.Law.conversion.reflexive.order (\cardinality (List.reverse p))
          (\cardinality l')),
        order).
Qed.

(* Graph.Directed.Search.Breadth.Law.paths.shortest.failure *)
Theorem failure
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Graph.Directed K),
      path.shortest u v g = None
      \Biconditional \neg (\forsome (l : \List[K]), Graph.Directed.Walk l g
        \Conjunction List.head l = Some u
        \Conjunction List.last l = Some v).
Proof.
  intros K E R O u v g.
  lemma same
    : path.shortest u v g = None \Biconditional Map.Avl.find v (distances u g) = None.
  {
    unfold path.shortest, distances in |- *.
    leibniz (Map.Avl.Law.mapping.search stretch v (reached u g)) in |- *.
    match (Map.Avl.find v (reached u g)) with | | p end.
    - divide et impera; intro h; quod idem est.
    - divide et impera.
      + quod est absurdum.
      + intro h.
        ex h quodlibet.
  }
  divide et impera.
  - intro e.
    ipso (modus aequans (distances.failure u v g), (modus aequans same, e)).
  - intro n.
    ipso (modus aequans same, (modus aequans (distances.failure u v g), n)).
Qed.

End shortest. (* Graph.Directed.Search.Breadth.Law.paths.shortest *)

End paths. (* Graph.Directed.Search.Breadth.Law.paths *)

End Law. (* Graph.Directed.Search.Breadth.Law *)

End Breadth. (* Graph.Directed.Search.Breadth *)

End Search. (* Graph.Directed.Search *)

End Directed. (* Graph.Directed *)

End Graph. (* Graph *)
