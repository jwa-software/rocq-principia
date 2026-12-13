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
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.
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
      | List.Nil      => List.Nil
      | List.Cons x _ =>
          (\fun (y : K) . List.Cons y p)
            \map (Menge.Ordered.convert.into.list (Graph.Directed.successors x g))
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
  | List.Nil       => (next \product table)
  | List.Cons q c' =>
      match q with
      | List.Nil      => admit g c' next table
      | List.Cons y _ =>
          match Graph.Directed.test.member y g with
          | false => admit g c' next table
          | true  =>
              match Map.Avl.test.member y table with
              | true  => admit g c' next table
              | false => admit g c' (List.Cons q next) (Map.Avl.insert (y \product q) table)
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
        | List.Nil      => table
        | List.Cons _ _ =>
            match admit g (candidates g frontier) List.Nil table with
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
  match Graph.Directed.test.member u g with
  | false => \empty
  | true  =>
      layers g (Nat0.Fast.convert.into.nat0 (\cardinality g))
        (List.Cons (List.Cons u List.Nil) List.Nil)
        (Map.Avl.insert (u \product (List.Cons u List.Nil)) \empty)
  end.

(* The number of edges of a walk with the vertices of [p]. *)
(* Graph.Directed.Search.Breadth.stretch *)
(* [\forall {K : \Universe}, \List[K] -> \Nat0.Fast] *)
#[local]
Definition stretch := \fun {K : \Universe} (p : \List[K]) .
  match p with
  | List.Nil       => Nat0.Fast.Zero
  | List.Cons _ p' => \cardinality p'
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

(* Every entry of [T] is a walk from [u] to its key, read backward. *)
(* Graph.Directed.Search.Breadth.Sound *)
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
(* Graph.Directed.Search.Breadth.Least *)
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
      \forall (n : \Nat0), List.Bounded n r -> List.Bounded n p.

(* Every walk of [F] is the entry of the vertex it ends at, with at most [k]
 * vertices.
 *)
(* Graph.Directed.Search.Breadth.Front *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[\List[K]] -> Map.Avl K (\List[K]) -> \Nat0 -> \Prop]
 *)
#[local]
Definition Front
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (k : \Nat0) .
  \forall (q : \List[K]),
    q \in F ->
    (\forsome (v : K), List.head q = Some v \Conjunction Map.Avl.find v T = Some q)
      \Conjunction List.Bounded k q.

(* Every vertex with a walk to it from [u] of at most [k] vertices is a key of
 * [T].
 *)
(* Graph.Directed.Search.Breadth.Near *)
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
      -> List.Bounded k r ->
    Map.Avl.test.member v T = true.

(* A vertex that a key of [T] has an edge to is a key too, or the key ends a
 * walk of [F].
 *)
(* Graph.Directed.Search.Breadth.Open *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \List[\List[K]] -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Open
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (F : \List[\List[K]]) (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]) (y : K),
    Map.Avl.find v T = Some p -> Graph.Directed.Edge v y g -> Graph.Directed.Contains y g ->
    Map.Avl.test.member y T = true
    \Disjunction \forsome (q : \List[K]), q \in F \Conjunction List.head q = Some v.

(* A vertex that a key of [T] has an edge to is a key too. *)
(* Graph.Directed.Search.Breadth.Closed *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Closed
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]) (y : K),
    Map.Avl.find v T = Some p -> Graph.Directed.Edge v y g -> Graph.Directed.Contains y g ->
    Map.Avl.test.member y T = true.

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
  List.filter (\fun (v : K) . \not (Map.Avl.test.member v T)) (Graph.Directed.vertices g).

Module Law. (* Graph.Directed.Search.Breadth.Law *)

Module layering. (* Graph.Directed.Search.Breadth.Law.layering *)

Module bounding. (* Graph.Directed.Search.Breadth.Law.layering.bounding *)

(* Graph.Directed.Search.Breadth.Law.layering.bounding.successor *)
#[local]
Lemma successor
  : \forall {K : \Universe} (q : \List[K]) (y : K) (k : \Nat0),
      List.Bounded k q -> List.Bounded (\increment k) (y :: q)%list.
Proof.
  intros K q y k h.
  match &k with | | p end.
  - match &q with | | z q' end.
    + ipso \verum.
    + ex &h quodlibet.
  - ipso &h.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.bounding.descent *)
#[local]
Lemma descent
  : \forall {K : \Universe} (r : \List[K]) (v : K) (k : \Nat0),
      List.Bounded (\increment k) (v :: r)%list -> List.Bounded k r.
Proof.
  intros K r v k h.
  match &k with | | p end; ipso &h.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.bounding.emptiness *)
#[local]
Lemma emptiness
  : \forall {K : \Universe} (a : \List[K]) (y : K), List.Bounded Nat0.Zero a -> y \in a -> \Falsum.
Proof.
  intros K a y b c.
  match &a with | | x a' end; quod est absurdum.
Qed.

(* A list of [x] and what [q] holds fits each bound that [r] meets, where [r]
 * misses [k] and [q] meets it.
 *)
(* Graph.Directed.Search.Breadth.Law.layering.bounding.exchange *)
#[local]
Lemma exchange
  : \forall {K : \Universe} (r : \List[K]) (n : \Nat0) (k : \Nat0) (q : \List[K]) (x : K),
      List.Bounded n r -> \neg List.Bounded k r -> List.Bounded k q -> List.Bounded n (x :: q)%list.
Proof.
  intros K r.
  match &r with | | y r' by IH end per List.induction.
  - intros n k q x b nb bq.
    ex (&nb \verum) quodlibet.
  - intros n k q x b nb bq.
    match &n with | | m end.
    + ex &b quodlibet.
    + match &q with | | z q' end.
      * ipso \verum.
      * match &k with | | j end.
        -- ex &bq quodlibet.
        --
          match &m with | | m' end.
          ++
            match &j with | | j' end.
            ** ipso (&IH Nat0.Zero Nat0.Zero &q' &z &b &nb &bq).
            ** ipso (&IH Nat0.Zero (Nat0.Positive &j') &q' &z &b &nb &bq).
          ++
            match &j with | | j' end.
            ** ipso (&IH (Nat0.Positive &m') Nat0.Zero &q' &z &b &nb &bq).
            ** ipso (&IH (Nat0.Positive &m') (Nat0.Positive &j') &q' &z &b &nb &bq).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.bounding.weakening *)
#[local]
Lemma weakening
  : \forall {K : \Universe} (q : K -> \Bool) (q' : K -> \Bool) (l : \List[K]) (n : \Nat0),
      (\forall (x : K), q' x = true -> q x = true) ->
      List.Bounded n (List.filter q l) -> List.Bounded n (List.filter q' l).
Proof.
  intros K q q' l.
  match &l with | | x l' by IH end per List.induction.
  - intros n s h.
    ipso \verum.
  - intros n s h.
    leibniz (List.Law.filtering.case.recurrence &q &x &l') in &h.
    leibniz (List.Law.filtering.case.recurrence &q' &x &l') in |- *.
    match (Bool.Law.dichotomy (&q' &x)) with | t' | f' end.
    + leibniz &t' in |- *.
      leibniz (&s &x &t') in &h.
      match &n with | | p end.
      * ex &h quodlibet.
      * match &p with | | p' end.
        -- ipso (&IH Nat0.Zero &s &h).
        -- ipso (&IH (Nat0.Positive &p') &s &h).
    + leibniz &f' in |- *.
      match (Bool.Law.dichotomy (&q &x)) with | t | f end.
      * leibniz &t in &h.
        match &n with | | p end.
        -- ex &h quodlibet.
        --
          match &p with | | p' end.
          ++
            ipso
            (&IH (Nat0.Positive Nat.One) &s
              (List.Law.bounding.extension Nat0.Zero (List.filter &q &l') &h)).
          ++
            ipso
            (&IH (Nat0.Positive (Nat.Successor &p')) &s
              (List.Law.bounding.extension (Nat0.Positive &p') (List.filter &q &l') &h)).
      * leibniz &f in &h.
        ipso (&IH &n &s &h).
Qed.

(* A filter that drops a vertex the other keeps is bounded one lower. *)
(* Graph.Directed.Search.Breadth.Law.layering.bounding.shrinking *)
#[local]
Lemma shrinking
  : \forall {K : \Universe} (q : K -> \Bool) (q' : K -> \Bool) (l : \List[K]) (y : K) (n : \Nat0),
      (\forall (x : K), q' x = true -> q x = true) -> y \in l -> q y = true ->
      q' y = false -> List.Bounded (\increment n) (List.filter q l) ->
      List.Bounded n (List.filter q' l).
Proof.
  intros K q q' l y.
  match &l with | | x l' by IH end per List.induction.
  - quod est absurdum.
  - intros n s c qy q'y h.
    leibniz (List.Law.filtering.case.recurrence &q &x &l') in &h.
    leibniz (List.Law.filtering.case.recurrence &q' &x &l') in |- *.
    match (Bool.Law.dichotomy (&q' &x)) with | t' | f' end.
    + leibniz &t' in |- *.
      leibniz (&s &x &t') in &h.
      lemma later : &y \in &l'.
      {
        match &c with | same | later end.
        - leibniz &same in &q'y.
          leibniz &t' in &q'y.
          ex &q'y quodlibet.
        - ipso &later.
      }
      match &n with | | p end.
      * lemma inside : &y \in List.filter &q &l'.
        {
          ipso (modus aequans (List.Law.filtering.specification &q &y &l'), (&later \conj &qy)).
        }
        ex (layering.bounding.emptiness (List.filter &q &l') &y &h &inside) quodlibet.
      * match &p with | | p' end.
        -- ipso (&IH Nat0.Zero &s &later &qy &q'y &h).
        -- ipso (&IH (Nat0.Positive &p') &s &later &qy &q'y &h).
    + leibniz &f' in |- *.
      match (Bool.Law.dichotomy (&q &x)) with | t | f end.
      * leibniz &t in &h.
        ipso
          (layering.bounding.weakening &q &q' &l' &n &s
            (layering.bounding.descent (List.filter &q &l') &x &n &h)).
      * leibniz &f in &h.
        lemma later : &y \in &l'.
        {
          match &c with | same | later end.
          - leibniz &same in &qy.
            leibniz &f in &qy.
            ex &qy quodlibet.
          - ipso &later.
        }
        ipso (&IH &n &s &later &qy &q'y &h).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.bounding.appending *)
#[local]
Lemma appending
  : \forall {K : \Universe} (a : \List[K]) (x : K) (k : \Nat0),
      List.Bounded k a -> List.Bounded (\increment k) (a ++ x :: [])%list.
Proof.
  intros K a x.
  match &a with | | y a' by IH end per List.induction.
  - intros k h.
    match &k with | | p end; ipso \verum.
  - intros k h.
    leibniz (List.Law.concatenation.case.recurrence &y &a' (&x :: [])%list) in |- *.
    match &k with | | j end.
    + ex &h quodlibet.
    + match &j with | | j' end.
      * ipso (&IH Nat0.Zero &h).
      * ipso (&IH (Nat0.Positive &j') &h).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.bounding.reversal *)
#[local]
Lemma reversal
  : \forall {K : \Universe} (l : \List[K]) (n : \Nat0),
      List.Bounded n l
      -> List.Bounded n (List.reverse l).
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - intros n h.
    ipso \verum.
  - intros n h.
    leibniz (List.Law.reversal.case.recurrence &x &l') in |- *.
    match &n with | | m end.
    + ex &h quodlibet.
    + match &m with | | m' end.
      * ipso (layering.bounding.appending (List.reverse &l') &x Nat0.Zero (&IH Nat0.Zero &h)).
      * ipso
          (layering.bounding.appending (List.reverse &l') &x (Nat0.Positive &m')
            (&IH (Nat0.Positive &m') &h)).
Qed.

End bounding. (* Graph.Directed.Search.Breadth.Law.layering.bounding *)

(* Graph.Directed.Search.Breadth.Law.layering.membership *)
#[local]
Lemma membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe}
    (k : K)
      (m : Map.Avl K V),
      Map.Avl.test.member k m = true \Biconditional \forsome (v : V), Map.Avl.find k m = Some v.
Proof.
  intros K E R O V k m.
  unfold Map.Avl.test.member in |- *.
  match (Map.Avl.find &k &m) with | | v end |- e.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      match &h with | introduction v' e' end.
      ex &e' quodlibet.
  - divide et impera.
    + intro h.
      exists &v.
      quod idem est.
    + intro h.
      quod idem est.
Qed.

Module admitting. (* Graph.Directed.Search.Breadth.Law.layering.admitting *)

(* Graph.Directed.Search.Breadth.Law.layering.admitting.step *)
#[local]
Lemma step
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (y : K) (s : \List[K])
      (c : \List[\List[K]]) (N : \List[\List[K]]) (T : Map.Avl K (\List[K])),
      admit g ((y :: s) :: c)%list N T
      = match Graph.Directed.test.member y g with
        | true  =>
            match Map.Avl.test.member y T with
            | true  => admit g c N T
            | false => admit g c ((y :: s) :: N)%list (Map.Avl.insert (y \product (y :: s)%list) T)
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
      Map.Avl.test.member y T = false -> Map.Avl.find v T = Some p ->
      Map.Avl.find v (Map.Avl.insert (y \product q) T) = Some p.
Proof.
  intros K E R O T y q v p n e.
  match (Bool.Law.dichotomy (&v == &y)) with | t | f end.
  - let proof same := modus aequans (Setoid.Decidable.reflection &v &y), &t.
    leibniz &same in &e.
    let proof mem := modus aequans (layering.membership &y &T), (Exists.introduction &p &e).
    leibniz &n in &mem.
    ex &mem quodlibet.
  - let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation &v &y), &f.
    leibniz (Map.Avl.Law.insertion.independence &v &y &q &T &other) in |- *.
    ipso &e.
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
  match &c with | | q c' by IH end per List.induction.
  - ut supra.
  - intros N T v p e.
    match &q with | | y s end.
    + ipso (&IH &N &T &v &p &e).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in |- *.
      match (Graph.Directed.test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- n.
        -- ipso (&IH &N &T &v &p &e).
        --
          ipso
          (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &v &p
            (layering.admitting.insertion &T &y (&y :: &s)%list &v &p &n &e)).
      * ipso (&IH &N &T &v &p &e).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.keeping *)
#[local]
Lemma keeping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K),
      Map.Avl.test.member v T = true ->
      Map.Avl.test.member v (\pi_2 (admit g c N T)) = true.
Proof.
  intros K E R O g c N T v h.
  match (modus aequans (layering.membership &v &T), &h) with | introduction p e end.
  ipso
    (modus aequans (layering.membership &v (\pi_2 (admit &g &c &N &T))),
      (Exists.introduction &p (layering.admitting.persistence &g &c &N &T &v &p &e))).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.origin *)
#[local]
Lemma origin
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v (\pi_2 (admit g c N T)) = Some p ->
      Map.Avl.find v T = Some p
      \Disjunction (p \in c
        \Conjunction List.head p = Some v
        \Conjunction Graph.Directed.Contains v g
                    \Conjunction Map.Avl.test.member v T = false).
Proof.
  intros K E R O g c.
  match &c with | | q c' by IH end per List.induction.
  - intros N T v p e.
    disj &e, _.
  - intros N T v p e.
    lemma shift
      : (&p \in &c' \Conjunction List.head &p = Some &v \Conjunction Graph.Directed.Contains &v &g
          \Conjunction Map.Avl.test.member &v &T = false) ->
        &p \in (&q :: &c')%list
          \Conjunction List.head &p = Some &v
          \Conjunction Graph.Directed.Contains &v &g
        \Conjunction Map.Avl.test.member &v &T = false.
    {
      intro h.
      match &h with | inside rest end.
      ipso ((_ \disj &inside) \conj &rest).
    }
    match &q with | | y s end.
    + match (&IH &N &T &v &p &e) with | old | new end.
      * disj &old, _.
      * ipso (_ \disj (&shift &new)).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in &e.
      match (Graph.Directed.test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- n.
        --
          match (&IH &N &T &v &p &e) with | old | new end.
          ++ disj &old, _.
          ++ ipso (_ \disj (&shift &new)).
        --
          match
            (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &v &p &e)
          with | old | new end.
          ++
            match (Bool.Law.dichotomy (&v == &y)) with | t | f end.
            **
              let proof same := modus aequans (Setoid.Decidable.reflection &v &y), &t.
              leibniz &same in &old |- *.
              leibniz (Map.Avl.Law.insertion.retrieval &y (&y :: &s)%list &T) in &old.
              let proof pe := Option.Law.some.injectivity &old.
              leibniz (symm &pe) in |- *.
              ipso
                (_ \disj
                  (((refl _) \disj _) \conj
                    ((refl _) \conj (&m \conj &n)))).
            **
              let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation &v &y), &f.
              leibniz (Map.Avl.Law.insertion.independence &v &y (&y :: &s)%list &T &other) in &old.
              disj &old, _.
          ++
            match &new with | inside rest end.
            match &rest with | hd rest' end.
            match &rest' with | cv nv end.
            lemma nv' : Map.Avl.test.member &v &T = false.
            {
              match (Bool.Law.dichotomy (Map.Avl.test.member &v &T)) with | t | f end.
              - lemma both
                  : Map.Avl.test.member &v (Map.Avl.insert (&y \product (&y :: &s)%list) &T) = true.
                {
                  ipso
                    (modus aequans
                      (Map.Avl.Law.insertion.membership &v &y (&y :: &s)%list &T), (_ \disj &t)).
                }
                leibniz &nv in &both.
                ex &both quodlibet.
              - ipso &f.
            }
            ipso (_ \disj (&shift (&inside \conj (&hd \conj (&cv \conj &nv'))))).
      * match (&IH &N &T &v &p &e) with | old | new end.
        -- disj &old, _.
        -- ipso (_ \disj (&shift &new)).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.absence *)
#[local]
Lemma absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (T : Map.Avl K (\List[K])) (y : K) (q : \List[K]) (v : K),
      Map.Avl.test.member v (Map.Avl.insert (y \product q) T) = false ->
      Map.Avl.test.member v T = false.
Proof.
  intros K E R O T y q v h.
  match (Bool.Law.dichotomy (Map.Avl.test.member &v &T)) with | t | f end.
  - lemma both : Map.Avl.test.member &v (Map.Avl.insert (&y \product &q) &T) = true.
    {
      ipso (modus aequans (Map.Avl.Law.insertion.membership &v &y &q &T), (_ \disj &t)).
    }
    leibniz &h in &both.
    ex &both quodlibet.
  - ipso &f.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.frontier *)
#[local]
Lemma frontier
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]),
      q \in \pi_1 (admit g c N T) ->
      q \in N
      \Disjunction (q \in c
                    \Conjunction \forsome (v : K),
                                    List.head q = Some v \Conjunction Graph.Directed.Contains v g
                                    \Conjunction Map.Avl.find v (\pi_2 (admit g c N T)) = Some q
                                    \Conjunction Map.Avl.test.member v T = false).
Proof.
  intros K E R O g c.
  match &c with | | q0 c' by IH end per List.induction.
  - intros N T q h.
    disj &h, _.
  - intros N T q h.
    match &q0 with | | y s end.
    + match (&IH &N &T &q &h) with | old | new end.
      * disj &old, _.
      * match &new with | inside rest end.
        ipso (_ \disj ((_ \disj &inside) \conj &rest)).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in &h |- *.
      match (Graph.Directed.test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- n.
        --
          match (&IH &N &T &q &h) with | old | new end.
          ++ disj &old, _.
          ++
            match &new with | inside rest end.
            ipso (_ \disj ((_ \disj &inside) \conj &rest)).
        --
          match
            (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &q &h)
          with | old | new end.
          ++
            match &old with | same | older end.
            **
              leibniz &same in |- *.
              let proof found
                := layering.admitting.persistence &g &c' ((&y :: &s) :: &N)%list
                    (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &y (&y :: &s)%list
                    (Map.Avl.Law.insertion.retrieval &y (&y :: &s)%list &T).
              ipso
                (_ \disj
                  (((refl _) \disj _) \conj
                    (Exists.introduction &y
                      ((refl _) \conj (&m \conj (&found \conj &n)))))).
            ** disj &older, _.
          ++
            match &new with | inside rest end.
            match &rest with | introduction v h' end.
            match &h' with | hd rest' end.
            match &rest' with | cv rest'' end.
            match &rest'' with | fv nv end.
            let proof nv'
              := layering.admitting.absence &T &y (&y :: &s)%list &v &nv.
            ipso
              (_ \disj
                ((_ \disj &inside) \conj
                  (Exists.introduction &v (&hd \conj (&cv \conj (&fv \conj &nv')))))).
      * match (&IH &N &T &q &h) with | old | new end.
        -- disj &old, _.
        --
          match &new with | inside rest end.
          ipso (_ \disj ((_ \disj &inside) \conj &rest)).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.coverage *)
#[local]
Lemma coverage
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]) (y : K),
      q \in c -> List.head q = Some y -> Graph.Directed.Contains y g ->
      Map.Avl.test.member y (\pi_2 (admit g c N T)) = true.
Proof.
  intros K E R O g c.
  match &c with | | q0 c' by IH end per List.induction.
  - quod est absurdum.
  - intros N T q y h hd cy.
    match &q0 with | | z s end.
    + match &h with | same | later end.
      * leibniz &same in &hd.
        ex &hd quodlibet.
      * ipso (&IH &N &T &q &y &later &hd &cy).
    + leibniz (layering.admitting.step &g &z &s &c' &N &T) in |- *.
      lemma yz : &q = (&z :: &s)%list -> &y = &z.
      {
        intro same.
        leibniz &same in &hd.
        ipso (symm (Option.Law.some.injectivity &hd)).
      }
      match (Graph.Directed.test.member &z &g) with | | end |- m.
      * match (Map.Avl.test.member &z &T) with | | end |- n.
        --
          match &h with | same | later end.
          ++
            leibniz (&yz &same) in |- *.
            ipso (layering.admitting.keeping &g &c' &N &T &z &n).
          ++ ipso (&IH &N &T &q &y &later &hd &cy).
        --
          match &h with | same | later end.
          ++
            leibniz (&yz &same) in |- *.
            ipso
              (layering.admitting.keeping &g &c' ((&z :: &s) :: &N)%list
                (Map.Avl.insert (&z \product (&z :: &s)%list) &T) &z
                (modus aequans (Map.Avl.Law.insertion.membership &z &z (&z :: &s)%list &T),
                  ((refl &z) \disj _))).
          ++
            let proof facto
              := &IH ((&z :: &s) :: &N)%list (Map.Avl.insert (&z \product (&z :: &s)%list) &T) &q &y
                &later &hd &cy.
            ipso facto.
      * match &h with | same | later end.
        --
          let proof e := &yz &same.
          leibniz &e in &cy.
          unfold Graph.Directed.Contains in &cy.
          leibniz &m in &cy.
          ex &cy quodlibet.
        -- ipso (&IH &N &T &q &y &later &hd &cy).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.retention *)
#[local]
Lemma retention
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]),
      q \in N -> q \in \pi_1 (admit g c N T).
Proof.
  intros K E R O g c.
  match &c with | | q0 c' by IH end per List.induction.
  - ut supra.
  - intros N T q h.
    match &q0 with | | y s end.
    + ipso (&IH &N &T &q &h).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in |- *.
      match (Graph.Directed.test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- n.
        -- ipso (&IH &N &T &q &h).
        --
          ipso
          (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &q
            (_ \disj &h)).
      * ipso (&IH &N &T &q &h).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.admitting.queue *)
#[local]
Lemma queue
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v (\pi_2 (admit g c N T)) = Some p ->
      Map.Avl.test.member v T = false -> p \in \pi_1 (admit g c N T).
Proof.
  intros K E R O g c.
  match &c with | | q0 c' by IH end per List.induction.
  - intros N T v p e n.
    let proof mem := modus aequans (layering.membership &v &T), (Exists.introduction &p &e).
    leibniz &n in &mem.
    ex &mem quodlibet.
  - intros N T v p e n.
    match &q0 with | | y s end.
    + ipso (&IH &N &T &v &p &e &n).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in &e |- *.
      match (Graph.Directed.test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- ny.
        -- ipso (&IH &N &T &v &p &e &n).
        --
          match (Bool.Law.dichotomy (&v == &y)) with | t | f end.
          ++
            let proof same := modus aequans (Setoid.Decidable.reflection &v &y), &t.
            leibniz &same in &e.
            let proof found
              := layering.admitting.persistence &g &c' ((&y :: &s) :: &N)%list
                  (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &y (&y :: &s)%list
                  (Map.Avl.Law.insertion.retrieval &y (&y :: &s)%list &T).
            leibniz &found in &e.
            let proof pe := Option.Law.some.injectivity &e.
            leibniz (symm &pe) in |- *.
            ipso
              (layering.admitting.retention &g &c' ((&y :: &s) :: &N)%list
                (Map.Avl.insert (&y \product (&y :: &s)%list) &T) (&y :: &s)%list
                  ((refl _) \disj _)).
          ++
            let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation &v &y), &f.
            lemma n'
              : Map.Avl.test.member &v (Map.Avl.insert (&y \product (&y :: &s)%list) &T) = false.
            {
              match (Bool.Law.dichotomy
                      (Map.Avl.test.member &v (Map.Avl.insert (&y \product (&y :: &s)%list) &T)))
                with | t' | f' end.
              - modus aequans (Map.Avl.Law.insertion.membership &v &y (&y :: &s)%list &T), &t' |- d.
                match &d with | same | old end.
                + ex (&other &same) quodlibet.
                + leibniz &n in &old.
                  ex &old quodlibet.
              - ipso &f'.
            }
            ipso
              (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &v &p
                &e
                &n').
      * ipso (&IH &N &T &v &p &e &n).
Qed.

End admitting. (* Graph.Directed.Search.Breadth.Law.layering.admitting *)

(* Graph.Directed.Search.Breadth.Law.layering.candidacy *)
#[local]
Lemma candidacy
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]]) (p : \List[K]),
      p \in candidates g F ->
      \forsome (q : \List[K]),
        q \in F
        \Conjunction \forsome (y : K),
                      p = (y :: q)%list
                        \Conjunction \forsome (x : K), List.head q = Some x
                        \Conjunction Graph.Directed.Edge x y g.
Proof.
  intros K E R O g F p h.
  unfold candidates in &h.
  modus aequans
    (List.Law.binding.membership &F
      (\fun (q : \List[&K]) .
        match q with
        | List.Nil      => List.Nil
        | List.Cons x _ =>
            (\fun (y : &K) . List.Cons y q)
              \map (Menge.Ordered.convert.into.list (Graph.Directed.successors x &g))
        end)
      &p), &h |- d.
  match &d with | introduction q h' end.
  match &h' with | inside m end.
  match &q with | | x s end.
  - ex &m quodlibet.
  - modus aequans
      (List.Law.mapping.membership.specification (\fun (y : &K) . List.Cons y (&x :: &s)%list) &p
        (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g))), &m |- d'.
    match &d' with | introduction y h'' end.
    match &h'' with | iny e end.
    exists (&x :: &s)%list.
    divide et impera.
    + ipso &inside.
    + exists &y.
      divide et impera.
      * ipso &e.
      * exists &x.
        divide et impera.
        -- quod idem est.
        --
          unfold Graph.Directed.Edge, Graph.Directed.test.edge in |- *.
          ipso
            (modus aequans
              (Menge.Ordered.Law.conversion.membership &y (Graph.Directed.successors &x &g)), &iny).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.offering *)
#[local]
Lemma offering
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]]) (q : \List[K]) (x : K)
      (y : K),
      q \in F -> List.head q = Some x -> Graph.Directed.Edge x y g ->
      (y :: q)%list \in candidates g F.
Proof.
  intros K E R O g F q x y inside hd f.
  unfold candidates in |- *.
  match &q with | | x' s end.
  - ex &hd quodlibet.
  - let proof same := Option.Law.some.injectivity &hd.
    leibniz &same in &inside |- *.
    unfold Graph.Directed.Edge, Graph.Directed.test.edge in &f.
    let proof listed
      := modus aequans
        (Menge.Ordered.Law.conversion.membership &y (Graph.Directed.successors &x &g)), &f.
    let proof mapped
      : (&y :: &x :: &s)%list
          \in (\fun (z : &K) . List.Cons z (&x :: &s)%list)
            \map (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g))
      := List.Law.mapping.preservation.membership (\fun (z : &K) . List.Cons z (&x :: &s)%list) &y
          (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)) &listed.
    ipso
      (modus aequans
        (List.Law.binding.membership &F
          (\fun (q : \List[&K]) .
            match q with
            | List.Nil      => List.Nil
            | List.Cons x _ =>
                (\fun (y : &K) . List.Cons y q)
                  \map (Menge.Ordered.convert.into.list (Graph.Directed.successors x &g))
            end)
          (&y :: &x :: &s)%list),
        (Exists.introduction (&x :: &s)%list (&inside \conj &mapped))).
Qed.

(* A walk of a new entry is a walk of [F] extended by one vertex. *)
(* Graph.Directed.Search.Breadth.Law.layering.novelty *)
#[local]
Lemma novelty
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v (\pi_2 (admit g (candidates g F) List.Nil T)) = Some p ->
      Map.Avl.test.member v T = false ->
      \forsome (q : \List[K]),
        q \in F \Conjunction p = (v :: q)%list
        \Conjunction \forsome (x : K), List.head q = Some x \Conjunction Graph.Directed.Edge x v g.
Proof.
  intros K E R O g F T v p e n.
  match (layering.admitting.origin &g (candidates &g &F) List.Nil &T &v &p &e) with | old | new end.
  - let proof mem := modus aequans (layering.membership &v &T), (Exists.introduction &p &old).
    leibniz &n in &mem.
    ex &mem quodlibet.
  - match &new with | inside rest end.
    match &rest with | hd _ end.
    match (layering.candidacy &g &F &p &inside) with | introduction q h end.
    match &h with | inq h' end.
    match &h' with | introduction y h'' end.
    match &h'' with | pe h3 end.
    leibniz &pe in &hd.
    let proof yv := Option.Law.some.injectivity &hd.
    leibniz &yv in &pe, &h3.
    exists &q.
    ipso (&inq \conj (&pe \conj &h3)).
Qed.

Module growth. (* Graph.Directed.Search.Breadth.Law.layering.growth *)

(* Graph.Directed.Search.Breadth.Law.layering.growth.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Sound u g T -> Front F T (Nat0.Positive j) ->
      Sound u g (\pi_2 (admit g (candidates g F) List.Nil T)).
Proof.
  intros K E R O u g F T j s f.
  unfold Sound in |- *.
  intros v p e.
  match (Bool.Law.dichotomy (Map.Avl.test.member &v &T)) with | t | n end.
  - match (modus aequans (layering.membership &v &T), &t) with | introduction p' e' end.
    let proof kept
      := layering.admitting.persistence &g (candidates &g &F) List.Nil &T &v &p' &e'.
    leibniz &kept in &e.
    let proof pe := Option.Law.some.injectivity &e.
    leibniz (symm &pe) in |- *.
    ipso (&s &v &p' &e').
  - match (layering.admitting.origin &g (candidates &g &F) List.Nil &T &v &p &e)
      with | old | new end.
    + ipso (&s &v &p &old).
    + match &new with | _ rest end.
      match &rest with | _ rest' end.
      match &rest' with | cv _ end.
      match (layering.novelty &g &F &T &v &p &e &n) with | introduction q h end.
      match &h with | inq h' end.
      match &h' with | pe h3 end.
      match &h3 with | introduction x h4 end.
      match &h4 with | hq exv end.
      match (&f &q &inq) with | entry _ end.
      match &entry with | introduction x' h5 end.
      match &h5 with | _ fq end.
      match (&s &x' &q &fq) with | _ rest5 end.
      match &rest5 with | bq botq end.
      leibniz &pe in |- *.
      match &q with | | x0 q' end.
      * ex &hq quodlibet.
      * let proof xx := Option.Law.some.injectivity &hq.
        leibniz (symm &xx) in &exv.
        leibniz (List.Law.last.invariance &v &x0 &q') in |- *.
        ipso
          ((Identity.reflexivity _) \conj ((&cv \conj (&exv \conj &bq)) \conj &botq)).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.growth.leastness *)
#[local]
Lemma leastness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Least u g T -> Front F T (Nat0.Positive j) -> Near u g T (Nat0.Positive j) ->
      Least u g (\pi_2 (admit g (candidates g F) List.Nil T)).
Proof.
  intros K E R O u g F T j l f near.
  unfold Least in |- *.
  intros v p e r br hr botr n bound.
  match (Bool.Law.dichotomy (Map.Avl.test.member &v &T)) with | t | nv end.
  - match (modus aequans (layering.membership &v &T), &t) with | introduction p' e' end.
    let proof kept
      := layering.admitting.persistence &g (candidates &g &F) List.Nil &T &v &p' &e'.
    leibniz &kept in &e.
    let proof pe := Option.Law.some.injectivity &e.
    leibniz (symm &pe) in |- *.
    ipso (&l &v &p' &e' &r &br &hr &botr &n &bound).
  - match (layering.novelty &g &F &T &v &p &e &nv) with | introduction q h end.
    match &h with | inq h' end.
    match &h' with | pe _ end.
    leibniz &pe in |- *.
    match (&f &q &inq) with | _ bq end.
    lemma missing : \neg List.Bounded (Nat0.Positive &j) &r.
    {
      intro b.
      let proof mem := &near &r &v &br &hr &botr &b.
      leibniz &nv in &mem.
      ex &mem quodlibet.
    }
    ipso (layering.bounding.exchange &r &n (Nat0.Positive &j) &q &v &bound &missing &bq).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.growth.front *)
#[local]
Lemma front
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Front F T (Nat0.Positive j) ->
      Front (\pi_1 (admit g (candidates g F) List.Nil T))
        (\pi_2 (admit g (candidates g F) List.Nil T)) (Nat0.Positive (Nat.Successor j)).
Proof.
  intros K E R O g F T j f.
  unfold Front in |- *.
  intros q h.
  match (layering.admitting.frontier &g (candidates &g &F) List.Nil &T &q &h) with | old | new end.
  - ex &old quodlibet.
  - match &new with | inside rest end.
    match &rest with | introduction v h' end.
    match &h' with | hd rest' end.
    match &rest' with | _ rest'' end.
    match &rest'' with | fv _ end.
    divide et impera.
    + exists &v.
      conj &hd, &fv.
    + match (layering.candidacy &g &F &q &inside) with | introduction q0 h0 end.
      match &h0 with | inq h1 end.
      match &h1 with | introduction y h2 end.
      match &h2 with | qe _ end.
      match (&f &q0 &inq) with | _ bq end.
      leibniz &qe in |- *.
      ipso (layering.bounding.successor &q0 &y (Nat0.Positive &j) &bq).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.growth.nearness *)
#[local]
Lemma nearness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Near u g T (Nat0.Positive j) -> Open g F T ->
      Near u g (\pi_2 (admit g (candidates g F) List.Nil T))
        (Nat0.Positive (Nat.Successor j)).
Proof.
  intros K E R O u g F T j near open.
  unfold Near in |- *.
  intros r v br hr botr bound.
  match &r with | | v' r' end.
  - ex &hr quodlibet.
  - let proof vv := Option.Law.some.injectivity &hr.
    leibniz &vv in &br, &botr, &bound.
    match &r' with | | w r'' end.
    + let proof uv := Option.Law.some.injectivity &botr.
      lemma inside : Map.Avl.test.member &v &T = true.
      {
        ipso (&near (&v :: [])%list &v &br (Identity.reflexivity _) &botr \verum).
      }
      ipso (layering.admitting.keeping &g (candidates &g &F) List.Nil &T &v &inside).
    + match &br with | cv rest end.
      match &rest with | wv bw end.
      leibniz (List.Law.last.invariance &v &w &r'') in &botr.
      let proof mw := &near (&w :: &r'')%list &w &bw (Identity.reflexivity _) &botr &bound.
      match (modus aequans (layering.membership &w &T), &mw) with | introduction p e end.
      match (&open &w &p &v &e &wv &cv) with | old | frontal end.
      * ipso (layering.admitting.keeping &g (candidates &g &F) List.Nil &T &v &old).
      * match &frontal with | introduction q h end.
        match &h with | inq hq end.
        ipso
          (layering.admitting.coverage &g (candidates &g &F) List.Nil &T (&v :: &q)%list &v
            (layering.offering &g &F &q &w &v &inq &hq &wv) (Identity.reflexivity _) &cv).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.growth.openness *)
#[local]
Lemma openness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])),
      Open g F T ->
      Open g (\pi_1 (admit g (candidates g F) List.Nil T))
        (\pi_2 (admit g (candidates g F) List.Nil T)).
Proof.
  intros K E R O g F T open.
  unfold Open in |- *.
  intros v p y e f cy.
  match (Bool.Law.dichotomy (Map.Avl.test.member &v &T)) with | t | nv end.
  - match (modus aequans (layering.membership &v &T), &t) with | introduction p' e' end.
    match (&open &v &p' &y &e' &f &cy) with | old | frontal end.
    + ipso ((layering.admitting.keeping &g (candidates &g &F) List.Nil &T &y &old) \disj _).
    + match &frontal with | introduction q h end.
      match &h with | inq hq end.
      ipso
        ((layering.admitting.coverage &g (candidates &g &F) List.Nil &T (&y :: &q)%list &y
            (layering.offering &g &F &q &v &y &inq &hq &f) (Identity.reflexivity _) &cy) \disj
          _).
  - match (layering.novelty &g &F &T &v &p &e &nv) with | introduction q h end.
    match &h with | _ h' end.
    match &h' with | pe _ end.
    let proof inn := layering.admitting.queue &g (candidates &g &F) List.Nil &T &v &p &e &nv.
    leibniz &pe in &inn.
    ipso
      (_ \disj (Exists.introduction (&v :: &q)%list (&inn \conj (Identity.reflexivity _)))).
Qed.

End growth. (* Graph.Directed.Search.Breadth.Law.layering.growth *)

(* A layer that adds a vertex leaves one vertex fewer unreached. *)
(* Graph.Directed.Search.Breadth.Law.layering.shrinkage *)
#[local]
Lemma shrinkage
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]) (n : \Nat0),
      List.Bounded (\increment n) (unreached g T) ->
      q \in \pi_1 (admit g (candidates g F) List.Nil T) ->
      List.Bounded n (unreached g (\pi_2 (admit g (candidates g F) List.Nil T))).
Proof.
  intros K E R O g F T q n b inq.
  match (layering.admitting.frontier &g (candidates &g &F) List.Nil &T &q &inq)
    with | none | new end.
  - ex &none quodlibet.
  - match &new with | _ rest end.
    match &rest with | introduction w h end.
    match &h with | _ rest' end.
    match &rest' with | cw rest'' end.
    match &rest'' with | fw nw end.
    lemma sub
      : \forall (x : &K),
          \not (Map.Avl.test.member x (\pi_2 (admit &g (candidates &g &F) List.Nil &T)))
          = true ->
          \not (Map.Avl.test.member x &T) = true.
    {
      intros x h'.
      match (Bool.Law.dichotomy (Map.Avl.test.member x &T)) with | t | f end.
      - leibniz (layering.admitting.keeping &g (candidates &g &F) List.Nil &T x &t) in &h'.
        ex &h' quodlibet.
      - leibniz &f in |- *.
        quod idem est.
    }
    lemma inw : &w \in Graph.Directed.vertices &g.
    {
      ipso (modus aequans (Graph.Directed.Law.vertices.membership &w &g), &cw).
    }
    lemma qw : \not (Map.Avl.test.member &w &T) = true.
    {
      leibniz &nw in |- *.
      quod idem est.
    }
    lemma q'w
      : \not (Map.Avl.test.member &w (\pi_2 (admit &g (candidates &g &F) List.Nil &T)))
        = false.
    {
      leibniz
        (modus aequans
          (layering.membership &w (\pi_2 (admit &g (candidates &g &F) List.Nil &T))),
          (Exists.introduction &q &fw))
        in |- *.
      quod idem est.
    }
    ipso
      (layering.bounding.shrinking (\fun (x : &K) . \not (Map.Avl.test.member x &T))
        (\fun (x : &K) .
          \not (Map.Avl.test.member x (\pi_2 (admit &g (candidates &g &F) List.Nil &T))))
        (Graph.Directed.vertices &g) &w &n &sub &inw &qw &q'w &b).
Qed.

Module unfolding. (* Graph.Directed.Search.Breadth.Law.layering.unfolding *)

(* Graph.Directed.Search.Breadth.Law.layering.unfolding.emptiness *)
#[local]
Lemma emptiness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (p : \Nat) (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive p) List.Nil T = T.
Proof.
  intros K E R O g p T.
  match &p with | | p' end; quod idem est.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.unfolding.last *)
#[local]
Lemma last
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (q : \List[K]) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive Nat.One) (q :: F)%list T
      = \pi_2 (admit g (candidates g (q :: F)%list) List.Nil T).
Proof.
  intros K E R O g q F T.
  quod idem est.
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.unfolding.next *)
#[local]
Lemma next
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (p : \Nat) (q : \List[K])
      (F : \List[\List[K]]) (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive (Nat.Successor p)) (q :: F)%list T
      = match admit g (candidates g (q :: F)%list) List.Nil T with
        | N \product T' => layers g (Nat0.Positive p) N T'
        end.
Proof.
  intros K E R O g p q F T.
  quod idem est.
Qed.

End unfolding. (* Graph.Directed.Search.Breadth.Law.layering.unfolding *)

(* What the layers from a sound start end with: sound, least, closed, and
 * holding every key of the start.
 *)
(* Graph.Directed.Search.Breadth.Law.layering.loop *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K) (p : \Nat) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Sound u g T -> Least u g T -> Front F T (Nat0.Positive j) -> Near u g T (Nat0.Positive j) ->
      Open g F T ->
      (\forall (q : \List[K]), q \in F -> List.Bounded (Nat0.Positive p) (unreached g T)) ->
      Sound u g (layers g (Nat0.Positive p) F T)
      \Conjunction Least u g (layers g (Nat0.Positive p) F T)
      \Conjunction Closed g (layers g (Nat0.Positive p) F T)
      \Conjunction (\forall (v : K),
                      Map.Avl.test.member v T = true ->
                      Map.Avl.test.member v (layers g (Nat0.Positive p) F T) = true).
Proof.
  intros K E R O u g p.
  match &p with | | p' by IH end per Nat.induction.
  - intros F T j s l f near open fuel.
    match &F with | | q0 F' end.
    + leibniz (layering.unfolding.emptiness &g Nat.One &T) in |- *.
      lemma closed : Closed &g &T.
      {
        unfold Closed in |- *.
        intros v p y e e' cy.
        match (&open &v &p &y &e &e' &cy) with | old | frontal end.
        - ipso &old.
        - match &frontal with | introduction q h end.
          match &h with | inq _ end.
          ex &inq quodlibet.
      }
      ipso
        (&s \conj
          (&l \conj
            (&closed \conj (\fun (v : &K) (h : Map.Avl.test.member v &T = true) . h)))).
    + leibniz (layering.unfolding.last &g &q0 &F' &T) in |- *.
      let proof s' := layering.growth.soundness &u &g (&q0 :: &F')%list &T &j &s &f.
      let proof l' := layering.growth.leastness &u &g (&q0 :: &F')%list &T &j &l &f &near.
      let proof open' := layering.growth.openness &g (&q0 :: &F')%list &T &open.
      lemma closed
        : Closed &g (\pi_2 (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)).
      {
        unfold Closed in |- *.
        intros v p y e e' cy.
        match (&open' &v &p &y &e &e' &cy) with | old | frontal end.
        - ipso &old.
        - match &frontal with | introduction q h end.
          match &h with | inq _ end.
          let proof none
            := layering.shrinkage &g (&q0 :: &F')%list &T &q Nat0.Zero
                (&fuel &q0 ((refl &q0) \disj _)) &inq.
          match (Bool.Law.dichotomy
                  (Map.Avl.test.member &y
                    (\pi_2 (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T))))
            with | t | nt end.
          + ipso &t.
          + lemma iny
              : &y \in unreached &g
                  (\pi_2 (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)).
            {
              unfold unreached in |- *.
              lemma kept
                : \not (Map.Avl.test.member &y
                      (\pi_2 (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)))
                  = true.
              {
                leibniz &nt in |- *.
                quod idem est.
              }
              ipso
                (modus aequans
                  (List.Law.filtering.specification
                    (\fun (x : &K) .
                      \not (Map.Avl.test.member x
                          (\pi_2
                            (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T))))
                    &y (Graph.Directed.vertices &g)),
                  ((modus aequans (Graph.Directed.Law.vertices.membership &y &g), &cy)
                    \conj &kept)).
            }
            ex
              (layering.bounding.emptiness
                (unreached &g
                  (\pi_2 (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)))
                &y &none &iny)
              quodlibet.
      }
      ipso
        (&s' \conj
          (&l' \conj
            (&closed \conj
              (\fun (v : &K) (h : Map.Avl.test.member v &T = true) .
                layering.admitting.keeping &g (candidates &g (&q0 :: &F')%list) List.Nil &T v
                  &h)))).
  - intros F T j s l f near open fuel.
    match &F with | | q0 F' end.
    + leibniz (layering.unfolding.emptiness &g (Nat.Successor &p') &T) in |- *.
      lemma closed : Closed &g &T.
      {
        unfold Closed in |- *.
        intros v p y e e' cy.
        match (&open &v &p &y &e &e' &cy) with | old | frontal end.
        - ipso &old.
        - match &frontal with | introduction q h end.
          match &h with | inq _ end.
          ex &inq quodlibet.
      }
      ipso
        (&s \conj
          (&l \conj
            (&closed \conj (\fun (v : &K) (h : Map.Avl.test.member v &T = true) . h)))).
    + leibniz (layering.unfolding.next &g &p' &q0 &F' &T) in |- *.
      let proof s' := layering.growth.soundness &u &g (&q0 :: &F')%list &T &j &s &f.
      let proof l' := layering.growth.leastness &u &g (&q0 :: &F')%list &T &j &l &f &near.
      let proof f' := layering.growth.front &g (&q0 :: &F')%list &T &j &f.
      let proof near' := layering.growth.nearness &u &g (&q0 :: &F')%list &T &j &near &open.
      let proof open' := layering.growth.openness &g (&q0 :: &F')%list &T &open.
      let proof keep := layering.admitting.keeping &g (candidates &g (&q0 :: &F')%list) List.Nil &T.
      lemma fuel'
        : \forall (q : \List[&K]),
            q \in \pi_1 (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T) ->
            List.Bounded
              (Nat0.Positive &p')
              (unreached &g
                (\pi_2 (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T))).
      {
        intros q inq.
        ipso
          (layering.shrinkage &g (&q0 :: &F')%list &T q (Nat0.Positive &p')
            (&fuel &q0 ((refl &q0) \disj _)) &inq).
      }
      match (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T) with | introduction N T' end
        |- e.
      match (&IH &N &T' (Nat.Successor &j) &s' &l' &f' &near' &open' &fuel') with | s'' rest end.
      match &rest with | l'' rest' end.
      match &rest' with | closed keep' end.
      ipso
        (&s'' \conj
          (&l'' \conj
            (&closed \conj
              (\fun (v : &K) (h : Map.Avl.test.member v &T = true) . &keep' v (&keep v &h))))).
Qed.

(* Graph.Directed.Search.Breadth.Law.layering.beginning *)
#[local]
Lemma beginning
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (p : \List[K]),
      Map.Avl.find v (Map.Avl.insert (u \product (u :: [])%list) \empty) = Some p ->
      v = u \Conjunction p = (u :: [])%list.
Proof.
  intros K E R O u v p e.
  match (Bool.Law.dichotomy (&v == &u)) with | t | f end.
  - let proof same := modus aequans (Setoid.Decidable.reflection &v &u), &t.
    leibniz &same in &e |- *.
    leibniz (Map.Avl.Law.insertion.retrieval &u (&u :: [])%list \empty) in &e.
    ipso ((refl &u) \conj (symm (Option.Law.some.injectivity &e))).
  - let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation &v &u), &f.
    leibniz
      -> (Map.Avl.Law.insertion.independence &v &u (&u :: [])%list \empty &other),
      -> (Map.Avl.Law.emptiness (\List[&K]) &v)
      in &e.
    ex &e quodlibet.
Qed.

(* What the breadth-first search from [u] ends with. *)
(* Graph.Directed.Search.Breadth.Law.layering.result *)
#[local]
Lemma result
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Graph.Directed K),
      Sound u g (reached u g)
        \Conjunction Least u g (reached u g)
        \Conjunction Closed g (reached u g)
      \Conjunction (Graph.Directed.Contains u g -> Map.Avl.test.member u (reached u g) = true).
Proof.
  intros K E R O u g.
  unfold reached in |- *.
  match (Graph.Directed.test.member &u &g) with | | end |- m.
  - lemma start
      : List.Bounded (Nat0.Fast.convert.into.nat0 (\cardinality &g)) (Graph.Directed.vertices &g).
    {
      leibniz (Graph.Directed.Law.counting.vertices.specification &g) in |- *.
      ipso (List.Law.bounding.length (Graph.Directed.vertices &g)).
    }
    lemma inu : &u \in Graph.Directed.vertices &g.
    {
      ipso (modus aequans (Graph.Directed.Law.vertices.membership &u &g), &m).
    }
    match (Nat0.Fast.convert.into.nat0 (\cardinality &g)) with | | p end |- ev.
    + ex (layering.bounding.emptiness (Graph.Directed.vertices &g) &u &start &inu) quodlibet.
    + lemma s0 : Sound &u &g (Map.Avl.insert (&u \product (&u :: [])%list) \empty).
      {
        unfold Sound in |- *.
        intros v p0 e.
        match (layering.beginning &u &v &p0 &e) with | vu pu end.
        leibniz
          -> &vu,
          -> &pu
          in |- *.
        ipso ((refl _) \conj ((&m \conj (\verum \conj \verum)) \conj (refl _))).
      }
      lemma l0 : Least &u &g (Map.Avl.insert (&u \product (&u :: [])%list) \empty).
      {
        unfold Least in |- *.
        intros v p0 e r br hr botr n b.
        match (layering.beginning &u &v &p0 &e) with | _ pu end.
        leibniz &pu in |- *.
        match &r with | | x r' end.
        - ex &hr quodlibet.
        - match &n with | | k end.
          + ex &b quodlibet.
          + ipso \verum.
      }
      lemma f0
        : Front ((&u :: []) :: [])%list
            (Map.Avl.insert (&u \product (&u :: [])%list) \empty)
            (Nat0.Positive Nat.One).
      {
        unfold Front in |- *.
        intros q inq.
        match &inq with | same | none end.
        - leibniz &same in |- *.
          divide et impera.
          + exists &u.
            ipso
              ((refl _) \conj
                (Map.Avl.Law.insertion.retrieval &u (&u :: [])%list \empty)).
          + ipso \verum.
        - ex &none quodlibet.
      }
      lemma n0
        : Near &u &g (Map.Avl.insert (&u \product (&u :: [])%list) \empty)
            (Nat0.Positive Nat.One).
      {
        unfold Near in |- *.
        intros r v br hr botr b.
        match &r with | | x r' end.
        - ex &hr quodlibet.
        - match &r' with | | w r'' end.
          + let proof xv := Option.Law.some.injectivity &hr.
            let proof xu := Option.Law.some.injectivity &botr.
            leibniz (symm &xv) in |- *.
            leibniz &xu in |- *.
            ipso
              (modus aequans
                (Map.Avl.Law.insertion.membership &u &u (&u :: [])%list \empty),
                ((refl &u) \disj _)).
          + ex &b quodlibet.
      }
      lemma o0
        : Open &g ((&u :: []) :: [])%list
            (Map.Avl.insert (&u \product (&u :: [])%list) \empty).
      {
        unfold Open in |- *.
        intros v p0 y e e' cy.
        match (layering.beginning &u &v &p0 &e) with | vu _ end.
        leibniz &vu in |- *.
        ipso
          (_ \disj
            (Exists.introduction (&u :: [])%list (((refl _) \disj _) \conj (refl _)))).
      }
      lemma fuel0
        : \forall (q : \List[&K]),
            q \in ((&u :: []) :: [])%list ->
            List.Bounded
              (Nat0.Positive &p)
              (unreached &g (Map.Avl.insert (&u \product (&u :: [])%list) \empty)).
      {
        intros q inq.
        ipso
          (List.Law.bounding.filtering
            (\fun (x : &K) .
              \not (Map.Avl.test.member x
                  (Map.Avl.insert (&u \product (&u :: [])%list) \empty)))
            (Nat0.Positive &p) (Graph.Directed.vertices &g) &start).
      }
      match (layering.loop &u &g &p ((&u :: []) :: [])%list
              (Map.Avl.insert (&u \product (&u :: [])%list) \empty) Nat.One
              &s0 &l0 &f0 &n0 &o0 &fuel0)
        with | s rest end.
      match &rest with | l rest' end.
      match &rest' with | closed keep end.
      lemma inside
        : Map.Avl.test.member &u
            (Map.Avl.insert (&u \product (&u :: [])%list) \empty)
          = true.
      {
        ipso
          (modus aequans
            (Map.Avl.Law.insertion.membership &u &u (&u :: [])%list \empty),
            ((refl &u) \disj _)).
      }
      ipso
        (&s \conj
          (&l \conj (&closed \conj (\fun (_ : Graph.Directed.Contains &u &g) . &keep &u &inside)))).
  - lemma nothing
      : \forall (v : &K) (p : \List[&K]),
          Map.Avl.find v \empty = Some p -> \Falsum.
    {
      intros v p e.
      leibniz (Map.Avl.Law.emptiness (\List[&K]) v) in &e.
      ex &e quodlibet.
    }
    divide et impera.
    + unfold Sound in |- *.
      intros v p e.
      ex (&nothing &v &p &e) quodlibet.
    + divide et impera.
      * unfold Least in |- *.
        intros v p e.
        ex (&nothing &v &p &e) quodlibet.
      * divide et impera.
        --
          unfold Closed in |- *.
          intros v p y e.
          ex (&nothing &v &p &e) quodlibet.
        --
          intro cu.
          unfold Graph.Directed.Contains in &cu.
          leibniz &m in &cu.
          ex &cu quodlibet.
Qed.

(* In a closed table holding [u], every walk from [u] ends at a key. *)
(* Graph.Directed.Search.Breadth.Law.layering.completeness *)
#[local]
Lemma completeness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Graph.Directed K)
      (T : Map.Avl K (\List[K])),
      Closed g T -> (Graph.Directed.Contains u g -> Map.Avl.test.member u T = true) ->
      \forall (r : \List[K]) (v : K),
        Graph.Directed.Walk.Reverse r g
          -> List.head r = Some v
          -> List.last r = Some u
          -> Map.Avl.test.member v T = true.
Proof.
  intros K E R O u g T closed start r.
  match &r with | | x r' by IH end per List.induction.
  - quod est absurdum.
  - intros v b hr br.
    let proof xv := Option.Law.some.injectivity &hr.
    leibniz (symm &xv) in |- *.
    match &b with | cx rest end.
    match &rest with | e b' end.
    match &r' with | | w r'' end.
    + let proof xu := Option.Law.some.injectivity &br.
      leibniz &xu in &cx |- *.
      ipso (&start &cx).
    + leibniz (List.Law.last.invariance &x &w &r'') in &br.
      let proof mw := &IH &w &b' (Identity.reflexivity _) &br.
      match (modus aequans (layering.membership &w &T), &mw) with | introduction p f end.
      ipso (&closed &w &p &x &f &e &cx).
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
  apply \delta-reduction distances to &e.
  apply \beta-reduction to &e.
  leibniz (Map.Avl.Law.mapping.search stretch &v (reached &u &g)) in &e.
  match (layering.result &u &g) with | sound _ end.
  match (Map.Avl.find &v (reached &u &g)) with | | p end |- f.
  - ex &e quodlibet.
  - unfold (_ \map _), Option_functor, Option.map in &e.
    let proof dp := Option.Law.some.injectivity &e.
    match (&sound &v &p &f) with | hp rest end.
    match &rest with | bp botp end.
    match (Graph.Directed.Law.walking.forward &g &p &u &v &bp &hp &botp) with | w rest' end.
    match &rest' with | hl ll end.
    exists (List.reverse &p).
    divide et impera.
    + ipso &w.
    + divide et impera.
      * ipso &hl.
      * divide et impera.
        -- ipso &ll.
        --
          leibniz (List.Law.reversal.preservation.length &p) in |- *.
          match &p with | | x p' end.
          ++ ex &hp quodlibet.
          ++
            leibniz (symm &dp) in |- *.
            leibniz (List.Law.length.case.recurrence &x &p') in |- *.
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
  apply \delta-reduction distances to &e.
  apply \beta-reduction to &e.
  leibniz (Map.Avl.Law.mapping.search stretch &v (reached &u &g)) in &e.
  match (layering.result &u &g) with | sound rest end.
  match &rest with | least _ end.
  match (Map.Avl.find &v (reached &u &g)) with | | p end |- f.
  - ex &e quodlibet.
  - unfold (_ \map _), Option_functor, Option.map in &e.
    let proof dp := Option.Law.some.injectivity &e.
    match (Graph.Directed.Law.walking.backward &g &l &u &v &w &hl &ll) with | br rest' end.
    match &rest' with | hr botr end.
    let proof bound
      := &least &v &p &f (List.reverse &l) &br &hr &botr
          (Nat0.Fast.convert.into.nat0 (\cardinality &l))
          (layering.bounding.reversal &l (Nat0.Fast.convert.into.nat0 (\cardinality &l))
            (List.Law.bounding.length &l)).
    let proof order
      := List.Law.bounding.order (Nat0.Fast.convert.into.nat0 (\cardinality &l)) &p &bound.
    match (&sound &v &p &f) with | hp _ end.
    match &p with | | x p' end.
    + ex &hp quodlibet.
    + lemma step
        : Nat0.Fast.convert.into.nat0 (\cardinality (&x :: &p')%list)
          = \increment (Nat0.Fast.convert.into.nat0 &d).
      {
        leibniz (symm &dp) in |- *.
        leibniz (List.Law.length.case.recurrence &x &p') in |- *.
        ipso (Nat0.Fast.Law.conversion.incrementation (\cardinality &p')).
      }
      leibniz &step in &order.
      lemma below
        : (Nat0.Fast.convert.into.nat0 &d < Nat0.Fast.convert.into.nat0 (\cardinality &l))%n0.
      {
        let proof up := Nat0.Law.incrementation.order.extensivity (Nat0.Fast.convert.into.nat0 &d).
        match &order with | same | smaller end.
        - leibniz (symm &same) in |- *.
          ipso &up.
        - ipso (Nat0.Law.order.strict.transitivity &up &smaller).
      }
      ipso (modus aequans (Nat0.Fast.Law.conversion.order &d (\cardinality &l)), &below).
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
  leibniz (Map.Avl.Law.mapping.search stretch &v (reached &u &g)) in |- *.
  match (layering.result &u &g) with | sound rest end.
  match &rest with | _ rest' end.
  match &rest' with | closed start end.
  match (Map.Avl.find &v (reached &u &g)) with | | p end |- f.
  - divide et impera.
    + intro e.
      intro h.
      match &h with | introduction l h' end.
      match &h' with | w rest'' end.
      match &rest'' with | hl ll end.
      match (Graph.Directed.Law.walking.backward &g &l &u &v &w &hl &ll) with | br rest3 end.
      match &rest3 with | hr botr end.
      let proof mv
        := layering.completeness &u &g (reached &u &g) &closed &start (List.reverse &l) &v &br
            &hr &botr.
      match (modus aequans (layering.membership &v (reached &u &g)), &mv)
        with | introduction p e' end.
      leibniz &f in &e'.
      ex &e' quodlibet.
    + intro n.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro n.
      match (&sound &v &p &f) with | hp rest3 end.
      match &rest3 with | bp botp end.
      ex
        (&n
          (Exists.introduction (List.reverse &p)
            (Graph.Directed.Law.walking.forward &g &p &u &v &bp &hp &botp)))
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
  unfold path.shortest in &e.
  match (layering.result &u &g) with | sound _ end.
  match (Map.Avl.find &v (reached &u &g)) with | | p end |- f.
  - ex &e quodlibet.
  - unfold (_ \map _), Option_functor, Option.map in &e.
    leibniz (symm (Option.Law.some.injectivity &e)) in |- *.
    match (&sound &v &p &f) with | hp rest end.
    match &rest with | bp botp end.
    ipso (Graph.Directed.Law.walking.forward &g &p &u &v &bp &hp &botp).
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
  unfold path.shortest in &e.
  match (layering.result &u &g) with | _ rest end.
  match &rest with | least _ end.
  match (Map.Avl.find &v (reached &u &g)) with | | p end |- f.
  - ex &e quodlibet.
  - unfold (_ \map _), Option_functor, Option.map in &e.
    leibniz (symm (Option.Law.some.injectivity &e)) in |- *.
    match (Graph.Directed.Law.walking.backward &g &l' &u &v &w &hl &ll) with | br rest' end.
    match &rest' with | hr botr end.
    let proof bound
      := &least &v &p &f (List.reverse &l') &br &hr &botr
          (Nat0.Fast.convert.into.nat0 (\cardinality &l'))
          (layering.bounding.reversal &l' (Nat0.Fast.convert.into.nat0 (\cardinality &l'))
            (List.Law.bounding.length &l')).
    let proof order
      := List.Law.bounding.order (Nat0.Fast.convert.into.nat0 (\cardinality &l')) (List.reverse &p)
          (layering.bounding.reversal &p (Nat0.Fast.convert.into.nat0 (\cardinality &l')) &bound).
    ipso
      (modus aequans
        (Nat0.Fast.Law.conversion.reflexive.order (\cardinality (List.reverse &p))
          (\cardinality &l')),
        &order).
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
    : path.shortest &u &v &g = None \Biconditional Map.Avl.find &v (distances &u &g) = None.
  {
    unfold path.shortest, distances in |- *.
    leibniz (Map.Avl.Law.mapping.search stretch &v (reached &u &g)) in |- *.
    match (Map.Avl.find &v (reached &u &g)) with | | p end.
    - unfold (_ \map _), Option_functor, Option.map in |- *.
      divide et impera; intro h; quod idem est.
    - divide et impera.
      + quod est absurdum.
      + intro h.
        ex &h quodlibet.
  }
  divide et impera.
  - intro e.
    ipso (modus aequans (distances.failure &u &v &g), (modus aequans &same, &e)).
  - intro n.
    ipso (modus aequans &same, (modus aequans (distances.failure &u &v &g), &n)).
Qed.

End shortest. (* Graph.Directed.Search.Breadth.Law.paths.shortest *)

End paths. (* Graph.Directed.Search.Breadth.Law.paths *)

End Law. (* Graph.Directed.Search.Breadth.Law *)

End Breadth. (* Graph.Directed.Search.Breadth *)

End Search. (* Graph.Directed.Search *)

End Directed. (* Graph.Directed *)

End Graph. (* Graph *)
