(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Transitive.
From Principia Require Import Relation.WF.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Collection.Map.Ordered.
From Principia Require Import Types.Collection.Menge.Ordered.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Not.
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
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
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
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  (vertices g)
    \bind (\fun (u : K) .
      (Product.introduction u) \map (Menge.Ordered.convert.into.list (successors u g))).

Module count. (* Graph.Directed.count *)

(* The number of vertices, called the order of the graph in graph theory. *)
(* Graph.Directed.count.vertices *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Nat0.Fast]
 *)
Definition vertices
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  match g with
  | Graph.Directed.introduction m => \cardinality m
  end.

(* The number of edges, called the size of the graph in graph theory. *)
(* Graph.Directed.count.edges *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Nat0.Fast]
 *)
Definition edges
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  \cardinality (Graph.Directed.edges g).

End count. (* Graph.Directed.count *)

(* A graph counts its vertices. *)
#[export]
Instance Graph_Directed_sized
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R}, Sized (Directed K) :=
  \fun (K : \Universe) (E : Comparable K) (R : K -> K -> \Prop) (O : Ordered R) .
    ({| Sized.cardinality := @count.vertices K E R O |}).

Module convert. (* Graph.Directed.convert *)

Module from. (* Graph.Directed.convert.from *)

(* The edges of [l] inserted from the left, with their ends as vertices. *)
(* Graph.Directed.convert.from.list *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[K \Product K] -> Directed K]
 *)
Definition list
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (l : \List[K \Product K]) .
  List.fold.left
    (\fun (g : Directed K) (p : K \Product K) .
      insert.edge (\pi_1 p) (\pi_2 p) g)
    \empty l.

End from. (* Graph.Directed.convert.from *)

End convert. (* Graph.Directed.convert *)

(* The vertices of [g] that [s] does not hold, counted. *)
(* Graph.Directed.unvisited *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> Menge.Ordered K -> \Nat0]
 *)
#[local]
Definition unvisited
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K) (s : Menge.Ordered K) .
  Nat0.Fast.convert.into.nat0
    (List.count (\fun (v : K) . \not (Menge.Ordered.test.member v s)) (vertices g)).

(* What every step of the search lowers. *)
(* Graph.Directed.measure *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> (\List[K]) \Product (Menge.Ordered K) -> \Nat0]
 *)
#[local]
Definition measure := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
                              (g : Directed K)
                              (p : (\List[K]) \Product (Menge.Ordered K)) .
  (\increment (\increment (Nat0.Fast.convert.into.nat0 (count.edges g)))
    \mul unvisited g (\pi_2 p)
  \add Nat0.Fast.convert.into.nat0 (\cardinality (\pi_1 p))).

Module Law1. (* Graph.Directed.Law *)

Module measure. (* Graph.Directed.Law.measure *)

(* Graph.Directed.Law.measure.skipping *)
#[local]
Lemma skipping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (x : K)
      (rest : \List[K]) (s : Menge.Ordered K),
      Induced (<)%n0 (measure g) (rest \product s)
        ((List.Cons x rest) \product s).
Proof.
  intros K E R O g x rest s.
  lemma less
    : (measure &g (&rest \product &s)
      < measure &g ((List.Cons &x &rest) \product &s))%n0.
  {
    unfold measure, \pi_1, \pi_2 in |- *.
    let proof one
      : \cardinality (List.Cons &x &rest) = (\increment (\cardinality &rest))
      := Identity.reflexivity _.
    leibniz
      -> &one,
      -> (Nat0.Fast.Law.conversion.incrementation (\cardinality &rest))
      in |- *.
    ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ (Nat0.Law.incrementation.order.extensivity _)).
  }
  ipso (Induced.Law.introduction &less).
Qed.

(* Visiting [x] counts one vertex fewer when it is one, and its successors,
 * fewer than the edges and two, weigh less than a vertex; when it is none it
 * has no successors.
 *)
(* Graph.Directed.Law.measure.visiting *)
#[local]
Lemma visiting
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (x : K) (rest : \List[K])
      (s : Menge.Ordered K),
      Menge.Ordered.test.member x s = false ->
      Induced (<)%n0 (measure g)
        ((List.concat (Menge.Ordered.convert.into.list (successors x g)) rest) \product
          (Menge.Ordered.insert x s))
        ((List.Cons x rest) \product s).
Proof.
  intros K E R O g x rest s e.
  lemma increasing
    : \forall (m : \Nat0) (n : \Nat0), (m < n)%n0 -> ((\increment m) < (\increment n))%n0.
  {
    intros m n h.
    leibniz
      -> (Nat0.Law.incrementation.specification &m),
      -> (Nat0.Law.incrementation.specification &n)
      in |- *.
    ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _ &h).
  }
  lemma weakly
    : \forall (m : \Nat0) (n : \Nat0), (m <= n)%n0 -> ((\increment m) <= (\increment n))%n0.
  {
    intros m n h.
    leibniz
      -> (Nat0.Law.incrementation.specification &m),
      -> (Nat0.Law.incrementation.specification &n)
      in |- *.
    ipso (Nat0.Law.addition.order.monotonicity _ _ _ &h).
  }
  lemma strict
    : \forall (W : \Nat0) (U : \Nat0) (U' : \Nat0) (S : \Nat0) (Q : \Nat0),
        (U' < U)%n0 -> (S < W)%n0 -> (W \mul U' \add (S \add Q) < W \mul U \add (\increment Q))%n0.
  {
    intros W U U' S Q less small.
    let proof a
      : (&Q \add &S < &Q \add &W)%n0
      := Nat0.Law.addition.order.strict.monotonicity &Q &S &W &small.
    leibniz
      -> (Nat0.Law.addition.commutativity &Q &S),
      -> (Nat0.Law.addition.commutativity &Q &W)
      in &a.
    let proof b
      : (&W \mul &U' \add (&S \add &Q) < &W \mul &U' \add (&W \add &Q))%n0
      := Nat0.Law.addition.order.strict.monotonicity (&W \mul &U') _ _ &a.
    lemma c : (&W \mul &U' \add (&W \add &Q) = &W \mul (&U' \add (Nat0.Positive Nat.One)) \add &Q).
    {
      leibniz
        -> (Nat0.Law.multiplication.left.distributivity.over.addition &W &U' (Nat0.Positive Nat.One)),
        -> (Nat0.Law.multiplication.right.identity &W)
        in |- *.
      leibniz (Nat0.Law.addition.associativity (&W \mul &U') &W &Q) in |- *.
      quod idem est.
    }
    leibniz &c in &b.
    let proof d := Nat0.Law.order.succession &U' &U &less.
    let proof f
      : (&W \mul (&U' \add (Nat0.Positive Nat.One)) <= &W \mul &U)%n0
      := Nat0.Law.multiplication.left.order.monotonicity &W _ _ &d.
    let proof h
      : (&W \mul (&U' \add (Nat0.Positive Nat.One)) \add &Q <= &W \mul &U \add &Q)%n0
      := Nat0.Law.addition.order.accumulation _ _ _ _ &f (Closure.Reflexive.Law.reflexivity &Q).
    let proof i
      : (&W \mul &U \add &Q < &W \mul &U \add (\increment &Q))%n0
      := Nat0.Law.addition.order.strict.monotonicity _ _ _ (Nat0.Law.incrementation.order.extensivity &Q).
    ipso (Nat0.Law.order.strict.transitivity (Closure.Reflexive.Law.right.absorption &b &h) &i).
  }
  lemma weak
    : \forall (W : \Nat0) (U : \Nat0) (U' : \Nat0) (Q : \Nat0),
        (U' <= U)%n0 -> (W \mul U' \add (0 \add Q) < W \mul U \add (\increment Q))%n0.
  {
    intros W U U' Q le.
    let proof z := Nat0.Law.addition.left.identity &Q.
    leibniz &z in |- *.
    let proof f := Nat0.Law.multiplication.left.order.monotonicity &W _ _ &le.
    let proof h
      : (&W \mul &U' \add &Q <= &W \mul &U \add &Q)%n0
      := Nat0.Law.addition.order.accumulation _ _ _ _ &f (Closure.Reflexive.Law.reflexivity &Q).
    let proof i
      : (&W \mul &U \add &Q < &W \mul &U \add (\increment &Q))%n0
      := Nat0.Law.addition.order.strict.monotonicity _ _ _ (Nat0.Law.incrementation.order.extensivity &Q).
    ipso (Closure.Reflexive.Law.left.absorption &h &i).
  }
  lemma monotone
    : \forall (p : &K -> \Bool) (p' : &K -> \Bool) (l : \List[&K]),
        (\forall (v : &K), p' v = true -> p v = true) ->
        (Nat0.Fast.convert.into.nat0 (List.count p' l)
        <= Nat0.Fast.convert.into.nat0 (List.count p l))%n0.
  {
    intros p p' l imp.
    match &l with | | a l' by IH end per List.induction.
    - ipso (Closure.Reflexive.Law.reflexivity _).
    - let proof cp
        : List.count &p (List.Cons &a &l')
          = match &p &a with
            | true  => \increment (List.count &p &l')
            | false => List.count &p &l'
            end
        := Identity.reflexivity _.
      let proof cq
        : List.count &p' (List.Cons &a &l')
          = match &p' &a with
            | true  => \increment (List.count &p' &l')
            | false => List.count &p' &l'
            end
        := Identity.reflexivity _.
      leibniz
        -> &cp,
        -> &cq
        in |- *.
      let proof up := Nat0.Law.incrementation.order.extensivity
        (Nat0.Fast.convert.into.nat0 (List.count &p &l')).
      leibniz (symm (Nat0.Fast.Law.conversion.incrementation (List.count &p &l'))) in &up.
      match (Bool.Law.dichotomy (&p' &a)) with | t' | f' end.
      + let proof t := &imp &a &t'.
        leibniz
          -> &t',
          -> &t
          in |- *.
        let proof q := &weakly _ _ &IH.
        leibniz
          <- (Nat0.Fast.Law.conversion.incrementation (List.count &p' &l')),
          <- (Nat0.Fast.Law.conversion.incrementation (List.count &p &l'))
          in &q.
        ipso &q.
      + match (Bool.Law.dichotomy (&p &a)) with | t | f end.
        * leibniz
            -> &f',
            -> &t
            in |- *.
          ipso (Closure.Reflexive.Law.inclusion _ _ (Closure.Reflexive.Law.left.absorption &IH &up)).
        * leibniz
            -> &f',
            -> &f
            in |- *.
          ipso &IH.
  }
  lemma strictly
    : \forall (p : &K -> \Bool) (p' : &K -> \Bool) (l : \List[&K]) (w : &K),
        (\forall (v : &K), p' v = true -> p v = true) ->
        w \in l -> p w = true -> p' w = false ->
        (Nat0.Fast.convert.into.nat0 (List.count p' l)
        < Nat0.Fast.convert.into.nat0 (List.count p l))%n0.
  {
    intros p p' l w imp.
    match &l with | | a l' by IH end per List.induction.
    - quod est absurdum.
    - intros c pw pw'.
      let proof cp
        : List.count &p (List.Cons &a &l')
          = match &p &a with
            | true  => \increment (List.count &p &l')
            | false => List.count &p &l'
            end
        := Identity.reflexivity _.
      let proof cq
        : List.count &p' (List.Cons &a &l')
          = match &p' &a with
            | true  => \increment (List.count &p' &l')
            | false => List.count &p' &l'
            end
        := Identity.reflexivity _.
      leibniz
        -> &cp,
        -> &cq
        in |- *.
      let proof up := Nat0.Law.incrementation.order.extensivity
        (Nat0.Fast.convert.into.nat0 (List.count &p &l')).
      leibniz (symm (Nat0.Fast.Law.conversion.incrementation (List.count &p &l'))) in &up.
      unfold (_ \in _), List.List_container, List.Contains in &c.
      match &c with | same | c' end.
      + leibniz (symm &same) in |- *.
        leibniz
          -> &pw,
          -> &pw'
          in |- *.
        let proof m := &monotone &p &p' &l' &imp.
        ipso (Closure.Reflexive.Law.left.absorption &m &up).
      + let proof less := &IH &c' &pw &pw'.
        match (Bool.Law.dichotomy (&p' &a)) with | t' | f' end.
        * let proof t := &imp &a &t'.
          leibniz
            -> &t',
            -> &t
            in |- *.
          let proof q := &increasing _ _ &less.
          leibniz
            <- (Nat0.Fast.Law.conversion.incrementation (List.count &p' &l')),
            <- (Nat0.Fast.Law.conversion.incrementation (List.count &p &l'))
            in &q.
          ipso &q.
        * match (Bool.Law.dichotomy (&p &a)) with | t | f end.
          --
            leibniz
              -> &f',
              -> &t
              in |- *.
            ipso (Nat0.Law.order.strict.transitivity &less &up).
          --
            leibniz
              -> &f',
              -> &f
              in |- *.
            ipso &less.
  }
  lemma included
    : \forall (l : \List[&K]) (f : &K -> \List[&K \Product &K]) (y : &K),
        y \in l ->
        (Nat0.Fast.convert.into.nat0 (\cardinality (f y))
        <= Nat0.Fast.convert.into.nat0 (\cardinality (l \bind f)))%n0.
  {
    intros l f y.
    match &l with | | a l' by IH end per List.induction.
    - quod est absurdum.
    - intro c.
      let proof bd
        : (List.Cons &a &l') \bind &f = List.concat (&f &a) (&l' \bind &f)
        := Identity.reflexivity _.
      let proof additivity
        : \cardinality (List.concat (&f &a) (&l' \bind &f))
          = ((\cardinality (&f &a)) \add (\cardinality (&l' \bind &f)))
        := List.Law.length.additivity.over.concatenation (&f &a) (&l' \bind &f).
      leibniz
        -> &bd,
        -> &additivity,
        -> (Nat0.Fast.Law.conversion.addition (\cardinality (&f &a)) (\cardinality (&l' \bind &f)))
        in |- *.
      unfold (_ \in _), List.List_container, List.Contains in &c.
      match &c with | same | c' end.
      + leibniz &same in |- *.
        let proof z
          := Nat0.Law.addition.right.order.extensivity
              (Nat0.Fast.convert.into.nat0 (\cardinality (&l' \bind &f)))
              (Nat0.Fast.convert.into.nat0 (\cardinality (&f &a))).
        leibniz
          (Nat0.Law.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (\cardinality (&l' \bind &f)))
            (Nat0.Fast.convert.into.nat0 (\cardinality (&f &a))))
          in &z.
        ipso &z.
      + let proof below := &IH &c'.
        let proof z
          := Nat0.Law.addition.right.order.extensivity
              (Nat0.Fast.convert.into.nat0 (\cardinality (&f &a)))
              (Nat0.Fast.convert.into.nat0 (\cardinality (&l' \bind &f))).
        ipso (Closure.Reflexive.Law.transitivity _ _ _ &below &z).
  }
  lemma kept
    : \forall (v : &K),
        \not (Menge.Ordered.test.member v (Menge.Ordered.insert &x &s)) = true ->
        \not (Menge.Ordered.test.member v &s) = true.
  {
    intros v h.
    match (Bool.Law.dichotomy (Menge.Ordered.test.member &v &s)) with | t | f end.
    - let proof m := modus aequans (Menge.Ordered.Law.insertion.membership &x &v &s), (_ \disj &t).
      leibniz &m in &h.
      ex &h quodlibet.
    - leibniz &f in |- *.
      quod idem est.
  }
  lemma less
    : (measure &g
        ((List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest) \product
          (Menge.Ordered.insert &x &s))
      < measure &g ((List.Cons &x &rest) \product &s))%n0.
  {
    unfold measure, unvisited, \pi_1, \pi_2 in |- *.
    let proof one
      : \cardinality (List.Cons &x &rest) = (\increment (\cardinality &rest))
      := Identity.reflexivity _.
    let proof additivity
      : \cardinality (List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest)
        = ((\cardinality (Menge.Ordered.convert.into.list (successors &x &g)))
          \add (\cardinality &rest))
      := List.Law.length.additivity.over.concatenation
          (Menge.Ordered.convert.into.list (successors &x &g)) &rest.
    leibniz
      -> &one,
      -> (Nat0.Fast.Law.conversion.incrementation (\cardinality &rest)),
      -> &additivity,
      -> (Nat0.Fast.Law.conversion.addition
        (\cardinality (Menge.Ordered.convert.into.list (successors &x &g))) (\cardinality &rest))
      in |- *.
    lemma side : &x \in vertices &g \Disjunction successors &x &g = {}%menge_ordered.
    {
      match &g : Directed with | introduction m end.
      match (Bool.Law.dichotomy (Map.Ordered.test.member &x &m)) with | t | f end.
      - disj (modus aequans (Map.Ordered.Law.keys.list.membership &x &m), &t), _.
      - unfold Map.Ordered.test.member in &f.
        unfold successors in |- *.
        match (Map.Ordered.find &x &m) with | | z end.
        + disj _, (refl _).
        + ex &f quodlibet.
    }
    match &side with | inside | none end.
    - lemma px : \not (Menge.Ordered.test.member &x &s) = true.
      {
        leibniz &e in |- *.
        quod idem est.
      }
      lemma px' : \not (Menge.Ordered.test.member &x (Menge.Ordered.insert &x &s)) = false.
      {
        leibniz
          (modus aequans (Menge.Ordered.Law.insertion.membership &x &x &s), ((refl &x) \disj _))
          in |- *.
        quod idem est.
      }
      let proof fewer
        := &strictly
            (\fun (v : &K) . \not (Menge.Ordered.test.member v &s))
            (\fun (v : &K) . \not (Menge.Ordered.test.member v (Menge.Ordered.insert &x &s)))
            (vertices &g) &x &kept &inside &px &px'.
      let proof within
        : (Nat0.Fast.convert.into.nat0
            (\cardinality
              ((Product.introduction &x)
                \map (Menge.Ordered.convert.into.list (successors &x &g))))
          <= Nat0.Fast.convert.into.nat0 (count.edges &g))%n0
        := &included (vertices &g)
            (\fun (w : &K) .
              (Product.introduction w) \map (Menge.Ordered.convert.into.list (successors w &g)))
            &x &inside.
      leibniz
        (List.Law.mapping.preservation.length (Product.introduction &x)
          (Menge.Ordered.convert.into.list (successors &x &g)))
        in &within.
      let proof small
        : (Nat0.Fast.convert.into.nat0
            (\cardinality (Menge.Ordered.convert.into.list (successors &x &g)))
          < (\increment (\increment (Nat0.Fast.convert.into.nat0 (count.edges &g)))))%n0
        := Closure.Reflexive.Law.left.absorption &within
            (Nat0.Law.order.strict.transitivity
              (Nat0.Law.incrementation.order.extensivity _) (Nat0.Law.incrementation.order.extensivity _)).
      ipso (&strict _ _ _ _ _ &fewer &small).
    - leibniz &none in |- *.
      let proof fewer
        := &monotone
            (\fun (v : &K) . \not (Menge.Ordered.test.member v &s))
            (\fun (v : &K) . \not (Menge.Ordered.test.member v (Menge.Ordered.insert &x &s)))
            (vertices &g) &kept.
      ipso (&weak _ _ _ _ &fewer).
  }
  ipso (Induced.Law.introduction &less).
Qed.

End measure. (* Graph.Directed.Law.measure *)

End Law1. (* Graph.Directed.Law *)
Import Law1.


(* One step of the depth-first search. *)
(* Graph.Directed.explore *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall (g : Directed K),
 *   Induction.Step (Induced (<)%n0 (measure g))
 *     (fun (_ : (\List[K]) \Product (Menge.Ordered K)) . Menge.Ordered K)]
 *)
#[local]
Definition explore
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K) (p : (\List[K]) \Product (Menge.Ordered K))
      (recurse
        : \forall (q : (\List[K]) \Product (Menge.Ordered K)),
            Induced (<)%n0 (measure g) q p -> Menge.Ordered K) .
  match p as p0
    return
      (\forall (q : (\List[K]) \Product (Menge.Ordered K)),
        Induced (<)%n0 (measure g) q p0 -> Menge.Ordered K)
      -> Menge.Ordered K
  with
  | todo \product s =>
      match todo as t0
        return
          (\forall (q : (\List[K]) \Product (Menge.Ordered K)),
            Induced (<)%n0 (measure g) q (t0 \product s) -> Menge.Ordered K)
          -> Menge.Ordered K
      with
      | List.Nil =>
          \fun (_
            : \forall (q : (\List[K]) \Product (Menge.Ordered K)),
                Induced (<)%n0 (measure g) q (List.Nil \product s)
                -> Menge.Ordered K) .
            s
      | List.Cons x rest =>
          \fun (recurse'
            : \forall (q : (\List[K]) \Product (Menge.Ordered K)),
                Induced (<)%n0 (measure g) q ((List.Cons x rest) \product s)
                -> Menge.Ordered K) .
            match Menge.Ordered.test.member x s as b
              return Menge.Ordered.test.member x s = b -> Menge.Ordered K
            with
            | true  =>
                \fun (_ : Menge.Ordered.test.member x s = true) .
                  recurse' (rest \product s) (Law1.measure.skipping g x rest s)
            | false =>
                \fun (e : Menge.Ordered.test.member x s = false) .
                  recurse'
                    ((List.concat (Menge.Ordered.convert.into.list (successors x g)) rest) \product
                      (Menge.Ordered.insert x s))
                    (Law1.measure.visiting g x rest s e)
            end (Identity.reflexivity (Menge.Ordered.test.member x s))
      end
  end recurse.

(* The search from a state to its end: the visited vertices then. *)
(* Graph.Directed.search *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K ->
 *   (\List[K]) \Product (Menge.Ordered K) -> Menge.Ordered K]
 *)
#[local]
Definition search
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K) (p : (\List[K]) \Product (Menge.Ordered K)) .
  @WF.recursion ((\List[K]) \Product (Menge.Ordered K)) (Induced (<)%n0 (measure g))
    (\fun (_ : (\List[K]) \Product (Menge.Ordered K)) . Menge.Ordered K)
    (WF.induced.preservation (<)%n0 (measure g) Nat0_less_than_well_founded)
    (explore g) p.

(* The vertices reached from [u], [u] itself included, found by a depth-first
 * search.
 *)
(* Graph.Directed.reachable *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Menge.Ordered K]
 *)
Definition reachable
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (g : Directed K) .
  search g ((List.Cons u List.Nil) \product {}%menge_ordered).

(* Whether a vertex of [l] has an edge to [v]. *)
(* Graph.Directed.entered *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> K -> \List[K] -> \Bool]
 *)
#[local]
Fixpoint entered {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Directed K) (v : K)
  (l : \List[K]) : \Bool :=
  match l with
  | List.Nil       => false
  | List.Cons u l' =>
      match Menge.Ordered.test.member v (successors u g) with
      | true  => true
      | false => entered g v l'
      end
  end.

(* The first vertex of [c] that no vertex of [l] has an edge to. *)
(* Graph.Directed.source *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \List[K] -> \List[K] -> Option K]
 *)
#[local]
Fixpoint source {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Directed K)
  (l : \List[K]) (c : \List[K]) : Option K :=
  match c with
  | List.Nil       => None
  | List.Cons v c' =>
      match entered g v l with
      | true  => source g l c'
      | false => Some v
      end
  end.

(* The vertices of [l] other than [s]. *)
(* Graph.Directed.others *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> \List[K] -> \List[K]]
 *)
#[local]
Definition others
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (s : K) (l : \List[K]) .
  List.filter (\fun (v : K) . \not (v == s)) l.

(* The empty list where [l] is empty, [None] otherwise. *)
(* Graph.Directed.finish *)
(* [\forall {K : \Universe}, \List[K] -> Option (\List[K])] *)
#[local]
Definition finish := \fun {K : \Universe} (l : \List[K]) .
  match l with
  | List.Nil      => Some (@List.Nil K)
  | List.Cons _ _ => None
  end.

(* The vertices of [l], each before its successors, taken one at a time as a
 * source of those left, at most [fuel] of them; [None] where no vertex left is a
 * source, or where [fuel] runs out.
 *)
(* Graph.Directed.arrange *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Nat0 -> \List[K] -> Option (\List[K])]
 *)
#[local]
Definition arrange
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (fuel : \Nat0)
      (l : \List[K]) .
  match fuel with
  | Nat0.Zero       => finish l
  | Nat0.Positive p =>
      (fix go (fuel : \Nat) (l : \List[K]) {struct fuel} : Option (\List[K]) :=
        match l with
        | List.Nil      => Some List.Nil
        | List.Cons _ _ =>
            match source g l l with
            | None   => None
            | Some s =>
                match
                  match fuel with
                  | Nat.One             => finish (others s l)
                  | Nat.Successor fuel' => go fuel' (others s l)
                  end
                with
                | None       => None
                | Some order => Some (List.Cons s order)
                end
            end
        end) p l
  end.

(* [l] has at most [fuel] elements. *)
(* Graph.Directed.Bounded *)
(* [\forall {K : \Universe}, \List[K] -> \Nat0 -> \Prop] *)
#[local]
Fixpoint Bounded {K : \Universe} (l : \List[K]) (fuel : \Nat0) : \Prop :=
  match l with
  | List.Nil       => \Verum
  | List.Cons _ l' =>
      match fuel with
      | Nat0.Zero       => \Falsum
      | Nat0.Positive p =>
          Bounded
            l'
            match p with
            | Nat.One             => Nat0.Zero
            | Nat.Successor fuel' => Nat0.Positive fuel'
            end
      end
  end.

Module sort. (* Graph.Directed.sort *)

(* The vertices, each before its successors, [None] exactly where [g] has a
 * cycle; found by taking, again and again, a vertex that no vertex left has an
 * edge to.
 *)
(* Graph.Directed.sort.topological *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> Option (\List[K])]
 *)
Definition topological
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  arrange g (Nat0.Fast.convert.into.nat0 (\cardinality g)) (vertices g).

End sort. (* Graph.Directed.sort *)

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

(* Whether [v] is reached from [u], found by a depth-first search. *)
(* Graph.Directed.test.reachable *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Directed K -> \Bool]
 *)
Definition reachable
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (v : K) (g : Directed K) .
  Menge.Ordered.test.member v (Graph.Directed.reachable u g).

(* Whether [g] has no cycle, found by its topological sort. *)
(* Graph.Directed.test.acyclic *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Bool]
 *)
Definition acyclic
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  Option.test.some (sort.topological g).

End test. (* Graph.Directed.test *)

(* Each walk [p] of [frontier], read backward, extended by each successor of the
 * vertex it ends at.
 *)
(* Graph.Directed.candidates *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \List[\List[K]] -> \List[\List[K]]]
 *)
#[local]
Definition candidates
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (frontier : \List[\List[K]]) .
  frontier
    \bind (\fun (p : \List[K]) .
      match p with
      | List.Nil      => List.Nil
      | List.Cons x _ =>
          (\fun (y : K) . List.Cons y p)
            \map (Menge.Ordered.convert.into.list (successors x g))
      end).

(* The walks of [c], read backward, that end at a vertex not yet in [table], put
 * into [table] and onto [next]; the first walk to reach a vertex is kept.
 *)
(* Graph.Directed.admit *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \List[\List[K]] -> \List[\List[K]] ->
 *   Map.Avl K (\List[K]) -> (\List[\List[K]]) \Product (Map.Avl K (\List[K]))]
 *)
#[local]
Fixpoint admit {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Directed K) (c : \List[\List[K]]) (next : \List[\List[K]])
  (table : Map.Avl K (\List[K]))
  : (\List[\List[K]]) \Product (Map.Avl K (\List[K])) :=
  match c with
  | List.Nil       => (next \product table)
  | List.Cons q c' =>
      match q with
      | List.Nil      => admit g c' next table
      | List.Cons y _ =>
          match test.member y g with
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
(* Graph.Directed.layers *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Nat0 -> \List[\List[K]] ->
 *   Map.Avl K (\List[K]) -> Map.Avl K (\List[K])]
 *)
#[local]
Definition layers
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Directed K) (fuel : \Nat0) (frontier : \List[\List[K]])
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
(* Graph.Directed.reached *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Map.Avl K (\List[K])]
 *)
#[local]
Definition reached
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (g : Directed K) .
  match test.member u g with
  | false => \empty
  | true  =>
      layers g (Nat0.Fast.convert.into.nat0 (\cardinality g))
        (List.Cons (List.Cons u List.Nil) List.Nil)
        (Map.Avl.insert (u \product (List.Cons u List.Nil)) \empty)
  end.

(* The number of edges of a walk with the vertices of [p]. *)
(* Graph.Directed.stretch *)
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
(* Graph.Directed.distances *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Map.Avl K \Nat0.Fast]
 *)
Definition distances
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (g : Directed K) .
  Map.Avl.map stretch (reached u g).

(* Whether [a] has no more elements than [b]. *)
(* Graph.Directed.fits *)
(* [\forall {K : \Universe}, \List[K] -> \List[K] -> \Bool] *)
#[local]
Fixpoint fits {K : \Universe} (a : \List[K]) (b : \List[K]) : \Bool :=
  match a with
  | List.Nil       => true
  | List.Cons _ a' =>
      match b with
      | List.Nil       => false
      | List.Cons _ b' => fits a' b'
      end
  end.

(* The longest walk of [done], read backward, that ends at a vertex with an edge
 * to [v]; [best] where no such walk is longer.
 *)
(* Graph.Directed.feeder *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> K -> \List[\List[K]] -> \List[K] -> \List[K]]
 *)
#[local]
Fixpoint feeder {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Directed K) (v : K)
  (done : \List[\List[K]]) (best : \List[K]) : \List[K] :=
  match done with
  | List.Nil          => best
  | List.Cons q done' =>
      match q with
      | List.Nil      => feeder g v done' best
      | List.Cons x _ =>
          match Menge.Ordered.test.member v (successors x g) with
          | false => feeder g v done' best
          | true  =>
              match fits q best with
              | true  => feeder g v done' best
              | false => feeder g v done' q
              end
          end
      end
  end.

(* For each vertex of [order] in turn, the longest walk ending at it, read
 * backward, put before [done].
 *)
(* Graph.Directed.chain *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \List[K] -> \List[\List[K]] -> \List[\List[K]]]
 *)
#[local]
Fixpoint chain {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Directed K)
  (order : \List[K]) (done : \List[\List[K]]) : \List[\List[K]] :=
  match order with
  | List.Nil          => done
  | List.Cons v order' =>
      chain g order' (List.Cons (List.Cons v (feeder g v done List.Nil)) done)
  end.

(* The longest list of [done]; [best] where no list of [done] is longer. *)
(* Graph.Directed.tallest *)
(* [\forall {K : \Universe}, \List[\List[K]] -> \List[K] -> \List[K]] *)
#[local]
Fixpoint tallest {K : \Universe} (done : \List[\List[K]]) (best : \List[K]) : \List[K] :=
  match done with
  | List.Nil          => best
  | List.Cons q done' =>
      match fits q best with
      | true  => tallest done' best
      | false => tallest done' q
      end
  end.

Module path. (* Graph.Directed.path *)

(* A walk from [u] to [v] with the fewest edges, [None] where no walk exists;
 * found by the breadth-first search of [distances].
 *)
(* Graph.Directed.path.shortest *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Directed K -> Option (\List[K])]
 *)
Definition shortest
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (v : K) (g : Directed K) .
  List.reverse \map (Map.Avl.find v (reached u g)).

(* A walk with the most edges, the critical path of [g], [None] exactly where
 * [g] has a cycle; found by taking the vertices in topological order, each with
 * the longest walk to it.
 *)
(* Graph.Directed.path.longest *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> Option (\List[K])]
 *)
Definition longest
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  match sort.topological g with
  | None       => None
  | Some order => Some (List.reverse (tallest (chain g order List.Nil) List.Nil))
  end.

End path. (* Graph.Directed.path *)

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
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
  \forall (v : K), \neg Closure.Transitive (\fun (x : K) (y : K) . Edge x y g) v v.

(* [l] holds every vertex of [g] once, each before its successors. *)
(* Graph.Directed.Topological *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[K] -> Directed K -> \Prop]
 *)
Definition Topological
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (l : \List[K])
      (g : Directed K) .
  (\forall (v : K), v \in l \Biconditional Contains v g)
  \Conjunction (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
                  l = (l1 ++ v :: l2)%list ->
                  \neg (v \in l2)
                  \Conjunction (\forall (u : K), u \in (v :: l2)%list -> \neg Edge u v g)).

(* Every vertex of [l] is a vertex of [g], with an edge to the next one. *)
(* Graph.Directed.Walk *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[K] -> Directed K -> \Prop]
 *)
Fixpoint Walk {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (l : \List[K]) (g : Directed K)
  : \Prop :=
  match l with
  | List.Nil       => \Verum
  | List.Cons x l' =>
      Contains x g
      \Conjunction (match l' with
                    | List.Nil      => \Verum
                    | List.Cons y _ => Edge x y g
                    end)
      \Conjunction Walk l' g
  end.

(* [r], read backward, is a walk of [g]. *)
(* Graph.Directed.Back *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[K] -> Directed K -> \Prop]
 *)
#[local]
Fixpoint Back {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (r : \List[K])
  (g : Directed K) : \Prop :=
  match r with
  | List.Nil       => \Verum
  | List.Cons v r' =>
      Contains v g
      \Conjunction (match r' with
                    | List.Nil      => \Verum
                    | List.Cons w _ => Edge w v g
                    end)
      \Conjunction Back r' g
  end.

(* The last element of [r]. *)
(* Graph.Directed.bottom *)
(* [\forall {K : \Universe}, \List[K] -> Option K] *)
#[local]
Fixpoint bottom {K : \Universe} (r : \List[K]) : Option K :=
  match r with
  | List.Nil       => None
  | List.Cons v r' =>
      match r' with
      | List.Nil      => Some v
      | List.Cons _ _ => bottom r'
      end
  end.

(* Every entry of [T] is a walk from [u] to its key, read backward. *)
(* Graph.Directed.Sound *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Sound
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Directed K)
      (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]),
    Map.Avl.find v T = Some p -> List.head p = Some v \Conjunction Back p g \Conjunction bottom p = Some u.

(* No walk from [u] to a key of [T] is shorter than the entry of the key. *)
(* Graph.Directed.Least *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Least
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Directed K)
      (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]),
    Map.Avl.find v T = Some p ->
    \forall (r : \List[K]),
      Back r g -> List.head r = Some v -> bottom r = Some u ->
      \forall (n : \Nat0), Bounded r n -> Bounded p n.

(* Every walk of [F] is the entry of the vertex it ends at, with at most [k]
 * vertices.
 *)
(* Graph.Directed.Front *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[\List[K]] -> Map.Avl K (\List[K]) -> \Nat0 -> \Prop]
 *)
#[local]
Definition Front
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (k : \Nat0) .
  \forall (q : \List[K]),
    q \in F ->
    (\forsome (v : K), List.head q = Some v \Conjunction Map.Avl.find v T = Some q) \Conjunction Bounded q k.

(* Every vertex with a walk to it from [u] of at most [k] vertices is a key of
 * [T].
 *)
(* Graph.Directed.Near *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Directed K -> Map.Avl K (\List[K]) -> \Nat0 -> \Prop]
 *)
#[local]
Definition Near
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Directed K)
      (T : Map.Avl K (\List[K])) (k : \Nat0) .
  \forall (r : \List[K]) (v : K),
    Back r g -> List.head r = Some v -> bottom r = Some u -> Bounded r k ->
    Map.Avl.test.member v T = true.

(* A vertex that a key of [T] has an edge to is a key too, or the key ends a
 * walk of [F].
 *)
(* Graph.Directed.Open *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \List[\List[K]] -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Open
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (F : \List[\List[K]]) (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]) (y : K),
    Map.Avl.find v T = Some p -> Edge v y g -> Contains y g ->
    Map.Avl.test.member y T = true
    \Disjunction \forsome (q : \List[K]), q \in F \Conjunction List.head q = Some v.

(* A vertex that a key of [T] has an edge to is a key too. *)
(* Graph.Directed.Closed *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> Map.Avl K (\List[K]) -> \Prop]
 *)
#[local]
Definition Closed
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (T : Map.Avl K (\List[K])) .
  \forall (v : K) (p : \List[K]) (y : K),
    Map.Avl.find v T = Some p -> Edge v y g -> Contains y g ->
    Map.Avl.test.member y T = true.

(* The vertices of [g] that are no keys of [T]. *)
(* Graph.Directed.unreached *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> Map.Avl K (\List[K]) -> \List[K]]
 *)
#[local]
Definition unreached
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (T : Map.Avl K (\List[K])) .
  List.filter (\fun (v : K) . \not (Map.Avl.test.member v T)) (vertices g).

(* Every successor is a vertex: the operations keep it, but a map written by
 * hand need not have it.
 *)
(* Graph.Directed.Valid *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Directed K -> \Prop]
 *)
Definition Valid
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K) .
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

Module Law2. (* Graph.Directed.Law *)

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

Module emptiness. (* Graph.Directed.Law.emptiness *)

(* Graph.Directed.Law.emptiness.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (v : K),
      test.member v \empty = false.
Proof.
  intros K E R O v.
  unfold test.member, Map.Ordered.test.member, (\empty), Graph_Directed_emptiable, empty in |- *.
  leibniz (Map.Ordered.Law.emptiness (V := Menge.Ordered &K) &v) in |- *.
  quod idem est.
Qed.

(* Graph.Directed.Law.emptiness.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K),
      test.edge u v \empty = false.
Proof.
  intros K E R O u v.
  unfold test.edge, successors, (\empty), Graph_Directed_emptiable, empty in |- *.
  leibniz (Map.Ordered.Law.emptiness (V := Menge.Ordered &K) &u) in |- *.
  unfold Option.unwrap.or in |- *.
  ipso (Menge.Ordered.Law.emptiness &v).
Qed.

(* Graph.Directed.Law.emptiness.validity *)
Theorem validity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}, Valid ((\empty : T K)).
Proof.
  intros K E R O u v h.
  unfold Edge in &h.
  leibniz (emptiness.adjacency &u &v) in &h.
  ex &h quodlibet.
Qed.

End emptiness. (* Graph.Directed.Law.emptiness *)

Module insertion. (* Graph.Directed.Law.insertion *)

Module vertex. (* Graph.Directed.Law.insertion.vertex *)

(* Graph.Directed.Law.insertion.vertex.membership *)
Theorem membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (v : K) (x : K) (g : Directed K),
      test.member x (insert.vertex v g) = true \Biconditional x = v \Disjunction test.member x g = true.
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
      test.member x (insert.edge u v g) = true \Biconditional x = u \Disjunction x = v \Disjunction test.member x g = true.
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
      test.edge x y (insert.edge u v g) = true \Biconditional (x = u \Conjunction y = v) \Disjunction test.edge x y g = true.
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
    let proof m := Menge.Ordered.Law.insertion.membership &v &y (successors &u (insert.vertex &v &g)).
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
      test.member x (remove.vertex v g) = true \Biconditional test.member x g = true \Conjunction (\neg (x = v)).
Proof.
  intros K E R O v x g.
  match &g : Directed with | introduction m end.
  unfold test.member, remove.vertex in |- *.
  leibniz (Map.Ordered.Law.mapping.membership (Menge.Ordered.remove &v) &x (Map.Ordered.remove &v &m))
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
  leibniz (Map.Ordered.Law.mapping.search (Menge.Ordered.remove &v) &x (Map.Ordered.remove &v &m)) in |- *.
  match (Bool.Law.dichotomy (&x == &v)) with | e | n end.
  - let proof same := modus aequans (Setoid.Decidable.reflection &x &v), &e.
    leibniz &same in |- *.
    leibniz (Map.Ordered.Law.removal.absence &v &m) in |- *.
    unfold (_ \map _), Option_functor, Option.map, Option.unwrap.or in |- *.
    leibniz (Menge.Ordered.Law.emptiness &y) in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      match &h with | _ rest end.
      match &rest with | xv _ end.
      ex (&xv (refl &v)) quodlibet.
  - let proof different := modus aequans (Setoid.Decidable.Law.equality.refutation &x &v), &n.
    leibniz (Map.Ordered.Law.removal.independence &x &v &m &different) in |- *.
    match (Map.Ordered.find &x &m) with | | s end.
    + unfold (_ \map _), Option_functor, Option.map, Option.unwrap.or in |- *.
      leibniz (Menge.Ordered.Law.emptiness &y) in |- *.
      divide et impera.
      * quod est absurdum.
      * intro h.
        match &h with | f _ end.
        ex &f quodlibet.
    + unfold (_ \map _), Option_functor, Option.map, Option.unwrap.or in |- *.
      let proof r := Menge.Ordered.Law.removal.membership &v &y &s.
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
      leibniz (Map.Ordered.Law.insertion.independence &x &u (Menge.Ordered.remove &v &s) &m &different)
        in |- *.
      quod idem est.
Qed.

(* Graph.Directed.Law.removal.edge.adjacency *)
Theorem adjacency
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (x : K) (y : K) (g : Directed K),
      test.edge x y (remove.edge u v g) = true \Biconditional test.edge x y g = true \Conjunction (\neg (x = u \Conjunction y = v)).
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
      * unfold (\neg _) in |- *.
        intro both.
        match &both with | xu _ end.
        leibniz &xu in &h.
        unfold successors in &h.
        leibniz &f in &h.
        unfold Option.unwrap.or in &h.
        leibniz (Menge.Ordered.Law.emptiness &y) in &h.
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
      lemma at' : successors &u (Graph.Directed.introduction &m) = &s.
      {
        unfold successors in |- *.
        leibniz &f in |- *.
        quod idem est.
      }
      leibniz &at' in |- *.
      let proof r := Menge.Ordered.Law.removal.membership &v &y &s.
      divide et impera.
      * intro h.
        modus aequans &r, &h |- p.
        match &p with | found yv end.
        divide et impera.
        -- ipso &found.
        --
          unfold (\neg _) in |- *.
          intro both.
          match &both with | _ ye end.
          ex (&yv &ye) quodlibet.
      * intro h.
        match &h with | found other end.
        lemma yv : \neg (&y = &v).
        {
          unfold (\neg _) in |- *.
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
          unfold (\neg _) in |- *.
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
          (Product.introduction w) \map (Menge.Ordered.convert.into.list (successors w &g)))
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
        leibniz (Menge.Ordered.Law.emptiness &v) in &h.
        ex &h quodlibet.
      - quod idem est.
    }
    let proof listed := modus aequans (vertices.membership &u &g), &vertex.
    let proof inside
      := modus aequans (Menge.Ordered.Law.conversion.membership &v (successors &u &g)), &h.
    let proof mapped
      := List.Law.mapping.preservation.membership (Product.introduction &u) &v
          (Menge.Ordered.convert.into.list (successors &u &g)) &inside.
    ipso (modus aequans &b, (Exists.introduction &u (&listed \conj &mapped))).
  - intro h.
    modus aequans &b, &h |- w.
    match &w with | w' c end.
    match &c with | _ m end.
    modus aequans
      (List.Law.mapping.membership.specification (Product.introduction &w') (&u \product &v)
        (Menge.Ordered.convert.into.list (successors &w' &g))), &m |- z.
    match &z with | z' d end.
    match &d with | inside e end.
    match (Product.Law.introduction.injectivity &e) with | uw vz end.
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
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K),
      \cardinality g = \cardinality (vertices g).
Proof.
  intros K E R O g.
  match &g : Directed with | introduction m end.
  unfold (\cardinality _), Graph_Directed_sized in |- *.
  unfold count.vertices, vertices in |- *.
  ipso (symm (Map.Ordered.Law.keys.list.length &m)).
Qed.

(* Graph.Directed.Law.counting.vertices.emptiness *)
Theorem emptiness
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
        unfold (\neg _) in |- *.
        intro e.
        match &n with | | p end; ex &e quodlibet.
      }
      ex (&positive _ &h) quodlibet.
    + intro h.
      lemma first : &b \in (&b :: &l)%list.
      {
        unfold (_ \in _), List.List_container, List.Contains in |- *.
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
      test.edge x y (convert.from.list l) = true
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
    unfold (_ \in _), List.List_container in |- *.
    match &l' with | | p l'' by IH end per List.induction.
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
      unfold List.fold.left, List.Contains in |- *.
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
        * match &front with | e | later end.
          --
            match (Product.Law.introduction.injectivity &e) with | xa yc end.
            ipso
              (modus aequans &step,
                (_ \disj (modus aequans &added, ((&xa \conj &yc) \disj _)))).
          -- ipso (modus aequans &step, (&later \disj _)).
        * ipso (modus aequans &step, (_ \disj (modus aequans &added, (_ \disj &old)))).
  }
  unfold convert.from.list in |- *.
  let proof f := &folded &l \empty.
  leibniz (emptiness.adjacency &x &y) in &f.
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
      Valid (convert.from.list l).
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
    match &l' with | | p l'' by IH end per List.induction.
    - ut supra.
    - intros g0 valid.
      unfold List.fold.left in |- *.
      ipso
        (&IH (insert.edge (\pi_1 &p) (\pi_2 &p) &g0)
          (insertion.edge.validity (\pi_1 &p) (\pi_2 &p) &g0 &valid)).
  }
  unfold convert.from.list in |- *.
  ipso (&folded &l \empty (emptiness.validity)).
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

Module searching. (* Graph.Directed.Law.searching *)

(* Graph.Directed.Law.searching.extensionality *)
#[local]
Lemma extensionality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K),
      Induction.Step.Extensional (explore g).
Proof.
  intros K E R O g p f1 f2 h.
  match &p with | introduction todo s end.
  match &todo with | | x rest end.
  - quod idem est.
  - unfold explore in |- *.
    lemma both
      : \forall (b : \Bool) (q : Menge.Ordered.test.member &x &s = b),
          match b as b' return Menge.Ordered.test.member &x &s = b' -> Menge.Ordered &K with
          | true  =>
              \fun (_ : Menge.Ordered.test.member &x &s = true) .
                &f1 (&rest \product &s) (Law1.measure.skipping &g &x &rest &s)
          | false =>
              \fun (e : Menge.Ordered.test.member &x &s = false) .
                &f1
                  ((List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest) \product
                    (Menge.Ordered.insert &x &s))
                  (Law1.measure.visiting &g &x &rest &s e)
          end q
          = match b as b' return Menge.Ordered.test.member &x &s = b' -> Menge.Ordered &K with
            | true  =>
                \fun (_ : Menge.Ordered.test.member &x &s = true) .
                  &f2 (&rest \product &s) (Law1.measure.skipping &g &x &rest &s)
            | false =>
                \fun (e : Menge.Ordered.test.member &x &s = false) .
                  &f2
                    ((List.concat (Menge.Ordered.convert.into.list
                      (successors &x &g)) &rest) \product (Menge.Ordered.insert &x &s))
                    (Law1.measure.visiting &g &x &rest &s e)
            end q.
    {
      intros b q.
      match &b with | | end.
      - ipso (&h _ _).
      - ipso (&h _ _).
    }
    ipso (&both _ (Identity.reflexivity _)).
Qed.

(* Graph.Directed.Law.searching.unfolding *)
#[local]
Lemma unfolding
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (p : (\List[K]) \Product (Menge.Ordered K)),
      search g p
      = explore g p
          (\fun (q : (\List[K]) \Product (Menge.Ordered K))
              (_ : Induced (<)%n0 (measure g) q p) .
            search g q).
Proof.
  intros K E R O g p.
  ipso
    (WF.Law.recursion.unfolding
      (W := WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      (searching.extensionality &g) &p).
Qed.

(* Graph.Directed.Law.searching.ending *)
#[local]
Lemma ending
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (s : Menge.Ordered K),
      search g (List.Nil \product s) = s.
Proof.
  intros K E R O g s.
  leibniz (searching.unfolding &g (List.Nil \product &s)) in |- *.
  quod idem est.
Qed.

(* Graph.Directed.Law.searching.skipping *)
#[local]
Lemma skipping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (x : K) (rest : \List[K])
      (s : Menge.Ordered K),
      Menge.Ordered.test.member x s = true ->
      search g ((List.Cons x rest) \product s) = search g (rest \product s).
Proof.
  intros K E R O g x rest s t.
  leibniz (searching.unfolding &g ((List.Cons &x &rest) \product &s)) in |- *.
  unfold explore in |- *.
  lemma convoy
    : \forall (b : \Bool) (q : Menge.Ordered.test.member &x &s = b),
        b = true ->
        match b as b' return Menge.Ordered.test.member &x &s = b' -> Menge.Ordered &K with
        | true  => \fun (_ : Menge.Ordered.test.member &x &s = true) .
            search &g (&rest \product &s)
        | false => \fun (_ : Menge.Ordered.test.member &x &s = false) .
            search &g
              ((List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest) \product
                (Menge.Ordered.insert &x &s))
        end q
        = search &g (&rest \product &s).
  {
    intros b q bt.
    match &b with | | end.
    - quod idem est.
    - ex &bt quodlibet.
  }
  ipso (&convoy _ (Identity.reflexivity _) &t).
Qed.

(* Graph.Directed.Law.searching.visiting *)
#[local]
Lemma visiting
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (x : K) (rest : \List[K])
      (s : Menge.Ordered K),
      Menge.Ordered.test.member x s = false ->
      search g ((List.Cons x rest) \product s)
      = search g
          ((List.concat (Menge.Ordered.convert.into.list (successors x g)) rest) \product
            (Menge.Ordered.insert x s)).
Proof.
  intros K E R O g x rest s f.
  leibniz (searching.unfolding &g ((List.Cons &x &rest) \product &s)) in |- *.
  unfold explore in |- *.
  lemma convoy
    : \forall (b : \Bool) (q : Menge.Ordered.test.member &x &s = b),
        b = false ->
        match b as b' return Menge.Ordered.test.member &x &s = b' -> Menge.Ordered &K with
        | true  => \fun (_ : Menge.Ordered.test.member &x &s = true) .
            search &g (&rest \product &s)
        | false => \fun (_ : Menge.Ordered.test.member &x &s = false) .
            search &g
              ((List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest) \product
                (Menge.Ordered.insert &x &s))
        end q
        = search &g
            ((List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest) \product
              (Menge.Ordered.insert &x &s)).
  {
    intros b q bf.
    match &b with | | end.
    - ex &bf quodlibet.
    - quod idem est.
  }
  ipso (&convoy _ (Identity.reflexivity _) &f).
Qed.

(* A vertex reached from a reached one by an edge is reached. *)
(* Graph.Directed.Law.searching.extension *)
#[local]
Lemma extension
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (u : K) (x : K)
      (w : K),
      Reachable u x g -> Edge x w g -> Reachable u w g.
Proof.
  intros K E R O g u x w r e.
  unfold Reachable in &r |- *.
  match &r with | same | path end.
  - leibniz &same in |- *.
    ipso (_ \disj (Closure.Transitive.step _ &x &w &e)).
  - ipso
      (_ \disj
        (Closure.Transitive.Law.transitivity &u &x &w &path (Closure.Transitive.step _ &x &w &e))).
Qed.

(* Everything the search visits is reached from [u], when what it starts
 * from is.
 *)
(* Graph.Directed.Law.searching.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (u : K)
      (p : (\List[K]) \Product (Menge.Ordered K)),
      (\forall (v : K), Menge.Ordered.test.member v (\pi_2 p) = true -> Reachable u v g) ->
      (\forall (v : K), v \in \pi_1 p -> Reachable u v g) ->
      \forall (v : K), Menge.Ordered.test.member v (search g p) = true -> Reachable u v g.
Proof.
  intros K E R O g u p.
  lemma step
    : \forall (q : (\List[&K]) \Product (Menge.Ordered &K)),
        (\forall (q' : (\List[&K]) \Product (Menge.Ordered &K)),
          Induced (<)%n0 (measure &g) q' q ->
          (\forall (v : &K),
            Menge.Ordered.test.member v (\pi_2 q') = true -> Reachable &u v &g) ->
          (\forall (v : &K), v \in \pi_1 q' -> Reachable &u v &g) ->
          \forall (v : &K), Menge.Ordered.test.member v (search &g q') = true -> Reachable &u v &g) ->
        (\forall (v : &K),
          Menge.Ordered.test.member v (\pi_2 q) = true -> Reachable &u v &g) ->
        (\forall (v : &K), v \in \pi_1 q -> Reachable &u v &g) ->
        \forall (v : &K), Menge.Ordered.test.member v (search &g q) = true -> Reachable &u v &g.
  {
    intros q IH visited listed v m.
    match &q with | introduction todo s end.
    match &todo with | | x rest end.
    - leibniz (searching.ending &g &s) in &m.
      ipso (&visited &v &m).
    - lemma later : \forall (w : &K), w \in &rest -> Reachable &u w &g.
      {
        intros w c.
        ipso (&listed &w (_ \disj &c)).
      }
      match (Bool.Law.dichotomy (Menge.Ordered.test.member &x &s)) with | t | e end.
      + leibniz (searching.skipping &g &x &rest &s &t) in &m.
        ipso (&IH _ (Law1.measure.skipping &g &x &rest &s) &visited &later &v &m).
      + leibniz (searching.visiting &g &x &rest &s &e) in &m.
        lemma visited'
          : \forall (w : &K),
              Menge.Ordered.test.member w (Menge.Ordered.insert &x &s) = true -> Reachable &u w &g.
        {
          intros w z.
          modus aequans (Menge.Ordered.Law.insertion.membership &x &w &s), &z |- d.
          match &d with | same | old end.
          - leibniz &same in |- *.
            ipso (&listed &x ((refl &x) \disj _)).
          - ipso (&visited &w &old).
        }
        lemma listed'
          : \forall (w : &K),
              w \in List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest
              -> Reachable &u w &g.
        {
          intros w c.
          modus aequans
            (List.Law.membership.distributivity.over.concatenation &w
              (Menge.Ordered.convert.into.list (successors &x &g)) &rest), &c |- d.
          match &d with | next | old end.
          - let proof edge
              : Edge &x &w &g
              := modus aequans
                  (Menge.Ordered.Law.conversion.membership &w (successors &x &g)), &next.
            ipso (searching.extension &g &u &x &w (&listed &x ((refl &x) \disj _)) &edge).
          - ipso (&later &w &old).
        }
        ipso (&IH _ (Law1.measure.visiting &g &x &rest &s &e) &visited' &listed' &v &m).
  }
  ipso
    (@WF.recursion ((\List[&K]) \Product (Menge.Ordered &K)) (Induced (<)%n0 (measure &g))
      (\fun (q : (\List[&K]) \Product (Menge.Ordered &K)) .
        (\forall (v : &K),
          Menge.Ordered.test.member v (\pi_2 q) = true -> Reachable &u v &g) ->
        (\forall (v : &K), v \in \pi_1 q -> Reachable &u v &g) ->
        \forall (v : &K), Menge.Ordered.test.member v (search &g q) = true -> Reachable &u v &g)
      (WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      &step &p).
Qed.

(* The search keeps what it starts from and ends with a set closed under the
 * edges, when every visited vertex has its successors visited or still to
 * visit.
 *)
(* Graph.Directed.Law.searching.completeness *)
#[local]
Lemma completeness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K)
      (p : (\List[K]) \Product (Menge.Ordered K)),
      (\forall (w : K) (y : K),
        Menge.Ordered.test.member w (\pi_2 p) = true -> Edge w y g ->
        Menge.Ordered.test.member y (\pi_2 p) = true
        \Disjunction y \in \pi_1 p) ->
      (\forall (v : K),
        Menge.Ordered.test.member v (\pi_2 p) = true ->
        Menge.Ordered.test.member v (search g p) = true)
      \Conjunction (\forall (v : K),
                      v \in \pi_1 p -> Menge.Ordered.test.member v (search g p) = true)
      \Conjunction (\forall (w : K) (y : K),
                      Menge.Ordered.test.member w (search g p) = true -> Edge w y g ->
                      Menge.Ordered.test.member y (search g p) = true).
Proof.
  intros K E R O g p.
  lemma step
    : \forall (q : (\List[&K]) \Product (Menge.Ordered &K)),
        (\forall (q' : (\List[&K]) \Product (Menge.Ordered &K)),
          Induced (<)%n0 (measure &g) q' q ->
          (\forall (w : &K) (y : &K),
            Menge.Ordered.test.member w (\pi_2 q') = true -> Edge w y &g ->
            Menge.Ordered.test.member y (\pi_2 q') = true
            \Disjunction y \in \pi_1 q') ->
          (\forall (v : &K),
            Menge.Ordered.test.member v (\pi_2 q') = true ->
            Menge.Ordered.test.member v (search &g q') = true)
          \Conjunction (\forall (v : &K),
                          v \in \pi_1 q'
                          -> Menge.Ordered.test.member v (search &g q') = true)
          \Conjunction (\forall (w : &K) (y : &K),
                          Menge.Ordered.test.member w (search &g q') = true -> Edge w y &g ->
                          Menge.Ordered.test.member y (search &g q') = true)) ->
        (\forall (w : &K) (y : &K),
          Menge.Ordered.test.member w (\pi_2 q) = true -> Edge w y &g ->
          Menge.Ordered.test.member y (\pi_2 q) = true
          \Disjunction y \in \pi_1 q) ->
        (\forall (v : &K),
          Menge.Ordered.test.member v (\pi_2 q) = true ->
          Menge.Ordered.test.member v (search &g q) = true)
        \Conjunction (\forall (v : &K),
                        v \in \pi_1 q
                        -> Menge.Ordered.test.member v (search &g q) = true)
        \Conjunction (\forall (w : &K) (y : &K),
                        Menge.Ordered.test.member w (search &g q) = true -> Edge w y &g ->
                        Menge.Ordered.test.member y (search &g q) = true).
  {
    intros q IH closed.
    match &q with | introduction todo s end.
    unfold \pi_1, \pi_2 in &closed |- *.
    match &todo with | | x rest end.
    - leibniz (searching.ending &g &s) in |- *.
      divide et impera.
      + ut supra.
      + divide et impera.
        * quod est absurdum.
        * intros w y z e.
          let proof d := &closed &w &y &z &e.
          match &d with | inside | c end.
          -- ipso &inside.
          -- ex &c quodlibet.
    - match (Bool.Law.dichotomy (Menge.Ordered.test.member &x &s)) with | e | n end.
      + leibniz (searching.skipping &g &x &rest &s &e) in |- *.
        lemma closed'
          : \forall (w : &K) (y : &K),
              Menge.Ordered.test.member w &s = true -> Edge w y &g ->
              Menge.Ordered.test.member y &s = true \Disjunction y \in &rest.
        {
          intros w y z f.
          let proof d := &closed &w &y &z &f.
          match &d with | inside | c end.
          - disj &inside, _.
          - unfold (_ \in _), List.List_container, List.Contains in &c.
            match &c with | same | later end.
            + leibniz &same in |- *.
              disj &e, _.
            + disj _, &later.
        }
        let proof all := &IH _ (Law1.measure.skipping &g &x &rest &s) &closed'.
        match &all with | kept rest' end.
        match &rest' with | listed closure end.
        divide et impera.
        * ipso &kept.
        * divide et impera.
          --
            intros v c.
            unfold (_ \in _), List.List_container, List.Contains in &c.
            match &c with | same | later end.
            ++
              leibniz &same in |- *.
              ipso (&kept &x &e).
            ++ ipso (&listed &v &later).
          -- ipso &closure.
      + leibniz (searching.visiting &g &x &rest &s &n) in |- *.
        lemma inserted
          : \forall (w : &K), Menge.Ordered.test.member w (Menge.Ordered.insert &x &s) = true
              \Biconditional w = &x \Disjunction Menge.Ordered.test.member w &s = true.
        {
          intro w.
          ipso (Menge.Ordered.Law.insertion.membership &x &w &s).
        }
        lemma joined
          : \forall (w : &K),
              w \in List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest
              \Biconditional w \in Menge.Ordered.convert.into.list (successors &x &g)
                  \Disjunction w \in &rest.
        {
          intro w.
          ipso
            (List.Law.membership.distributivity.over.concatenation &w
              (Menge.Ordered.convert.into.list (successors &x &g)) &rest).
        }
        lemma closed'
          : \forall (w : &K) (y : &K),
              Menge.Ordered.test.member w (Menge.Ordered.insert &x &s) = true -> Edge w y &g ->
              Menge.Ordered.test.member y (Menge.Ordered.insert &x &s) = true
              \Disjunction y \in List.concat (Menge.Ordered.convert.into.list (successors &x &g)) &rest.
        {
          intros w y z f.
          modus aequans (&inserted &w), &z |- d.
          match &d with | same | old end.
          - leibniz &same in &f.
            let proof next
              := modus aequans (Menge.Ordered.Law.conversion.membership &y (successors &x &g)), &f.
            ipso (_ \disj (modus aequans (&joined &y), (&next \disj _))).
          - let proof d' := &closed &w &y &old &f.
            match &d' with | inside | c end.
            + ipso ((modus aequans (&inserted &y), (_ \disj &inside)) \disj _).
            + unfold (_ \in _), List.List_container, List.Contains in &c.
              match &c with | same | later end.
              * ipso ((modus aequans (&inserted &y), (&same \disj _)) \disj _).
              * ipso (_ \disj (modus aequans (&joined &y), (_ \disj &later))).
        }
        let proof all := &IH _ (Law1.measure.visiting &g &x &rest &s &n) &closed'.
        match &all with | kept rest' end.
        match &rest' with | listed closure end.
        divide et impera.
        * intros v z.
          ipso (&kept &v (modus aequans (&inserted &v), (_ \disj &z))).
        * divide et impera.
          --
            intros v c.
            unfold (_ \in _), List.List_container, List.Contains in &c.
            match &c with | same | later end.
            ++
              leibniz &same in |- *.
              ipso (&kept &x (modus aequans (&inserted &x), ((refl &x) \disj _))).
            ++ ipso (&listed &v (modus aequans (&joined &v), (_ \disj &later))).
          -- ipso &closure.
  }
  ipso
    (@WF.recursion ((\List[&K]) \Product (Menge.Ordered &K)) (Induced (<)%n0 (measure &g))
      (\fun (q : (\List[&K]) \Product (Menge.Ordered &K)) .
        (\forall (w : &K) (y : &K),
          Menge.Ordered.test.member w (\pi_2 q) = true -> Edge w y &g ->
          Menge.Ordered.test.member y (\pi_2 q) = true
          \Disjunction y \in \pi_1 q) ->
        (\forall (v : &K),
          Menge.Ordered.test.member v (\pi_2 q) = true ->
          Menge.Ordered.test.member v (search &g q) = true)
        \Conjunction (\forall (v : &K),
                        v \in \pi_1 q
                        -> Menge.Ordered.test.member v (search &g q) = true)
        \Conjunction (\forall (w : &K) (y : &K),
                        Menge.Ordered.test.member w (search &g q) = true -> Edge w y &g ->
                        Menge.Ordered.test.member y (search &g q) = true))
      (WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      &step &p).
Qed.

End searching. (* Graph.Directed.Law.searching *)

Module reachability. (* Graph.Directed.Law.reachability *)

(* Graph.Directed.Law.reachability.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K),
      Assert (test.reachable u v g) \Biconditional Reachable u v g.
Proof.
  intros K E R O u v g.
  lemma nothing
    : \forall (w : &K), Menge.Ordered.test.member w {} = true -> \Falsum.
  {
    intros w z.
    leibniz (Menge.Ordered.Law.emptiness &w) in &z.
    ex &z quodlibet.
  }
  divide et impera.
  - intro h.
    let proof m := modus aequans (Assert.Law.specification (test.reachable &u &v &g)), &h.
    lemma visited
      : \forall (w : &K),
          Menge.Ordered.test.member w {} = true -> Reachable &u w &g.
    {
      intros w z.
      ex (&nothing &w &z) quodlibet.
    }
    lemma listed
      : \forall (w : &K), w \in (List.Cons &u List.Nil) -> Reachable &u w &g.
    {
      intros w c.
      unfold (_ \in _), List.List_container, List.Contains in &c.
      match &c with | same | z end.
      - leibniz &same in |- *.
        ipso (Closure.Reflexive.Law.reflexivity &u).
      - ex &z quodlibet.
    }
    ipso
      (searching.soundness &g &u
        ((List.Cons &u List.Nil) \product {}%menge_ordered)
        &visited &listed &v &m).
  - intro r.
    lemma closed
      : \forall (w : &K) (y : &K),
          Menge.Ordered.test.member w {} = true -> Edge w y &g ->
          Menge.Ordered.test.member y {} = true
          \Disjunction y \in (List.Cons &u List.Nil).
    {
      intros w y z f.
      ex (&nothing &w &z) quodlibet.
    }
    let proof all
      := searching.completeness &g
          ((List.Cons &u List.Nil) \product {}%menge_ordered) &closed.
    match &all with | _ rest end.
    match &rest with | listed closure end.
    lemma start : Menge.Ordered.test.member &u (reachable &u &g) = true.
    {
      ipso (&listed &u ((refl &u) \disj _)).
    }
    lemma along
      : \forall (a : &K) (b : &K),
          Closure.Transitive (\fun (x : &K) (y : &K) . Edge x y &g) a b ->
          Menge.Ordered.test.member a (reachable &u &g) = true ->
          Menge.Ordered.test.member b (reachable &u &g) = true.
    {
      ipso
        (Closure.Transitive.induction &K (\fun (x : &K) (y : &K) . Edge x y &g)
          (\fun (a : &K) (b : &K) .
            Menge.Ordered.test.member a (reachable &u &g) = true ->
            Menge.Ordered.test.member b (reachable &u &g) = true)
          (\fun (a : &K) (b : &K) (f : Edge a b &g)
              (z : Menge.Ordered.test.member a (reachable &u &g) = true) .
            &closure a b z f)
          (\fun (a : &K) (b : &K) (c : &K) (f : Edge a b &g)
              (t : Closure.Transitive (\fun (x : &K) (y : &K) . Edge x y &g) b c)
              (IH : Menge.Ordered.test.member b (reachable &u &g) = true ->
                Menge.Ordered.test.member c (reachable &u &g) = true)
              (z : Menge.Ordered.test.member a (reachable &u &g) = true) .
            IH (&closure a b z f))).
    }
    unfold Reachable in &r.
    match &r with | same | path end.
    + leibniz (symm &same) in |- *.
      ipso (modus aequans (Assert.Law.specification (test.reachable &u &u &g)), &start).
    + ipso
        (modus aequans (Assert.Law.specification (test.reachable &u &v &g)),
          (&along &u &v &path &start)).
Qed.

End reachability. (* Graph.Directed.Law.reachability *)

Module arranging. (* Graph.Directed.Law.arranging *)

(* Graph.Directed.Law.arranging.origin *)
#[local]
Lemma origin
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K)
      (g : Directed K),
      Edge u v g -> Contains u g.
Proof.
  intros K E R O u v g h.
  match &g : Directed with | introduction m end.
  unfold Contains, test.member, Map.Ordered.test.member in |- *.
  unfold Edge, test.edge, successors in &h.
  match (Map.Ordered.find &u &m) with | | s end.
  - unfold Option.unwrap.or in &h.
    leibniz (Menge.Ordered.Law.emptiness &v) in &h.
    ex &h quodlibet.
  - quod idem est.
Qed.

Module entering. (* Graph.Directed.Law.arranging.entering *)

(* Graph.Directed.Law.arranging.entering.absence *)
#[local]
Lemma absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (v : K)
      (l : \List[K]),
      entered g v l = false -> \forall (u : K), u \in l -> \neg Edge u v g.
Proof.
  intros K E R O g v l.
  match &l with | | x l' by IH end per List.induction.
  - quod est absurdum.
  - unfold entered in |- *.
    match (Menge.Ordered.test.member &v (successors &x &g)) with | | end |- m.
    + quod est absurdum.
    + intros e u c.
      match &c with | same | later end.
      * leibniz &same in |- *.
        unfold (\neg _), Edge, test.edge in |- *.
        intro f.
        leibniz &m in &f.
        ex &f quodlibet.
      * ipso (&IH &e &u &later).
Qed.

(* Graph.Directed.Law.arranging.entering.presence *)
#[local]
Lemma presence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (v : K)
      (l : \List[K]),
      entered g v l = true -> \forsome (u : K), u \in l \Conjunction Edge u v g.
Proof.
  intros K E R O g v l.
  match &l with | | x l' by IH end per List.induction.
  - unfold entered in |- *.
    quod est absurdum.
  - unfold entered in |- *.
    match (Menge.Ordered.test.member &v (successors &x &g)) with | | end |- m.
    + intro e.
      exists &x.
      divide et impera.
      * ipso ((refl &x) \disj _).
      * unfold Edge, test.edge in |- *.
        ipso &m.
    + intro e.
      match (&IH &e) with | introduction u h end.
      match &h with | inside f end.
      exists &u.
      divide et impera.
      * disj _, &inside.
      * ipso &f.
Qed.

End entering. (* Graph.Directed.Law.arranging.entering *)

(* Graph.Directed.Law.arranging.selection *)
#[local]
Lemma selection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (l : \List[K])
      (c : \List[K]) (s : K),
      source g l c = Some s -> s \in c \Conjunction entered g s l = false.
Proof.
  intros K E R O g l c s.
  match &c with | | v c' by IH end per List.induction.
  - unfold source in |- *.
    quod est absurdum.
  - unfold source in |- *.
    match (entered &g &v &l) with | | end |- n.
    + intro e.
      match (&IH &e) with | inside free end.
      divide et impera.
      * disj _, &inside.
      * ipso &free.
    + intro e.
      let proof same := Option.Law.some.injectivity &e.
      leibniz (symm &same) in |- *.
      divide et impera.
      * ipso ((refl &v) \disj _).
      * ipso &n.
Qed.

(* Graph.Directed.Law.arranging.exhaustion *)
#[local]
Lemma exhaustion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (l : \List[K])
      (c : \List[K]),
      source g l c = None -> \forall (v : K), v \in c -> entered g v l = true.
Proof.
  intros K E R O g l c.
  match &c with | | w c' by IH end per List.induction.
  - quod est absurdum.
  - unfold source in |- *.
    match (entered &g &w &l) with | | end |- n.
    + intros e v inside.
      match &inside with | same | later end.
      * leibniz &same in |- *.
        ipso &n.
      * ipso (&IH &e &v &later).
    + quod est absurdum.
Qed.

(* Graph.Directed.Law.arranging.exclusion *)
#[local]
Lemma exclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (s : K) (l : \List[K]) (v : K),
      v \in others s l \Biconditional v \in l \Conjunction (\neg (v = s)).
Proof.
  intros K E R O s l v.
  unfold others in |- *.
  let proof f
    := List.Law.filtering.specification
        (\fun (w : &K) . \not (w == &s)) &v &l.
  divide et impera.
  - intro h.
    modus aequans &f, &h |- d.
    match &d with | inside kept end.
    let proof kept'
      : \not (&v == &s) = true
      := &kept.
    divide et impera.
    + ipso &inside.
    + match (&v == &s) with | true | false end |- q.
      * ex &kept' quodlibet.
      * ipso (modus aequans (Setoid.Decidable.Law.equality.refutation &v &s), &q).
  - intro h.
    match &h with | inside other end.
    lemma q : (&v == &s) = false.
    {
      ipso (modus aequans (Setoid.Decidable.Law.equality.refutation &v &s), &other).
    }
    lemma kept : \not (&v == &s) = true.
    {
      leibniz &q in |- *.
      quod idem est.
    }
    ipso (modus aequans &f, (&inside \conj &kept)).
Qed.

Module bounding. (* Graph.Directed.Law.arranging.bounding *)

(* Graph.Directed.Law.arranging.bounding.length *)
#[local]
Lemma length
  : \forall {K : \Universe} (l : \List[K]), Bounded l (Nat0.Fast.convert.into.nat0 (\cardinality l)).
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - ipso I.
  - lemma step
      : Nat0.Fast.convert.into.nat0 (\cardinality (&x :: &l')%list)
        = \increment (Nat0.Fast.convert.into.nat0 (\cardinality &l')).
    {
      ipso (Nat0.Fast.Law.conversion.incrementation (\cardinality &l')).
    }
    leibniz &step in |- *.
    match (Nat0.Fast.convert.into.nat0 (\cardinality &l')) with | | p end |- e.
    + ipso &IH.
    + ipso &IH.
Qed.

(* Graph.Directed.Law.arranging.bounding.extension *)
#[local]
Lemma extension
  : \forall {K : \Universe} (l : \List[K]) (fuel : \Nat0),
      Bounded l fuel -> Bounded l (\increment fuel).
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - intros fuel h.
    ipso I.
  - intros fuel h.
    match &fuel with | | p end.
    + ex &h quodlibet.
    + match &p with | | p' end.
      * ipso (&IH Nat0.Zero &h).
      * ipso (&IH (Nat0.Positive &p') &h).
Qed.

(* Graph.Directed.Law.arranging.bounding.filtering *)
#[local]
Lemma filtering
  : \forall {K : \Universe} (p : K -> \Bool) (l : \List[K]) (fuel : \Nat0),
      Bounded l fuel -> Bounded (List.filter p l) fuel.
Proof.
  intros K p l.
  match &l with | | x l' by IH end per List.induction.
  - intros fuel h.
    ipso I.
  - intros fuel h.
    match &fuel with | | q end.
    + ex &h quodlibet.
    + unfold List.filter in |- *.
      match (&p &x) with | | end |- e.
      * match &q with | | q' end.
        -- ipso (&IH Nat0.Zero &h).
        -- ipso (&IH (Nat0.Positive &q') &h).
      * match &q with | | q' end.
        -- ipso (arranging.bounding.extension (List.filter &p &l') Nat0.Zero (&IH Nat0.Zero &h)).
        --
          ipso
          (arranging.bounding.extension (List.filter &p &l') (Nat0.Positive &q')
            (&IH (Nat0.Positive &q') &h)).
Qed.

(* [x :: l] without one of its vertices is bounded where [l] is. *)
(* Graph.Directed.Law.arranging.bounding.strictness *)
#[local]
Lemma strictness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (s : K) (l : \List[K]) (x : K) (fuel : \Nat0),
      s \in (x :: l)%list -> Bounded l fuel ->
      Bounded (others s (x :: l)%list) fuel.
Proof.
  intros K E R O s l.
  match &l with | | y l' by IH end per List.induction.
  - intros x fuel c b.
    unfold others, List.filter in |- *.
    match (&x == &s) with | true | false end |- q.
    + ipso I.
    + match &c with | same | z end.
      * let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation &x &s), &q.
        ex (&other (symm &same)) quodlibet.
      * ex &z quodlibet.
  - intros x fuel c b.
    unfold others, List.filter in |- *.
    match (&x == &s) with | true | false end |- q.
    + ipso
        (arranging.bounding.filtering
          (\fun (v : &K) . \not (v == &s)) (&y :: &l')%list &fuel
          &b).
    + match &c with | same | later end.
      * let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation &x &s), &q.
        ex (&other (symm &same)) quodlibet.
      * match &fuel with | | r end.
        -- ex &b quodlibet.
        --
          match &r with | | r' end.
          ++ ipso (&IH &y Nat0.Zero &later &b).
          ++ ipso (&IH &y (Nat0.Positive &r') &later &b).
Qed.

End bounding. (* Graph.Directed.Law.arranging.bounding *)

Module finishing. (* Graph.Directed.Law.arranging.finishing *)

(* Graph.Directed.Law.arranging.finishing.boundedness *)
#[local]
Lemma boundedness
  : \forall {K : \Universe} (l : \List[K]), Bounded l Nat0.Zero -> finish l = None -> \Falsum.
Proof.
  intros K l b e.
  match &l with | | x l' end; quod est absurdum.
Qed.

(* Graph.Directed.Law.arranging.finishing.emptiness *)
#[local]
Lemma emptiness
  : \forall {K : \Universe} (l : \List[K]) (order : \List[K]),
      finish l = Some order -> l = List.Nil \Conjunction order = List.Nil.
Proof.
  intros K l order e.
  match &l with | | x l' end.
  - unfold finish in &e.
    divide et impera.
    + quod idem est.
    + ipso (symm (Option.Law.some.injectivity &e)).
  - ex &e quodlibet.
Qed.

End finishing. (* Graph.Directed.Law.arranging.finishing *)

Module stepping. (* Graph.Directed.Law.arranging.stepping *)

(* Graph.Directed.Law.arranging.stepping.emptiness *)
#[local]
Lemma emptiness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (fuel : \Nat0),
      arrange g fuel (@List.Nil K) = Some List.Nil.
Proof.
  intros K E R O g fuel.
  match &fuel with | | p end.
  - quod idem est.
  - match &p with | | p' end.
    + quod idem est.
    + quod idem est.
Qed.

(* Graph.Directed.Law.arranging.stepping.last *)
#[local]
Lemma last
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (x : K)
      (l : \List[K]),
      arrange g (Nat0.Positive Nat.One) (x :: l)%list
      = match source g (x :: l)%list (x :: l)%list with
        | None   => None
        | Some s =>
            match finish (others s (x :: l)%list) with
            | None       => None
            | Some order => Some (s :: order)%list
            end
        end.
Proof.
  intros K E R O g x l.
  quod idem est.
Qed.

(* Graph.Directed.Law.arranging.stepping.next *)
#[local]
Lemma next
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (fuel : \Nat)
      (x : K) (l : \List[K]),
      arrange g (Nat0.Positive (Nat.Successor fuel)) (x :: l)%list
      = match source g (x :: l)%list (x :: l)%list with
        | None   => None
        | Some s =>
            match arrange g (Nat0.Positive fuel) (others s (x :: l)%list) with
            | None       => None
            | Some order => Some (s :: order)%list
            end
        end.
Proof.
  intros K E R O g fuel x l.
  quod idem est.
Qed.

End stepping. (* Graph.Directed.Law.arranging.stepping *)

(* Graph.Directed.Law.arranging.emptiness *)
#[local]
Lemma emptiness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K),
      (\forall (v : K), v \in @List.Nil K \Biconditional v \in @List.Nil K)
      \Conjunction (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
                      @List.Nil K = (l1 ++ v :: l2)%list ->
                      \neg (v \in l2)
                      \Conjunction (\forall (u : K), u \in (v :: l2)%list -> \neg Edge u v g)).
Proof.
  intros K E R O g.
  divide et impera.
  - intro v.
    divide et impera.
    + ut supra.
    + intro h.
      ipso &h.
  - intros l1 v l2.
    match &l1 with | | y l1' end.
    + unfold List.concat in |- *.
      quod est absurdum.
    + unfold List.concat in |- *.
      quod est absurdum.
Qed.

(* [s] followed by what is left of [l] without [s] holds what [l] holds. *)
(* Graph.Directed.Law.arranging.covering *)
#[local]
Lemma covering
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (s : K) (rest : \List[K]) (l : \List[K]),
      s \in l ->
      (\forall (v : K), v \in rest \Biconditional v \in others s l) ->
      \forall (v : K), v \in (s :: rest)%list \Biconditional v \in l.
Proof.
  intros K E R O s rest l inside covered v.
  divide et impera.
  - intro h.
    match &h with | same | later end.
    + leibniz &same in |- *.
      ipso &inside.
    + modus aequans (&covered &v), &later |- o.
      match (modus aequans (arranging.exclusion &s &l &v), &o) with | i _ end.
      ipso &i.
  - intro h.
    match (Bool.Law.dichotomy (&v == &s)) with | q | q end.
    + ipso ((modus aequans (Setoid.Decidable.reflection &v &s), &q) \disj _).
    + let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation &v &s), &q.
      let proof o := modus aequans (arranging.exclusion &s &l &v), (&h \conj &other).
      ipso (_ \disj (modus aequans (&covered &v), &o)).
Qed.

(* A source [s] of [l] put before a sound order of the rest keeps every vertex
 * once and before its successors.
 *)
(* Graph.Directed.Law.arranging.ordering *)
#[local]
Lemma ordering
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (s : K) (rest : \List[K]) (l : \List[K]),
      (\forall (u : K), u \in l -> \neg Edge u s g) ->
      (\forall (v : K), v \in rest \Biconditional v \in others s l) ->
      (\forall (v : K), v \in (s :: rest)%list \Biconditional v \in l) ->
      (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
        rest = (l1 ++ v :: l2)%list ->
        \neg (v \in l2)
        \Conjunction (\forall (u : K), u \in (v :: l2)%list -> \neg Edge u v g)) ->
      \forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
        (s :: rest)%list = (l1 ++ v :: l2)%list ->
        \neg (v \in l2)
        \Conjunction (\forall (u : K), u \in (v :: l2)%list -> \neg Edge u v g).
Proof.
  intros K E R O g s rest l blocked covered coverage ordered l1 v l2.
  match &l1 with | | y l1' end.
  - unfold List.concat in |- *.
    intro e.
    match (List.Law.cons.injectivity &e) with | sv rl end.
    leibniz (symm &sv) in |- *.
    leibniz (symm &rl) in |- *.
    divide et impera.
    + unfold (\neg _) in |- *.
      intro c.
      modus aequans (&covered &s), &c |- o.
      match (modus aequans (arranging.exclusion &s &l &s), &o) with | _ other end.
      ex (&other (refl &s)) quodlibet.
    + intros u c.
      ipso (&blocked &u (modus aequans (&coverage &u), &c)).
  - intro e.
    let proof e'
      : (&s :: &rest)%list = (&y :: (&l1' ++ &v :: &l2))%list
      := &e.
    match (List.Law.cons.injectivity &e') with | _ rl end.
    ipso (&ordered &l1' &v &l2 &rl).
Qed.

(* A source [s] of [l] put before a sound order of the rest is a sound order of
 * [l].
 *)
(* Graph.Directed.Law.arranging.placing *)
#[local]
Lemma placing
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (l : \List[K]) (s : K) (rest : \List[K]),
      source g l l = Some s ->
      (\forall (v : K), v \in rest \Biconditional v \in others s l) ->
      (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
        rest = (l1 ++ v :: l2)%list ->
        \neg (v \in l2)
        \Conjunction (\forall (u : K), u \in (v :: l2)%list -> \neg Edge u v g)) ->
      (\forall (v : K), v \in (s :: rest)%list \Biconditional v \in l)
      \Conjunction (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
                      (s :: rest)%list = (l1 ++ v :: l2)%list ->
                      \neg (v \in l2)
                      \Conjunction (\forall (u : K), u \in (v :: l2)%list -> \neg Edge u v g)).
Proof.
  intros K E R O g l s rest choice covered ordered.
  match (arranging.selection &g &l &l &s &choice) with | inside free end.
  let proof blocked := arranging.entering.absence &g &s &l &free.
  let proof coverage := arranging.covering &s &rest &l &inside &covered.
  divide et impera.
  - ipso &coverage.
  - ipso (arranging.ordering &g &s &rest &l &blocked &covered &coverage &ordered).
Qed.

(* What [arrange] answers holds the vertices of [l], each once and before its
 * successors.
 *)
(* Graph.Directed.Law.arranging.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (fuel : \Nat0) (l : \List[K])
      (order : \List[K]),
      arrange g fuel l = Some order ->
      (\forall (v : K), v \in order \Biconditional v \in l)
      \Conjunction (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
                      order = (l1 ++ v :: l2)%list ->
                      \neg (v \in l2)
                      \Conjunction (\forall (u : K), u \in (v :: l2)%list -> \neg Edge u v g)).
Proof.
  intros K E R O g fuel.
  match &fuel with | | p end.
  - intros l order.
    match &l with | | x l' end.
    + intro e.
      let proof e'
        : Some (@List.Nil &K) = Some &order
        := &e.
      leibniz (symm (Option.Law.some.injectivity &e')) in |- *.
      ipso (arranging.emptiness &g).
    + intro e.
      let proof e'
        : @None (\List[&K]) = Some &order
        := &e.
      ex &e' quodlibet.
  - match &p with | | q by IH end per Nat.induction.
    + intros l order.
      match &l with | | x l' end.
      * intro e.
        leibniz (arranging.stepping.emptiness &g (Nat0.Positive Nat.One)) in &e.
        leibniz (symm (Option.Law.some.injectivity &e)) in |- *.
        ipso (arranging.emptiness &g).
      * leibniz (arranging.stepping.last &g &x &l') in |- *.
        match (source &g (&x :: &l')%list (&x :: &l')%list) with | | s end |- choice.
        --
          quod est absurdum.
        --
          match (finish (others &s (&x :: &l')%list)) with | | rest end |- r.
          ++
            quod est absurdum.
          ++
            intro e.
            leibniz (symm (Option.Law.some.injectivity &e)) in |- *.
            match (arranging.finishing.emptiness (others &s (&x :: &l')%list) &rest &r)
              with | none empty end.
            leibniz &empty in |- *.
            match (arranging.emptiness &g) with | _ ordered end.
            lemma covered
              : \forall (v : &K),
                  v \in @List.Nil &K
                  \Biconditional v \in others &s (&x :: &l')%list.
            {
              intro v.
              leibniz &none in |- *.
              divide et impera.
              - ut supra.
              - intro h.
                ipso &h.
            }
            ipso (arranging.placing &g (&x :: &l')%list &s List.Nil &choice &covered &ordered).
    + intros l order.
      match &l with | | x l' end.
      * intro e.
        leibniz (arranging.stepping.emptiness &g (Nat0.Positive (Nat.Successor &q))) in &e.
        leibniz (symm (Option.Law.some.injectivity &e)) in |- *.
        ipso (arranging.emptiness &g).
      * leibniz (arranging.stepping.next &g &q &x &l') in |- *.
        match (source &g (&x :: &l')%list (&x :: &l')%list) with | | s end |- choice.
        --
          quod est absurdum.
        --
          match (arrange &g (Nat0.Positive &q) (others &s (&x :: &l')%list))
          with | | rest end |- r.
          ++
            quod est absurdum.
          ++
            intro e.
            leibniz (symm (Option.Law.some.injectivity &e)) in |- *.
            match (&IH (others &s (&x :: &l')%list) &rest &r) with | covered ordered end.
            ipso (arranging.placing &g (&x :: &l')%list &s &rest &choice &covered &ordered).
Qed.

(* Where every vertex of [l] has a vertex of [l] before it on a path, some vertex
 * lies on a cycle.
 *)
(* Graph.Directed.Law.arranging.cycle *)
#[local]
Lemma cycle
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (l : \List[K]),
      (\forsome (w : K), w \in l) ->
      (\forall (m : K), m \in l ->
        \forsome (u : K),
          u \in l \Conjunction Closure.Transitive (\fun (x : K) (y : K) . Edge x y g) u m) ->
      \forsome (v : K), Closure.Transitive (\fun (x : K) (y : K) . Edge x y g) v v.
Proof.
  intros K E R O g l.
  match &l with | | x l' by IH end per List.induction.
  - intros w all.
    match &w with | introduction w' inside end.
    ex &inside quodlibet.
  - intros w all.
    match (&all &x ((refl &x) \disj _)) with | introduction u h end.
    match &h with | inside t end.
    match &inside with | same | later end.
    + leibniz &same in &t.
      exists &x.
      ipso &t.
    + lemma all'
        : \forall (m : &K), m \in &l' ->
            \forsome (p : &K),
              p \in &l'
              \Conjunction Closure.Transitive (\fun (a : &K) (b : &K) . Edge a b &g) p m.
      {
        intros m c.
        match (&all m (_ \disj &c)) with | introduction p hp end.
        match &hp with | pin tp end.
        match &pin with | px | pl end.
        - leibniz &px in &tp.
          exists &u.
          divide et impera.
          + ipso &later.
          + ipso (Closure.Transitive.Law.transitivity &u &x &m &t &tp).
        - exists &p.
          divide et impera; ut supra.
      }
      ipso (&IH (Exists.introduction &u &later) &all').
Qed.

(* Where no vertex of [x :: l] is a source of it, [g] has a cycle. *)
(* Graph.Directed.Law.arranging.stuck *)
#[local]
Lemma stuck
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (x : K)
      (l : \List[K]),
      Acyclic g -> source g (x :: l)%list (x :: l)%list = None -> \Falsum.
Proof.
  intros K E R O g x l a choice.
  let proof none := arranging.exhaustion &g (&x :: &l)%list (&x :: &l)%list &choice.
  lemma all
    : \forall (m : &K), m \in (&x :: &l)%list ->
        \forsome (u : &K),
          u \in (&x :: &l)%list
          \Conjunction Closure.Transitive (\fun (p : &K) (q : &K) . Edge p q &g) u m.
  {
    intros m c.
    match (arranging.entering.presence &g m (&x :: &l)%list (&none m &c))
      with | introduction u h end.
    match &h with | inside edge end.
    exists &u.
    divide et impera.
    - ipso &inside.
    - ipso (Closure.Transitive.Law.inclusion &u &m &edge).
  }
  match (arranging.cycle &g (&x :: &l)%list (Exists.introduction &x ((refl &x) \disj _)) &all)
    with | introduction v t end.
  ex (&a &v &t) quodlibet.
Qed.

(* Without a cycle, and with [fuel] no less than the length of [l], [arrange]
 * never gives [None].
 *)
(* Graph.Directed.Law.arranging.completeness *)
#[local]
Lemma completeness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (fuel : \Nat0) (l : \List[K]),
      Acyclic g -> Bounded l fuel -> arrange g fuel l = None -> \Falsum.
Proof.
  intros K E R O g fuel.
  match &fuel with | | p end.
  - intros l a b e.
    ipso (arranging.finishing.boundedness &l &b &e).
  - match &p with | | q by IH end per Nat.induction.
    + intros l a b.
      match &l with | | x l' end.
      * leibniz (arranging.stepping.emptiness &g (Nat0.Positive Nat.One)) in |- *.
        quod est absurdum.
      * leibniz (arranging.stepping.last &g &x &l') in |- *.
        match (source &g (&x :: &l')%list (&x :: &l')%list) with | | s end |- choice.
        --
          intro e.
          ipso (arranging.stuck &g &x &l' &a &choice).
        --
          match (finish (others &s (&x :: &l')%list)) with | | rest end |- r.
          ++
            intro e.
            match (arranging.selection &g (&x :: &l')%list (&x :: &l')%list &s &choice)
              with | inside _ end.
            ipso
              (arranging.finishing.boundedness (others &s (&x :: &l')%list)
                (arranging.bounding.strictness &s &l' &x Nat0.Zero &inside &b) &r).
          ++
            quod est absurdum.
    + intros l a b.
      match &l with | | x l' end.
      * leibniz (arranging.stepping.emptiness &g (Nat0.Positive (Nat.Successor &q))) in |- *.
        quod est absurdum.
      * leibniz (arranging.stepping.next &g &q &x &l') in |- *.
        match (source &g (&x :: &l')%list (&x :: &l')%list) with | | s end |- choice.
        --
          intro e.
          ipso (arranging.stuck &g &x &l' &a &choice).
        --
          match (arrange &g (Nat0.Positive &q) (others &s (&x :: &l')%list))
          with | | rest end |- r.
          ++
            intro e.
            match (arranging.selection &g (&x :: &l')%list (&x :: &l')%list &s &choice)
              with | inside _ end.
            ipso
              (&IH (others &s (&x :: &l')%list) &a
                (arranging.bounding.strictness &s &l' &x (Nat0.Positive &q) &inside &b) &r).
          ++
            quod est absurdum.
Qed.

(* A graph with a topological order has no cycle. *)
(* Graph.Directed.Law.arranging.acyclicity *)
#[local]
Lemma acyclicity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (order : \List[K]),
      Topological order g -> Acyclic g.
Proof.
  intros K E R O g order h.
  match &h with | covered ordered end.
  lemma split
    : \forall (a : &K) (l : \List[&K]),
        a \in l -> \forsome (q : \List[&K]), \forsome (r : \List[&K]), l = (q ++ a :: r)%list.
  {
    intros a l.
    match &l with | | y l' by IH end per List.induction.
    - quod est absurdum.
    - intro c.
      match &c with | same | later end.
      + exists (@List.Nil &K), &l'.
        leibniz &same in |- *.
        quod idem est.
      + match (&IH &later) with | introduction q h' end.
        match &h' with | introduction r e end.
        exists (&y :: &q)%list, &r.
        leibniz &e in |- *.
        quod idem est.
  }
  lemma regroup
    : \forall (q : \List[&K]) (a : &K) (r : \List[&K]) (b : &K) (l2 : \List[&K]),
        ((q ++ a :: r) ++ b :: l2)%list = (q ++ a :: (r ++ b :: l2))%list.
  {
    intros q a r b l2.
    leibniz (List.Law.concatenation.associativity &q (&a :: &r)%list (&b :: &l2)%list) in |- *.
    quod idem est.
  }
  lemma before
    : \forall (a : &K) (b : &K), Edge a b &g ->
        \forall (l1 : \List[&K]) (l2 : \List[&K]), &order = (l1 ++ b :: l2)%list -> a \in l1.
  {
    intros a b f l1 l2 e.
    let proof inside := modus aequans (&covered &a), (arranging.origin &a &b &g &f).
    leibniz &e in &inside.
    modus aequans (List.Law.membership.distributivity.over.concatenation &a &l1 (&b :: &l2)%list),
      &inside |- d.
    match &d with | left | right end.
    - ipso &left.
    - match (&ordered &l1 &b &l2 &e) with | _ none end.
      ex (&none &a &right &f) quodlibet.
  }
  lemma beyond
    : \forall (a : &K) (b : &K) (c : &K), Edge a b &g ->
        (\forall (l1 : \List[&K]) (l2 : \List[&K]),
          &order = (l1 ++ c :: l2)%list -> b \in l1) ->
        \forall (l1 : \List[&K]) (l2 : \List[&K]), &order = (l1 ++ c :: l2)%list -> a \in l1.
  {
    intros a b c f IH l1 l2 e.
    match (&split &b &l1 (&IH &l1 &l2 &e)) with | introduction q h' end.
    match &h' with | introduction r e' end.
    lemma whole : &order = (&q ++ &b :: (&r ++ &c :: &l2))%list.
    {
      leibniz
        -> &e,
        -> &e'
        in |- *.
      ipso (&regroup &q &b &r &c &l2).
    }
    let proof ina := &before &a &b &f &q (&r ++ &c :: &l2)%list &whole.
    leibniz &e' in |- *.
    ipso
      (modus aequans (List.Law.membership.distributivity.over.concatenation &a &q (&b :: &r)%list),
        (&ina \disj _)).
  }
  lemma earlier
    : \forall (a : &K) (b : &K),
        Closure.Transitive (\fun (x : &K) (y : &K) . Edge x y &g) a b ->
        \forall (l1 : \List[&K]) (l2 : \List[&K]), &order = (l1 ++ b :: l2)%list -> a \in l1.
  {
    ipso
      (Closure.Transitive.induction &K (\fun (x : &K) (y : &K) . Edge x y &g)
        (\fun (a : &K) (b : &K) .
          \forall (l1 : \List[&K]) (l2 : \List[&K]),
            &order = (l1 ++ b :: l2)%list -> a \in l1)
        &before
        (\fun (a : &K) (b : &K) (c : &K) (f : Edge a b &g)
            (_ : Closure.Transitive (\fun (x : &K) (y : &K) . Edge x y &g) b c)
            (IH : \forall (l1 : \List[&K]) (l2 : \List[&K]),
              &order = (l1 ++ c :: l2)%list -> b \in l1) .
          &beyond a b c f IH)).
  }
  unfold Acyclic in |- *.
  intro v.
  unfold (\neg _) in |- *.
  intro t.
  lemma vertex : Contains &v &g.
  {
    ipso
      (Closure.Transitive.induction &K (\fun (x : &K) (y : &K) . Edge x y &g)
        (\fun (a : &K) (_ : &K) . Contains a &g)
        (\fun (a : &K) (b : &K) (f : Edge a b &g) . arranging.origin a b &g f)
        (\fun (a : &K) (b : &K) (c : &K) (f : Edge a b &g)
            (_ : Closure.Transitive (\fun (x : &K) (y : &K) . Edge x y &g) b c)
            (_ : Contains b &g) .
          arranging.origin a b &g f)
        &v &v &t).
  }
  let proof inside := modus aequans (&covered &v), &vertex.
  match (&split &v &order &inside) with | introduction l1 h1 end.
  match &h1 with | introduction l2 e end.
  match (&split &v &l1 (&earlier &v &v &t &l1 &l2 &e)) with | introduction q h2 end.
  match &h2 with | introduction r e' end.
  lemma whole : &order = (&q ++ &v :: (&r ++ &v :: &l2))%list.
  {
    leibniz
      -> &e,
      -> &e'
      in |- *.
    ipso (&regroup &q &v &r &v &l2).
  }
  match (&ordered &q &v (&r ++ &v :: &l2)%list &whole) with | once _ end.
  unfold (\neg _) in &once.
  ipso
    (&once
      (modus aequans (List.Law.membership.distributivity.over.concatenation &v &r (&v :: &l2)%list),
        (_ \disj ((refl &v) \disj _)))).
Qed.

End arranging. (* Graph.Directed.Law.arranging *)

Module sorting. (* Graph.Directed.Law.sorting *)

Module topological. (* Graph.Directed.Law.sorting.topological *)

(* Graph.Directed.Law.sorting.topological.soundness *)
Theorem soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (l : \List[K]),
      sort.topological g = Some l -> Topological l g.
Proof.
  intros K E R O g l e.
  match
    (arranging.soundness &g (Nat0.Fast.convert.into.nat0 (\cardinality &g)) (vertices &g) &l &e)
    with | covered ordered end.
  unfold Topological in |- *.
  divide et impera.
  - intro v.
    divide et impera.
    + intro h.
      ipso (modus aequans (vertices.membership &v &g), (modus aequans (&covered &v), &h)).
    + intro h.
      ipso (modus aequans (&covered &v), (modus aequans (vertices.membership &v &g), &h)).
  - ipso &ordered.
Qed.

(* Graph.Directed.Law.sorting.topological.failure *)
Theorem failure
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K),
      sort.topological g = None \Biconditional \neg Acyclic g.
Proof.
  intros K E R O g.
  divide et impera.
  - intro e.
    unfold (\neg _) in |- *.
    intro a.
    lemma start : Bounded (vertices &g) (Nat0.Fast.convert.into.nat0 (\cardinality &g)).
    {
      leibniz (counting.vertices.specification &g) in |- *.
      ipso (arranging.bounding.length (vertices &g)).
    }
    ipso
      (arranging.completeness &g (Nat0.Fast.convert.into.nat0 (\cardinality &g)) (vertices &g)
        &a &start &e).
  - intro n.
    match (sort.topological &g) with | | l end |- e.
    + quod idem est.
    + ex (&n (arranging.acyclicity &g &l (sorting.topological.soundness &g &l &e))) quodlibet.
Qed.

End topological. (* Graph.Directed.Law.sorting.topological *)

End sorting. (* Graph.Directed.Law.sorting *)

Module acyclicity. (* Graph.Directed.Law.acyclicity *)

(* Graph.Directed.Law.acyclicity.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K),
      Assert (test.acyclic g) \Biconditional Acyclic g.
Proof.
  intros K E R O g.
  unfold test.acyclic, Option.test.some in |- *.
  match (sort.topological &g) with | | l end |- e.
  - divide et impera.
    + quod est absurdum.
    + intro a.
      let proof n := modus aequans (sorting.topological.failure &g), &e.
      ex (&n &a) quodlibet.
  - divide et impera.
    + intro h.
      ipso (arranging.acyclicity &g &l (sorting.topological.soundness &g &l &e)).
    + intro a.
      ipso (modus aequans (Assert.Law.specification true), (refl true)).
Qed.

End acyclicity. (* Graph.Directed.Law.acyclicity *)

Module walking. (* Graph.Directed.Law.walking *)

(* Graph.Directed.Law.walking.appending *)
#[local]
Lemma appending
  : \forall {K : \Universe} (r : \List[K]) (x : K), bottom (r ++ x :: [])%list = Some x.
Proof.
  intros K r x.
  match &r with | | v r' by IH end per List.induction.
  - quod idem est.
  - match &r' with | | w r'' end.
    + quod idem est.
    + ipso &IH.
Qed.

(* Graph.Directed.Law.walking.head *)
#[local]
Lemma head : \forall {K : \Universe} (l : \List[K]), bottom (List.reverse l) = List.head l.
Proof.
  intros K l.
  match &l with | | x l' end.
  - quod idem est.
  - lemma e : List.reverse (&x :: &l')%list = (List.reverse &l' ++ &x :: [])%list.
    {
      ipso (List.Law.appending.specification (List.reverse &l') &x).
    }
    leibniz &e in |- *.
    ipso (walking.appending (List.reverse &l') &x).
Qed.

(* Graph.Directed.Law.walking.last *)
#[local]
Lemma last : \forall {K : \Universe} (l : \List[K]), List.last l = List.head (List.reverse l).
Proof.
  intros K l.
  unfold List.last in |- *.
  leibniz (List.Law.reversal.fast.specification &l) in |- *.
  quod idem est.
Qed.

(* Graph.Directed.Law.walking.extension *)
#[local]
Lemma extension
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (r : \List[K]) (x : K),
      Back (r ++ x :: [])%list g
      \Biconditional Back r g \Conjunction Contains x g
          \Conjunction (match bottom r with
                        | None   => \Verum
                        | Some w => Edge x w g
                        end).
Proof.
  intros K E R O g r x.
  match &r with | | v r' by IH end per List.induction.
  - divide et impera.
    + intro h.
      match &h with | cx _ end.
      ipso (I \conj (&cx \conj I)).
    + intro h.
      match &h with | _ rest end.
      match &rest with | cx _ end.
      ipso (&cx \conj (I \conj I)).
  - match &r' with | | w r'' end.
    + divide et impera.
      * intro h.
        match &h with | cv rest end.
        match &rest with | e bx end.
        match &bx with | cx _ end.
        ipso ((&cv \conj (I \conj I)) \conj (&cx \conj &e)).
      * intro h.
        match &h with | bv rest end.
        match &bv with | cv _ end.
        match &rest with | cx e end.
        ipso (&cv \conj (&e \conj (&cx \conj (I \conj I)))).
    + divide et impera.
      * intro h.
        match &h with | cv rest end.
        match &rest with | e b end.
        match (modus aequans &IH, &b) with | bw rest' end.
        match &rest' with | cx f end.
        ipso ((&cv \conj (&e \conj &bw)) \conj (&cx \conj &f)).
      * intro h.
        match &h with | bv rest end.
        match &bv with | cv rest' end.
        match &rest' with | e bw end.
        match &rest with | cx f end.
        ipso (&cv \conj (&e \conj (modus aequans &IH, (&bw \conj (&cx \conj &f))))).
Qed.

(* Graph.Directed.Law.walking.reversal *)
#[local]
Lemma reversal
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (l : \List[K]),
      Walk l g \Biconditional Back (List.reverse l) g.
Proof.
  intros K E R O g l.
  match &l with | | x l' by IH end per List.induction.
  - divide et impera.
    + intro h.
      ipso I.
    + intro h.
      ipso I.
  - lemma e : List.reverse (&x :: &l')%list = (List.reverse &l' ++ &x :: [])%list.
    {
      ipso (List.Law.appending.specification (List.reverse &l') &x).
    }
    leibniz &e in |- *.
    let proof b := walking.extension &g (List.reverse &l') &x.
    leibniz (walking.head &l') in &b.
    match &l' with | | y l'' end.
    + divide et impera.
      * intro h.
        match &h with | cx _ end.
        ipso (modus aequans &b, (I \conj (&cx \conj I))).
      * intro h.
        match (modus aequans &b, &h) with | _ rest end.
        match &rest with | cx _ end.
        ipso (&cx \conj (I \conj I)).
    + divide et impera.
      * intro h.
        match &h with | cx rest end.
        match &rest with | f w end.
        ipso (modus aequans &b, ((modus aequans &IH, &w) \conj (&cx \conj &f))).
      * intro h.
        match (modus aequans &b, &h) with | br rest end.
        match &rest with | cx f end.
        ipso (&cx \conj (&f \conj (modus aequans &IH, &br))).
Qed.

(* Graph.Directed.Law.walking.length *)
#[local]
Lemma length
  : \forall {K : \Universe} (l : \List[K]), \cardinality (List.reverse l) = \cardinality l.
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - quod idem est.
  - lemma e : List.reverse (&x :: &l')%list = (List.reverse &l' ++ &x :: [])%list.
    {
      ipso (List.Law.appending.specification (List.reverse &l') &x).
    }
    leibniz &e in |- *.
    let proof additivity
      : \cardinality (List.reverse &l' ++ &x :: [])%list
        = ((\cardinality (List.reverse &l')) \add (\cardinality (&x :: [])%list))%nat0_fast
      := List.Law.length.additivity.over.concatenation (List.reverse &l') (&x :: [])%list.
    leibniz
      -> &additivity,
      -> &IH
      in |- *.
    lemma one
      : \cardinality (&x :: &l')%list = (\increment (\cardinality &l')).
    {
      quod idem est.
    }
    lemma unit : \cardinality (&x :: [])%list = (\increment Nat0.Fast.Zero).
    {
      quod idem est.
    }
    leibniz
      -> &one,
      -> &unit
      in |- *.
    mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    let n := Nat0.Fast.convert.into.nat0 (\cardinality &l') in |- *.
    leibniz
      -> (Nat0.Law.incrementation.specification &n),
      -> (Nat0.Law.addition.commutativity &n (\increment Nat0.Zero))
      in |- *.
    quod idem est.
Qed.

(* A walk read backward, turned around, is a walk from its bottom to its head. *)
(* Graph.Directed.Law.walking.forward *)
#[local]
Lemma forward
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (p : \List[K])
      (u : K) (v : K),
      Back p g -> List.head p = Some v -> bottom p = Some u ->
      Walk (List.reverse p) g \Conjunction List.head (List.reverse p) = Some u
      \Conjunction List.last (List.reverse p) = Some v.
Proof.
  intros K E R O g p u v b hp bp.
  divide et impera.
  - lemma b' : Back (List.reverse (List.reverse &p)) &g.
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
        -> (walking.last (List.reverse &p)),
        -> (List.Law.reversal.involution &p)
        in |- *.
      ipso &hp.
Qed.

(* A walk turned around is a walk read backward, from its last vertex to its first. *)
(* Graph.Directed.Law.walking.backward *)
#[local]
Lemma backward
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (l : \List[K])
      (u : K) (v : K),
      Walk l g -> List.head l = Some u -> List.last l = Some v ->
      Back (List.reverse l) g \Conjunction List.head (List.reverse l) = Some v
      \Conjunction bottom (List.reverse l) = Some u.
Proof.
  intros K E R O g l u v w hl ll.
  divide et impera.
  - ipso (modus aequans (walking.reversal &g &l), &w).
  - divide et impera.
    + leibniz (symm (walking.last &l)) in |- *.
      ipso &ll.
    + leibniz (walking.head &l) in |- *.
      ipso &hl.
Qed.

End walking. (* Graph.Directed.Law.walking *)

Module layering. (* Graph.Directed.Law.layering *)

Module bounding. (* Graph.Directed.Law.layering.bounding *)

(* Graph.Directed.Law.layering.bounding.successor *)
#[local]
Lemma successor
  : \forall {K : \Universe} (q : \List[K]) (y : K) (k : \Nat0),
      Bounded q k -> Bounded (y :: q)%list (\increment k).
Proof.
  intros K q y k h.
  match &k with | | p end.
  - match &q with | | z q' end.
    + ipso I.
    + ex &h quodlibet.
  - ipso &h.
Qed.

(* Graph.Directed.Law.layering.bounding.descent *)
#[local]
Lemma descent
  : \forall {K : \Universe} (r : \List[K]) (v : K) (k : \Nat0),
      Bounded (v :: r)%list (\increment k) -> Bounded r k.
Proof.
  intros K r v k h.
  match &k with | | p end.
  - ipso &h.
  - ipso &h.
Qed.

(* Graph.Directed.Law.layering.bounding.emptiness *)
#[local]
Lemma emptiness
  : \forall {K : \Universe} (a : \List[K]) (y : K), Bounded a Nat0.Zero -> y \in a -> \Falsum.
Proof.
  intros K a y b c.
  match &a with | | x a' end; quod est absurdum.
Qed.

(* A list of [x] and what [q] holds fits each bound that [r] meets, where [r]
 * misses [k] and [q] meets it.
 *)
(* Graph.Directed.Law.layering.bounding.exchange *)
#[local]
Lemma exchange
  : \forall {K : \Universe} (r : \List[K]) (n : \Nat0) (k : \Nat0) (q : \List[K]) (x : K),
      Bounded r n -> \neg Bounded r k -> Bounded q k -> Bounded (x :: q)%list n.
Proof.
  intros K r.
  match &r with | | y r' by IH end per List.induction.
  - intros n k q x b nb bq.
    ex (&nb I) quodlibet.
  - intros n k q x b nb bq.
    match &n with | | m end.
    + ex &b quodlibet.
    + match &q with | | z q' end.
      * ipso I.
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

(* Graph.Directed.Law.layering.bounding.weakening *)
#[local]
Lemma weakening
  : \forall {K : \Universe} (q : K -> \Bool) (q' : K -> \Bool) (l : \List[K]) (n : \Nat0),
      (\forall (x : K), q' x = true -> q x = true) ->
      Bounded (List.filter q l) n -> Bounded (List.filter q' l) n.
Proof.
  intros K q q' l.
  match &l with | | x l' by IH end per List.induction.
  - intros n s h.
    ipso I.
  - intros n s h.
    unfold List.filter in &h |- *.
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
              (arranging.bounding.extension (List.filter &q &l') Nat0.Zero &h)).
          ++
            ipso
            (&IH (Nat0.Positive (Nat.Successor &p')) &s
              (arranging.bounding.extension (List.filter &q &l') (Nat0.Positive &p') &h)).
      * leibniz &f in &h.
        ipso (&IH &n &s &h).
Qed.

(* A filter that drops a vertex the other keeps is bounded one lower. *)
(* Graph.Directed.Law.layering.bounding.shrinking *)
#[local]
Lemma shrinking
  : \forall {K : \Universe} (q : K -> \Bool) (q' : K -> \Bool) (l : \List[K]) (y : K) (n : \Nat0),
      (\forall (x : K), q' x = true -> q x = true) -> y \in l -> q y = true ->
      q' y = false -> Bounded (List.filter q l) (\increment n) ->
      Bounded (List.filter q' l) n.
Proof.
  intros K q q' l y.
  match &l with | | x l' by IH end per List.induction.
  - quod est absurdum.
  - intros n s c qy q'y h.
    unfold List.filter in &h |- *.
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

(* Graph.Directed.Law.layering.bounding.appending *)
#[local]
Lemma appending
  : \forall {K : \Universe} (a : \List[K]) (x : K) (k : \Nat0),
      Bounded a k -> Bounded (a ++ x :: [])%list (\increment k).
Proof.
  intros K a x.
  match &a with | | y a' by IH end per List.induction.
  - intros k h.
    match &k with | | p end.
    + ipso I.
    + ipso I.
  - intros k h.
    match &k with | | j end.
    + ex &h quodlibet.
    + match &j with | | j' end.
      * ipso (&IH Nat0.Zero &h).
      * ipso (&IH (Nat0.Positive &j') &h).
Qed.

(* Graph.Directed.Law.layering.bounding.reversal *)
#[local]
Lemma reversal
  : \forall {K : \Universe} (l : \List[K]) (n : \Nat0), Bounded l n -> Bounded (List.reverse l) n.
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - intros n h.
    ipso I.
  - intros n h.
    lemma e : List.reverse (&x :: &l')%list = (List.reverse &l' ++ &x :: [])%list.
    {
      ipso (List.Law.appending.specification (List.reverse &l') &x).
    }
    leibniz &e in |- *.
    match &n with | | m end.
    + ex &h quodlibet.
    + match &m with | | m' end.
      * ipso (layering.bounding.appending (List.reverse &l') &x Nat0.Zero (&IH Nat0.Zero &h)).
      * ipso
          (layering.bounding.appending (List.reverse &l') &x (Nat0.Positive &m')
            (&IH (Nat0.Positive &m') &h)).
Qed.

(* Graph.Directed.Law.layering.bounding.order *)
#[local]
Lemma order
  : \forall {K : \Universe} (l : \List[K]) (n : \Nat0),
      Bounded l n -> (Nat0.Fast.convert.into.nat0 (\cardinality l) <= n)%n0.
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - intros n h.
    ipso (Nat0.Law.order.bottom &n).
  - intros n h.
    lemma step
      : Nat0.Fast.convert.into.nat0 (\cardinality (&x :: &l')%list)
        = \increment (Nat0.Fast.convert.into.nat0 (\cardinality &l')).
    {
      ipso (Nat0.Fast.Law.conversion.incrementation (\cardinality &l')).
    }
    leibniz &step in |- *.
    match &n with | | m end.
    + ex &h quodlibet.
    + lemma climb
        : \forall (a : \Nat0) (b : \Nat0), (a <= b)%n0 -> ((\increment a) <= (\increment b))%n0.
      {
        intros a b ab.
        leibniz
          -> (Nat0.Law.incrementation.specification &a),
          -> (Nat0.Law.incrementation.specification &b)
          in |- *.
        ipso (Nat0.Law.addition.order.monotonicity (Nat0.Positive Nat.One) &a &b &ab).
      }
      match &m with | | m' end.
      * ipso (&climb _ Nat0.Zero (&IH Nat0.Zero &h)).
      * ipso (&climb _ (Nat0.Positive &m') (&IH (Nat0.Positive &m') &h)).
Qed.

End bounding. (* Graph.Directed.Law.layering.bounding *)

(* Graph.Directed.Law.layering.membership *)
#[local]
Lemma membership
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} {V : \Universe} (k : K)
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

Module admitting. (* Graph.Directed.Law.layering.admitting *)

(* Graph.Directed.Law.layering.admitting.step *)
#[local]
Lemma step
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (y : K) (s : \List[K])
      (c : \List[\List[K]]) (N : \List[\List[K]]) (T : Map.Avl K (\List[K])),
      admit g ((y :: s) :: c)%list N T
      = match test.member y g with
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

(* Graph.Directed.Law.layering.admitting.insertion *)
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

(* Graph.Directed.Law.layering.admitting.persistence *)
#[local]
Lemma persistence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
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
      match (test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- n.
        -- ipso (&IH &N &T &v &p &e).
        --
          ipso
          (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &v &p
            (layering.admitting.insertion &T &y (&y :: &s)%list &v &p &n &e)).
      * ipso (&IH &N &T &v &p &e).
Qed.

(* Graph.Directed.Law.layering.admitting.keeping *)
#[local]
Lemma keeping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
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

(* Graph.Directed.Law.layering.admitting.origin *)
#[local]
Lemma origin
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v (\pi_2 (admit g c N T)) = Some p ->
      Map.Avl.find v T = Some p
      \Disjunction (p \in c \Conjunction List.head p = Some v \Conjunction Contains v g
                    \Conjunction Map.Avl.test.member v T = false).
Proof.
  intros K E R O g c.
  match &c with | | q c' by IH end per List.induction.
  - intros N T v p e.
    disj &e, _.
  - intros N T v p e.
    lemma shift
      : (&p \in &c' \Conjunction List.head &p = Some &v \Conjunction Contains &v &g
          \Conjunction Map.Avl.test.member &v &T = false) ->
        &p \in (&q :: &c')%list \Conjunction List.head &p = Some &v \Conjunction Contains &v &g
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
      match (test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- n.
        --
          match (&IH &N &T &v &p &e) with | old | new end.
          ++ disj &old, _.
          ++ ipso (_ \disj (&shift &new)).
        --
          match (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &v &p &e)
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

(* Graph.Directed.Law.layering.admitting.absence *)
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

(* Graph.Directed.Law.layering.admitting.frontier *)
#[local]
Lemma frontier
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]),
      q \in \pi_1 (admit g c N T) ->
      q \in N
      \Disjunction (q \in c
                    \Conjunction \forsome (v : K),
                                    List.head q = Some v \Conjunction Contains v g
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
      match (test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- n.
        --
          match (&IH &N &T &q &h) with | old | new end.
          ++ disj &old, _.
          ++
            match &new with | inside rest end.
            ipso (_ \disj ((_ \disj &inside) \conj &rest)).
        --
          match (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &q &h)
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

(* Graph.Directed.Law.layering.admitting.coverage *)
#[local]
Lemma coverage
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]) (y : K),
      q \in c -> List.head q = Some y -> Contains y g ->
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
      match (test.member &z &g) with | | end |- m.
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
          unfold Contains in &cy.
          leibniz &m in &cy.
          ex &cy quodlibet.
        -- ipso (&IH &N &T &q &y &later &hd &cy).
Qed.

(* Graph.Directed.Law.layering.admitting.retention *)
#[local]
Lemma retention
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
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
      match (test.member &y &g) with | | end |- m.
      * match (Map.Avl.test.member &y &T) with | | end |- n.
        -- ipso (&IH &N &T &q &h).
        --
          ipso
          (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &q
            (_ \disj &h)).
      * ipso (&IH &N &T &q &h).
Qed.

(* Graph.Directed.Law.layering.admitting.queue *)
#[local]
Lemma queue
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (c : \List[\List[K]]) (N : \List[\List[K]])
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
      match (test.member &y &g) with | | end |- m.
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
                (Map.Avl.insert (&y \product (&y :: &s)%list) &T) (&y :: &s)%list ((refl _) \disj _)).
          ++
            let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation &v &y), &f.
            lemma n' : Map.Avl.test.member &v (Map.Avl.insert (&y \product (&y :: &s)%list) &T) = false.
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
              (&IH ((&y :: &s) :: &N)%list (Map.Avl.insert (&y \product (&y :: &s)%list) &T) &v &p &e
                &n').
      * ipso (&IH &N &T &v &p &e &n).
Qed.

End admitting. (* Graph.Directed.Law.layering.admitting *)

(* Graph.Directed.Law.layering.candidacy *)
#[local]
Lemma candidacy
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (F : \List[\List[K]]) (p : \List[K]),
      p \in candidates g F ->
      \forsome (q : \List[K]),
        q \in F
        \Conjunction \forsome (y : K),
                      p = (y :: q)%list \Conjunction \forsome (x : K), List.head q = Some x \Conjunction Edge x y g.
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
              \map (Menge.Ordered.convert.into.list (successors x &g))
        end)
      &p), &h |- d.
  match &d with | introduction q h' end.
  match &h' with | inside m end.
  match &q with | | x s end.
  - ex &m quodlibet.
  - modus aequans
      (List.Law.mapping.membership.specification (\fun (y : &K) . List.Cons y (&x :: &s)%list) &p
        (Menge.Ordered.convert.into.list (successors &x &g))), &m |- d'.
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
          unfold Edge, test.edge in |- *.
          ipso (modus aequans (Menge.Ordered.Law.conversion.membership &y (successors &x &g)), &iny).
Qed.

(* Graph.Directed.Law.layering.offering *)
#[local]
Lemma offering
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (F : \List[\List[K]]) (q : \List[K]) (x : K)
      (y : K),
      q \in F -> List.head q = Some x -> Edge x y g ->
      (y :: q)%list \in candidates g F.
Proof.
  intros K E R O g F q x y inside hd f.
  unfold candidates in |- *.
  match &q with | | x' s end.
  - ex &hd quodlibet.
  - let proof same := Option.Law.some.injectivity &hd.
    leibniz &same in &inside |- *.
    unfold Edge, test.edge in &f.
    let proof listed
      := modus aequans (Menge.Ordered.Law.conversion.membership &y (successors &x &g)), &f.
    let proof mapped
      : (&y :: &x :: &s)%list
          \in (\fun (z : &K) . List.Cons z (&x :: &s)%list)
            \map (Menge.Ordered.convert.into.list (successors &x &g))
      := List.Law.mapping.preservation.membership (\fun (z : &K) . List.Cons z (&x :: &s)%list) &y
          (Menge.Ordered.convert.into.list (successors &x &g)) &listed.
    ipso
      (modus aequans
        (List.Law.binding.membership &F
          (\fun (q : \List[&K]) .
            match q with
            | List.Nil      => List.Nil
            | List.Cons x _ =>
                (\fun (y : &K) . List.Cons y q)
                  \map (Menge.Ordered.convert.into.list (successors x &g))
            end)
          (&y :: &x :: &s)%list),
        (Exists.introduction (&x :: &s)%list (&inside \conj &mapped))).
Qed.

(* A walk of a new entry is a walk of [F] extended by one vertex. *)
(* Graph.Directed.Law.layering.novelty *)
#[local]
Lemma novelty
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (v : K) (p : \List[K]),
      Map.Avl.find v (\pi_2 (admit g (candidates g F) List.Nil T)) = Some p ->
      Map.Avl.test.member v T = false ->
      \forsome (q : \List[K]),
        q \in F \Conjunction p = (v :: q)%list
        \Conjunction \forsome (x : K), List.head q = Some x \Conjunction Edge x v g.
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

Module growth. (* Graph.Directed.Law.layering.growth *)

(* Graph.Directed.Law.layering.growth.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Directed K) (F : \List[\List[K]])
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
        ipso
          ((Identity.reflexivity _) \conj ((&cv \conj (&exv \conj &bq)) \conj &botq)).
Qed.

(* Graph.Directed.Law.layering.growth.leastness *)
#[local]
Lemma leastness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Directed K) (F : \List[\List[K]])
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
    lemma missing : \neg Bounded &r (Nat0.Positive &j).
    {
      unfold (\neg _) in |- *.
      intro b.
      let proof mem := &near &r &v &br &hr &botr &b.
      leibniz &nv in &mem.
      ex &mem quodlibet.
    }
    ipso (layering.bounding.exchange &r &n (Nat0.Positive &j) &q &v &bound &missing &bq).
Qed.

(* Graph.Directed.Law.layering.growth.front *)
#[local]
Lemma front
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (F : \List[\List[K]])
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

(* Graph.Directed.Law.layering.growth.nearness *)
#[local]
Lemma nearness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Directed K) (F : \List[\List[K]])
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
        ipso (&near (&v :: [])%list &v &br (Identity.reflexivity _) &botr I).
      }
      ipso (layering.admitting.keeping &g (candidates &g &F) List.Nil &T &v &inside).
    + match &br with | cv rest end.
      match &rest with | wv bw end.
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

(* Graph.Directed.Law.layering.growth.openness *)
#[local]
Lemma openness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (F : \List[\List[K]])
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

End growth. (* Graph.Directed.Law.layering.growth *)

(* A layer that adds a vertex leaves one vertex fewer unreached. *)
(* Graph.Directed.Law.layering.shrinkage *)
#[local]
Lemma shrinkage
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (q : \List[K]) (n : \Nat0),
      Bounded (unreached g T) (\increment n) ->
      q \in \pi_1 (admit g (candidates g F) List.Nil T) ->
      Bounded (unreached g (\pi_2 (admit g (candidates g F) List.Nil T))) n.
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
    lemma inw : &w \in vertices &g.
    {
      ipso (modus aequans (vertices.membership &w &g), &cw).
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
        (vertices &g) &w &n &sub &inw &qw &q'w &b).
Qed.

Module unfolding. (* Graph.Directed.Law.layering.unfolding *)

(* Graph.Directed.Law.layering.unfolding.emptiness *)
#[local]
Lemma emptiness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (p : \Nat) (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive p) List.Nil T = T.
Proof.
  intros K E R O g p T.
  match &p with | | p' end.
  - quod idem est.
  - quod idem est.
Qed.

(* Graph.Directed.Law.layering.unfolding.last *)
#[local]
Lemma last
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (q : \List[K]) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive Nat.One) (q :: F)%list T
      = \pi_2 (admit g (candidates g (q :: F)%list) List.Nil T).
Proof.
  intros K E R O g q F T.
  quod idem est.
Qed.

(* Graph.Directed.Law.layering.unfolding.next *)
#[local]
Lemma next
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (p : \Nat) (q : \List[K])
      (F : \List[\List[K]]) (T : Map.Avl K (\List[K])),
      layers g (Nat0.Positive (Nat.Successor p)) (q :: F)%list T
      = match admit g (candidates g (q :: F)%list) List.Nil T with
        | N \product T' => layers g (Nat0.Positive p) N T'
        end.
Proof.
  intros K E R O g p q F T.
  quod idem est.
Qed.

End unfolding. (* Graph.Directed.Law.layering.unfolding *)

(* What the layers from a sound start end with: sound, least, closed, and
 * holding every key of the start.
 *)
(* Graph.Directed.Law.layering.loop *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Directed K) (p : \Nat) (F : \List[\List[K]])
      (T : Map.Avl K (\List[K])) (j : \Nat),
      Sound u g T -> Least u g T -> Front F T (Nat0.Positive j) -> Near u g T (Nat0.Positive j) ->
      Open g F T ->
      (\forall (q : \List[K]), q \in F -> Bounded (unreached g T) (Nat0.Positive p)) ->
      Sound u g (layers g (Nat0.Positive p) F T) \Conjunction Least u g (layers g (Nat0.Positive p) F T)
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
                    &y (vertices &g)),
                  ((modus aequans (vertices.membership &y &g), &cy) \conj &kept)).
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
            Bounded
              (unreached &g
                (\pi_2 (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)))
              (Nat0.Positive &p').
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

(* Graph.Directed.Law.layering.beginning *)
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
(* Graph.Directed.Law.layering.result *)
#[local]
Lemma result
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (g : Directed K),
      Sound u g (reached u g) \Conjunction Least u g (reached u g) \Conjunction Closed g (reached u g)
      \Conjunction (Contains u g -> Map.Avl.test.member u (reached u g) = true).
Proof.
  intros K E R O u g.
  unfold reached in |- *.
  match (test.member &u &g) with | | end |- m.
  - lemma start : Bounded (vertices &g) (Nat0.Fast.convert.into.nat0 (\cardinality &g)).
    {
      leibniz (counting.vertices.specification &g) in |- *.
      ipso (arranging.bounding.length (vertices &g)).
    }
    lemma inu : &u \in vertices &g.
    {
      ipso (modus aequans (vertices.membership &u &g), &m).
    }
    match (Nat0.Fast.convert.into.nat0 (\cardinality &g)) with | | p end |- ev.
    + ex (layering.bounding.emptiness (vertices &g) &u &start &inu) quodlibet.
    + lemma s0 : Sound &u &g (Map.Avl.insert (&u \product (&u :: [])%list) \empty).
      {
        unfold Sound in |- *.
        intros v p0 e.
        match (layering.beginning &u &v &p0 &e) with | vu pu end.
        leibniz
          -> &vu,
          -> &pu
          in |- *.
        ipso ((refl _) \conj ((&m \conj (I \conj I)) \conj (refl _))).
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
          + ipso I.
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
          + ipso I.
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
            Bounded
              (unreached &g (Map.Avl.insert (&u \product (&u :: [])%list) \empty))
              (Nat0.Positive &p).
      {
        intros q inq.
        ipso
          (arranging.bounding.filtering
            (\fun (x : &K) .
              \not (Map.Avl.test.member x
                  (Map.Avl.insert (&u \product (&u :: [])%list) \empty)))
            (vertices &g) (Nat0.Positive &p) &start).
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
          (&l \conj (&closed \conj (\fun (_ : Contains &u &g) . &keep &u &inside)))).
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
          unfold Contains in &cu.
          leibniz &m in &cu.
          ex &cu quodlibet.
Qed.

(* In a closed table holding [u], every walk from [u] ends at a key. *)
(* Graph.Directed.Law.layering.completeness *)
#[local]
Lemma completeness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K)
      (g : Directed K)
      (T : Map.Avl K (\List[K])),
      Closed g T -> (Contains u g -> Map.Avl.test.member u T = true) ->
      \forall (r : \List[K]) (v : K),
        Back r g -> List.head r = Some v -> bottom r = Some u -> Map.Avl.test.member v T = true.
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
    + let proof mw := &IH &w &b' (Identity.reflexivity _) &br.
      match (modus aequans (layering.membership &w &T), &mw) with | introduction p f end.
      ipso (&closed &w &p &x &f &e &cx).
Qed.

End layering. (* Graph.Directed.Law.layering *)

Module distances. (* Graph.Directed.Law.distances *)

(* Graph.Directed.Law.distances.soundness *)
Theorem soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K) (d : \Nat0.Fast),
      Map.Avl.find v (distances u g) = Some d ->
      \forsome (l : \List[K]),
        Walk l g \Conjunction List.head l = Some u \Conjunction List.last l = Some v
        \Conjunction \cardinality l = (\increment d).
Proof.
  intros K E R O u v g d e.
  unfold distances in &e.
  leibniz (Map.Avl.Law.mapping.search stretch &v (reached &u &g)) in &e.
  match (layering.result &u &g) with | sound _ end.
  match (Map.Avl.find &v (reached &u &g)) with | | p end |- f.
  - ex &e quodlibet.
  - unfold (_ \map _), Option_functor, Option.map in &e.
    let proof dp := Option.Law.some.injectivity &e.
    match (&sound &v &p &f) with | hp rest end.
    match &rest with | bp botp end.
    match (walking.forward &g &p &u &v &bp &hp &botp) with | w rest' end.
    match &rest' with | hl ll end.
    exists (List.reverse &p).
    divide et impera.
    + ipso &w.
    + divide et impera.
      * ipso &hl.
      * divide et impera.
        -- ipso &ll.
        --
          leibniz (walking.length &p) in |- *.
          match &p with | | x p' end.
          ++ ex &hp quodlibet.
          ++
            leibniz (symm &dp) in |- *.
            quod idem est.
Qed.

(* Graph.Directed.Law.distances.minimality *)
Theorem minimality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K) (d : \Nat0.Fast)
      (l : \List[K]),
      Map.Avl.find v (distances u g) = Some d ->
      Walk l g -> List.head l = Some u -> List.last l = Some v ->
      (d < \cardinality l)%nat0_fast.
Proof.
  intros K E R O u v g d l e w hl ll.
  unfold distances in &e.
  leibniz (Map.Avl.Law.mapping.search stretch &v (reached &u &g)) in &e.
  match (layering.result &u &g) with | sound rest end.
  match &rest with | least _ end.
  match (Map.Avl.find &v (reached &u &g)) with | | p end |- f.
  - ex &e quodlibet.
  - unfold (_ \map _), Option_functor, Option.map in &e.
    let proof dp := Option.Law.some.injectivity &e.
    match (walking.backward &g &l &u &v &w &hl &ll) with | br rest' end.
    match &rest' with | hr botr end.
    let proof bound
      := &least &v &p &f (List.reverse &l) &br &hr &botr
          (Nat0.Fast.convert.into.nat0 (\cardinality &l))
          (layering.bounding.reversal &l (Nat0.Fast.convert.into.nat0 (\cardinality &l))
            (arranging.bounding.length &l)).
    let proof order
      := layering.bounding.order &p (Nat0.Fast.convert.into.nat0 (\cardinality &l)) &bound.
    match (&sound &v &p &f) with | hp _ end.
    match &p with | | x p' end.
    + ex &hp quodlibet.
    + lemma step
        : Nat0.Fast.convert.into.nat0 (\cardinality (&x :: &p')%list)
          = \increment (Nat0.Fast.convert.into.nat0 &d).
      {
        leibniz (symm &dp) in |- *.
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

(* Graph.Directed.Law.distances.failure *)
Theorem failure
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K),
      Map.Avl.find v (distances u g) = None
      \Biconditional \neg (\forsome (l : \List[K]), Walk l g \Conjunction List.head l = Some u \Conjunction List.last l = Some v).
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
      unfold (\neg _) in |- *.
      intro h.
      match &h with | introduction l h' end.
      match &h' with | w rest'' end.
      match &rest'' with | hl ll end.
      match (walking.backward &g &l &u &v &w &hl &ll) with | br rest3 end.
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
      ex (&n (Exists.introduction (List.reverse &p) (walking.forward &g &p &u &v &bp &hp &botp)))
        quodlibet.
Qed.

End distances. (* Graph.Directed.Law.distances *)

Module lengthening. (* Graph.Directed.Law.lengthening *)

Module fitting. (* Graph.Directed.Law.lengthening.fitting *)

(* Graph.Directed.Law.lengthening.fitting.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} (a : \List[K]) (b : \List[K]),
      fits a b = true -> \forall (n : \Nat0), Bounded b n -> Bounded a n.
Proof.
  intros K a.
  match &a with | | x a' by IH end per List.induction.
  - intros b h n bb.
    ipso I.
  - intros b h n bb.
    match &b with | | y b' end.
    + ex &h quodlibet.
    + match &n with | | p end.
      * ex &bb quodlibet.
      * match &p with | | p' end.
        -- ipso (&IH &b' &h Nat0.Zero &bb).
        -- ipso (&IH &b' &h (Nat0.Positive &p') &bb).
Qed.

(* Graph.Directed.Law.lengthening.fitting.totality *)
#[local]
Lemma totality
  : \forall {K : \Universe} (a : \List[K]) (b : \List[K]), fits a b = false -> fits b a = true.
Proof.
  intros K a.
  match &a with | | x a' by IH end per List.induction.
  - quod est absurdum.
  - intros b h.
    match &b with | | y b' end.
    + quod idem est.
    + ipso (&IH &b' &h).
Qed.

End fitting. (* Graph.Directed.Law.lengthening.fitting *)

(* Graph.Directed.Law.lengthening.stepping *)
#[local]
Lemma stepping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (v : K) (x : K)
      (s : \List[K]) (done : \List[\List[K]]) (best : \List[K]),
      feeder g v ((x :: s) :: done)%list best
      = match Menge.Ordered.test.member v (successors x g) with
        | false => feeder g v done best
        | true  =>
            match fits (x :: s)%list best with
            | true  => feeder g v done best
            | false => feeder g v done (x :: s)%list
            end
        end.
Proof.
  intros K E R O g v x s done best.
  quod idem est.
Qed.

(* What [feeder] answers is [best] or a walk of [done] into [v], no shorter than
 * [best] and than every walk of [done] into [v].
 *)
(* Graph.Directed.Law.lengthening.feeding *)
#[local]
Lemma feeding
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (v : K)
      (done : \List[\List[K]]) (best : \List[K]),
      (feeder g v done best = best
        \Disjunction (feeder g v done best \in done
                      \Conjunction \forsome (x : K), List.head (feeder g v done best) = Some x \Conjunction Edge x v g))
      \Conjunction (\forall (n : \Nat0), Bounded (feeder g v done best) n -> Bounded best n)
      \Conjunction (\forall (q : \List[K]) (x : K),
                      q \in done -> List.head q = Some x -> Edge x v g ->
                      \forall (n : \Nat0), Bounded (feeder g v done best) n -> Bounded q n).
Proof.
  intros K E R O g v done.
  match &done with | | q0 done' by IH end per List.induction.
  - intro best.
    divide et impera.
    + ipso ((refl &best) \disj _).
    + divide et impera.
      * ut supra.
      * intros q x inq.
        ex &inq quodlibet.
  - intro best.
    match &q0 with | | x0 s end.
    + match (&IH &best) with | first rest end.
      match &rest with | second third end.
      divide et impera.
      * match &first with | same | inside end.
        -- disj &same, _.
        --
          match &inside with | ins rest' end.
          ipso (_ \disj ((_ \disj &ins) \conj &rest')).
      * divide et impera.
        -- ipso &second.
        --
          intros q x inq hq exv.
          match &inq with | same | later end.
          ++
            leibniz &same in &hq.
            ex &hq quodlibet.
          ++ ipso (&third &q &x &later &hq &exv).
    + leibniz (lengthening.stepping &g &v &x0 &s &done' &best) in |- *.
      match (Menge.Ordered.test.member &v (successors &x0 &g)) with | | end |- m.
      * match (fits (&x0 :: &s)%list &best) with | | end |- fq.
        --
          match (&IH &best) with | first rest end.
          match &rest with | second third end.
          divide et impera.
          ++
            match &first with | same | inside end.
            ** disj &same, _.
            **
              match &inside with | ins rest' end.
              ipso (_ \disj ((_ \disj &ins) \conj &rest')).
          ++
            divide et impera.
            ** ipso &second.
            **
              intros q x inq hq exv n bound.
              match &inq with | same | later end.
              --- leibniz &same in |- *.
                ipso
                  (lengthening.fitting.soundness (&x0 :: &s)%list &best &fq &n
                    (&second &n &bound)).
              --- ipso (&third &q &x &later &hq &exv &n &bound).
        --
          match (&IH (&x0 :: &s)%list) with | first rest end.
          match &rest with | second third end.
          lemma back
            : \forall (n : \Nat0),
                Bounded (feeder &g &v &done' (&x0 :: &s)%list) n -> Bounded &best n.
          {
            intros n bound.
            ipso
              (lengthening.fitting.soundness &best (&x0 :: &s)%list
                (lengthening.fitting.totality (&x0 :: &s)%list &best &fq) &n (&second &n &bound)).
          }
          divide et impera.
          ++
            match &first with | same | inside end.
            **
              leibniz &same in |- *.
              ipso
                (_ \disj
                  (((refl _) \disj _) \conj
                    (Exists.introduction &x0 ((Identity.reflexivity _) \conj &m)))).
            **
              match &inside with | ins rest' end.
              ipso (_ \disj ((_ \disj &ins) \conj &rest')).
          ++
            divide et impera.
            ** ipso &back.
            **
              intros q x inq hq exv n bound.
              match &inq with | same | later end.
              --- leibniz &same in |- *.
                ipso (&second &n &bound).
              --- ipso (&third &q &x &later &hq &exv &n &bound).
      * match (&IH &best) with | first rest end.
        match &rest with | second third end.
        divide et impera.
        --
          match &first with | same | inside end.
          ++ disj &same, _.
          ++
            match &inside with | ins rest' end.
            ipso (_ \disj ((_ \disj &ins) \conj &rest')).
        --
          divide et impera.
          ++ ipso &second.
          ++
            intros q x inq hq exv.
            match &inq with | same | later end.
            **
              leibniz &same in &hq.
              let proof xx := Option.Law.some.injectivity &hq.
              leibniz &xx in &m.
              unfold Edge, test.edge in &exv.
              leibniz &m in &exv.
              ex &exv quodlibet.
            ** ipso (&third &q &x &later &hq &exv).
Qed.

(* What [tallest] answers is [best] or a list of [done], no shorter than [best]
 * and than every list of [done].
 *)
(* Graph.Directed.Law.lengthening.tallness *)
#[local]
Lemma tallness
  : \forall {K : \Universe} (done : \List[\List[K]]) (best : \List[K]),
      (tallest done best = best \Disjunction tallest done best \in done)
      \Conjunction (\forall (n : \Nat0), Bounded (tallest done best) n -> Bounded best n)
      \Conjunction (\forall (q : \List[K]),
                      q \in done ->
                      \forall (n : \Nat0), Bounded (tallest done best) n -> Bounded q n).
Proof.
  intros K done.
  match &done with | | q0 done' by IH end per List.induction.
  - intro best.
    divide et impera.
    + ipso ((refl &best) \disj _).
    + divide et impera.
      * ut supra.
      * intros q inq.
        ex &inq quodlibet.
  - intro best.
    lemma step
      : tallest (&q0 :: &done')%list &best
        = match fits &q0 &best with
          | true  => tallest &done' &best
          | false => tallest &done' &q0
          end.
    {
      quod idem est.
    }
    leibniz &step in |- *.
    match (fits &q0 &best) with | | end |- fq.
    + match (&IH &best) with | first rest end.
      match &rest with | second third end.
      divide et impera.
      * match &first with | same | inside end.
        -- disj &same, _.
        -- ipso (_ \disj (_ \disj &inside)).
      * divide et impera.
        -- ipso &second.
        --
          intros q inq n bound.
          match &inq with | same | later end.
          ++
            leibniz &same in |- *.
            ipso (lengthening.fitting.soundness &q0 &best &fq &n (&second &n &bound)).
          ++ ipso (&third &q &later &n &bound).
    + match (&IH &q0) with | first rest end.
      match &rest with | second third end.
      divide et impera.
      * match &first with | same | inside end.
        --
          leibniz &same in |- *.
          ipso (_ \disj ((refl _) \disj _)).
        -- ipso (_ \disj (_ \disj &inside)).
      * divide et impera.
        --
          intros n bound.
          ipso
            (lengthening.fitting.soundness &best &q0 (lengthening.fitting.totality &q0 &best &fq) &n
              (&second &n &bound)).
        --
          intros q inq n bound.
          match &inq with | same | later end.
          ++
            leibniz &same in |- *.
            ipso (&second &n &bound).
          ++ ipso (&third &q &later &n &bound).
Qed.

(* In a topological order, a vertex with an edge to [b] stands before [b]. *)
(* Graph.Directed.Law.lengthening.precedence *)
#[local]
Lemma precedence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (order : \List[K])
      (a : K) (b : K) (l1 : \List[K]) (l2 : \List[K]),
      Topological order g -> Edge a b g -> order = (l1 ++ b :: l2)%list -> a \in l1.
Proof.
  intros K E R O g order a b l1 l2 h f e.
  match &h with | covered ordered end.
  let proof inside := modus aequans (&covered &a), (arranging.origin &a &b &g &f).
  leibniz &e in &inside.
  modus aequans (List.Law.membership.distributivity.over.concatenation &a &l1 (&b :: &l2)%list),
    &inside |- d.
  match &d with | left | right end.
  - ipso &left.
  - match (&ordered &l1 &b &l2 &e) with | _ none end.
    ex (&none &a &right &f) quodlibet.
Qed.

(* The walks [chain] puts before [done], one for each vertex, read backward,
 * each no shorter than any walk to its vertex.
 *)
(* Graph.Directed.Law.lengthening.chaining *)
#[local]
Lemma chaining
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (order : \List[K])
      (rest : \List[K]) (P : \List[K]) (D : \List[\List[K]]),
      Topological order g -> order = (P ++ rest)%list ->
      (\forall (q : \List[K]), q \in D -> Back q g) ->
      (\forall (x : K), x \in P ->
        \forsome (q : \List[K]), q \in D \Conjunction List.head q = Some x) ->
      (\forall (q : \List[K]),
        q \in D ->
        \forall (r : \List[K]),
          Back r g -> List.head r = List.head q -> \forall (n : \Nat0), Bounded q n -> Bounded r n) ->
      (\forall (q : \List[K]), q \in chain g rest D -> Back q g)
      \Conjunction (\forall (x : K), x \in order ->
                      \forsome (q : \List[K]), q \in chain g rest D \Conjunction List.head q = Some x)
      \Conjunction (\forall (q : \List[K]),
                      q \in chain g rest D ->
                      \forall (r : \List[K]),
                        Back r g -> List.head r = List.head q ->
                        \forall (n : \Nat0), Bounded q n -> Bounded r n).
Proof.
  intros K E R O g order rest.
  match &rest with | | v rest' by IH end per List.induction.
  - intros P D t e backs entries longest.
    divide et impera.
    + ipso &backs.
    + divide et impera.
      * intros x inx.
        leibniz
          -> &e,
          -> (List.Law.concatenation.right.identity &P)
          in &inx.
        ipso (&entries &x &inx).
      * ipso &longest.
  - intros P D t e backs entries longest.
    match (lengthening.feeding &g &v &D List.Nil) with | first rest end.
    match &rest with | second third end.
    lemma inv : &v \in &order.
    {
      leibniz &e in |- *.
      ipso
        (modus aequans
          (List.Law.membership.distributivity.over.concatenation &v &P (&v :: &rest')%list),
          (_ \disj ((refl &v) \disj _))).
    }
    let proof t' := &t.
    match &t' with | covered _ end.
    let proof cv := modus aequans (&covered &v), &inv.
    lemma backs'
      : \forall (q : \List[&K]),
          q \in ((&v :: feeder &g &v &D List.Nil) :: &D)%list -> Back q &g.
    {
      intros q inq.
      match &inq with | same | later end.
      - leibniz &same in |- *.
        match &first with | none | some end.
        + leibniz &none in |- *.
          ipso (&cv \conj (I \conj I)).
        + match &some with | ins h end.
          match &h with | introduction x h' end.
          match &h' with | hx exv end.
          let proof bf := &backs (feeder &g &v &D List.Nil) &ins.
          match (feeder &g &v &D List.Nil) with | | x' f' end |- ef.
          * ipso (&cv \conj (I \conj I)).
          * let proof xx := Option.Law.some.injectivity &hx.
            leibniz &xx in &bf |- *.
            ipso (&cv \conj (&exv \conj &bf)).
      - ipso (&backs &q &later).
    }
    lemma entries'
      : \forall (x : &K),
          x \in (&P ++ &v :: [])%list ->
          \forsome (q : \List[&K]),
            q \in ((&v :: feeder &g &v &D List.Nil) :: &D)%list
            \Conjunction List.head q = Some x.
    {
      intros x inx.
      modus aequans
        (List.Law.membership.distributivity.over.concatenation &x &P (&v :: [])%list), &inx |- d.
      match &d with | inp | inv' end.
      - match (&entries &x &inp) with | introduction q h end.
        match &h with | inq hq end.
        exists &q.
        ipso ((_ \disj &inq) \conj &hq).
      - match &inv' with | same | none end.
        + leibniz &same in |- *.
          exists (&v :: feeder &g &v &D List.Nil)%list.
          ipso (((refl _) \disj _) \conj (Identity.reflexivity _)).
        + ex &none quodlibet.
    }
    lemma longest'
      : \forall (q : \List[&K]),
          q \in ((&v :: feeder &g &v &D List.Nil) :: &D)%list ->
          \forall (r : \List[&K]),
            Back r &g -> List.head r = List.head q ->
            \forall (n : \Nat0), Bounded q n -> Bounded r n.
    {
      intros q inq.
      match &inq with | same | later end.
      - leibniz &same in |- *.
        intros r br hr n bound.
        match &r with | | v' r' end.
        + ipso I.
        + match &n with | | p end.
          * ex &bound quodlibet.
          * match &r' with | | x r'' end.
            --
              match &p with | | p' end.
              ++ ipso I.
              ++ ipso I.
            --
              match &br with | _ rest'' end.
              match &rest'' with | exv' br' end.
              let proof vv := Option.Law.some.injectivity &hr.
              leibniz &vv in &exv'.
              lemma inp : &x \in &P.
              {
                ipso (lengthening.precedence &g &order &x &v &P &rest' &t &exv' &e).
              }
              match (&entries &x &inp) with | introduction qx h end.
              match &h with | inqx hqx end.
              lemma step
                : \forall (m : \Nat0),
                    Bounded (feeder &g &v &D List.Nil) m -> Bounded (&x :: &r'')%list m.
              {
                intros m bm.
                ipso
                  (&longest &qx &inqx (&x :: &r'')%list &br' (symm &hqx) &m
                    (&third &qx &x &inqx &hqx &exv' &m &bm)).
              }
              match &p with | | p' end.
              ++ ipso (&step Nat0.Zero &bound).
              ++ ipso (&step (Nat0.Positive &p') &bound).
      - ipso (&longest &q &later).
    }
    lemma e' : &order = ((&P ++ &v :: []) ++ &rest')%list.
    {
      leibniz (List.Law.concatenation.associativity &P (&v :: [])%list &rest') in |- *.
      ipso &e.
    }
    ipso
      (&IH (&P ++ &v :: [])%list ((&v :: feeder &g &v &D List.Nil) :: &D)%list &t &e' &backs'
        &entries' &longest').
Qed.

End lengthening. (* Graph.Directed.Law.lengthening *)

Module paths. (* Graph.Directed.Law.paths *)

Module shortest. (* Graph.Directed.Law.paths.shortest *)

(* Graph.Directed.Law.paths.shortest.soundness *)
Theorem soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K) (l : \List[K]),
      path.shortest u v g = Some l ->
      Walk l g \Conjunction List.head l = Some u \Conjunction List.last l = Some v.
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
    ipso (walking.forward &g &p &u &v &bp &hp &botp).
Qed.

(* Graph.Directed.Law.paths.shortest.minimality *)
Theorem minimality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K) (l : \List[K])
      (l' : \List[K]),
      path.shortest u v g = Some l ->
      Walk l' g -> List.head l' = Some u -> List.last l' = Some v ->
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
    match (walking.backward &g &l' &u &v &w &hl &ll) with | br rest' end.
    match &rest' with | hr botr end.
    let proof bound
      := &least &v &p &f (List.reverse &l') &br &hr &botr
          (Nat0.Fast.convert.into.nat0 (\cardinality &l'))
          (layering.bounding.reversal &l' (Nat0.Fast.convert.into.nat0 (\cardinality &l'))
            (arranging.bounding.length &l')).
    let proof order
      := layering.bounding.order (List.reverse &p) (Nat0.Fast.convert.into.nat0 (\cardinality &l'))
          (layering.bounding.reversal &p (Nat0.Fast.convert.into.nat0 (\cardinality &l')) &bound).
    ipso
      (modus aequans
        (Nat0.Fast.Law.conversion.reflexive.order (\cardinality (List.reverse &p)) (\cardinality &l')),
        &order).
Qed.

(* Graph.Directed.Law.paths.shortest.failure *)
Theorem failure
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Directed K),
      path.shortest u v g = None
      \Biconditional \neg (\forsome (l : \List[K]), Walk l g \Conjunction List.head l = Some u \Conjunction List.last l = Some v).
Proof.
  intros K E R O u v g.
  lemma same : path.shortest &u &v &g = None \Biconditional Map.Avl.find &v (distances &u &g) = None.
  {
    unfold path.shortest, distances in |- *.
    leibniz (Map.Avl.Law.mapping.search stretch &v (reached &u &g)) in |- *.
    match (Map.Avl.find &v (reached &u &g)) with | | p end.
    - unfold (_ \map _), Option_functor, Option.map in |- *.
      divide et impera.
      + intro h.
        quod idem est.
      + intro h.
        quod idem est.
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

End shortest. (* Graph.Directed.Law.paths.shortest *)

Module longest. (* Graph.Directed.Law.paths.longest *)

(* What [chain] answers along a topological order, from no walk at all. *)
(* Graph.Directed.Law.paths.longest.start *)
#[local]
Lemma start
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K)
      (order : \List[K]),
      Topological order g ->
      (\forall (q : \List[K]), q \in chain g order List.Nil -> Back q g)
      \Conjunction (\forall (x : K), x \in order ->
                      \forsome (q : \List[K]), q \in chain g order List.Nil \Conjunction List.head q = Some x)
      \Conjunction (\forall (q : \List[K]),
                      q \in chain g order List.Nil ->
                      \forall (r : \List[K]),
                        Back r g -> List.head r = List.head q ->
                        \forall (n : \Nat0), Bounded q n -> Bounded r n).
Proof.
  intros K E R O g order t.
  lemma backs : \forall (q : \List[&K]), q \in @List.Nil (\List[&K]) -> Back q &g.
  {
    quod est absurdum.
  }
  lemma entries
    : \forall (x : &K),
        x \in @List.Nil &K ->
        \forsome (q : \List[&K]), q \in @List.Nil (\List[&K]) \Conjunction List.head q = Some x.
  {
    quod est absurdum.
  }
  lemma longest
    : \forall (q : \List[&K]),
        q \in @List.Nil (\List[&K]) ->
        \forall (r : \List[&K]),
          Back r &g -> List.head r = List.head q -> \forall (n : \Nat0), Bounded q n -> Bounded r n.
  {
    quod est absurdum.
  }
  ipso
    (lengthening.chaining &g &order &order List.Nil List.Nil &t (Identity.reflexivity _) &backs
      &entries &longest).
Qed.

(* Graph.Directed.Law.paths.longest.soundness *)
Theorem soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (l : \List[K]),
      path.longest g = Some l -> Walk l g.
Proof.
  intros K E R O g l e.
  unfold path.longest in &e.
  match (sort.topological &g) with | | order end |- s.
  - let proof e'
      : @None (\List[&K]) = Some &l
      := &e.
    ex &e' quodlibet.
  - let proof e'
      : Some (List.reverse (tallest (chain &g &order List.Nil) List.Nil)) = Some &l
      := &e.
    leibniz (symm (Option.Law.some.injectivity &e')) in |- *.
    let proof t := sorting.topological.soundness &g &order &s.
    match (paths.longest.start &g &order &t) with | backs _ end.
    match (lengthening.tallness (chain &g &order List.Nil) List.Nil) with | first _ end.
    match &first with | none | inside end.
    + leibniz &none in |- *.
      ipso I.
    + lemma b
        : Back
            (List.reverse (List.reverse (tallest (chain &g &order List.Nil) List.Nil))) &g.
      {
        leibniz (List.Law.reversal.involution (tallest (chain &g &order List.Nil) List.Nil)) in |- *.
        ipso (&backs (tallest (chain &g &order List.Nil) List.Nil) &inside).
      }
      ipso
        (modus aequans
          (walking.reversal &g (List.reverse (tallest (chain &g &order List.Nil) List.Nil))),
          &b).
Qed.

(* Graph.Directed.Law.paths.longest.maximality *)
Theorem maximality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K) (l : \List[K]) (l' : \List[K]),
      path.longest g = Some l -> Walk l' g -> (\cardinality l' <= \cardinality l)%nat0_fast.
Proof.
  intros K E R O g l l' e w.
  unfold path.longest in &e.
  match (sort.topological &g) with | | order end |- s.
  - let proof e'
      : @None (\List[&K]) = Some &l
      := &e.
    ex &e' quodlibet.
  - let proof e'
      : Some (List.reverse (tallest (chain &g &order List.Nil) List.Nil)) = Some &l
      := &e.
    leibniz (symm (Option.Law.some.injectivity &e')) in |- *.
    leibniz (walking.length (tallest (chain &g &order List.Nil) List.Nil)) in |- *.
    let proof t := sorting.topological.soundness &g &order &s.
    let proof t' := &t.
    match &t' with | covered _ end.
    match (paths.longest.start &g &order &t) with | _ rest end.
    match &rest with | entries longest end.
    match (lengthening.tallness (chain &g &order List.Nil) List.Nil) with | _ rest' end.
    match &rest' with | _ third end.
    match &l' with | | y l'' end.
    + ipso
        (modus aequans
          (Nat0.Fast.Law.conversion.reflexive.order Nat0.Fast.Zero
            (\cardinality (tallest (chain &g &order List.Nil) List.Nil))),
          (Nat0.Law.order.bottom _)).
    + lemma final : \forsome (v : &K), List.last (&y :: &l'')%list = Some v.
      {
        leibniz (walking.last (&y :: &l'')%list) in |- *.
        lemma re : List.reverse (&y :: &l'')%list = (List.reverse &l'' ++ &y :: [])%list.
        {
          ipso (List.Law.appending.specification (List.reverse &l'') &y).
        }
        leibniz &re in |- *.
        match (List.reverse &l'') with | | z m end.
        - exists &y.
          quod idem est.
        - exists &z.
          quod idem est.
      }
      match &final with | introduction v lv end.
      match (walking.backward &g (&y :: &l'')%list &y &v &w (Identity.reflexivity _) &lv)
        with | br rest3 end.
      match &rest3 with | hr _ end.
      lemma cv : Contains &v &g.
      {
        match (List.reverse (&y :: &l'')%list) with | | v' r' end |- er.
        - ex &hr quodlibet.
        - match &br with | cv' _ end.
          leibniz (Option.Law.some.injectivity &hr) in &cv'.
          ipso &cv'.
      }
      match (&entries &v (modus aequans (&covered &v), &cv)) with | introduction q h end.
      match &h with | inq hq end.
      let proof hrq
        : List.head (List.reverse (&y :: &l'')%list) = List.head &q
        := trans &hr, (symm &hq).
      let proof bound
        := &longest &q &inq (List.reverse (&y :: &l'')%list) &br &hrq
            (Nat0.Fast.convert.into.nat0
              (\cardinality (tallest (chain &g &order List.Nil) List.Nil)))
            (&third &q &inq
              (Nat0.Fast.convert.into.nat0
                (\cardinality (tallest (chain &g &order List.Nil) List.Nil)))
              (arranging.bounding.length (tallest (chain &g &order List.Nil) List.Nil))).
      let proof below
        := layering.bounding.order (List.reverse (&y :: &l'')%list)
            (Nat0.Fast.convert.into.nat0
              (\cardinality (tallest (chain &g &order List.Nil) List.Nil)))
            &bound.
      leibniz (walking.length (&y :: &l'')%list) in &below.
      ipso
        (modus aequans
          (Nat0.Fast.Law.conversion.reflexive.order (\cardinality (&y :: &l'')%list)
            (\cardinality (tallest (chain &g &order List.Nil) List.Nil))),
          &below).
Qed.

(* Graph.Directed.Law.paths.longest.failure *)
Theorem failure
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Directed K),
      path.longest g = None \Biconditional \neg Acyclic g.
Proof.
  intros K E R O g.
  lemma same : path.longest &g = None \Biconditional sort.topological &g = None.
  {
    unfold path.longest in |- *.
    match (sort.topological &g) with | | order end.
    - divide et impera.
      + intro h.
        quod idem est.
      + intro h.
        quod idem est.
    - divide et impera.
      + intro h.
        let proof h'
          : Some (List.reverse (tallest (chain &g &order List.Nil) List.Nil)) = None
          := &h.
        ex &h' quodlibet.
      + quod est absurdum.
  }
  divide et impera.
  - intro e.
    ipso (modus aequans (sorting.topological.failure &g), (modus aequans &same, &e)).
  - intro n.
    ipso (modus aequans &same, (modus aequans (sorting.topological.failure &g), &n)).
Qed.

End longest. (* Graph.Directed.Law.paths.longest *)

End paths. (* Graph.Directed.Law.paths *)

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
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (g : Directed K),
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

End Law2. (* Graph.Directed.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Graph.Directed.Law *)

End Directed. (* Graph.Directed *)

#[export]
Abbreviation Directed := Directed.T.

End Graph. (* Graph *)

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
