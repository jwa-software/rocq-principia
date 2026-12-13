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
From Principia Require Import Types.Collection.Graph.Directed.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Ordered.
From Principia Require Import Types.Collection.Menge.Ordered.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Module Graph. (* Graph *)

Module Directed. (* Graph.Directed *)

(* The searches of a graph from a vertex. *)
Module Search. (* Graph.Directed.Search *)

(* Depth-first search: the successors of a vertex are visited before the
 * vertices left from earlier.
 *)
Module Depth. (* Graph.Directed.Search.Depth *)

(* The vertices of [g] that [s] does not hold, counted. *)
(* Graph.Directed.Search.Depth.unvisited *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> Menge.Ordered K -> \Nat0]
 *)
#[local]
Definition unvisited
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Graph.Directed K) (s : Menge.Ordered K) .
  Nat0.Fast.convert.into.nat0
    (List.count (\fun (v : K) . \not (Menge.Ordered.test.member v s)) (Graph.Directed.vertices g)).

(* What every step of the search lowers. *)
(* Graph.Directed.Search.Depth.measure *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> (\List[K]) \Product (Menge.Ordered K) -> \Nat0]
 *)
#[local]
Definition measure := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
                              (g : Graph.Directed K)
                              (p : (\List[K]) \Product (Menge.Ordered K)) .
  (\increment (\increment (Nat0.Fast.convert.into.nat0 (Graph.Directed.count.edges g)))
    \mul unvisited g (\pi_2 p)
  \add Nat0.Fast.convert.into.nat0 (\cardinality (\pi_1 p))).

Module Law1. (* Graph.Directed.Search.Depth.Law *)

Module measure. (* Graph.Directed.Search.Depth.Law.measure *)

(* Graph.Directed.Search.Depth.Law.measure.skipping *)
#[local]
Lemma skipping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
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
    apply \delta-reduction measure, \pi_1, \pi_2 to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    leibniz
      -> (List.Law.length.case.recurrence &x &rest),
      -> (Nat0.Fast.Law.conversion.incrementation (\cardinality &rest))
      in |- *.
    ipso (Nat0.Law.addition.order.strict.monotonicity _ _ _
      (Nat0.Law.incrementation.order.extensivity _)).
  }
  ipso (Induced.Law.introduction &less).
Qed.

(* Visiting [x] counts one vertex fewer when it is one, and its successors,
 * fewer than the edges and two, weigh less than a vertex; when it is none it
 * has no successors.
 *)
(* Graph.Directed.Search.Depth.Law.measure.visiting *)
#[local]
Lemma visiting
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (x : K) (rest : \List[K])
      (s : Menge.Ordered K),
      Menge.Ordered.test.member x s = false ->
      Induced (<)%n0 (measure g)
        ((List.concat (Menge.Ordered.convert.into.list (Graph.Directed.successors x g))
          rest) \product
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
        -> (Nat0.Law.multiplication.left.distributivity.over.addition &W &U'
          (Nat0.Positive Nat.One)),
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
      := Nat0.Law.addition.order.strict.monotonicity _ _ _
        (Nat0.Law.incrementation.order.extensivity &Q).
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
      := Nat0.Law.addition.order.strict.monotonicity _ _ _
        (Nat0.Law.incrementation.order.extensivity &Q).
    ipso (Closure.Reflexive.Law.left.absorption &h &i).
  }
  lemma monotone
    : \forall (p : &K -> \Bool) (p' : &K -> \Bool) (l : \List[&K]),
        (\forall (v : &K), p' v = true -> p v = true) ->
        (Nat0.Fast.convert.into.nat0 (List.count p' l)
        <= Nat0.Fast.convert.into.nat0 (List.count p l))%n0.
  {
    intros p p' l imp.
    match &l with | | a l' by IH end by List.induction.
    - ipso (Closure.Reflexive.Law.reflexivity _).
    - let proof cp
        : List.count &p (List.Cons &a &l')
          = match &p &a with
            | true  => \increment (List.count &p &l')
            | false => List.count &p &l'
            end
        := List.Law.counting.case.recurrence &p &a &l'.
      let proof cq
        : List.count &p' (List.Cons &a &l')
          = match &p' &a with
            | true  => \increment (List.count &p' &l')
            | false => List.count &p' &l'
            end
        := List.Law.counting.case.recurrence &p' &a &l'.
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
          ipso (Closure.Reflexive.Law.inclusion _ _
            (Closure.Reflexive.Law.left.absorption &IH &up)).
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
    match &l with | | a l' by IH end by List.induction.
    - quod est absurdum.
    - intros c pw pw'.
      let proof cp
        : List.count &p (List.Cons &a &l')
          = match &p &a with
            | true  => \increment (List.count &p &l')
            | false => List.count &p &l'
            end
        := List.Law.counting.case.recurrence &p &a &l'.
      let proof cq
        : List.count &p' (List.Cons &a &l')
          = match &p' &a with
            | true  => \increment (List.count &p' &l')
            | false => List.count &p' &l'
            end
        := List.Law.counting.case.recurrence &p' &a &l'.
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
    match &l with | | a l' by IH end by List.induction.
    - quod est absurdum.
    - intro c.
      let proof bd
        : (List.Cons &a &l') \bind &f = List.concat (&f &a) (&l' \bind &f)
        := List.Law.binding.case.recurrence &a &l' &f.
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
        ((List.concat (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g))
          &rest) \product
          (Menge.Ordered.insert &x &s))
      < measure &g ((List.Cons &x &rest) \product &s))%n0.
  {
    apply \delta-reduction measure, unvisited, \pi_1, \pi_2 to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    let proof additivity
      : \cardinality (List.concat
        (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)) &rest)
        = ((\cardinality (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)))
          \add (\cardinality &rest))
      := List.Law.length.additivity.over.concatenation
          (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)) &rest.
    leibniz
      -> (List.Law.length.case.recurrence &x &rest),
      -> (Nat0.Fast.Law.conversion.incrementation (\cardinality &rest)),
      -> &additivity,
      -> (Nat0.Fast.Law.conversion.addition
        (\cardinality (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)))
          (\cardinality &rest))
      in |- *.
    lemma side : &x \in Graph.Directed.vertices &g
      \Disjunction Graph.Directed.successors &x &g = {}%menge_ordered.
    {
      match &g : Graph.Directed with | introduction m end.
      match (Bool.Law.dichotomy (Map.Ordered.test.member &x &m)) with | t | f end.
      - disj (modus aequans (Map.Ordered.Law.keys.list.membership &x &m), &t), _.
      - apply \delta-reduction Map.Ordered.test.member to &f.
        apply \beta-reduction to &f.
        apply \delta-reduction Graph.Directed.successors to |- *.
        apply \beta-reduction to |- *.
        apply \iota-reduction to |- *.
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
            (Graph.Directed.vertices &g) &x &kept &inside &px &px'.
      let proof within
        : (Nat0.Fast.convert.into.nat0
            (\cardinality
              ((Product.introduction &x)
                \map (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g))))
          <= Nat0.Fast.convert.into.nat0 (Graph.Directed.count.edges &g))%n0
        := &included (Graph.Directed.vertices &g)
            (\fun (w : &K) .
              (Product.introduction w)
                \map (Menge.Ordered.convert.into.list (Graph.Directed.successors w &g)))
            &x &inside.
      leibniz
        (List.Law.mapping.preservation.length (Product.introduction &x)
          (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)))
        in &within.
      let proof small
        : (Nat0.Fast.convert.into.nat0
            (\cardinality (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)))
          < (\increment
            (\increment (Nat0.Fast.convert.into.nat0 (Graph.Directed.count.edges &g)))))%n0
        := Closure.Reflexive.Law.left.absorption &within
            (Nat0.Law.order.strict.transitivity
              (Nat0.Law.incrementation.order.extensivity _)
                (Nat0.Law.incrementation.order.extensivity _)).
      ipso (&strict _ _ _ _ _ &fewer &small).
    - leibniz &none in |- *.
      let proof fewer
        := &monotone
            (\fun (v : &K) . \not (Menge.Ordered.test.member v &s))
            (\fun (v : &K) . \not (Menge.Ordered.test.member v (Menge.Ordered.insert &x &s)))
            (Graph.Directed.vertices &g) &kept.
      ipso (&weak _ _ _ _ &fewer).
  }
  ipso (Induced.Law.introduction &less).
Qed.

End measure. (* Graph.Directed.Search.Depth.Law.measure *)

End Law1. (* Graph.Directed.Search.Depth.Law *)
Import Law1.

(* One step of the depth-first search. *)
(* Graph.Directed.Search.Depth.explore *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \forall (g : Graph.Directed K),
 *   Induction.Step (Induced (<)%n0 (measure g))
 *     (fun (_ : (\List[K]) \Product (Menge.Ordered K)) . Menge.Ordered K)]
 *)
#[local]
Definition explore
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Graph.Directed K) (p : (\List[K]) \Product (Menge.Ordered K))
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
                    ((List.concat (Menge.Ordered.convert.into.list (Graph.Directed.successors x g))
                      rest) \product
                      (Menge.Ordered.insert x s))
                    (Law1.measure.visiting g x rest s e)
            end (Identity.reflexivity (Menge.Ordered.test.member x s))
      end
  end recurse.

(* The search from a state to its end: the visited vertices then. *)
(* Graph.Directed.Search.Depth.search *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K ->
 *   (\List[K]) \Product (Menge.Ordered K) -> Menge.Ordered K]
 *)
#[local]
Definition search
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (g : Graph.Directed K) (p : (\List[K]) \Product (Menge.Ordered K)) .
  @WF.recursion ((\List[K]) \Product (Menge.Ordered K)) (Induced (<)%n0 (measure g))
    (\fun (_ : (\List[K]) \Product (Menge.Ordered K)) . Menge.Ordered K)
    (WF.induced.preservation (<)%n0 (measure g) Nat0_less_than_well_founded)
    (explore g) p.

Module reachable. (* Graph.Directed.Search.Depth.reachable *)

(* The vertices reached from [u], [u] itself included, found by a depth-first
 * search.
 *)
(* Graph.Directed.Search.Depth.reachable.vertices *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> Graph.Directed K -> Menge.Ordered K]
 *)
Definition vertices
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (g : Graph.Directed K) .
  search g ((List.Cons u List.Nil) \product {}%menge_ordered).

End reachable. (* Graph.Directed.Search.Depth.reachable *)

Module test. (* Graph.Directed.Search.Depth.test *)

(* Whether [v] is reached from [u], found by a depth-first search. *)
(* Graph.Directed.Search.Depth.test.reachable *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> K -> Graph.Directed K -> \Bool]
 *)
Definition reachable
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
      (u : K) (v : K) (g : Graph.Directed K) .
  Menge.Ordered.test.member v (reachable.vertices u g).

End test. (* Graph.Directed.Search.Depth.test *)

Module Law2. (* Graph.Directed.Search.Depth.Law *)

Module searching. (* Graph.Directed.Search.Depth.Law.searching *)

(* Graph.Directed.Search.Depth.Law.searching.extensionality *)
#[local]
Lemma extensionality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K),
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
                  ((List.concat (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g))
                    &rest) \product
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
                      (Graph.Directed.successors &x &g)) &rest)
                        \product (Menge.Ordered.insert &x &s))
                    (Law1.measure.visiting &g &x &rest &s e)
            end q.
    {
      intros b q.
      match &b with | | end; ipso (&h _ _).
    }
    ipso (&both _ (Identity.reflexivity _)).
Qed.

(* Graph.Directed.Search.Depth.Law.searching.computation *)
#[local]
Lemma computation
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (p : (\List[K]) \Product (Menge.Ordered K)),
      search g p
      = explore g p
          (\fun (q : (\List[K]) \Product (Menge.Ordered K))
              (_ : Induced (<)%n0 (measure g) q p) .
            search g q).
Proof.
  intros K E R O g p.
  ipso
    (WF.Law.recursion.computation
      (W := WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      (searching.extensionality &g) &p).
Qed.

Module case. (* Graph.Directed.Search.Depth.Law.searching.case *)

(* Graph.Directed.Search.Depth.Law.searching.case.base *)
#[local]
Lemma base
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (s : Menge.Ordered K),
      search g (List.Nil \product s) = s.
Proof.
  intros K E R O g s.
  leibniz (searching.computation &g (List.Nil \product &s)) in |- *.
  quod idem est.
Qed.

End case. (* Graph.Directed.Search.Depth.Law.searching.case *)

(* Graph.Directed.Search.Depth.Law.searching.skipping *)
#[local]
Lemma skipping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (x : K) (rest : \List[K])
      (s : Menge.Ordered K),
      Menge.Ordered.test.member x s = true ->
      search g ((List.Cons x rest) \product s) = search g (rest \product s).
Proof.
  intros K E R O g x rest s t.
  leibniz (searching.computation &g ((List.Cons &x &rest) \product &s)) in |- *.
  unfold explore in |- *.
  lemma convoy
    : \forall (b : \Bool) (q : Menge.Ordered.test.member &x &s = b),
        b = true ->
        match b as b' return Menge.Ordered.test.member &x &s = b' -> Menge.Ordered &K with
        | true  => \fun (_ : Menge.Ordered.test.member &x &s = true) .
            search &g (&rest \product &s)
        | false => \fun (_ : Menge.Ordered.test.member &x &s = false) .
            search &g
              ((List.concat (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g))
                &rest) \product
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

(* Graph.Directed.Search.Depth.Law.searching.visiting *)
#[local]
Lemma visiting
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (x : K) (rest : \List[K])
      (s : Menge.Ordered K),
      Menge.Ordered.test.member x s = false ->
      search g ((List.Cons x rest) \product s)
      = search g
          ((List.concat (Menge.Ordered.convert.into.list (Graph.Directed.successors x g))
            rest) \product
            (Menge.Ordered.insert x s)).
Proof.
  intros K E R O g x rest s f.
  leibniz (searching.computation &g ((List.Cons &x &rest) \product &s)) in |- *.
  unfold explore in |- *.
  lemma convoy
    : \forall (b : \Bool) (q : Menge.Ordered.test.member &x &s = b),
        b = false ->
        match b as b' return Menge.Ordered.test.member &x &s = b' -> Menge.Ordered &K with
        | true  => \fun (_ : Menge.Ordered.test.member &x &s = true) .
            search &g (&rest \product &s)
        | false => \fun (_ : Menge.Ordered.test.member &x &s = false) .
            search &g
              ((List.concat (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g))
                &rest) \product
                (Menge.Ordered.insert &x &s))
        end q
        = search &g
            ((List.concat (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g))
              &rest) \product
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
(* Graph.Directed.Search.Depth.Law.searching.extension *)
#[local]
Lemma extension
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (u : K) (x : K)
      (w : K),
      Graph.Directed.Reachable u x g -> Graph.Directed.Edge x w g -> Graph.Directed.Reachable u w g.
Proof.
  intros K E R O g u x w r e.
  unfold Graph.Directed.Reachable in &r |- *.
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
(* Graph.Directed.Search.Depth.Law.searching.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (u : K)
      (p : (\List[K]) \Product (Menge.Ordered K)),
      (\forall (v : K), Menge.Ordered.test.member v (\pi_2 p) = true
        -> Graph.Directed.Reachable u v g) ->
      (\forall (v : K), v \in \pi_1 p -> Graph.Directed.Reachable u v g) ->
      \forall (v : K),
        Menge.Ordered.test.member v (search g p) = true -> Graph.Directed.Reachable u v g.
Proof.
  intros K E R O g u p.
  lemma step
    : \forall (q : (\List[&K]) \Product (Menge.Ordered &K)),
        (\forall (q' : (\List[&K]) \Product (Menge.Ordered &K)),
          Induced (<)%n0 (measure &g) q' q ->
          (\forall (v : &K),
            Menge.Ordered.test.member v (\pi_2 q') = true -> Graph.Directed.Reachable &u v &g) ->
          (\forall (v : &K), v \in \pi_1 q' -> Graph.Directed.Reachable &u v &g) ->
          \forall (v : &K),
            Menge.Ordered.test.member v (search &g q') = true
            -> Graph.Directed.Reachable &u v &g) ->
        (\forall (v : &K),
          Menge.Ordered.test.member v (\pi_2 q) = true -> Graph.Directed.Reachable &u v &g) ->
        (\forall (v : &K), v \in \pi_1 q -> Graph.Directed.Reachable &u v &g) ->
        \forall (v : &K),
          Menge.Ordered.test.member v (search &g q) = true -> Graph.Directed.Reachable &u v &g.
  {
    intros q IH visited listed v m.
    match &q with | introduction todo s end.
    match &todo with | | x rest end.
    - leibniz (searching.case.base &g &s) in &m.
      ipso (&visited &v &m).
    - lemma later : \forall (w : &K), w \in &rest -> Graph.Directed.Reachable &u w &g.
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
              Menge.Ordered.test.member w (Menge.Ordered.insert &x &s) = true
                -> Graph.Directed.Reachable &u w &g.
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
              w \in List.concat
                (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)) &rest
              -> Graph.Directed.Reachable &u w &g.
        {
          intros w c.
          modus aequans
            (List.Law.membership.distributivity.over.concatenation &w
              (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)) &rest), &c |- d.
          match &d with | next | old end.
          - let proof edge
              : Graph.Directed.Edge &x &w &g
              := modus aequans
                  (Menge.Ordered.Law.conversion.membership &w
                    (Graph.Directed.successors &x &g)), &next.
            ipso (searching.extension &g &u &x &w (&listed &x ((refl &x) \disj _)) &edge).
          - ipso (&later &w &old).
        }
        ipso (&IH _ (Law1.measure.visiting &g &x &rest &s &e) &visited' &listed' &v &m).
  }
  ipso
    (@WF.recursion ((\List[&K]) \Product (Menge.Ordered &K)) (Induced (<)%n0 (measure &g))
      (\fun (q : (\List[&K]) \Product (Menge.Ordered &K)) .
        (\forall (v : &K),
          Menge.Ordered.test.member v (\pi_2 q) = true -> Graph.Directed.Reachable &u v &g) ->
        (\forall (v : &K), v \in \pi_1 q -> Graph.Directed.Reachable &u v &g) ->
        \forall (v : &K),
          Menge.Ordered.test.member v (search &g q) = true -> Graph.Directed.Reachable &u v &g)
      (WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      &step &p).
Qed.

(* The search keeps what it starts from and ends with a set closed under the
 * edges, when every visited vertex has its successors visited or still to
 * visit.
 *)
(* Graph.Directed.Search.Depth.Law.searching.completeness *)
#[local]
Lemma completeness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K)
      (p : (\List[K]) \Product (Menge.Ordered K)),
      (\forall (w : K) (y : K),
        Menge.Ordered.test.member w (\pi_2 p) = true -> Graph.Directed.Edge w y g ->
        Menge.Ordered.test.member y (\pi_2 p) = true
        \Disjunction y \in \pi_1 p) ->
      (\forall (v : K),
        Menge.Ordered.test.member v (\pi_2 p) = true ->
        Menge.Ordered.test.member v (search g p) = true)
      \Conjunction (\forall (v : K),
                      v \in \pi_1 p -> Menge.Ordered.test.member v (search g p) = true)
      \Conjunction (\forall (w : K) (y : K),
                      Menge.Ordered.test.member w (search g p) = true
                        -> Graph.Directed.Edge w y g ->
                      Menge.Ordered.test.member y (search g p) = true).
Proof.
  intros K E R O g p.
  lemma step
    : \forall (q : (\List[&K]) \Product (Menge.Ordered &K)),
        (\forall (q' : (\List[&K]) \Product (Menge.Ordered &K)),
          Induced (<)%n0 (measure &g) q' q ->
          (\forall (w : &K) (y : &K),
            Menge.Ordered.test.member w (\pi_2 q') = true -> Graph.Directed.Edge w y &g ->
            Menge.Ordered.test.member y (\pi_2 q') = true
            \Disjunction y \in \pi_1 q') ->
          (\forall (v : &K),
            Menge.Ordered.test.member v (\pi_2 q') = true ->
            Menge.Ordered.test.member v (search &g q') = true)
          \Conjunction (\forall (v : &K),
                          v \in \pi_1 q'
                          -> Menge.Ordered.test.member v (search &g q') = true)
          \Conjunction (\forall (w : &K) (y : &K),
                          Menge.Ordered.test.member w (search &g q') = true
                            -> Graph.Directed.Edge w y &g ->
                          Menge.Ordered.test.member y (search &g q') = true)) ->
        (\forall (w : &K) (y : &K),
          Menge.Ordered.test.member w (\pi_2 q) = true -> Graph.Directed.Edge w y &g ->
          Menge.Ordered.test.member y (\pi_2 q) = true
          \Disjunction y \in \pi_1 q) ->
        (\forall (v : &K),
          Menge.Ordered.test.member v (\pi_2 q) = true ->
          Menge.Ordered.test.member v (search &g q) = true)
        \Conjunction (\forall (v : &K),
                        v \in \pi_1 q
                        -> Menge.Ordered.test.member v (search &g q) = true)
        \Conjunction (\forall (w : &K) (y : &K),
                        Menge.Ordered.test.member w (search &g q) = true
                          -> Graph.Directed.Edge w y &g ->
                        Menge.Ordered.test.member y (search &g q) = true).
  {
    intros q IH closed.
    match &q with | introduction todo s end.
    unfold \pi_1, \pi_2 in &closed |- *.
    match &todo with | | x rest end.
    - leibniz (searching.case.base &g &s) in |- *.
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
              Menge.Ordered.test.member w &s = true -> Graph.Directed.Edge w y &g ->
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
              w \in List.concat
                (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)) &rest
              \Biconditional w \in Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)
                  \Disjunction w \in &rest.
        {
          intro w.
          ipso
            (List.Law.membership.distributivity.over.concatenation &w
              (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)) &rest).
        }
        lemma closed'
          : \forall (w : &K) (y : &K),
              Menge.Ordered.test.member w (Menge.Ordered.insert &x &s) = true
                -> Graph.Directed.Edge w y &g ->
              Menge.Ordered.test.member y (Menge.Ordered.insert &x &s) = true
              \Disjunction y \in List.concat
                (Menge.Ordered.convert.into.list (Graph.Directed.successors &x &g)) &rest.
        {
          intros w y z f.
          modus aequans (&inserted &w), &z |- d.
          match &d with | same | old end.
          - leibniz &same in &f.
            let proof next
              := modus aequans
                (Menge.Ordered.Law.conversion.membership &y (Graph.Directed.successors &x &g)), &f.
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
          Menge.Ordered.test.member w (\pi_2 q) = true -> Graph.Directed.Edge w y &g ->
          Menge.Ordered.test.member y (\pi_2 q) = true
          \Disjunction y \in \pi_1 q) ->
        (\forall (v : &K),
          Menge.Ordered.test.member v (\pi_2 q) = true ->
          Menge.Ordered.test.member v (search &g q) = true)
        \Conjunction (\forall (v : &K),
                        v \in \pi_1 q
                        -> Menge.Ordered.test.member v (search &g q) = true)
        \Conjunction (\forall (w : &K) (y : &K),
                        Menge.Ordered.test.member w (search &g q) = true
                          -> Graph.Directed.Edge w y &g ->
                        Menge.Ordered.test.member y (search &g q) = true))
      (WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      &step &p).
Qed.

End searching. (* Graph.Directed.Search.Depth.Law.searching *)

Module reachability. (* Graph.Directed.Search.Depth.Law.reachability *)

(* Graph.Directed.Search.Depth.Law.reachability.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (u : K) (v : K) (g : Graph.Directed K),
      Assert (test.reachable u v g) \Biconditional Graph.Directed.Reachable u v g.
Proof.
  intros K E R O u v g.
  lemma nothing
    : \forall (w : &K), Menge.Ordered.test.member w {} = true -> \Falsum.
  {
    intros w z.
    leibniz (Menge.Ordered.Law.empty.membership &w) in &z.
    ex &z quodlibet.
  }
  divide et impera.
  - intro h.
    let proof m := modus aequans (Assert.Law.specification (test.reachable &u &v &g)), &h.
    lemma visited
      : \forall (w : &K),
          Menge.Ordered.test.member w {} = true -> Graph.Directed.Reachable &u w &g.
    {
      intros w z.
      ex (&nothing &w &z) quodlibet.
    }
    lemma listed
      : \forall (w : &K), w \in (List.Cons &u List.Nil) -> Graph.Directed.Reachable &u w &g.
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
          Menge.Ordered.test.member w {} = true -> Graph.Directed.Edge w y &g ->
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
    lemma start : Menge.Ordered.test.member &u (reachable.vertices &u &g) = true.
    {
      ipso (&listed &u ((refl &u) \disj _)).
    }
    lemma along
      : \forall (a : &K) (b : &K),
          Closure.Transitive (\fun (x : &K) (y : &K) . Graph.Directed.Edge x y &g) a b ->
          Menge.Ordered.test.member a (reachable.vertices &u &g) = true ->
          Menge.Ordered.test.member b (reachable.vertices &u &g) = true.
    {
      ipso
        (Closure.Transitive.induction &K (\fun (x : &K) (y : &K) . Graph.Directed.Edge x y &g)
          (\fun (a : &K) (b : &K) .
            Menge.Ordered.test.member a (reachable.vertices &u &g) = true ->
            Menge.Ordered.test.member b (reachable.vertices &u &g) = true)
          (\fun (a : &K) (b : &K) (f : Graph.Directed.Edge a b &g)
              (z : Menge.Ordered.test.member a (reachable.vertices &u &g) = true) .
            &closure a b z f)
          (\fun (a : &K) (b : &K) (c : &K) (f : Graph.Directed.Edge a b &g)
              (t : Closure.Transitive (\fun (x : &K) (y : &K) . Graph.Directed.Edge x y &g) b c)
              (IH : Menge.Ordered.test.member b (reachable.vertices &u &g) = true ->
                Menge.Ordered.test.member c (reachable.vertices &u &g) = true)
              (z : Menge.Ordered.test.member a (reachable.vertices &u &g) = true) .
            IH (&closure a b z f))).
    }
    unfold Graph.Directed.Reachable in &r.
    match &r with | same | path end.
    + leibniz (symm &same) in |- *.
      ipso (modus aequans (Assert.Law.specification (test.reachable &u &u &g)), &start).
    + ipso
        (modus aequans (Assert.Law.specification (test.reachable &u &v &g)),
          (&along &u &v &path &start)).
Qed.

End reachability. (* Graph.Directed.Search.Depth.Law.reachability *)

End Law2. (* Graph.Directed.Search.Depth.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Graph.Directed.Search.Depth.Law *)

End Depth. (* Graph.Directed.Search.Depth *)

End Search. (* Graph.Directed.Search *)

End Directed. (* Graph.Directed *)

End Graph. (* Graph *)
