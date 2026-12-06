(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Equivalence.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.
From Principia Require Import Relation.WF.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.
From Principia Require Import Types.Collection.Menge.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Local Open Scope principia_container_scope.

(* A graph is a set of vertices and the edges between them. *)
Module Graph. (* Graph *)

(* A graph whose edges have a direction: an edge from [u] to [v] is not one
 * from [v] to [u].
 *)
Module Directed. (* Graph.Directed *)

(* Graph.Directed.T *)
(* [forall {K : Type}, (K -> K -> Comparison) -> Type] *)
Definition T := fun {K : Type} (compare : K -> K -> Comparison) .
  Map.Sorted compare (Menge.Sorted compare).

Abbreviation Directed := T.

(* The graph with no vertex. *)
(* Graph.Directed.empty *)
(* [forall {K : Type} (compare : K -> K -> Comparison), Directed compare] *)
Definition empty := fun {K : Type} (compare : K -> K -> Comparison) .
  @Map.Sorted.empty K compare (Menge.Sorted compare).

(* The successors of [u], the ends of the edges from it; the empty set where
 * [u] is not a vertex.
 *)
(* Graph.Directed.successors *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   K -> Directed compare -> Menge.Sorted compare]
 *)
Definition successors := fun {K : Type} {compare : K -> K -> Comparison} (u : K)
                          (g : Directed compare) .
  Option.unwrap.or (Menge.Sorted.empty compare) (Map.Sorted.find u g).

Module insert. (* Graph.Directed.insert *)

(* [v] as a vertex, with its successors where it is one already. *)
(* Graph.Directed.insert.vertex *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Directed compare -> Directed compare]
 *)
Definition vertex
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare) .
  Map.Sorted.insert v (successors v g) g.

(* The edge from [u] to [v], both ends inserted as vertices, so that every
 * successor stays a vertex.
 *)
(* Graph.Directed.insert.edge *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> K -> Directed compare -> Directed compare]
 *)
Definition edge
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare) .
  Map.Sorted.insert u (Menge.Sorted.insert v (successors u (vertex v g))) (vertex v g).

End insert. (* Graph.Directed.insert *)

Module remove. (* Graph.Directed.remove *)

(* [v] and every edge from or to it. *)
(* Graph.Directed.remove.vertex *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Directed compare -> Directed compare]
 *)
Definition vertex
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare) .
  Map.Sorted.map (Menge.Sorted.remove v) (Map.Sorted.remove v g).

(* The edge from [u] to [v]; both stay vertices, and a [u] that is no vertex
 * is not made one.
 *)
(* Graph.Directed.remove.edge *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> K -> Directed compare -> Directed compare]
 *)
Definition edge
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare) .
  match Map.Sorted.find u g with
  | None   => g
  | Some s => Map.Sorted.insert u (Menge.Sorted.remove v s) g
  end.

End remove. (* Graph.Directed.remove *)

(* The vertices in increasing order. *)
(* Graph.Directed.vertices *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> List K] *)
Definition vertices := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  Map.Sorted.keys g.

(* The edges as pairs, those from a smaller vertex first, and from one vertex in
 * the order of their ends.
 *)
(* Graph.Directed.edges *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> List (Product K K)] *)
Definition edges := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  List.bind (vertices g)
    (fun (u : K) .
      List.map (Product.introduction u) (Menge.Sorted.convert.into.list (successors u g))).

Module count. (* Graph.Directed.count *)

(* The number of vertices, called the order of the graph in graph theory. *)
(* Graph.Directed.count.vertices *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Nat0.Fast] *)
Definition vertices := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  Map.Sorted.size g.

(* The number of edges, called the size of the graph in graph theory. *)
(* Graph.Directed.count.edges *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Nat0.Fast] *)
Definition edges := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  List.length (Graph.Directed.edges g).

End count. (* Graph.Directed.count *)

Module convert. (* Graph.Directed.convert *)

Module from. (* Graph.Directed.convert.from *)

(* The edges of [l] inserted from the left, with their ends as vertices. *)
(* Graph.Directed.convert.from.list *)
(* [forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop},
 *   Ordered compare lt -> List (Product K K) -> Directed compare]
 *)
Definition list
  := fun {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K K)) .
  List.fold.left
    (fun (g : Directed compare) (p : Product K K) .
      insert.edge (Product.first p) (Product.second p) g)
    (empty compare) l.

End from. (* Graph.Directed.convert.from *)

End convert. (* Graph.Directed.convert *)

(* The vertices of [g] that [s] does not hold, counted. *)
(* Graph.Directed.unvisited *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Menge.Sorted compare -> Nat0]
 *)
Local Definition unvisited := fun {K : Type} {compare : K -> K -> Comparison}
                                (g : Directed compare) (s : Menge.Sorted compare) .
  Nat0.Fast.convert.into.nat0
    (List.count (fun (v : K) . Bool.negate (Menge.Sorted.test.member v s)) (vertices g)).

(* What every step of the search lowers. *)
(* Graph.Directed.measure *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Product (List K) (Menge.Sorted compare) -> Nat0]
 *)
Local Definition measure := fun {K : Type} {compare : K -> K -> Comparison}
                              (g : Directed compare)
                              (p : Product (List K) (Menge.Sorted compare)) .
  (Nat0.increment (Nat0.increment (Nat0.Fast.convert.into.nat0 (count.edges g)))
    * unvisited g (Product.second p)
  + Nat0.Fast.convert.into.nat0 (List.length (Product.first p)))%n0.

Module measure. (* Graph.Directed.measure *)

(* Graph.Directed.measure.skipping *)
Local Lemma skipping
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (x : K)
      (rest : List K) (s : Menge.Sorted compare),
      Induced (<)%n0 (measure g) (Product.introduction rest s)
        (Product.introduction (List.Cons x rest) s).
Proof.
  intros K compare g x rest s.
  lemma less
    : (measure &g (Product.introduction &rest &s)
      < measure &g (Product.introduction (List.Cons &x &rest) &s))%n0.
  {
    simpl measure, Product.first, Product.second in |- *.
    let proof one
      : List.length (List.Cons &x &rest) = Nat0.Fast.increment (List.length &rest)
      := Identity.reflexivity _.
    leibniz &one, (Nat0.Fast.conversion.incrementation (List.length &rest)) in |- *.
    ipso (Nat0.addition.order.strict.monotonicity _ _ _ (Nat0.incrementation.order.extensivity _)).
  }
  ipso (Induced.introduction &less).
Qed.

(* Visiting [x] counts one vertex fewer when it is one, and its successors,
 * fewer than the edges and two, weigh less than a vertex; when it is none it
 * has no successors.
 *)
(* Graph.Directed.measure.visiting *)
Local Lemma visiting
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (x : K) (rest : List K)
      (s : Menge.Sorted compare),
      Menge.Sorted.test.member x s = false ->
      Induced (<)%n0 (measure g)
        (Product.introduction
          (List.concat (Menge.Sorted.convert.into.list (successors x g)) rest)
          (Menge.Sorted.insert x s))
        (Product.introduction (List.Cons x rest) s).
Proof.
  intros K compare lt C g x rest s e.
  lemma increasing
    : forall (m : Nat0) (n : Nat0), (m < n)%n0 -> (Nat0.increment m < Nat0.increment n)%n0.
  {
    intros m n h.
    leibniz (Nat0.incrementation.specification &m), (Nat0.incrementation.specification &n) in |- *.
    ipso (Nat0.addition.order.strict.monotonicity _ _ _ &h).
  }
  lemma weakly
    : forall (m : Nat0) (n : Nat0), (m <= n)%n0 -> (Nat0.increment m <= Nat0.increment n)%n0.
  {
    intros m n h.
    leibniz (Nat0.incrementation.specification &m), (Nat0.incrementation.specification &n) in |- *.
    ipso (Nat0.addition.order.monotonicity _ _ _ &h).
  }
  lemma strict
    : forall (W : Nat0) (U : Nat0) (U' : Nat0) (S : Nat0) (R : Nat0),
        (U' < U)%n0 -> (S < W)%n0 -> (W * U' + (S + R) < W * U + Nat0.increment R)%n0.
  {
    intros W U U' S R less small.
    let proof a : (&R + &S < &R + &W)%n0 := Nat0.addition.order.strict.monotonicity &R &S &W &small.
    leibniz (Nat0.addition.commutativity &R &S), (Nat0.addition.commutativity &R &W) in &a.
    let proof b
      : (&W * &U' + (&S + &R) < &W * &U' + (&W + &R))%n0
      := Nat0.addition.order.strict.monotonicity (&W * &U')%n0 _ _ &a.
    lemma c : (&W * &U' + (&W + &R) = &W * (&U' + (Nat0.Positive Nat.One)) + &R)%n0.
    {
      leibniz
        (Nat0.multiplication.left.distributivity.over.addition &W &U' (Nat0.Positive Nat.One)%n0),
        (Nat0.multiplication.right.identity &W)
        in |- *.
      leibniz (Nat0.addition.associativity (&W * &U')%n0 &W &R) in |- *.
      quod idem est.
    }
    leibniz &c in &b.
    let proof d := Nat0.order.succession &U' &U &less.
    let proof f
      : (&W * (&U' + (Nat0.Positive Nat.One)) <= &W * &U)%n0
      := Nat0.multiplication.left.order.monotonicity &W _ _ &d.
    let proof h
      : (&W * (&U' + (Nat0.Positive Nat.One)) + &R <= &W * &U + &R)%n0
      := Nat0.addition.order.accumulation _ _ _ _ &f (Closure.Reflexive.reflexivity &R).
    let proof i
      : (&W * &U + &R < &W * &U + Nat0.increment &R)%n0
      := Nat0.addition.order.strict.monotonicity _ _ _ (Nat0.incrementation.order.extensivity &R).
    ipso (Nat0.order.strict.transitivity (Closure.Reflexive.right.absorption &b &h) &i).
  }
  lemma weak
    : forall (W : Nat0) (U : Nat0) (U' : Nat0) (R : Nat0),
        (U' <= U)%n0 -> (W * U' + (0 + R) < W * U + Nat0.increment R)%n0.
  {
    intros W U U' R le.
    let proof z := Nat0.addition.left.identity &R.
    leibniz &z in |- *.
    let proof f := Nat0.multiplication.left.order.monotonicity &W _ _ &le.
    let proof h
      : (&W * &U' + &R <= &W * &U + &R)%n0
      := Nat0.addition.order.accumulation _ _ _ _ &f (Closure.Reflexive.reflexivity &R).
    let proof i
      : (&W * &U + &R < &W * &U + Nat0.increment &R)%n0
      := Nat0.addition.order.strict.monotonicity _ _ _ (Nat0.incrementation.order.extensivity &R).
    ipso (Closure.Reflexive.left.absorption &h &i).
  }
  lemma monotone
    : forall (p : &K -> Bool) (p' : &K -> Bool) (l : List &K),
        (forall (v : &K), p' v = true -> p v = true) ->
        (Nat0.Fast.convert.into.nat0 (List.count p' l)
        <= Nat0.Fast.convert.into.nat0 (List.count p l))%n0.
  {
    intros p p' l imp.
    match &l with | | a l' by IH end per List.induction.
    - ipso (Closure.Reflexive.reflexivity _).
    - let proof cp
        : List.count &p (List.Cons &a &l')
          = match &p &a with
            | true  => Nat0.Fast.increment (List.count &p &l')
            | false => List.count &p &l'
            end
        := Identity.reflexivity _.
      let proof cq
        : List.count &p' (List.Cons &a &l')
          = match &p' &a with
            | true  => Nat0.Fast.increment (List.count &p' &l')
            | false => List.count &p' &l'
            end
        := Identity.reflexivity _.
      leibniz &cp, &cq in |- *.
      let proof up := Nat0.incrementation.order.extensivity
        (Nat0.Fast.convert.into.nat0 (List.count &p &l')).
      leibniz <- (Nat0.Fast.conversion.incrementation (List.count &p &l')) in &up.
      match (Bool.dichotomy (&p' &a)) with | t' | f' end.
      + let proof t := &imp &a &t'.
        leibniz &t', &t in |- *.
        let proof q := &weakly _ _ &IH.
        leibniz
          <- (Nat0.Fast.conversion.incrementation (List.count &p' &l')),
          <- (Nat0.Fast.conversion.incrementation (List.count &p &l'))
          in &q.
        ipso &q.
      + match (Bool.dichotomy (&p &a)) with | t | f end.
        * leibniz &f', &t in |- *.
          ipso (Closure.Reflexive.inclusion _ _ (Closure.Reflexive.left.absorption &IH &up)).
        * leibniz &f', &f in |- *.
          ipso &IH.
  }
  lemma strictly
    : forall (p : &K -> Bool) (p' : &K -> Bool) (l : List &K) (w : &K),
        (forall (v : &K), p' v = true -> p v = true) ->
        l contains_member w -> p w = true -> p' w = false ->
        (Nat0.Fast.convert.into.nat0 (List.count p' l)
        < Nat0.Fast.convert.into.nat0 (List.count p l))%n0.
  {
    intros p p' l w imp.
    match &l with | | a l' by IH end per List.induction.
    - intros c pw pw'.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      ex &c quodlibet.
    - intros c pw pw'.
      let proof cp
        : List.count &p (List.Cons &a &l')
          = match &p &a with
            | true  => Nat0.Fast.increment (List.count &p &l')
            | false => List.count &p &l'
            end
        := Identity.reflexivity _.
      let proof cq
        : List.count &p' (List.Cons &a &l')
          = match &p' &a with
            | true  => Nat0.Fast.increment (List.count &p' &l')
            | false => List.count &p' &l'
            end
        := Identity.reflexivity _.
      leibniz &cp, &cq in |- *.
      let proof up := Nat0.incrementation.order.extensivity
        (Nat0.Fast.convert.into.nat0 (List.count &p &l')).
      leibniz <- (Nat0.Fast.conversion.incrementation (List.count &p &l')) in &up.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      match &c with | same | c' end.
      + leibniz <- &same in |- *.
        leibniz &pw, &pw' in |- *.
        let proof m := &monotone &p &p' &l' &imp.
        ipso (Closure.Reflexive.left.absorption &m &up).
      + let proof less := &IH &c' &pw &pw'.
        match (Bool.dichotomy (&p' &a)) with | t' | f' end.
        * let proof t := &imp &a &t'.
          leibniz &t', &t in |- *.
          let proof q := &increasing _ _ &less.
          leibniz
            <- (Nat0.Fast.conversion.incrementation (List.count &p' &l')),
            <- (Nat0.Fast.conversion.incrementation (List.count &p &l'))
            in &q.
          ipso &q.
        * match (Bool.dichotomy (&p &a)) with | t | f end.
          -- leibniz &f', &t in |- *.
            ipso (Nat0.order.strict.transitivity &less &up).
          -- leibniz &f', &f in |- *.
            ipso &less.
  }
  lemma included
    : forall (l : List &K) (f : &K -> List (Product &K &K)) (y : &K),
        l contains_member y ->
        (Nat0.Fast.convert.into.nat0 (List.length (f y))
        <= Nat0.Fast.convert.into.nat0 (List.length (List.bind l f)))%n0.
  {
    intros l f y.
    match &l with | | a l' by IH end per List.induction.
    - intro c.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      ex &c quodlibet.
    - intro c.
      let proof bd
        : List.bind (List.Cons &a &l') &f = List.concat (&f &a) (List.bind &l' &f)
        := Identity.reflexivity _.
      leibniz
        &bd,
        (List.length.additivity.over.concatenation (&f &a) (List.bind &l' &f)),
        (Nat0.Fast.conversion.addition (List.length (&f &a)) (List.length (List.bind &l' &f)))
        in |- *.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      match &c with | same | c' end.
      + leibniz &same in |- *.
        let proof z
          := Nat0.addition.right.order.extensivity
              (Nat0.Fast.convert.into.nat0 (List.length (List.bind &l' &f)))
              (Nat0.Fast.convert.into.nat0 (List.length (&f &a))).
        leibniz
          (Nat0.addition.commutativity
            (Nat0.Fast.convert.into.nat0 (List.length (List.bind &l' &f)))
            (Nat0.Fast.convert.into.nat0 (List.length (&f &a))))
          in &z.
        ipso &z.
      + let proof below := &IH &c'.
        let proof z
          := Nat0.addition.right.order.extensivity
              (Nat0.Fast.convert.into.nat0 (List.length (&f &a)))
              (Nat0.Fast.convert.into.nat0 (List.length (List.bind &l' &f))).
        ipso (Closure.Reflexive.transitivity _ _ _ &below &z).
  }
  lemma kept
    : forall (v : &K),
        Bool.negate (Menge.Sorted.test.member v (Menge.Sorted.insert &x &s)) = true ->
        Bool.negate (Menge.Sorted.test.member v &s) = true.
  {
    intros v h.
    match (Bool.dichotomy (Menge.Sorted.test.member &v &s)) with | t | f end.
    - let proof m := modus aequans (Menge.Sorted.insertion.membership &x &v &s), (disjoin _, &t).
      leibniz &m in &h.
      simpl Bool.negate in &h.
      ex &h quodlibet.
    - leibniz &f in |- *.
      ipso (Identity.reflexivity true).
  }
  lemma less
    : (measure &g
        (Product.introduction
          (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
          (Menge.Sorted.insert &x &s))
      < measure &g (Product.introduction (List.Cons &x &rest) &s))%n0.
  {
    simpl measure, unvisited, Product.first, Product.second in |- *.
    let proof one
      : List.length (List.Cons &x &rest) = Nat0.Fast.increment (List.length &rest)
      := Identity.reflexivity _.
    leibniz
      &one,
      (Nat0.Fast.conversion.incrementation (List.length &rest)),
      (List.length.additivity.over.concatenation
        (Menge.Sorted.convert.into.list (successors &x &g)) &rest),
      (Nat0.Fast.conversion.addition
        (List.length (Menge.Sorted.convert.into.list (successors &x &g))) (List.length &rest))
      in |- *.
    match (Bool.dichotomy (Map.Sorted.test.member &x &g)) with | t | f end.
    - let proof inside : vertices &g contains_member &x
        := modus aequans (Map.Sorted.keys.membership &x &g), &t.
      lemma px : Bool.negate (Menge.Sorted.test.member &x &s) = true.
      {
        leibniz &e in |- *.
        ipso (Identity.reflexivity true).
      }
      lemma px' : Bool.negate (Menge.Sorted.test.member &x (Menge.Sorted.insert &x &s)) = false.
      {
        leibniz
          (modus aequans (Menge.Sorted.insertion.membership &x &x &s), (disjoin (refl &x), _))
          in |- *.
        ipso (Identity.reflexivity false).
      }
      let proof fewer
        := &strictly
            (fun (v : &K) . Bool.negate (Menge.Sorted.test.member v &s))
            (fun (v : &K) . Bool.negate (Menge.Sorted.test.member v (Menge.Sorted.insert &x &s)))
            (vertices &g) &x &kept &inside &px &px'.
      let proof within
        : (Nat0.Fast.convert.into.nat0
            (List.length
              (List.map (Product.introduction &x)
                (Menge.Sorted.convert.into.list (successors &x &g))))
          <= Nat0.Fast.convert.into.nat0 (count.edges &g))%n0
        := &included (vertices &g)
            (fun (w : &K) .
              List.map (Product.introduction w) (Menge.Sorted.convert.into.list (successors w &g)))
            &x &inside.
      leibniz
        (List.mapping.preservation.length (Product.introduction &x)
          (Menge.Sorted.convert.into.list (successors &x &g)))
        in &within.
      let proof small
        : (Nat0.Fast.convert.into.nat0
            (List.length (Menge.Sorted.convert.into.list (successors &x &g)))
          < Nat0.increment (Nat0.increment (Nat0.Fast.convert.into.nat0 (count.edges &g))))%n0
        := Closure.Reflexive.left.absorption &within
            (Nat0.order.strict.transitivity
              (Nat0.incrementation.order.extensivity _) (Nat0.incrementation.order.extensivity _)).
      ipso (&strict _ _ _ _ _ &fewer &small).
    - lemma none : successors &x &g = Menge.Sorted.empty &compare.
      {
        simpl Map.Sorted.test.member in &f.
        simpl successors in |- *.
        match (Map.Sorted.find &x &g) with | | z end.
        - simpl Option.unwrap.or in |- *.
          quod idem est.
        - ex &f quodlibet.
      }
      leibniz &none in |- *.
      let proof fewer
        := &monotone
            (fun (v : &K) . Bool.negate (Menge.Sorted.test.member v &s))
            (fun (v : &K) . Bool.negate (Menge.Sorted.test.member v (Menge.Sorted.insert &x &s)))
            (vertices &g) &kept.
      ipso (&weak _ _ _ _ &fewer).
  }
  ipso (Induced.introduction &less).
Qed.

End measure. (* Graph.Directed.measure *)

(* One step of the depth-first search. *)
(* Graph.Directed.explore *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> forall (g : Directed compare),
 *   Induction.Step (Induced (<)%n0 (measure g))
 *     (fun (_ : Product (List K) (Menge.Sorted compare)) . Menge.Sorted compare)]
 *)
Local Definition explore
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (g : Directed compare) (p : Product (List K) (Menge.Sorted compare))
      (recurse
        : forall (q : Product (List K) (Menge.Sorted compare)),
            Induced (<)%n0 (measure g) q p -> Menge.Sorted compare) .
  match p as p0
    return
      (forall (q : Product (List K) (Menge.Sorted compare)),
        Induced (<)%n0 (measure g) q p0 -> Menge.Sorted compare)
      -> Menge.Sorted compare
  with
  | Product.introduction todo s =>
      match todo as t0
        return
          (forall (q : Product (List K) (Menge.Sorted compare)),
            Induced (<)%n0 (measure g) q (Product.introduction t0 s) -> Menge.Sorted compare)
          -> Menge.Sorted compare
      with
      | List.Nil =>
          fun (_
            : forall (q : Product (List K) (Menge.Sorted compare)),
                Induced (<)%n0 (measure g) q (Product.introduction List.Nil s)
                -> Menge.Sorted compare) .
            s
      | List.Cons x rest =>
          fun (recurse'
            : forall (q : Product (List K) (Menge.Sorted compare)),
                Induced (<)%n0 (measure g) q (Product.introduction (List.Cons x rest) s)
                -> Menge.Sorted compare) .
            match Menge.Sorted.test.member x s as b
              return Menge.Sorted.test.member x s = b -> Menge.Sorted compare
            with
            | true  =>
                fun (_ : Menge.Sorted.test.member x s = true) .
                  recurse' (Product.introduction rest s) (measure.skipping g x rest s)
            | false =>
                fun (e : Menge.Sorted.test.member x s = false) .
                  recurse'
                    (Product.introduction
                      (List.concat (Menge.Sorted.convert.into.list (successors x g)) rest)
                      (Menge.Sorted.insert x s))
                    (measure.visiting g x rest s e)
            end (Identity.reflexivity (Menge.Sorted.test.member x s))
      end
  end recurse.

(* The search from a state to its end: the visited vertices then. *)
(* Graph.Directed.search *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Directed compare ->
 *   Product (List K) (Menge.Sorted compare) -> Menge.Sorted compare]
 *)
Local Definition search
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (g : Directed compare) (p : Product (List K) (Menge.Sorted compare)) .
  @WF.recursion (Product (List K) (Menge.Sorted compare)) (Induced (<)%n0 (measure g))
    (fun (_ : Product (List K) (Menge.Sorted compare)) . Menge.Sorted compare)
    (WF.induced.preservation (<)%n0 (measure g) Nat0_less_than_well_founded)
    (explore g) p.

(* The vertices reached from [u], [u] itself included, found by a depth-first
 * search.
 *)
(* Graph.Directed.reachable *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Directed compare -> Menge.Sorted compare]
 *)
Definition reachable
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (u : K) (g : Directed compare) .
  search g (Product.introduction (List.Cons u List.Nil) (Menge.Sorted.empty compare)).

(* Whether a vertex of [l] has an edge to [v]. *)
(* Graph.Directed.entered *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> K -> List K -> Bool] *)
Local Fixpoint entered {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (v : K)
  (l : List K) : Bool :=
  match l with
  | List.Nil       => false
  | List.Cons u l' =>
      match Menge.Sorted.test.member v (successors u g) with
      | true  => true
      | false => entered g v l'
      end
  end.

(* The first vertex of [c] that no vertex of [l] has an edge to. *)
(* Graph.Directed.source *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> List K -> List K -> Option K]
 *)
Local Fixpoint source {K : Type} {compare : K -> K -> Comparison} (g : Directed compare)
  (l : List K) (c : List K) : Option K :=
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
(* [forall {K : Type}, (K -> K -> Comparison) -> K -> List K -> List K] *)
Local Definition others := fun {K : Type} (compare : K -> K -> Comparison) (s : K) (l : List K) .
  List.filter (fun (v : K) . Bool.negate (Ordered.equal_to compare v s)) l.

(* The empty list where [l] is empty, [None] otherwise. *)
(* Graph.Directed.finish *)
(* [forall {K : Type}, List K -> Option (List K)] *)
Local Definition finish := fun {K : Type} (l : List K) .
  match l with
  | List.Nil      => Some (@List.Nil K)
  | List.Cons _ _ => None
  end.

(* The vertices of [l], each before its successors, taken one at a time as a
 * source of those left, at most [fuel] of them; [None] where no vertex left is a
 * source, or where [fuel] runs out.
 *)
(* Graph.Directed.arrange *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Nat0 -> List K -> Option (List K)]
 *)
Local Definition arrange
  := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (fuel : Nat0)
      (l : List K) .
  match fuel with
  | Nat0.Zero       => finish l
  | Nat0.Positive p =>
      (fix go (fuel : Nat) (l : List K) {struct fuel} : Option (List K) :=
        match l with
        | List.Nil      => Some List.Nil
        | List.Cons _ _ =>
            match source g l l with
            | None   => None
            | Some s =>
                match
                  match fuel with
                  | Nat.One             => finish (others compare s l)
                  | Nat.Successor fuel' => go fuel' (others compare s l)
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
(* [forall {K : Type}, List K -> Nat0 -> Prop] *)
Local Fixpoint Bounded {K : Type} (l : List K) (fuel : Nat0) : Prop :=
  match l with
  | List.Nil       => Verum
  | List.Cons _ l' =>
      match fuel with
      | Nat0.Zero       => Falsum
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
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Option (List K)] *)
Definition topological := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  arrange g (Nat0.Fast.convert.into.nat0 (count.vertices g)) (vertices g).

End sort. (* Graph.Directed.sort *)

(* Each walk [p] of [frontier], read backward, extended by each successor of the
 * vertex it ends at.
 *)
(* Graph.Directed.candidates *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> List (List K) -> List (List K)]
 *)
Local Definition candidates
  := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare)
      (frontier : List (List K)) .
  List.bind frontier
    (fun (p : List K) .
      match p with
      | List.Nil      => List.Nil
      | List.Cons x _ =>
          List.map (fun (y : K) . List.Cons y p)
            (Menge.Sorted.convert.into.list (successors x g))
      end).

(* The walks of [c], read backward, that end at a vertex not yet in [table], put
 * into [table] and onto [next]; the first walk to reach a vertex is kept.
 *)
(* Graph.Directed.admit *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Directed compare -> List (List K) -> List (List K) ->
 *   Map.Sorted compare (List K) -> Product (List (List K)) (Map.Sorted compare (List K))]
 *)
Local Fixpoint admit {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
  {C : Ordered compare lt} (g : Directed compare) (c : List (List K)) (next : List (List K))
  (table : Map.Sorted compare (List K))
  : Product (List (List K)) (Map.Sorted compare (List K)) :=
  match c with
  | List.Nil       => Product.introduction next table
  | List.Cons q c' =>
      match q with
      | List.Nil      => admit g c' next table
      | List.Cons y _ =>
          match Map.Sorted.test.member y g with
          | false => admit g c' next table
          | true  =>
              match Map.Sorted.test.member y table with
              | true  => admit g c' next table
              | false => admit g c' (List.Cons q next) (Map.Sorted.insert y q table)
              end
          end
      end
  end.

(* [table] grown one layer of vertices at a time from [frontier], at most [fuel]
 * layers.
 *)
(* Graph.Directed.layers *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> Directed compare -> Nat0 -> List (List K) ->
 *   Map.Sorted compare (List K) -> Map.Sorted compare (List K)]
 *)
Local Definition layers
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (g : Directed compare) (fuel : Nat0) (frontier : List (List K))
      (table : Map.Sorted compare (List K)) .
  match fuel with
  | Nat0.Zero       => table
  | Nat0.Positive p =>
      (fix go (fuel : Nat) (frontier : List (List K)) (table : Map.Sorted compare (List K))
          {struct fuel} : Map.Sorted compare (List K) :=
        match frontier with
        | List.Nil      => table
        | List.Cons _ _ =>
            match admit g (candidates g frontier) List.Nil table with
            | Product.introduction next table' =>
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
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Directed compare -> Map.Sorted compare (List K)]
 *)
Local Definition reached
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (u : K) (g : Directed compare) .
  match Map.Sorted.test.member u g with
  | false => Map.Sorted.empty compare
  | true  =>
      layers g (Nat0.Fast.convert.into.nat0 (count.vertices g))
        (List.Cons (List.Cons u List.Nil) List.Nil)
        (Map.Sorted.insert u (List.Cons u List.Nil) (Map.Sorted.empty compare))
  end.

(* The number of edges of a walk with the vertices of [p]. *)
(* Graph.Directed.stretch *)
(* [forall {K : Type}, List K -> Nat0.Fast] *)
Local Definition stretch := fun {K : Type} (p : List K) .
  match p with
  | List.Nil       => Nat0.Fast.Zero
  | List.Cons _ p' => List.length p'
  end.

(* Each vertex reached from [u] with the fewest edges on a walk to it from [u],
 * found by a breadth-first search, one layer of vertices at a time.
 *)
(* Graph.Directed.distances *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> Directed compare -> Map.Sorted compare Nat0.Fast]
 *)
Definition distances
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (u : K) (g : Directed compare) .
  Map.Sorted.map stretch (reached u g).

(* Whether [a] has no more elements than [b]. *)
(* Graph.Directed.fits *)
(* [forall {K : Type}, List K -> List K -> Bool] *)
Local Fixpoint fits {K : Type} (a : List K) (b : List K) : Bool :=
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
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> K -> List (List K) -> List K -> List K]
 *)
Local Fixpoint feeder {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (v : K)
  (done : List (List K)) (best : List K) : List K :=
  match done with
  | List.Nil          => best
  | List.Cons q done' =>
      match q with
      | List.Nil      => feeder g v done' best
      | List.Cons x _ =>
          match Menge.Sorted.test.member v (successors x g) with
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
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> List K -> List (List K) -> List (List K)]
 *)
Local Fixpoint chain {K : Type} {compare : K -> K -> Comparison} (g : Directed compare)
  (order : List K) (done : List (List K)) : List (List K) :=
  match order with
  | List.Nil          => done
  | List.Cons v order' =>
      chain g order' (List.Cons (List.Cons v (feeder g v done List.Nil)) done)
  end.

(* The longest list of [done]; [best] where no list of [done] is longer. *)
(* Graph.Directed.tallest *)
(* [forall {K : Type}, List (List K) -> List K -> List K] *)
Local Fixpoint tallest {K : Type} (done : List (List K)) (best : List K) : List K :=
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
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> K -> Directed compare -> Option (List K)]
 *)
Definition shortest
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (u : K) (v : K) (g : Directed compare) .
  Option.map List.reverse (Map.Sorted.find v (reached u g)).

(* A walk with the most edges, the critical path of [g], [None] exactly where
 * [g] has a cycle; found by taking the vertices in topological order, each with
 * the longest walk to it.
 *)
(* Graph.Directed.path.longest *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Option (List K)] *)
Definition longest := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  match sort.topological g with
  | None       => None
  | Some order => Some (List.reverse (tallest (chain g order List.Nil) List.Nil))
  end.

End path. (* Graph.Directed.path *)

Module test. (* Graph.Directed.test *)

(* Whether [v] is a vertex of [g]. *)
(* Graph.Directed.test.member *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> Directed compare -> Bool] *)
Definition member := fun {K : Type} {compare : K -> K -> Comparison} (v : K)
                      (g : Directed compare) .
  Map.Sorted.test.member v g.

(* Whether [g] has the edge from [u] to [v]. *)
(* Graph.Directed.test.edge *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> K -> Directed compare -> Bool] *)
Definition edge := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K)
                    (g : Directed compare) .
  Menge.Sorted.test.member v (successors u g).

(* Whether two graphs have the same vertices and the same edges. *)
(* Graph.Directed.test.equivalent *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Directed compare -> Bool]
 *)
Definition equivalent := fun {K : Type} {compare : K -> K -> Comparison} (g1 : Directed compare)
                          (g2 : Directed compare) .
  (List.equal_to (Ordered.equal_to compare) (vertices g1) (vertices g2)
  && List.fold.left
      (fun (b : Bool) (u : K) .
        b && Menge.Sorted.test.equivalent (successors u g1) (successors u g2))
      true (vertices g1))%bool.

(* Whether [v] is reached from [u], found by a depth-first search. *)
(* Graph.Directed.test.reachable *)
(* [forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop},
 *   Ordered compare lt -> K -> K -> Directed compare -> Bool]
 *)
Definition reachable
  := fun {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop} {C : Ordered compare lt}
      (u : K) (v : K) (g : Directed compare) .
  Menge.Sorted.test.member v (Graph.Directed.reachable u g).

(* Whether [g] has no cycle, found by its topological sort. *)
(* Graph.Directed.test.acyclic *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Bool] *)
Definition acyclic := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  Option.test.some (sort.topological g).

End test. (* Graph.Directed.test *)

(* [v] is a vertex of [g]. *)
(* Graph.Directed.Contains *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> Directed compare -> Prop] *)
Definition Contains := fun {K : Type} {compare : K -> K -> Comparison} (v : K)
                        (g : Directed compare) .
  test.member v g = true.

(* [g] has the edge from [u] to [v]. *)
(* Graph.Directed.Edge *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> K -> Directed compare -> Prop] *)
Definition Edge := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K)
                    (g : Directed compare) .
  test.edge u v g = true.

(* [v] is reached from [u] by zero or more edges. *)
(* Graph.Directed.Reachable *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, K -> K -> Directed compare -> Prop] *)
Definition Reachable := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K)
                          (g : Directed compare) .
  Closure.Reflexive (Closure.Transitive (fun (x : K) (y : K) . Edge x y g)) u v.

(* No vertex is reached from itself by one edge or more. *)
(* Graph.Directed.Acyclic *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Prop] *)
Definition Acyclic := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  forall (v : K), ~ Closure.Transitive (fun (x : K) (y : K) . Edge x y g) v v.

(* [l] holds every vertex of [g] once, each before its successors. *)
(* Graph.Directed.Topological *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, List K -> Directed compare -> Prop] *)
Definition Topological := fun {K : Type} {compare : K -> K -> Comparison} (l : List K)
                            (g : Directed compare) .
  (forall (v : K), l contains_member v <-> Contains v g)
  /\ (forall (l1 : List K) (v : K) (l2 : List K),
        l = (l1 ++ v :: l2)%list ->
        ~ (l2 contains_member v)
        /\ (forall (u : K), (v :: l2)%list contains_member u -> ~ Edge u v g)).

(* Every vertex of [l] is a vertex of [g], with an edge to the next one. *)
(* Graph.Directed.Walk *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, List K -> Directed compare -> Prop] *)
Fixpoint Walk {K : Type} {compare : K -> K -> Comparison} (l : List K) (g : Directed compare)
  : Prop :=
  match l with
  | List.Nil       => Verum
  | List.Cons x l' =>
      Contains x g
      /\ (match l' with
          | List.Nil      => Verum
          | List.Cons y _ => Edge x y g
          end)
      /\ Walk l' g
  end.

(* [r], read backward, is a walk of [g]. *)
(* Graph.Directed.Back *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, List K -> Directed compare -> Prop] *)
Local Fixpoint Back {K : Type} {compare : K -> K -> Comparison} (r : List K)
  (g : Directed compare) : Prop :=
  match r with
  | List.Nil       => Verum
  | List.Cons v r' =>
      Contains v g
      /\ (match r' with
          | List.Nil      => Verum
          | List.Cons w _ => Edge w v g
          end)
      /\ Back r' g
  end.

(* The last element of [r]. *)
(* Graph.Directed.bottom *)
(* [forall {K : Type}, List K -> Option K] *)
Local Fixpoint bottom {K : Type} (r : List K) : Option K :=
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
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   K -> Directed compare -> Map.Sorted compare (List K) -> Prop]
 *)
Local Definition Sound
  := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (g : Directed compare)
      (T : Map.Sorted compare (List K)) .
  forall (v : K) (p : List K),
    Map.Sorted.find v T = Some p -> List.head p = Some v /\ Back p g /\ bottom p = Some u.

(* No walk from [u] to a key of [T] is shorter than the entry of the key. *)
(* Graph.Directed.Least *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   K -> Directed compare -> Map.Sorted compare (List K) -> Prop]
 *)
Local Definition Least
  := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (g : Directed compare)
      (T : Map.Sorted compare (List K)) .
  forall (v : K) (p : List K),
    Map.Sorted.find v T = Some p ->
    forall (r : List K),
      Back r g -> List.head r = Some v -> bottom r = Some u ->
      forall (n : Nat0), Bounded r n -> Bounded p n.

(* Every walk of [F] is the entry of the vertex it ends at, with at most [k]
 * vertices.
 *)
(* Graph.Directed.Front *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   List (List K) -> Map.Sorted compare (List K) -> Nat0 -> Prop]
 *)
Local Definition Front
  := fun {K : Type} {compare : K -> K -> Comparison} (F : List (List K))
      (T : Map.Sorted compare (List K)) (k : Nat0) .
  forall (q : List K),
    F contains_member q ->
    (forsome (v : K), List.head q = Some v /\ Map.Sorted.find v T = Some q) /\ Bounded q k.

(* Every vertex with a walk to it from [u] of at most [k] vertices is a key of
 * [T].
 *)
(* Graph.Directed.Near *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   K -> Directed compare -> Map.Sorted compare (List K) -> Nat0 -> Prop]
 *)
Local Definition Near
  := fun {K : Type} {compare : K -> K -> Comparison} (u : K) (g : Directed compare)
      (T : Map.Sorted compare (List K)) (k : Nat0) .
  forall (r : List K) (v : K),
    Back r g -> List.head r = Some v -> bottom r = Some u -> Bounded r k ->
    Map.Sorted.test.member v T = true.

(* A vertex that a key of [T] has an edge to is a key too, or the key ends a
 * walk of [F].
 *)
(* Graph.Directed.Open *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> List (List K) -> Map.Sorted compare (List K) -> Prop]
 *)
Local Definition Open
  := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare)
      (F : List (List K)) (T : Map.Sorted compare (List K)) .
  forall (v : K) (p : List K) (y : K),
    Map.Sorted.find v T = Some p -> Edge v y g -> Contains y g ->
    Map.Sorted.test.member y T = true
    \/ forsome (q : List K), F contains_member q /\ List.head q = Some v.

(* A vertex that a key of [T] has an edge to is a key too. *)
(* Graph.Directed.Closed *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Map.Sorted compare (List K) -> Prop]
 *)
Local Definition Closed
  := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare)
      (T : Map.Sorted compare (List K)) .
  forall (v : K) (p : List K) (y : K),
    Map.Sorted.find v T = Some p -> Edge v y g -> Contains y g ->
    Map.Sorted.test.member y T = true.

(* The vertices of [g] that are no keys of [T]. *)
(* Graph.Directed.unreached *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Map.Sorted compare (List K) -> List K]
 *)
Local Definition unreached
  := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare)
      (T : Map.Sorted compare (List K)) .
  List.filter (fun (v : K) . Bool.negate (Map.Sorted.test.member v T)) (vertices g).

(* Every successor is a vertex: the operations keep it, but a map written by
 * hand need not have it.
 *)
(* Graph.Directed.Valid *)
(* [forall {K : Type} {compare : K -> K -> Comparison}, Directed compare -> Prop] *)
Definition Valid := fun {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) .
  forall (u : K) (v : K), Edge u v g -> Contains v g.

(* The same vertices and the same edges, whatever the shapes of the trees. *)
(* Graph.Directed.Equivalent *)
(* [forall {K : Type} {compare : K -> K -> Comparison},
 *   Directed compare -> Directed compare -> Prop]
 *)
Definition Equivalent := fun {K : Type} {compare : K -> K -> Comparison} (g1 : Directed compare)
                          (g2 : Directed compare) .
  (forall (v : K), test.member v g1 = test.member v g2)
  /\ (forall (u : K) (v : K), test.edge u v g1 = test.edge u v g2).

Module membership. (* Graph.Directed.membership *)

(* Graph.Directed.membership.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} (v : K) (g : Directed compare),
      Assert (test.member v g) <-> Contains v g.
Proof.
  intros K compare v g.
  simpl Contains in |- *.
  ipso (Assert.specification (test.member &v &g)).
Qed.

End membership. (* Graph.Directed.membership *)

Module adjacency. (* Graph.Directed.adjacency *)

(* Graph.Directed.adjacency.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K) (g : Directed compare),
      Assert (test.edge u v g) <-> Edge u v g.
Proof.
  intros K compare u v g.
  simpl Edge in |- *.
  ipso (Assert.specification (test.edge &u &v &g)).
Qed.

End adjacency. (* Graph.Directed.adjacency *)

Module emptiness. (* Graph.Directed.emptiness *)

(* Graph.Directed.emptiness.membership *)
Theorem membership
  : forall {K : Type} (compare : K -> K -> Comparison) (v : K),
      test.member v (empty compare) = false.
Proof.
  intros K compare v.
  simpl test.member, Map.Sorted.test.member, empty in |- *.
  leibniz (Map.Sorted.emptiness &compare (Menge.Sorted &compare) &v) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* Graph.Directed.emptiness.adjacency *)
Theorem adjacency
  : forall {K : Type} (compare : K -> K -> Comparison) (u : K) (v : K),
      test.edge u v (empty compare) = false.
Proof.
  intros K compare u v.
  simpl test.edge, successors, empty in |- *.
  leibniz (Map.Sorted.emptiness &compare (Menge.Sorted &compare) &u) in |- *.
  simpl Option.unwrap.or in |- *.
  ipso (Menge.Sorted.emptiness &compare &v).
Qed.

(* Graph.Directed.emptiness.validity *)
Theorem validity : forall {K : Type} (compare : K -> K -> Comparison), Valid (empty compare).
Proof.
  intros K compare u v h.
  simpl Edge in &h.
  leibniz (emptiness.adjacency &compare &u &v) in &h.
  ex &h quodlibet.
Qed.

End emptiness. (* Graph.Directed.emptiness *)

Module insertion. (* Graph.Directed.insertion *)

Module vertex. (* Graph.Directed.insertion.vertex *)

(* Graph.Directed.insertion.vertex.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (x : K) (g : Directed compare),
      test.member x (insert.vertex v g) = true <-> x = v \/ test.member x g = true.
Proof.
  intros K compare lt C v x g.
  simpl test.member, insert.vertex in |- *.
  ipso (Map.Sorted.insertion.membership &x &v (successors &v &g) &g).
Qed.

(* The successors of every vertex stay as they are. *)
(* Graph.Directed.insertion.vertex.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (x : K) (y : K) (g : Directed compare),
      test.edge x y (insert.vertex v g) = test.edge x y g.
Proof.
  intros K compare lt C v x y g.
  simpl test.edge, insert.vertex in |- *.
  match (Bool.dichotomy (Ordered.equal_to &compare &x &v)) with | e | n end.
  - let proof same := modus aequans (Ordered.comparison.equality.reflection &x &v), &e.
    leibniz &same in |- *.
    simpl successors in |- *.
    leibniz
      (Map.Sorted.insertion.retrieval &v
        (Option.unwrap.or (Menge.Sorted.empty &compare) (Map.Sorted.find &v &g)) &g)
      in |- *.
    simpl Option.unwrap.or in |- *.
    quod idem est.
  - let proof different := modus aequans (Ordered.comparison.equality.refutation &x &v), &n.
    simpl successors in |- *.
    leibniz
      (Map.Sorted.insertion.independence &x &v
        (Option.unwrap.or (Menge.Sorted.empty &compare) (Map.Sorted.find &v &g)) &g &different)
      in |- *.
    quod idem est.
Qed.

(* Graph.Directed.insertion.vertex.validity *)
Theorem validity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare),
      Valid g -> Valid (insert.vertex v g).
Proof.
  intros K compare lt C v g valid x y h.
  simpl Edge in &h.
  leibniz (insertion.vertex.adjacency &v &x &y &g) in &h.
  let proof inside : Contains &y &g := &valid &x &y &h.
  simpl Contains in |- *.
  ipso (modus aequans (insertion.vertex.membership &v &y &g), (disjoin _, &inside)).
Qed.

End vertex. (* Graph.Directed.insertion.vertex *)

Module edge. (* Graph.Directed.insertion.edge *)

(* Graph.Directed.insertion.edge.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (x : K) (g : Directed compare),
      test.member x (insert.edge u v g) = true <-> x = u \/ x = v \/ test.member x g = true.
Proof.
  intros K compare lt C u v x g.
  simpl test.member, insert.edge in |- *.
  ipso
    (Biconditional.transitivity
      (Map.Sorted.insertion.membership &x &u
        (Menge.Sorted.insert &v (successors &u (insert.vertex &v &g))) (insert.vertex &v &g))
      (Disjunction.congruence (Biconditional.reflexivity (&x = &u))
        (insertion.vertex.membership &v &x &g))).
Qed.

(* Graph.Directed.insertion.edge.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (x : K) (y : K) (g : Directed compare),
      test.edge x y (insert.edge u v g) = true <-> (x = u /\ y = v) \/ test.edge x y g = true.
Proof.
  intros K compare lt C u v x y g.
  lemma here
    : forall (w : &K) (s : Menge.Sorted &compare) (m : Directed &compare),
        successors w (Map.Sorted.insert w s m) = s.
  {
    intros w s m.
    simpl successors in |- *.
    leibniz (Map.Sorted.insertion.retrieval &w &s &m) in |- *.
    simpl Option.unwrap.or in |- *.
    quod idem est.
  }
  lemma there
    : forall (w : &K) (z : &K) (s : Menge.Sorted &compare) (m : Directed &compare),
        ~ (w = z) -> successors w (Map.Sorted.insert z s m) = successors w m.
  {
    intros w z s m d.
    simpl successors in |- *.
    leibniz (Map.Sorted.insertion.independence &w &z &s &m &d) in |- *.
    quod idem est.
  }
  let proof kept := insertion.vertex.adjacency &v &x &y &g.
  simpl test.edge in &kept.
  simpl test.edge, insert.edge in |- *.
  match (Bool.dichotomy (Ordered.equal_to &compare &x &u)) with | e | n end.
  - let proof same := modus aequans (Ordered.comparison.equality.reflection &x &u), &e.
    leibniz &same in |- *.
    leibniz &same in &kept.
    leibniz
      (&here &u (Menge.Sorted.insert &v (successors &u (insert.vertex &v &g)))
        (insert.vertex &v &g))
      in |- *.
    let proof m := Menge.Sorted.insertion.membership &v &y (successors &u (insert.vertex &v &g)).
    leibniz &kept in &m.
    divide et impera.
    + intro h.
      modus aequans &m, &h |- d.
      match &d with | ye | found end.
      * ipso (disjoin (conjoin (refl &u), &ye), _).
      * ipso (disjoin _, &found).
    + intro h.
      match &h with | both | found end.
      * match &both with | _ ye end.
        ipso (modus aequans &m, (disjoin &ye, _)).
      * ipso (modus aequans &m, (disjoin _, &found)).
  - let proof different := modus aequans (Ordered.comparison.equality.refutation &x &u), &n.
    leibniz
      (&there &x &u (Menge.Sorted.insert &v (successors &u (insert.vertex &v &g)))
        (insert.vertex &v &g) &different)
      in |- *.
    leibniz &kept in |- *.
    divide et impera.
    + intro h.
      ipso (disjoin _, &h).
    + intro h.
      match &h with | both | found end.
      * match &both with | xu _ end.
        ex (&different &xu) quodlibet.
      * ipso &found.
Qed.

(* Graph.Directed.insertion.edge.validity *)
Theorem validity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      Valid g -> Valid (insert.edge u v g).
Proof.
  intros K compare lt C u v g valid x y h.
  simpl Edge in &h.
  modus aequans (insertion.edge.adjacency &u &v &x &y &g), &h |- d.
  simpl Contains in |- *.
  match &d with | both | found end.
  - match &both with | _ ye end.
    ipso (modus aequans (insertion.edge.membership &u &v &y &g), (disjoin _, (disjoin &ye, _))).
  - let proof inside : Contains &y &g := &valid &x &y &found.
    ipso (modus aequans (insertion.edge.membership &u &v &y &g), (disjoin _, (disjoin _, &inside))).
Qed.

End edge. (* Graph.Directed.insertion.edge *)

End insertion. (* Graph.Directed.insertion *)

Module removal. (* Graph.Directed.removal *)

Module vertex. (* Graph.Directed.removal.vertex *)

(* Graph.Directed.removal.vertex.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (x : K) (g : Directed compare),
      test.member x (remove.vertex v g) = true <-> test.member x g = true /\ ~ (x = v).
Proof.
  intros K compare lt C v x g.
  simpl test.member, remove.vertex in |- *.
  leibniz (Map.Sorted.mapping.membership (Menge.Sorted.remove &v) &x (Map.Sorted.remove &v &g))
    in |- *.
  ipso (Map.Sorted.removal.membership &x &v &g).
Qed.

(* Graph.Directed.removal.vertex.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (x : K) (y : K) (g : Directed compare),
      test.edge x y (remove.vertex v g) = true
      <-> test.edge x y g = true /\ ~ (x = v) /\ ~ (y = v).
Proof.
  intros K compare lt C v x y g.
  simpl test.edge, remove.vertex, successors in |- *.
  leibniz (Map.Sorted.mapping.search (Menge.Sorted.remove &v) &x (Map.Sorted.remove &v &g)) in |- *.
  match (Bool.dichotomy (Ordered.equal_to &compare &x &v)) with | e | n end.
  - let proof same := modus aequans (Ordered.comparison.equality.reflection &x &v), &e.
    leibniz &same in |- *.
    leibniz (Map.Sorted.removal.absence &v &g) in |- *.
    simpl Option.map, Option.unwrap.or in |- *.
    leibniz (Menge.Sorted.emptiness &compare &y) in |- *.
    divide et impera.
    + intro h.
      ex &h quodlibet.
    + intro h.
      match &h with | _ rest end.
      match &rest with | xv _ end.
      ex (&xv (refl &v)) quodlibet.
  - let proof different := modus aequans (Ordered.comparison.equality.refutation &x &v), &n.
    leibniz (Map.Sorted.removal.independence &x &v &g &different) in |- *.
    match (Map.Sorted.find &x &g) with | | s end.
    + simpl Option.map, Option.unwrap.or in |- *.
      leibniz (Menge.Sorted.emptiness &compare &y) in |- *.
      divide et impera.
      * intro h.
        ex &h quodlibet.
      * intro h.
        match &h with | f _ end.
        ex &f quodlibet.
    + simpl Option.map, Option.unwrap.or in |- *.
      let proof r := Menge.Sorted.removal.membership &v &y &s.
      divide et impera.
      * intro h.
        modus aequans &r, &h |- p.
        match &p with | found yv end.
        ipso (conjoin &found, (conjoin &different, &yv)).
      * intro h.
        match &h with | found rest end.
        match &rest with | _ yv end.
        ipso (modus aequans &r, (conjoin &found, &yv)).
Qed.

(* Graph.Directed.removal.vertex.validity *)
Theorem validity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare),
      Valid g -> Valid (remove.vertex v g).
Proof.
  intros K compare lt C v g valid x y h.
  simpl Edge in &h.
  modus aequans (removal.vertex.adjacency &v &x &y &g), &h |- p.
  match &p with | found rest end.
  match &rest with | _ yv end.
  let proof inside : Contains &y &g := &valid &x &y &found.
  simpl Contains in |- *.
  ipso (modus aequans (removal.vertex.membership &v &y &g), (conjoin &inside, &yv)).
Qed.

End vertex. (* Graph.Directed.removal.vertex *)

Module edge. (* Graph.Directed.removal.edge *)

(* Graph.Directed.removal.edge.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (x : K) (g : Directed compare),
      test.member x (remove.edge u v g) = test.member x g.
Proof.
  intros K compare lt C u v x g.
  simpl test.member, remove.edge in |- *.
  match (Map.Sorted.find &u &g) with | | s end |- f.
  - quod idem est.
  - match (Bool.dichotomy (Ordered.equal_to &compare &x &u)) with | e | n end.
    + let proof same := modus aequans (Ordered.comparison.equality.reflection &x &u), &e.
      leibniz &same in |- *.
      simpl Map.Sorted.test.member in |- *.
      leibniz (Map.Sorted.insertion.retrieval &u (Menge.Sorted.remove &v &s) &g), &f in |- *.
      simpl in |- *.
      quod idem est.
    + let proof different := modus aequans (Ordered.comparison.equality.refutation &x &u), &n.
      simpl Map.Sorted.test.member in |- *.
      leibniz (Map.Sorted.insertion.independence &x &u (Menge.Sorted.remove &v &s) &g &different)
        in |- *.
      quod idem est.
Qed.

(* Graph.Directed.removal.edge.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (x : K) (y : K) (g : Directed compare),
      test.edge x y (remove.edge u v g) = true <-> test.edge x y g = true /\ ~ (x = u /\ y = v).
Proof.
  intros K compare lt C u v x y g.
  lemma here
    : forall (w : &K) (s : Menge.Sorted &compare) (m : Directed &compare),
        successors w (Map.Sorted.insert w s m) = s.
  {
    intros w s m.
    simpl successors in |- *.
    leibniz (Map.Sorted.insertion.retrieval &w &s &m) in |- *.
    simpl Option.unwrap.or in |- *.
    quod idem est.
  }
  lemma there
    : forall (w : &K) (z : &K) (s : Menge.Sorted &compare) (m : Directed &compare),
        ~ (w = z) -> successors w (Map.Sorted.insert z s m) = successors w m.
  {
    intros w z s m d.
    simpl successors in |- *.
    leibniz (Map.Sorted.insertion.independence &w &z &s &m &d) in |- *.
    quod idem est.
  }
  simpl test.edge, remove.edge in |- *.
  match (Map.Sorted.find &u &g) with | | s end |- f.
  - divide et impera.
    + intro h.
      divide et impera.
      * ipso &h.
      * simpl (~ _) in |- *.
        intro both.
        match &both with | xu _ end.
        leibniz &xu in &h.
        simpl successors in &h.
        leibniz &f in &h.
        simpl Option.unwrap.or in &h.
        leibniz (Menge.Sorted.emptiness &compare &y) in &h.
        ex &h quodlibet.
    + intro h.
      match &h with | found _ end.
      ipso &found.
  - match (Bool.dichotomy (Ordered.equal_to &compare &x &u)) with | e | n end.
    + let proof same := modus aequans (Ordered.comparison.equality.reflection &x &u), &e.
      leibniz &same in |- *.
      leibniz (&here &u (Menge.Sorted.remove &v &s) &g) in |- *.
      lemma at' : successors &u &g = &s.
      {
        simpl successors in |- *.
        leibniz &f in |- *.
        simpl Option.unwrap.or in |- *.
        quod idem est.
      }
      leibniz &at' in |- *.
      let proof r := Menge.Sorted.removal.membership &v &y &s.
      divide et impera.
      * intro h.
        modus aequans &r, &h |- p.
        match &p with | found yv end.
        divide et impera.
        -- ipso &found.
        -- simpl (~ _) in |- *.
          intro both.
          match &both with | _ ye end.
          ex (&yv &ye) quodlibet.
      * intro h.
        match &h with | found other end.
        lemma yv : ~ (&y = &v).
        {
          simpl (~ _) in |- *.
          intro ye.
          ex (&other (conjoin (refl &u), &ye)) quodlibet.
        }
        ipso (modus aequans &r, (conjoin &found, &yv)).
    + let proof different := modus aequans (Ordered.comparison.equality.refutation &x &u), &n.
      leibniz (&there &x &u (Menge.Sorted.remove &v &s) &g &different) in |- *.
      divide et impera.
      * intro h.
        divide et impera.
        -- ipso &h.
        -- simpl (~ _) in |- *.
          intro both.
          match &both with | xu _ end.
          ex (&different &xu) quodlibet.
      * intro h.
        match &h with | found _ end.
        ipso &found.
Qed.

(* Graph.Directed.removal.edge.validity *)
Theorem validity
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      Valid g -> Valid (remove.edge u v g).
Proof.
  intros K compare lt C u v g valid x y h.
  simpl Edge in &h.
  modus aequans (removal.edge.adjacency &u &v &x &y &g), &h |- p.
  match &p with | found _ end.
  let proof inside : Contains &y &g := &valid &x &y &found.
  simpl Contains in |- *.
  leibniz (removal.edge.membership &u &v &y &g) in |- *.
  ipso &inside.
Qed.

End edge. (* Graph.Directed.removal.edge *)

End removal. (* Graph.Directed.removal *)

Module vertices. (* Graph.Directed.vertices *)

(* Graph.Directed.vertices.membership *)
Theorem membership
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (v : K) (g : Directed compare),
      test.member v g = true <-> vertices g contains_member v.
Proof.
  intros K compare lt C v g.
  ipso (Map.Sorted.keys.membership &v &g).
Qed.

End vertices. (* Graph.Directed.vertices *)

Module edges. (* Graph.Directed.edges *)

(* Graph.Directed.edges.adjacency *)
Theorem adjacency
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      test.edge u v g = true <-> edges g contains_member (Product.introduction u v).
Proof.
  intros K compare lt C u v g.
  simpl edges in |- *.
  let proof b
    := List.binding.membership (vertices &g)
        (fun (w : &K) .
          List.map (Product.introduction w) (Menge.Sorted.convert.into.list (successors w &g)))
        (Product.introduction &u &v).
  divide et impera.
  - intro h.
    lemma vertex : test.member &u &g = true.
    {
      simpl test.member, Map.Sorted.test.member in |- *.
      simpl test.edge, successors in &h.
      match (Map.Sorted.find &u &g) with | | s end.
      - simpl Option.unwrap.or in &h.
        leibniz (Menge.Sorted.emptiness &compare &v) in &h.
        ex &h quodlibet.
      - quod idem est.
    }
    let proof listed := modus aequans (vertices.membership &u &g), &vertex.
    let proof inside
      := modus aequans (Menge.Sorted.conversion.membership &v (successors &u &g)), &h.
    let proof mapped
      := List.mapping.preservation.membership (Product.introduction &u) &v
          (Menge.Sorted.convert.into.list (successors &u &g)) &inside.
    ipso (modus aequans &b, (Exists.introduction &u (conjoin &listed, &mapped))).
  - intro h.
    modus aequans &b, &h |- w.
    match &w with | w' c end.
    match &c with | _ m end.
    modus aequans
      (List.mapping.membership.specification (Product.introduction &w') (Product.introduction &u &v)
        (Menge.Sorted.convert.into.list (successors &w' &g))), &m |- z.
    match &z with | z' d end.
    match &d with | inside e end.
    match (Product.introduction.injectivity &e) with | uw vz end.
    leibniz &uw, &vz in |- *.
    ipso (modus aequans (Menge.Sorted.conversion.membership &z' (successors &w' &g)), &inside).
Qed.

End edges. (* Graph.Directed.edges *)

Module counting. (* Graph.Directed.counting *)

Module vertices. (* Graph.Directed.counting.vertices *)

(* Graph.Directed.counting.vertices.specification *)
Theorem specification
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare),
      count.vertices g = List.length (vertices g).
Proof.
  intros K compare g.
  simpl count.vertices, vertices in |- *.
  ipso (symm (Map.Sorted.keys.length &g)).
Qed.

(* Graph.Directed.counting.vertices.emptiness *)
Theorem emptiness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare),
      count.vertices g = Nat0.Fast.Zero <-> forall (v : K), test.member v g = false.
Proof.
  intros K compare lt C g.
  leibniz (counting.vertices.specification &g) in |- *.
  lemma listed : forall (v : &K), test.member v &g = true <-> vertices &g contains_member v.
  {
    intro v.
    ipso (vertices.membership &v &g).
  }
  match (vertices &g) with | | b l end.
  - divide et impera.
    + intros z v.
      match (Bool.dichotomy (test.member &v &g)) with | t | f end.
      * modus aequans (&listed &v), &t |- c.
        simpl Container.Contains, List.List_container, List.Contains in &c.
        ex &c quodlibet.
      * ipso &f.
    + intro h.
      simpl List.length in |- *.
      quod idem est.
  - divide et impera.
    + intro h.
      lemma positive : forall (n : Nat0.Fast), ~ (Nat0.Fast.increment n = Nat0.Fast.Zero).
      {
        intro n.
        simpl (~ _) in |- *.
        intro e.
        match &n with | | p end; simpl Nat0.Fast.increment in &e; ex &e quodlibet.
      }
      ex (&positive (List.length &l) &h) quodlibet.
    + intro h.
      lemma first : (&b :: &l)%list contains_member &b.
      {
        simpl Container.Contains, List.List_container, List.Contains in |- *.
        ipso (disjoin (refl &b), _).
      }
      modus aequans (&listed &b), &first |- m.
      leibniz (&h &b) in &m.
      ex &m quodlibet.
Qed.

End vertices. (* Graph.Directed.counting.vertices *)

End counting. (* Graph.Directed.counting *)

Module conversion. (* Graph.Directed.conversion *)

Module list. (* Graph.Directed.conversion.list *)

(* Graph.Directed.conversion.list.adjacency *)
Theorem adjacency
  : forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K K)) (x : K) (y : K),
      test.edge x y (convert.from.list compare l) = true
      <-> l contains_member (Product.introduction x y).
Proof.
  intros K compare lt C l x y.
  lemma folded
    : forall (l' : List (Product &K &K)) (g0 : Directed &compare),
        test.edge &x &y
          (List.fold.left
            (fun (g : Directed &compare) (p : Product &K &K) .
              insert.edge (Product.first p) (Product.second p) g)
            g0 l')
        = true
        <-> l' contains_member (Product.introduction &x &y) \/ test.edge &x &y g0 = true.
  {
    intro l'.
    simpl Container.Contains, List.List_container in |- *.
    match &l' with | | p l'' by IH end per List.induction.
    - intro g0.
      simpl in |- *.
      divide et impera.
      + intro h.
        ipso (disjoin _, &h).
      + intro h.
        match &h with | z | h' end.
        * ex &z quodlibet.
        * ipso &h'.
    - intro g0.
      simpl List.fold.left, List.Contains in |- *.
      match &p with | a c end.
      let proof step := &IH (insert.edge &a &c &g0).
      let proof added := insertion.edge.adjacency &a &c &x &y &g0.
      simpl Product.first, Product.second in |- *.
      divide et impera.
      + intro h.
        modus aequans &step, &h |- d.
        match &d with | later | edge end.
        * ipso (disjoin (disjoin _, &later), _).
        * modus aequans &added, &edge |- d'.
          match &d' with | both | old end.
          -- match &both with | xa yc end.
            leibniz &xa, &yc in |- *.
            ipso (disjoin (disjoin (refl _), _), _).
          -- ipso (disjoin _, &old).
      + intro h.
        match &h with | front | old end.
        * match &front with | e | later end.
          -- match (Product.introduction.injectivity &e) with | xa yc end.
            ipso
              (modus aequans &step,
                (disjoin _, (modus aequans &added, (disjoin (conjoin &xa, &yc), _)))).
          -- ipso (modus aequans &step, (disjoin &later, _)).
        * ipso (modus aequans &step, (disjoin _, (modus aequans &added, (disjoin _, &old)))).
  }
  simpl convert.from.list in |- *.
  let proof f := &folded &l (empty &compare).
  leibniz (emptiness.adjacency &compare &x &y) in &f.
  divide et impera.
  - intro h.
    modus aequans &f, &h |- d.
    match &d with | inside | z end.
    + ipso &inside.
    + ex &z quodlibet.
  - intro h.
    ipso (modus aequans &f, (disjoin &h, _)).
Qed.

(* Graph.Directed.conversion.list.validity *)
Theorem validity
  : forall {K : Type} (compare : K -> K -> Comparison) {lt : K -> K -> Prop}
      {C : Ordered compare lt} (l : List (Product K K)),
      Valid (convert.from.list compare l).
Proof.
  intros K compare lt C l.
  lemma folded
    : forall (l' : List (Product &K &K)) (g0 : Directed &compare),
        Valid g0
        -> Valid
            (List.fold.left
              (fun (g : Directed &compare) (p : Product &K &K) .
                insert.edge (Product.first p) (Product.second p) g)
              g0 l').
  {
    intro l'.
    match &l' with | | p l'' by IH end per List.induction.
    - intros g0 valid.
      simpl List.fold.left in |- *.
      ipso &valid.
    - intros g0 valid.
      simpl List.fold.left in |- *.
      ipso
        (&IH (insert.edge (Product.first &p) (Product.second &p) &g0)
          (insertion.edge.validity (Product.first &p) (Product.second &p) &g0 &valid)).
  }
  simpl convert.from.list in |- *.
  ipso (&folded &l (empty &compare) (emptiness.validity &compare)).
Qed.

End list. (* Graph.Directed.conversion.list *)

End conversion. (* Graph.Directed.conversion *)

Module equivalence. (* Graph.Directed.equivalence *)

(* Graph.Directed.equivalence.reflexivity *)
Theorem reflexivity
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare), Equivalent g g.
Proof.
  intros K compare g.
  simpl Equivalent in |- *.
  divide et impera.
  - intro v.
    quod idem est.
  - intros u v.
    quod idem est.
Qed.

(* Graph.Directed.equivalence.symmetry *)
Theorem symmetry
  : forall {K : Type} {compare : K -> K -> Comparison}
      (g1 : Directed compare) (g2 : Directed compare),
      Equivalent g1 g2 -> Equivalent g2 g1.
Proof.
  intros K compare g1 g2 h.
  simpl Equivalent in &h |- *.
  match &h with | m e end.
  divide et impera.
  - intro v.
    ipso (symm (&m &v)).
  - intros u v.
    ipso (symm (&e &u &v)).
Qed.

(* Graph.Directed.equivalence.transitivity *)
Theorem transitivity
  : forall {K : Type} {compare : K -> K -> Comparison}
      (g1 : Directed compare) (g2 : Directed compare) (g3 : Directed compare),
      Equivalent g1 g2 -> Equivalent g2 g3 -> Equivalent g1 g3.
Proof.
  intros K compare g1 g2 g3 h12 h23.
  simpl Equivalent in &h12, &h23 |- *.
  match &h12 with | m12 e12 end.
  match &h23 with | m23 e23 end.
  divide et impera.
  - intro v.
    ipso (trans (&m12 &v), (&m23 &v)).
  - intros u v.
    ipso (trans (&e12 &u &v), (&e23 &u &v)).
Qed.

(* Two graphs of the same vertices list them alike, the lists being sorted. *)
(* Graph.Directed.equivalence.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g1 : Directed compare) (g2 : Directed compare),
      test.equivalent g1 g2 = true <-> Equivalent g1 g2.
Proof.
  intros K compare lt C g1 g2.
  lemma folded
    : forall (p : &K -> Bool) (l : List &K) (a : Bool),
        List.fold.left (fun (b : Bool) (u : &K) . (b && p u)%bool) a l = true
        <-> a = true /\ (forall (u : &K), l contains_member u -> p u = true).
  {
    intros p l.
    match &l with | | w l' by IH end per List.induction.
    - intro a.
      simpl List.fold.left in |- *.
      divide et impera.
      + intro h.
        divide et impera.
        * ipso &h.
        * intros u c.
          simpl Container.Contains, List.List_container, List.Contains in &c.
          ex &c quodlibet.
      + intro h.
        match &h with | ha _ end.
        ipso &ha.
    - intro a.
      simpl List.fold.left in |- *.
      let proof step := &IH (&a && &p &w)%bool.
      let proof split := Bool.conjunction.truth.specification &a (&p &w).
      divide et impera.
      + intro h.
        modus aequans &step, &h |- d.
        match &d with | aw rest end.
        modus aequans &split, &aw |- e.
        match &e with | ha pw end.
        divide et impera.
        * ipso &ha.
        * intros u c.
          simpl Container.Contains, List.List_container, List.Contains in &c.
          match &c with | uw | c' end.
          -- leibniz &uw in |- *.
            ipso &pw.
          -- ipso (&rest &u &c').
      + intro h.
        match &h with | ha all end.
        lemma inw : (&w :: &l')%list contains_member &w.
        {
          simpl Container.Contains, List.List_container, List.Contains in |- *.
          ipso (disjoin (refl &w), _).
        }
        lemma rest : forall (u : &K), &l' contains_member u -> &p u = true.
        {
          intros u c.
          lemma inl : (&w :: &l')%list contains_member &u.
          {
            simpl Container.Contains, List.List_container, List.Contains in |- *.
            simpl Container.Contains, List.List_container in &c.
            ipso (disjoin _, &c).
          }
          ipso (&all &u &inl).
        }
        ipso
          (modus aequans &step,
            (conjoin (modus aequans &split, (conjoin &ha, (&all &w &inw))), &rest)).
  }
  lemma bools : forall (b1 : Bool) (b2 : Bool), (b1 = true <-> b2 = true) -> b1 = b2.
  {
    intros b1 b2 h.
    match &b1 with | | end; match &b2 with | | end;
      try quod idem est, ex (modus aequans &h, (refl true)) quodlibet.
  }
  simpl test.equivalent in |- *.
  let proof both
    := Bool.conjunction.truth.specification
        (List.equal_to (Ordered.equal_to &compare) (vertices &g1) (vertices &g2))
        (List.fold.left
          (fun (b : Bool) (u : &K) .
            (b && Menge.Sorted.test.equivalent (successors u &g1) (successors u &g2))%bool)
          true (vertices &g1)).
  let proof lists := List.equality.reflection (vertices &g1) (vertices &g2).
  let proof all
    := &folded (fun (u : &K) . Menge.Sorted.test.equivalent (successors u &g1) (successors u &g2))
        (vertices &g1) true.
  divide et impera.
  - intro h.
    modus aequans &both, &h |- parts.
    match &parts with | l12 f end.
    let proof same := modus aequans &lists, &l12.
    modus aequans &all, &f |- fparts.
    match &fparts with | _ each end.
    simpl Equivalent in |- *.
    divide et impera.
    + intro v.
      let proof m1 := vertices.membership &v &g1.
      let proof m2 := vertices.membership &v &g2.
      leibniz &same in &m1.
      ipso (&bools _ _ (Biconditional.transitivity &m1 (Biconditional.symmetry &m2))).
    + intros u v.
      match (Bool.dichotomy (test.member &u &g1)) with | t | n end.
      * let proof inside := modus aequans (vertices.membership &u &g1), &t.
        let proof eqv := &each &u &inside.
        let proof ms
          := modus aequans
              (Menge.Sorted.equivalence.reflection (successors &u &g1) (successors &u &g2)), &eqv.
        simpl test.edge in |- *.
        ipso (&ms &v).
      * lemma n2 : test.member &u &g2 = false.
        {
          let proof m1 := vertices.membership &u &g1.
          let proof m2 := vertices.membership &u &g2.
          leibniz &same in &m1.
          match (Bool.dichotomy (test.member &u &g2)) with | t2 | f2 end.
          - let proof c := modus aequans &m2, &t2.
            let proof back := modus aequans &m1, &c.
            leibniz &n in &back.
            ex &back quodlibet.
          - ipso &f2.
        }
        lemma none
          : forall (g : Directed &compare),
              test.member &u g = false -> successors &u g = Menge.Sorted.empty &compare.
        {
          intros g z.
          simpl test.member, Map.Sorted.test.member in &z.
          simpl successors in |- *.
          match (Map.Sorted.find &u &g) with | | s end.
          - simpl Option.unwrap.or in |- *.
            quod idem est.
          - ex &z quodlibet.
        }
        simpl test.edge in |- *.
        leibniz (&none &g1 &n), (&none &g2 &n2) in |- *.
        quod idem est.
  - intro h.
    simpl Equivalent in &h.
    match &h with | m e end.
    lemma listed : vertices &g1 = vertices &g2.
    {
      lemma irreflexive : forall (a : &K), Ordered.less_than &compare a a = false.
      {
        intro a.
        lemma le : Closure.Reflexive &lt &a &a.
        {
          simpl Closure.Reflexive in |- *.
          ipso (disjoin (Identity.reflexivity &a), _).
        }
        ipso (modus aequans (Ordered.order.strict.refutation &a &a), &le).
      }
      lemma transitive
        : forall (a : &K) (b : &K) (c : &K),
            Ordered.less_than &compare a b = true ->
            Ordered.less_than &compare b c = true ->
            Ordered.less_than &compare a c = true.
      {
        intros a b c ab bc.
        let proof ab' := modus aequans (Ordered.order.strict.reflection &a &b), &ab.
        let proof bc' := modus aequans (Ordered.order.strict.reflection &b &c), &bc.
        ipso
          (modus aequans (Ordered.order.strict.reflection &a &c),
            (Ordered.transitivity &a &b &c &ab' &bc')).
      }
      lemma members
        : forall (a : &K), vertices &g1 contains_member a <-> vertices &g2 contains_member a.
      {
        intro a.
        let proof m1 := vertices.membership &a &g1.
        let proof m2 := vertices.membership &a &g2.
        leibniz (&m &a) in &m1.
        ipso (Biconditional.transitivity (Biconditional.symmetry &m1) &m2).
      }
      ipso
        (List.sortedness.uniqueness (Ordered.less_than &compare) &irreflexive &transitive
          (vertices &g1) (vertices &g2) (Map.Sorted.keys.order &g1) (Map.Sorted.keys.order &g2)
          &members).
    }
    lemma each
      : forall (u : &K),
          vertices &g1 contains_member u
          -> Menge.Sorted.test.equivalent (successors u &g1) (successors u &g2) = true.
    {
      intros u c.
      ipso
        (modus aequans
          (Menge.Sorted.equivalence.reflection (successors &u &g1) (successors &u &g2)), (&e &u)).
    }
    ipso
      (modus aequans &both,
        (conjoin (modus aequans &lists, &listed),
          (modus aequans &all, (conjoin (refl true), &each)))).
Qed.

End equivalence. (* Graph.Directed.equivalence *)

Module searching. (* Graph.Directed.searching *)

(* Graph.Directed.searching.extensionality *)
Local Lemma extensionality
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare),
      Induction.Step.Extensional (explore g).
Proof.
  intros K compare lt C g p f1 f2 h.
  match &p with | introduction todo s end.
  match &todo with | | x rest end.
  - simpl explore in |- *.
    quod idem est.
  - simpl explore in |- *.
    lemma both
      : forall (b : Bool) (q : Menge.Sorted.test.member &x &s = b),
          match b as b' return Menge.Sorted.test.member &x &s = b' -> Menge.Sorted &compare with
          | true  =>
              fun (_ : Menge.Sorted.test.member &x &s = true) .
                &f1 (Product.introduction &rest &s) (measure.skipping &g &x &rest &s)
          | false =>
              fun (e : Menge.Sorted.test.member &x &s = false) .
                &f1
                  (Product.introduction
                    (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
                    (Menge.Sorted.insert &x &s))
                  (measure.visiting &g &x &rest &s e)
          end q
          = match b as b' return Menge.Sorted.test.member &x &s = b' -> Menge.Sorted &compare with
            | true  =>
                fun (_ : Menge.Sorted.test.member &x &s = true) .
                  &f2 (Product.introduction &rest &s) (measure.skipping &g &x &rest &s)
            | false =>
                fun (e : Menge.Sorted.test.member &x &s = false) .
                  &f2
                    (Product.introduction
                      (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
                      (Menge.Sorted.insert &x &s))
                    (measure.visiting &g &x &rest &s e)
            end q.
    {
      intros b q.
      match &b with | | end.
      - ipso (&h _ _).
      - ipso (&h _ _).
    }
    ipso (&both _ (Identity.reflexivity _)).
Qed.

(* Graph.Directed.searching.unfolding *)
Local Lemma unfolding
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (p : Product (List K) (Menge.Sorted compare)),
      search g p
      = explore g p
          (fun (q : Product (List K) (Menge.Sorted compare))
              (_ : Induced (<)%n0 (measure g) q p) .
            search g q).
Proof.
  intros K compare lt C g p.
  ipso
    (WF.recursion.unfolding
      (W := WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      (searching.extensionality &g) &p).
Qed.

(* Graph.Directed.searching.ending *)
Local Lemma ending
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (s : Menge.Sorted compare),
      search g (Product.introduction List.Nil s) = s.
Proof.
  intros K compare lt C g s.
  leibniz (searching.unfolding &g (Product.introduction List.Nil &s)) in |- *.
  simpl explore in |- *.
  quod idem est.
Qed.

(* Graph.Directed.searching.skipping *)
Local Lemma skipping
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (x : K) (rest : List K)
      (s : Menge.Sorted compare),
      Menge.Sorted.test.member x s = true ->
      search g (Product.introduction (List.Cons x rest) s) = search g (Product.introduction rest s).
Proof.
  intros K compare lt C g x rest s t.
  leibniz (searching.unfolding &g (Product.introduction (List.Cons &x &rest) &s)) in |- *.
  simpl explore in |- *.
  lemma convoy
    : forall (b : Bool) (q : Menge.Sorted.test.member &x &s = b),
        b = true ->
        match b as b' return Menge.Sorted.test.member &x &s = b' -> Menge.Sorted &compare with
        | true  => fun (_ : Menge.Sorted.test.member &x &s = true) .
            search &g (Product.introduction &rest &s)
        | false => fun (_ : Menge.Sorted.test.member &x &s = false) .
            search &g
              (Product.introduction
                (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
                (Menge.Sorted.insert &x &s))
        end q
        = search &g (Product.introduction &rest &s).
  {
    intros b q bt.
    match &b with | | end.
    - quod idem est.
    - ex &bt quodlibet.
  }
  ipso (&convoy _ (Identity.reflexivity _) &t).
Qed.

(* Graph.Directed.searching.visiting *)
Local Lemma visiting
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (x : K) (rest : List K)
      (s : Menge.Sorted compare),
      Menge.Sorted.test.member x s = false ->
      search g (Product.introduction (List.Cons x rest) s)
      = search g
          (Product.introduction
            (List.concat (Menge.Sorted.convert.into.list (successors x g)) rest)
            (Menge.Sorted.insert x s)).
Proof.
  intros K compare lt C g x rest s f.
  leibniz (searching.unfolding &g (Product.introduction (List.Cons &x &rest) &s)) in |- *.
  simpl explore in |- *.
  lemma convoy
    : forall (b : Bool) (q : Menge.Sorted.test.member &x &s = b),
        b = false ->
        match b as b' return Menge.Sorted.test.member &x &s = b' -> Menge.Sorted &compare with
        | true  => fun (_ : Menge.Sorted.test.member &x &s = true) .
            search &g (Product.introduction &rest &s)
        | false => fun (_ : Menge.Sorted.test.member &x &s = false) .
            search &g
              (Product.introduction
                (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
                (Menge.Sorted.insert &x &s))
        end q
        = search &g
            (Product.introduction
              (List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest)
              (Menge.Sorted.insert &x &s)).
  {
    intros b q bf.
    match &b with | | end.
    - ex &bf quodlibet.
    - quod idem est.
  }
  ipso (&convoy _ (Identity.reflexivity _) &f).
Qed.

(* A vertex reached from a reached one by an edge is reached. *)
(* Graph.Directed.searching.extension *)
Local Lemma extension
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (u : K) (x : K)
      (w : K),
      Reachable u x g -> Edge x w g -> Reachable u w g.
Proof.
  intros K compare g u x w r e.
  simpl Reachable in &r |- *.
  match &r with | same | path end.
  - leibniz &same in |- *.
    ipso (disjoin _, (Closure.Transitive.step _ &x &w &e)).
  - ipso
      (disjoin _,
        (Closure.Transitive.transitivity &u &x &w &path (Closure.Transitive.step _ &x &w &e))).
Qed.

(* Everything the search visits is reached from [u], when what it starts
 * from is.
 *)
(* Graph.Directed.searching.soundness *)
Local Lemma soundness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (u : K)
      (p : Product (List K) (Menge.Sorted compare)),
      (forall (v : K), Menge.Sorted.test.member v (Product.second p) = true -> Reachable u v g) ->
      (forall (v : K), Product.first p contains_member v -> Reachable u v g) ->
      forall (v : K), Menge.Sorted.test.member v (search g p) = true -> Reachable u v g.
Proof.
  intros K compare lt C g u p.
  lemma step
    : forall (q : Product (List &K) (Menge.Sorted &compare)),
        (forall (q' : Product (List &K) (Menge.Sorted &compare)),
          Induced (<)%n0 (measure &g) q' q ->
          (forall (v : &K),
            Menge.Sorted.test.member v (Product.second q') = true -> Reachable &u v &g) ->
          (forall (v : &K), Product.first q' contains_member v -> Reachable &u v &g) ->
          forall (v : &K), Menge.Sorted.test.member v (search &g q') = true -> Reachable &u v &g) ->
        (forall (v : &K),
          Menge.Sorted.test.member v (Product.second q) = true -> Reachable &u v &g) ->
        (forall (v : &K), Product.first q contains_member v -> Reachable &u v &g) ->
        forall (v : &K), Menge.Sorted.test.member v (search &g q) = true -> Reachable &u v &g.
  {
    intros q IH visited listed v m.
    match &q with | introduction todo s end.
    match &todo with | | x rest end.
    - leibniz (searching.ending &g &s) in &m.
      ipso (&visited &v &m).
    - lemma later : forall (w : &K), &rest contains_member w -> Reachable &u w &g.
      {
        intros w c.
        ipso (&listed &w (disjoin _, &c)).
      }
      match (Bool.dichotomy (Menge.Sorted.test.member &x &s)) with | t | e end.
      + leibniz (searching.skipping &g &x &rest &s &t) in &m.
        ipso (&IH _ (measure.skipping &g &x &rest &s) &visited &later &v &m).
      + leibniz (searching.visiting &g &x &rest &s &e) in &m.
        lemma visited'
          : forall (w : &K),
              Menge.Sorted.test.member w (Menge.Sorted.insert &x &s) = true -> Reachable &u w &g.
        {
          intros w z.
          modus aequans (Menge.Sorted.insertion.membership &x &w &s), &z |- d.
          match &d with | same | old end.
          - leibniz &same in |- *.
            ipso (&listed &x (disjoin (refl &x), _)).
          - ipso (&visited &w &old).
        }
        lemma listed'
          : forall (w : &K),
              List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest
              contains_member w
              -> Reachable &u w &g.
        {
          intros w c.
          modus aequans
            (List.membership.distributivity.over.concatenation &w
              (Menge.Sorted.convert.into.list (successors &x &g)) &rest), &c |- d.
          match &d with | next | old end.
          - let proof edge : Edge &x &w &g
              := modus aequans
                  (Menge.Sorted.conversion.membership &w (successors &x &g)), &next.
            ipso (searching.extension &g &u &x &w (&listed &x (disjoin (refl &x), _)) &edge).
          - ipso (&later &w &old).
        }
        ipso (&IH _ (measure.visiting &g &x &rest &s &e) &visited' &listed' &v &m).
  }
  ipso
    (@WF.recursion (Product (List &K) (Menge.Sorted &compare)) (Induced (<)%n0 (measure &g))
      (fun (q : Product (List &K) (Menge.Sorted &compare)) .
        (forall (v : &K),
          Menge.Sorted.test.member v (Product.second q) = true -> Reachable &u v &g) ->
        (forall (v : &K), Product.first q contains_member v -> Reachable &u v &g) ->
        forall (v : &K), Menge.Sorted.test.member v (search &g q) = true -> Reachable &u v &g)
      (WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      &step &p).
Qed.

(* The search keeps what it starts from and ends with a set closed under the
 * edges, when every visited vertex has its successors visited or still to
 * visit.
 *)
(* Graph.Directed.searching.completeness *)
Local Lemma completeness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare)
      (p : Product (List K) (Menge.Sorted compare)),
      (forall (w : K) (y : K),
        Menge.Sorted.test.member w (Product.second p) = true -> Edge w y g ->
        Menge.Sorted.test.member y (Product.second p) = true
        \/ Product.first p contains_member y) ->
      (forall (v : K),
        Menge.Sorted.test.member v (Product.second p) = true ->
        Menge.Sorted.test.member v (search g p) = true)
      /\ (forall (v : K),
            Product.first p contains_member v -> Menge.Sorted.test.member v (search g p) = true)
      /\ (forall (w : K) (y : K),
            Menge.Sorted.test.member w (search g p) = true -> Edge w y g ->
            Menge.Sorted.test.member y (search g p) = true).
Proof.
  intros K compare lt C g p.
  lemma step
    : forall (q : Product (List &K) (Menge.Sorted &compare)),
        (forall (q' : Product (List &K) (Menge.Sorted &compare)),
          Induced (<)%n0 (measure &g) q' q ->
          (forall (w : &K) (y : &K),
            Menge.Sorted.test.member w (Product.second q') = true -> Edge w y &g ->
            Menge.Sorted.test.member y (Product.second q') = true
            \/ Product.first q' contains_member y) ->
          (forall (v : &K),
            Menge.Sorted.test.member v (Product.second q') = true ->
            Menge.Sorted.test.member v (search &g q') = true)
          /\ (forall (v : &K),
                Product.first q' contains_member v
                -> Menge.Sorted.test.member v (search &g q') = true)
          /\ (forall (w : &K) (y : &K),
                Menge.Sorted.test.member w (search &g q') = true -> Edge w y &g ->
                Menge.Sorted.test.member y (search &g q') = true)) ->
        (forall (w : &K) (y : &K),
          Menge.Sorted.test.member w (Product.second q) = true -> Edge w y &g ->
          Menge.Sorted.test.member y (Product.second q) = true
          \/ Product.first q contains_member y) ->
        (forall (v : &K),
          Menge.Sorted.test.member v (Product.second q) = true ->
          Menge.Sorted.test.member v (search &g q) = true)
        /\ (forall (v : &K),
              Product.first q contains_member v
              -> Menge.Sorted.test.member v (search &g q) = true)
        /\ (forall (w : &K) (y : &K),
              Menge.Sorted.test.member w (search &g q) = true -> Edge w y &g ->
              Menge.Sorted.test.member y (search &g q) = true).
  {
    intros q IH closed.
    match &q with | introduction todo s end.
    simpl Product.first, Product.second in &closed |- *.
    match &todo with | | x rest end.
    - leibniz (searching.ending &g &s) in |- *.
      divide et impera.
      + intros v z.
        ipso &z.
      + divide et impera.
        * intros v c.
          simpl Container.Contains, List.List_container, List.Contains in &c.
          ex &c quodlibet.
        * intros w y z e.
          let proof d := &closed &w &y &z &e.
          match &d with | inside | c end.
          -- ipso &inside.
          -- simpl Container.Contains, List.List_container, List.Contains in &c.
            ex &c quodlibet.
    - match (Bool.dichotomy (Menge.Sorted.test.member &x &s)) with | e | n end.
      + leibniz (searching.skipping &g &x &rest &s &e) in |- *.
        lemma closed'
          : forall (w : &K) (y : &K),
              Menge.Sorted.test.member w &s = true -> Edge w y &g ->
              Menge.Sorted.test.member y &s = true \/ &rest contains_member y.
        {
          intros w y z f.
          let proof d := &closed &w &y &z &f.
          match &d with | inside | c end.
          - ipso (disjoin &inside, _).
          - simpl Container.Contains, List.List_container, List.Contains in &c.
            match &c with | same | later end.
            + leibniz &same in |- *.
              ipso (disjoin &e, _).
            + ipso (disjoin _, &later).
        }
        let proof all := &IH _ (measure.skipping &g &x &rest &s) &closed'.
        match &all with | kept rest' end.
        match &rest' with | listed closure end.
        divide et impera.
        * ipso &kept.
        * divide et impera.
          -- intros v c.
            simpl Container.Contains, List.List_container, List.Contains in &c.
            match &c with | same | later end.
            ++ leibniz &same in |- *.
              ipso (&kept &x &e).
            ++ ipso (&listed &v &later).
          -- ipso &closure.
      + leibniz (searching.visiting &g &x &rest &s &n) in |- *.
        lemma inserted
          : forall (w : &K), Menge.Sorted.test.member w (Menge.Sorted.insert &x &s) = true
              <-> w = &x \/ Menge.Sorted.test.member w &s = true.
        {
          intro w.
          ipso (Menge.Sorted.insertion.membership &x &w &s).
        }
        lemma joined
          : forall (w : &K),
              List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest
              contains_member w
              <-> Menge.Sorted.convert.into.list (successors &x &g) contains_member w
                  \/ &rest contains_member w.
        {
          intro w.
          ipso
            (List.membership.distributivity.over.concatenation &w
              (Menge.Sorted.convert.into.list (successors &x &g)) &rest).
        }
        lemma closed'
          : forall (w : &K) (y : &K),
              Menge.Sorted.test.member w (Menge.Sorted.insert &x &s) = true -> Edge w y &g ->
              Menge.Sorted.test.member y (Menge.Sorted.insert &x &s) = true
              \/ List.concat (Menge.Sorted.convert.into.list (successors &x &g)) &rest
                  contains_member y.
        {
          intros w y z f.
          modus aequans (&inserted &w), &z |- d.
          match &d with | same | old end.
          - leibniz &same in &f.
            let proof next
              := modus aequans (Menge.Sorted.conversion.membership &y (successors &x &g)), &f.
            ipso (disjoin _, (modus aequans (&joined &y), (disjoin &next, _))).
          - let proof d' := &closed &w &y &old &f.
            match &d' with | inside | c end.
            + ipso (disjoin (modus aequans (&inserted &y), (disjoin _, &inside)), _).
            + simpl Container.Contains, List.List_container, List.Contains in &c.
              match &c with | same | later end.
              * ipso (disjoin (modus aequans (&inserted &y), (disjoin &same, _)), _).
              * ipso (disjoin _, (modus aequans (&joined &y), (disjoin _, &later))).
        }
        let proof all := &IH _ (measure.visiting &g &x &rest &s &n) &closed'.
        match &all with | kept rest' end.
        match &rest' with | listed closure end.
        divide et impera.
        * intros v z.
          ipso (&kept &v (modus aequans (&inserted &v), (disjoin _, &z))).
        * divide et impera.
          -- intros v c.
            simpl Container.Contains, List.List_container, List.Contains in &c.
            match &c with | same | later end.
            ++ leibniz &same in |- *.
              ipso (&kept &x (modus aequans (&inserted &x), (disjoin (refl &x), _))).
            ++ ipso (&listed &v (modus aequans (&joined &v), (disjoin _, &later))).
          -- ipso &closure.
  }
  ipso
    (@WF.recursion (Product (List &K) (Menge.Sorted &compare)) (Induced (<)%n0 (measure &g))
      (fun (q : Product (List &K) (Menge.Sorted &compare)) .
        (forall (w : &K) (y : &K),
          Menge.Sorted.test.member w (Product.second q) = true -> Edge w y &g ->
          Menge.Sorted.test.member y (Product.second q) = true
          \/ Product.first q contains_member y) ->
        (forall (v : &K),
          Menge.Sorted.test.member v (Product.second q) = true ->
          Menge.Sorted.test.member v (search &g q) = true)
        /\ (forall (v : &K),
              Product.first q contains_member v
              -> Menge.Sorted.test.member v (search &g q) = true)
        /\ (forall (w : &K) (y : &K),
              Menge.Sorted.test.member w (search &g q) = true -> Edge w y &g ->
              Menge.Sorted.test.member y (search &g q) = true))
      (WF.induced.preservation (<)%n0 (measure &g) Nat0_less_than_well_founded)
      &step &p).
Qed.

End searching. (* Graph.Directed.searching *)

Module reachability. (* Graph.Directed.reachability *)

(* Graph.Directed.reachability.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      Assert (test.reachable u v g) <-> Reachable u v g.
Proof.
  intros K compare lt C u v g.
  lemma nothing
    : forall (w : &K), Menge.Sorted.test.member w (Menge.Sorted.empty &compare) = true -> Falsum.
  {
    intros w z.
    leibniz (Menge.Sorted.emptiness &compare &w) in &z.
    ex &z quodlibet.
  }
  divide et impera.
  - intro h.
    let proof m := modus aequans (Assert.specification (test.reachable &u &v &g)), &h.
    lemma visited
      : forall (w : &K),
          Menge.Sorted.test.member w (Menge.Sorted.empty &compare) = true -> Reachable &u w &g.
    {
      intros w z.
      ex (&nothing &w &z) quodlibet.
    }
    lemma listed
      : forall (w : &K), (List.Cons &u List.Nil) contains_member w -> Reachable &u w &g.
    {
      intros w c.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      match &c with | same | z end.
      - leibniz &same in |- *.
        ipso (Closure.Reflexive.reflexivity &u).
      - ex &z quodlibet.
    }
    ipso
      (searching.soundness &g &u
        (Product.introduction (List.Cons &u List.Nil) (Menge.Sorted.empty &compare))
        &visited &listed &v &m).
  - intro r.
    lemma closed
      : forall (w : &K) (y : &K),
          Menge.Sorted.test.member w (Menge.Sorted.empty &compare) = true -> Edge w y &g ->
          Menge.Sorted.test.member y (Menge.Sorted.empty &compare) = true
          \/ (List.Cons &u List.Nil) contains_member y.
    {
      intros w y z f.
      ex (&nothing &w &z) quodlibet.
    }
    let proof all
      := searching.completeness &g
          (Product.introduction (List.Cons &u List.Nil) (Menge.Sorted.empty &compare)) &closed.
    match &all with | _ rest end.
    match &rest with | listed closure end.
    lemma start : Menge.Sorted.test.member &u (reachable &u &g) = true.
    {
      ipso (&listed &u (disjoin (refl &u), _)).
    }
    lemma along
      : forall (a : &K) (b : &K),
          Closure.Transitive (fun (x : &K) (y : &K) . Edge x y &g) a b ->
          Menge.Sorted.test.member a (reachable &u &g) = true ->
          Menge.Sorted.test.member b (reachable &u &g) = true.
    {
      ipso
        (Closure.Transitive.induction &K (fun (x : &K) (y : &K) . Edge x y &g)
          (fun (a : &K) (b : &K) .
            Menge.Sorted.test.member a (reachable &u &g) = true ->
            Menge.Sorted.test.member b (reachable &u &g) = true)
          (fun (a : &K) (b : &K) (f : Edge a b &g)
              (z : Menge.Sorted.test.member a (reachable &u &g) = true) .
            &closure a b z f)
          (fun (a : &K) (b : &K) (c : &K) (f : Edge a b &g)
              (t : Closure.Transitive (fun (x : &K) (y : &K) . Edge x y &g) b c)
              (IH : Menge.Sorted.test.member b (reachable &u &g) = true ->
                Menge.Sorted.test.member c (reachable &u &g) = true)
              (z : Menge.Sorted.test.member a (reachable &u &g) = true) .
            IH (&closure a b z f))).
    }
    simpl Reachable in &r.
    match &r with | same | path end.
    + leibniz <- &same in |- *.
      ipso (modus aequans (Assert.specification (test.reachable &u &u &g)), &start).
    + ipso
        (modus aequans (Assert.specification (test.reachable &u &v &g)),
          (&along &u &v &path &start)).
Qed.

End reachability. (* Graph.Directed.reachability *)

Module arranging. (* Graph.Directed.arranging *)

(* Graph.Directed.arranging.origin *)
Local Lemma origin
  : forall {K : Type} {compare : K -> K -> Comparison} (u : K) (v : K) (g : Directed compare),
      Edge u v g -> Contains u g.
Proof.
  intros K compare u v g h.
  simpl Contains, test.member, Map.Sorted.test.member in |- *.
  simpl Edge, test.edge, successors in &h.
  match (Map.Sorted.find &u &g) with | | s end.
  - simpl Option.unwrap.or in &h.
    leibniz (Menge.Sorted.emptiness &compare &v) in &h.
    ex &h quodlibet.
  - quod idem est.
Qed.

Module entering. (* Graph.Directed.arranging.entering *)

(* Graph.Directed.arranging.entering.absence *)
Local Lemma absence
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (v : K)
      (l : List K),
      entered g v l = false -> forall (u : K), l contains_member u -> ~ Edge u v g.
Proof.
  intros K compare g v l.
  match &l with | | x l' by IH end per List.induction.
  - intros e u c.
    simpl Container.Contains, List.List_container, List.Contains in &c.
    ex &c quodlibet.
  - simpl entered in |- *.
    match (Menge.Sorted.test.member &v (successors &x &g)) with | | end |- m.
    + intro e.
      ex &e quodlibet.
    + intros e u c.
      match &c with | same | later end.
      * leibniz &same in |- *.
        simpl (~ _), Edge, test.edge in |- *.
        intro f.
        leibniz &m in &f.
        ex &f quodlibet.
      * ipso (&IH &e &u &later).
Qed.

(* Graph.Directed.arranging.entering.presence *)
Local Lemma presence
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (v : K)
      (l : List K),
      entered g v l = true -> forsome (u : K), l contains_member u /\ Edge u v g.
Proof.
  intros K compare g v l.
  match &l with | | x l' by IH end per List.induction.
  - simpl entered in |- *.
    intro e.
    ex &e quodlibet.
  - simpl entered in |- *.
    match (Menge.Sorted.test.member &v (successors &x &g)) with | | end |- m.
    + intro e.
      exists &x.
      divide et impera.
      * ipso (disjoin (refl &x), _).
      * simpl Edge, test.edge in |- *.
        ipso &m.
    + intro e.
      match (&IH &e) with | introduction u h end.
      match &h with | inside f end.
      exists &u.
      divide et impera.
      * ipso (disjoin _, &inside).
      * ipso &f.
Qed.

End entering. (* Graph.Directed.arranging.entering *)

(* Graph.Directed.arranging.selection *)
Local Lemma selection
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (l : List K)
      (c : List K) (s : K),
      source g l c = Some s -> c contains_member s /\ entered g s l = false.
Proof.
  intros K compare g l c s.
  match &c with | | v c' by IH end per List.induction.
  - simpl source in |- *.
    intro e.
    ex &e quodlibet.
  - simpl source in |- *.
    match (entered &g &v &l) with | | end |- n.
    + intro e.
      match (&IH &e) with | inside free end.
      divide et impera.
      * ipso (disjoin _, &inside).
      * ipso &free.
    + intro e.
      let proof same := Option.some.injectivity &e.
      leibniz <- &same in |- *.
      divide et impera.
      * ipso (disjoin (refl &v), _).
      * ipso &n.
Qed.

(* Graph.Directed.arranging.exhaustion *)
Local Lemma exhaustion
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (l : List K)
      (c : List K),
      source g l c = None -> forall (v : K), c contains_member v -> entered g v l = true.
Proof.
  intros K compare g l c.
  match &c with | | w c' by IH end per List.induction.
  - intros e v inside.
    simpl Container.Contains, List.List_container, List.Contains in &inside.
    ex &inside quodlibet.
  - simpl source in |- *.
    match (entered &g &w &l) with | | end |- n.
    + intros e v inside.
      match &inside with | same | later end.
      * leibniz &same in |- *.
        ipso &n.
      * ipso (&IH &e &v &later).
    + intro e.
      ex &e quodlibet.
Qed.

(* Graph.Directed.arranging.exclusion *)
Local Lemma exclusion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (s : K) (l : List K) (v : K),
      others compare s l contains_member v <-> l contains_member v /\ ~ (v = s).
Proof.
  intros K compare lt C s l v.
  simpl others in |- *.
  let proof f
    := List.filtering.specification
        (fun (w : &K) . Bool.negate (Ordered.equal_to &compare w &s)) &v &l.
  divide et impera.
  - intro h.
    modus aequans &f, &h |- d.
    match &d with | inside kept end.
    let proof kept' : Bool.negate (Ordered.equal_to &compare &v &s) = true := &kept.
    divide et impera.
    + ipso &inside.
    + match (Ordered.equal_to &compare &v &s) with | | end |- q.
      * simpl Bool.negate in &kept'.
        ex &kept' quodlibet.
      * ipso (modus aequans (Ordered.comparison.equality.refutation &v &s), &q).
  - intro h.
    match &h with | inside other end.
    lemma q : Ordered.equal_to &compare &v &s = false.
    {
      ipso (modus aequans (Ordered.comparison.equality.refutation &v &s), &other).
    }
    lemma kept : Bool.negate (Ordered.equal_to &compare &v &s) = true.
    {
      leibniz &q in |- *.
      simpl Bool.negate in |- *.
      quod idem est.
    }
    ipso (modus aequans &f, (conjoin &inside, &kept)).
Qed.

Module bounding. (* Graph.Directed.arranging.bounding *)

(* Graph.Directed.arranging.bounding.length *)
Local Lemma length
  : forall {K : Type} (l : List K), Bounded l (Nat0.Fast.convert.into.nat0 (List.length l)).
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - ipso I.
  - lemma step
      : Nat0.Fast.convert.into.nat0 (List.length (&x :: &l')%list)
        = Nat0.increment (Nat0.Fast.convert.into.nat0 (List.length &l')).
    {
      ipso (Nat0.Fast.conversion.incrementation (List.length &l')).
    }
    leibniz &step in |- *.
    match (Nat0.Fast.convert.into.nat0 (List.length &l')) with | | p end |- e.
    + ipso &IH.
    + ipso &IH.
Qed.

(* Graph.Directed.arranging.bounding.extension *)
Local Lemma extension
  : forall {K : Type} (l : List K) (fuel : Nat0),
      Bounded l fuel -> Bounded l (Nat0.increment fuel).
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - intros fuel h.
    ipso I.
  - intros fuel h.
    match &fuel with | | p end.
    + simpl Bounded in &h.
      ex &h quodlibet.
    + match &p with | | p' end.
      * ipso (&IH Nat0.Zero &h).
      * ipso (&IH (Nat0.Positive &p') &h).
Qed.

(* Graph.Directed.arranging.bounding.filtering *)
Local Lemma filtering
  : forall {K : Type} (p : K -> Bool) (l : List K) (fuel : Nat0),
      Bounded l fuel -> Bounded (List.filter p l) fuel.
Proof.
  intros K p l.
  match &l with | | x l' by IH end per List.induction.
  - intros fuel h.
    ipso I.
  - intros fuel h.
    match &fuel with | | q end.
    + simpl Bounded in &h.
      ex &h quodlibet.
    + simpl List.filter in |- *.
      match (&p &x) with | | end |- e.
      * match &q with | | q' end.
        -- ipso (&IH Nat0.Zero &h).
        -- ipso (&IH (Nat0.Positive &q') &h).
      * match &q with | | q' end.
        -- ipso (arranging.bounding.extension (List.filter &p &l') Nat0.Zero (&IH Nat0.Zero &h)).
        -- ipso
            (arranging.bounding.extension (List.filter &p &l') (Nat0.Positive &q')
              (&IH (Nat0.Positive &q') &h)).
Qed.

(* [x :: l] without one of its vertices is bounded where [l] is. *)
(* Graph.Directed.arranging.bounding.strictness *)
Local Lemma strictness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (s : K) (l : List K) (x : K) (fuel : Nat0),
      (x :: l)%list contains_member s -> Bounded l fuel ->
      Bounded (others compare s (x :: l)%list) fuel.
Proof.
  intros K compare lt C s l.
  match &l with | | y l' by IH end per List.induction.
  - intros x fuel c b.
    simpl others, List.filter in |- *.
    match (Ordered.equal_to &compare &x &s) with | | end |- q.
    + ipso I.
    + match &c with | same | z end.
      * let proof other := modus aequans (Ordered.comparison.equality.refutation &x &s), &q.
        ex (&other (symm &same)) quodlibet.
      * simpl List.Contains in &z.
        ex &z quodlibet.
  - intros x fuel c b.
    simpl others, List.filter in |- *.
    match (Ordered.equal_to &compare &x &s) with | | end |- q.
    + ipso
        (arranging.bounding.filtering
          (fun (v : &K) . Bool.negate (Ordered.equal_to &compare v &s)) (&y :: &l')%list &fuel
          &b).
    + match &c with | same | later end.
      * let proof other := modus aequans (Ordered.comparison.equality.refutation &x &s), &q.
        ex (&other (symm &same)) quodlibet.
      * match &fuel with | | r end.
        -- simpl Bounded in &b.
          ex &b quodlibet.
        -- match &r with | | r' end.
          ++ ipso (&IH &y Nat0.Zero &later &b).
          ++ ipso (&IH &y (Nat0.Positive &r') &later &b).
Qed.

End bounding. (* Graph.Directed.arranging.bounding *)

Module finishing. (* Graph.Directed.arranging.finishing *)

(* Graph.Directed.arranging.finishing.boundedness *)
Local Lemma boundedness
  : forall {K : Type} (l : List K), Bounded l Nat0.Zero -> finish l = None -> Falsum.
Proof.
  intros K l b e.
  match &l with | | x l' end.
  - simpl finish in &e.
    ex &e quodlibet.
  - simpl Bounded in &b.
    ex &b quodlibet.
Qed.

(* Graph.Directed.arranging.finishing.emptiness *)
Local Lemma emptiness
  : forall {K : Type} (l : List K) (order : List K),
      finish l = Some order -> l = List.Nil /\ order = List.Nil.
Proof.
  intros K l order e.
  match &l with | | x l' end.
  - simpl finish in &e.
    divide et impera.
    + quod idem est.
    + ipso (symm (Option.some.injectivity &e)).
  - simpl finish in &e.
    ex &e quodlibet.
Qed.

End finishing. (* Graph.Directed.arranging.finishing *)

Module stepping. (* Graph.Directed.arranging.stepping *)

(* Graph.Directed.arranging.stepping.emptiness *)
Local Lemma emptiness
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (fuel : Nat0),
      arrange g fuel (@List.Nil K) = Some List.Nil.
Proof.
  intros K compare g fuel.
  match &fuel with | | p end.
  - ipso (Identity.reflexivity _).
  - match &p with | | p' end.
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
Qed.

(* Graph.Directed.arranging.stepping.last *)
Local Lemma last
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (x : K)
      (l : List K),
      arrange g (Nat0.Positive Nat.One) (x :: l)%list
      = match source g (x :: l)%list (x :: l)%list with
        | None   => None
        | Some s =>
            match finish (others compare s (x :: l)%list) with
            | None       => None
            | Some order => Some (s :: order)%list
            end
        end.
Proof.
  intros K compare g x l.
  ipso (Identity.reflexivity _).
Qed.

(* Graph.Directed.arranging.stepping.next *)
Local Lemma next
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (fuel : Nat)
      (x : K) (l : List K),
      arrange g (Nat0.Positive (Nat.Successor fuel)) (x :: l)%list
      = match source g (x :: l)%list (x :: l)%list with
        | None   => None
        | Some s =>
            match arrange g (Nat0.Positive fuel) (others compare s (x :: l)%list) with
            | None       => None
            | Some order => Some (s :: order)%list
            end
        end.
Proof.
  intros K compare g fuel x l.
  ipso (Identity.reflexivity _).
Qed.

End stepping. (* Graph.Directed.arranging.stepping *)

(* Graph.Directed.arranging.emptiness *)
Local Lemma emptiness
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare),
      (forall (v : K), @List.Nil K contains_member v <-> @List.Nil K contains_member v)
      /\ (forall (l1 : List K) (v : K) (l2 : List K),
            @List.Nil K = (l1 ++ v :: l2)%list ->
            ~ (l2 contains_member v)
            /\ (forall (u : K), (v :: l2)%list contains_member u -> ~ Edge u v g)).
Proof.
  intros K compare g.
  divide et impera.
  - intro v.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - intros l1 v l2.
    match &l1 with | | y l1' end.
    + simpl List.concat in |- *.
      intro e.
      ex &e quodlibet.
    + simpl List.concat in |- *.
      intro e.
      ex &e quodlibet.
Qed.

(* [s] followed by what is left of [l] without [s] holds what [l] holds. *)
(* Graph.Directed.arranging.covering *)
Local Lemma covering
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (s : K) (rest : List K) (l : List K),
      l contains_member s ->
      (forall (v : K), rest contains_member v <-> others compare s l contains_member v) ->
      forall (v : K), (s :: rest)%list contains_member v <-> l contains_member v.
Proof.
  intros K compare lt C s rest l inside covered v.
  divide et impera.
  - intro h.
    match &h with | same | later end.
    + leibniz &same in |- *.
      ipso &inside.
    + modus aequans (&covered &v), &later |- o.
      match (modus aequans (arranging.exclusion &s &l &v), &o) with | i _ end.
      ipso &i.
  - intro h.
    match (Bool.dichotomy (Ordered.equal_to &compare &v &s)) with | q | q end.
    + ipso (disjoin (modus aequans (Ordered.comparison.equality.reflection &v &s), &q), _).
    + let proof other := modus aequans (Ordered.comparison.equality.refutation &v &s), &q.
      let proof o := modus aequans (arranging.exclusion &s &l &v), (conjoin &h, &other).
      ipso (disjoin _, (modus aequans (&covered &v), &o)).
Qed.

(* A source [s] of [l] put before a sound order of the rest keeps every vertex
 * once and before its successors.
 *)
(* Graph.Directed.arranging.ordering *)
Local Lemma ordering
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (s : K) (rest : List K) (l : List K),
      (forall (u : K), l contains_member u -> ~ Edge u s g) ->
      (forall (v : K), rest contains_member v <-> others compare s l contains_member v) ->
      (forall (v : K), (s :: rest)%list contains_member v <-> l contains_member v) ->
      (forall (l1 : List K) (v : K) (l2 : List K),
        rest = (l1 ++ v :: l2)%list ->
        ~ (l2 contains_member v)
        /\ (forall (u : K), (v :: l2)%list contains_member u -> ~ Edge u v g)) ->
      forall (l1 : List K) (v : K) (l2 : List K),
        (s :: rest)%list = (l1 ++ v :: l2)%list ->
        ~ (l2 contains_member v)
        /\ (forall (u : K), (v :: l2)%list contains_member u -> ~ Edge u v g).
Proof.
  intros K compare lt C g s rest l blocked covered coverage ordered l1 v l2.
  match &l1 with | | y l1' end.
  - simpl List.concat in |- *.
    intro e.
    match (List.cons.injectivity &e) with | sv rl end.
    leibniz <- &sv in |- *.
    leibniz <- &rl in |- *.
    divide et impera.
    + simpl (~ _) in |- *.
      intro c.
      modus aequans (&covered &s), &c |- o.
      match (modus aequans (arranging.exclusion &s &l &s), &o) with | _ other end.
      ex (&other (refl &s)) quodlibet.
    + intros u c.
      ipso (&blocked &u (modus aequans (&coverage &u), &c)).
  - intro e.
    let proof e' : (&s :: &rest)%list = (&y :: (&l1' ++ &v :: &l2))%list := &e.
    match (List.cons.injectivity &e') with | _ rl end.
    ipso (&ordered &l1' &v &l2 &rl).
Qed.

(* A source [s] of [l] put before a sound order of the rest is a sound order of
 * [l].
 *)
(* Graph.Directed.arranging.placing *)
Local Lemma placing
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (l : List K) (s : K) (rest : List K),
      source g l l = Some s ->
      (forall (v : K), rest contains_member v <-> others compare s l contains_member v) ->
      (forall (l1 : List K) (v : K) (l2 : List K),
        rest = (l1 ++ v :: l2)%list ->
        ~ (l2 contains_member v)
        /\ (forall (u : K), (v :: l2)%list contains_member u -> ~ Edge u v g)) ->
      (forall (v : K), (s :: rest)%list contains_member v <-> l contains_member v)
      /\ (forall (l1 : List K) (v : K) (l2 : List K),
            (s :: rest)%list = (l1 ++ v :: l2)%list ->
            ~ (l2 contains_member v)
            /\ (forall (u : K), (v :: l2)%list contains_member u -> ~ Edge u v g)).
Proof.
  intros K compare lt C g l s rest choice covered ordered.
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
(* Graph.Directed.arranging.soundness *)
Local Lemma soundness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (fuel : Nat0) (l : List K)
      (order : List K),
      arrange g fuel l = Some order ->
      (forall (v : K), order contains_member v <-> l contains_member v)
      /\ (forall (l1 : List K) (v : K) (l2 : List K),
            order = (l1 ++ v :: l2)%list ->
            ~ (l2 contains_member v)
            /\ (forall (u : K), (v :: l2)%list contains_member u -> ~ Edge u v g)).
Proof.
  intros K compare lt C g fuel.
  match &fuel with | | p end.
  - intros l order.
    match &l with | | x l' end.
    + intro e.
      let proof e' : Some (@List.Nil &K) = Some &order := &e.
      leibniz <- (Option.some.injectivity &e') in |- *.
      ipso (arranging.emptiness &g).
    + intro e.
      let proof e' : @None (List &K) = Some &order := &e.
      ex &e' quodlibet.
  - match &p with | | q by IH end per Nat.induction.
    + intros l order.
      match &l with | | x l' end.
      * intro e.
        leibniz (arranging.stepping.emptiness &g (Nat0.Positive Nat.One)) in &e.
        leibniz <- (Option.some.injectivity &e) in |- *.
        ipso (arranging.emptiness &g).
      * leibniz (arranging.stepping.last &g &x &l') in |- *.
        match (source &g (&x :: &l')%list (&x :: &l')%list) with | | s end |- choice.
        -- intro e.
          ex &e quodlibet.
        -- match (finish (others &compare &s (&x :: &l')%list)) with | | rest end |- r.
          ++ intro e.
            ex &e quodlibet.
          ++ intro e.
            leibniz <- (Option.some.injectivity &e) in |- *.
            match (arranging.finishing.emptiness (others &compare &s (&x :: &l')%list) &rest &r)
              with | none empty end.
            leibniz &empty in |- *.
            match (arranging.emptiness &g) with | _ ordered end.
            lemma covered
              : forall (v : &K),
                  @List.Nil &K contains_member v
                  <-> others &compare &s (&x :: &l')%list contains_member v.
            {
              intro v.
              leibniz &none in |- *.
              divide et impera.
              - intro h.
                ipso &h.
              - intro h.
                ipso &h.
            }
            ipso (arranging.placing &g (&x :: &l')%list &s List.Nil &choice &covered &ordered).
    + intros l order.
      match &l with | | x l' end.
      * intro e.
        leibniz (arranging.stepping.emptiness &g (Nat0.Positive (Nat.Successor &q))) in &e.
        leibniz <- (Option.some.injectivity &e) in |- *.
        ipso (arranging.emptiness &g).
      * leibniz (arranging.stepping.next &g &q &x &l') in |- *.
        match (source &g (&x :: &l')%list (&x :: &l')%list) with | | s end |- choice.
        -- intro e.
          ex &e quodlibet.
        -- match (arrange &g (Nat0.Positive &q) (others &compare &s (&x :: &l')%list))
            with | | rest end |- r.
          ++ intro e.
            ex &e quodlibet.
          ++ intro e.
            leibniz <- (Option.some.injectivity &e) in |- *.
            match (&IH (others &compare &s (&x :: &l')%list) &rest &r) with | covered ordered end.
            ipso (arranging.placing &g (&x :: &l')%list &s &rest &choice &covered &ordered).
Qed.

(* Where every vertex of [l] has a vertex of [l] before it on a path, some vertex
 * lies on a cycle.
 *)
(* Graph.Directed.arranging.cycle *)
Local Lemma cycle
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (l : List K),
      (forsome (w : K), l contains_member w) ->
      (forall (m : K), l contains_member m ->
        forsome (u : K),
          l contains_member u /\ Closure.Transitive (fun (x : K) (y : K) . Edge x y g) u m) ->
      forsome (v : K), Closure.Transitive (fun (x : K) (y : K) . Edge x y g) v v.
Proof.
  intros K compare g l.
  match &l with | | x l' by IH end per List.induction.
  - intros w all.
    match &w with | introduction w' inside end.
    simpl Container.Contains, List.List_container, List.Contains in &inside.
    ex &inside quodlibet.
  - intros w all.
    match (&all &x (disjoin (refl &x), _)) with | introduction u h end.
    match &h with | inside t end.
    match &inside with | same | later end.
    + leibniz &same in &t.
      exists &x.
      ipso &t.
    + lemma all'
        : forall (m : &K), &l' contains_member m ->
            forsome (p : &K),
              &l' contains_member p
              /\ Closure.Transitive (fun (a : &K) (b : &K) . Edge a b &g) p m.
      {
        intros m c.
        match (&all m (disjoin _, &c)) with | introduction p hp end.
        match &hp with | pin tp end.
        match &pin with | px | pl end.
        - leibniz &px in &tp.
          exists &u.
          divide et impera.
          + ipso &later.
          + ipso (Closure.Transitive.transitivity &u &x &m &t &tp).
        - exists &p.
          divide et impera.
          + ipso &pl.
          + ipso &tp.
      }
      ipso (&IH (Exists.introduction &u &later) &all').
Qed.

(* Where no vertex of [x :: l] is a source of it, [g] has a cycle. *)
(* Graph.Directed.arranging.stuck *)
Local Lemma stuck
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (x : K)
      (l : List K),
      Acyclic g -> source g (x :: l)%list (x :: l)%list = None -> Falsum.
Proof.
  intros K compare g x l a choice.
  let proof none := arranging.exhaustion &g (&x :: &l)%list (&x :: &l)%list &choice.
  lemma all
    : forall (m : &K), (&x :: &l)%list contains_member m ->
        forsome (u : &K),
          (&x :: &l)%list contains_member u
          /\ Closure.Transitive (fun (p : &K) (q : &K) . Edge p q &g) u m.
  {
    intros m c.
    match (arranging.entering.presence &g m (&x :: &l)%list (&none m &c))
      with | introduction u h end.
    match &h with | inside edge end.
    exists &u.
    divide et impera.
    - ipso &inside.
    - ipso (Closure.Transitive.inclusion &u &m &edge).
  }
  match (arranging.cycle &g (&x :: &l)%list (Exists.introduction &x (disjoin (refl &x), _)) &all)
    with | introduction v t end.
  ex (&a &v &t) quodlibet.
Qed.

(* Without a cycle, and with [fuel] no less than the length of [l], [arrange]
 * never gives [None].
 *)
(* Graph.Directed.arranging.completeness *)
Local Lemma completeness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (fuel : Nat0) (l : List K),
      Acyclic g -> Bounded l fuel -> arrange g fuel l = None -> Falsum.
Proof.
  intros K compare lt C g fuel.
  match &fuel with | | p end.
  - intros l a b e.
    ipso (arranging.finishing.boundedness &l &b &e).
  - match &p with | | q by IH end per Nat.induction.
    + intros l a b.
      match &l with | | x l' end.
      * leibniz (arranging.stepping.emptiness &g (Nat0.Positive Nat.One)) in |- *.
        intro e.
        ex &e quodlibet.
      * leibniz (arranging.stepping.last &g &x &l') in |- *.
        match (source &g (&x :: &l')%list (&x :: &l')%list) with | | s end |- choice.
        -- intro e.
          ipso (arranging.stuck &g &x &l' &a &choice).
        -- match (finish (others &compare &s (&x :: &l')%list)) with | | rest end |- r.
          ++ intro e.
            match (arranging.selection &g (&x :: &l')%list (&x :: &l')%list &s &choice)
              with | inside _ end.
            ipso
              (arranging.finishing.boundedness (others &compare &s (&x :: &l')%list)
                (arranging.bounding.strictness &s &l' &x Nat0.Zero &inside &b) &r).
          ++ intro e.
            ex &e quodlibet.
    + intros l a b.
      match &l with | | x l' end.
      * leibniz (arranging.stepping.emptiness &g (Nat0.Positive (Nat.Successor &q))) in |- *.
        intro e.
        ex &e quodlibet.
      * leibniz (arranging.stepping.next &g &q &x &l') in |- *.
        match (source &g (&x :: &l')%list (&x :: &l')%list) with | | s end |- choice.
        -- intro e.
          ipso (arranging.stuck &g &x &l' &a &choice).
        -- match (arrange &g (Nat0.Positive &q) (others &compare &s (&x :: &l')%list))
            with | | rest end |- r.
          ++ intro e.
            match (arranging.selection &g (&x :: &l')%list (&x :: &l')%list &s &choice)
              with | inside _ end.
            ipso
              (&IH (others &compare &s (&x :: &l')%list) &a
                (arranging.bounding.strictness &s &l' &x (Nat0.Positive &q) &inside &b) &r).
          ++ intro e.
            ex &e quodlibet.
Qed.

(* A graph with a topological order has no cycle. *)
(* Graph.Directed.arranging.acyclicity *)
Local Lemma acyclicity
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (order : List K),
      Topological order g -> Acyclic g.
Proof.
  intros K compare g order h.
  match &h with | covered ordered end.
  lemma split
    : forall (a : &K) (l : List &K),
        l contains_member a -> forsome (q : List &K), forsome (r : List &K), l = (q ++ a :: r)%list.
  {
    intros a l.
    match &l with | | y l' by IH end per List.induction.
    - intro c.
      simpl Container.Contains, List.List_container, List.Contains in &c.
      ex &c quodlibet.
    - intro c.
      match &c with | same | later end.
      + exists (@List.Nil &K), &l'.
        leibniz &same in |- *.
        simpl List.concat in |- *.
        quod idem est.
      + match (&IH &later) with | introduction q h' end.
        match &h' with | introduction r e end.
        exists (&y :: &q)%list, &r.
        leibniz &e in |- *.
        simpl List.concat in |- *.
        quod idem est.
  }
  lemma regroup
    : forall (q : List &K) (a : &K) (r : List &K) (b : &K) (l2 : List &K),
        ((q ++ a :: r) ++ b :: l2)%list = (q ++ a :: (r ++ b :: l2))%list.
  {
    intros q a r b l2.
    leibniz (List.concatenation.associativity &q (&a :: &r)%list (&b :: &l2)%list) in |- *.
    simpl List.concat in |- *.
    quod idem est.
  }
  lemma before
    : forall (a : &K) (b : &K), Edge a b &g ->
        forall (l1 : List &K) (l2 : List &K), &order = (l1 ++ b :: l2)%list -> l1 contains_member a.
  {
    intros a b f l1 l2 e.
    let proof inside := modus aequans (&covered &a), (arranging.origin &a &b &g &f).
    leibniz &e in &inside.
    modus aequans (List.membership.distributivity.over.concatenation &a &l1 (&b :: &l2)%list),
      &inside |- d.
    match &d with | left | right end.
    - ipso &left.
    - match (&ordered &l1 &b &l2 &e) with | _ none end.
      ex (&none &a &right &f) quodlibet.
  }
  lemma beyond
    : forall (a : &K) (b : &K) (c : &K), Edge a b &g ->
        (forall (l1 : List &K) (l2 : List &K),
          &order = (l1 ++ c :: l2)%list -> l1 contains_member b) ->
        forall (l1 : List &K) (l2 : List &K), &order = (l1 ++ c :: l2)%list -> l1 contains_member a.
  {
    intros a b c f IH l1 l2 e.
    match (&split &b &l1 (&IH &l1 &l2 &e)) with | introduction q h' end.
    match &h' with | introduction r e' end.
    lemma whole : &order = (&q ++ &b :: (&r ++ &c :: &l2))%list.
    {
      leibniz &e, &e' in |- *.
      ipso (&regroup &q &b &r &c &l2).
    }
    let proof ina := &before &a &b &f &q (&r ++ &c :: &l2)%list &whole.
    leibniz &e' in |- *.
    ipso
      (modus aequans (List.membership.distributivity.over.concatenation &a &q (&b :: &r)%list),
        (disjoin &ina, _)).
  }
  lemma earlier
    : forall (a : &K) (b : &K),
        Closure.Transitive (fun (x : &K) (y : &K) . Edge x y &g) a b ->
        forall (l1 : List &K) (l2 : List &K), &order = (l1 ++ b :: l2)%list -> l1 contains_member a.
  {
    ipso
      (Closure.Transitive.induction &K (fun (x : &K) (y : &K) . Edge x y &g)
        (fun (a : &K) (b : &K) .
          forall (l1 : List &K) (l2 : List &K),
            &order = (l1 ++ b :: l2)%list -> l1 contains_member a)
        &before
        (fun (a : &K) (b : &K) (c : &K) (f : Edge a b &g)
            (_ : Closure.Transitive (fun (x : &K) (y : &K) . Edge x y &g) b c)
            (IH : forall (l1 : List &K) (l2 : List &K),
              &order = (l1 ++ c :: l2)%list -> l1 contains_member b) .
          &beyond a b c f IH)).
  }
  simpl Acyclic in |- *.
  intro v.
  simpl (~ _) in |- *.
  intro t.
  lemma vertex : Contains &v &g.
  {
    ipso
      (Closure.Transitive.induction &K (fun (x : &K) (y : &K) . Edge x y &g)
        (fun (a : &K) (_ : &K) . Contains a &g)
        (fun (a : &K) (b : &K) (f : Edge a b &g) . arranging.origin a b &g f)
        (fun (a : &K) (b : &K) (c : &K) (f : Edge a b &g)
            (_ : Closure.Transitive (fun (x : &K) (y : &K) . Edge x y &g) b c)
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
    leibniz &e, &e' in |- *.
    ipso (&regroup &q &v &r &v &l2).
  }
  match (&ordered &q &v (&r ++ &v :: &l2)%list &whole) with | once _ end.
  simpl (~ _) in &once.
  ipso
    (&once
      (modus aequans (List.membership.distributivity.over.concatenation &v &r (&v :: &l2)%list),
        (disjoin _, (disjoin (refl &v), _)))).
Qed.

End arranging. (* Graph.Directed.arranging *)

Module sorting. (* Graph.Directed.sorting *)

Module topological. (* Graph.Directed.sorting.topological *)

(* Graph.Directed.sorting.topological.soundness *)
Theorem soundness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (l : List K),
      sort.topological g = Some l -> Topological l g.
Proof.
  intros K compare lt C g l e.
  match
    (arranging.soundness &g (Nat0.Fast.convert.into.nat0 (count.vertices &g)) (vertices &g) &l &e)
    with | covered ordered end.
  simpl Topological in |- *.
  divide et impera.
  - intro v.
    divide et impera.
    + intro h.
      ipso (modus aequans (vertices.membership &v &g), (modus aequans (&covered &v), &h)).
    + intro h.
      ipso (modus aequans (&covered &v), (modus aequans (vertices.membership &v &g), &h)).
  - ipso &ordered.
Qed.

(* Graph.Directed.sorting.topological.failure *)
Theorem failure
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare),
      sort.topological g = None <-> ~ Acyclic g.
Proof.
  intros K compare lt C g.
  divide et impera.
  - intro e.
    simpl (~ _) in |- *.
    intro a.
    lemma start : Bounded (vertices &g) (Nat0.Fast.convert.into.nat0 (count.vertices &g)).
    {
      leibniz (counting.vertices.specification &g) in |- *.
      ipso (arranging.bounding.length (vertices &g)).
    }
    ipso
      (arranging.completeness &g (Nat0.Fast.convert.into.nat0 (count.vertices &g)) (vertices &g)
        &a &start &e).
  - intro n.
    match (sort.topological &g) with | | l end |- e.
    + quod idem est.
    + ex (&n (arranging.acyclicity &g &l (sorting.topological.soundness &g &l &e))) quodlibet.
Qed.

End topological. (* Graph.Directed.sorting.topological *)

End sorting. (* Graph.Directed.sorting *)

Module acyclicity. (* Graph.Directed.acyclicity *)

(* Graph.Directed.acyclicity.reflection *)
Theorem reflection
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare),
      Assert (test.acyclic g) <-> Acyclic g.
Proof.
  intros K compare lt C g.
  simpl test.acyclic, Option.test.some in |- *.
  match (sort.topological &g) with | | l end |- e.
  - divide et impera.
    + intro h.
      simpl Assert in &h.
      ex &h quodlibet.
    + intro a.
      let proof n := modus aequans (sorting.topological.failure &g), &e.
      ex (&n &a) quodlibet.
  - divide et impera.
    + intro h.
      ipso (arranging.acyclicity &g &l (sorting.topological.soundness &g &l &e)).
    + intro a.
      ipso (modus aequans (Assert.specification true), (refl true)).
Qed.

End acyclicity. (* Graph.Directed.acyclicity *)

Module walking. (* Graph.Directed.walking *)

(* Graph.Directed.walking.appending *)
Local Lemma appending
  : forall {K : Type} (r : List K) (x : K), bottom (r ++ x :: [])%list = Some x.
Proof.
  intros K r x.
  match &r with | | v r' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - match &r' with | | w r'' end.
    + ipso (Identity.reflexivity _).
    + ipso &IH.
Qed.

(* Graph.Directed.walking.head *)
Local Lemma head : forall {K : Type} (l : List K), bottom (List.reverse l) = List.head l.
Proof.
  intros K l.
  match &l with | | x l' end.
  - ipso (Identity.reflexivity _).
  - lemma e : List.reverse (&x :: &l')%list = (List.reverse &l' ++ &x :: [])%list.
    {
      ipso (List.appending.specification (List.reverse &l') &x).
    }
    leibniz &e in |- *.
    ipso (walking.appending (List.reverse &l') &x).
Qed.

(* Graph.Directed.walking.last *)
Local Lemma last : forall {K : Type} (l : List K), List.last l = List.head (List.reverse l).
Proof.
  intros K l.
  simpl List.last in |- *.
  leibniz (List.reversal.fast.specification &l) in |- *.
  quod idem est.
Qed.

(* Graph.Directed.walking.extension *)
Local Lemma extension
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (r : List K) (x : K),
      Back (r ++ x :: [])%list g
      <-> Back r g /\ Contains x g
          /\ (match bottom r with
              | None   => Verum
              | Some w => Edge x w g
              end).
Proof.
  intros K compare g r x.
  match &r with | | v r' by IH end per List.induction.
  - divide et impera.
    + intro h.
      match &h with | cx _ end.
      ipso (conjoin I, (conjoin &cx, I)).
    + intro h.
      match &h with | _ rest end.
      match &rest with | cx _ end.
      ipso (conjoin &cx, (conjoin I, I)).
  - match &r' with | | w r'' end.
    + divide et impera.
      * intro h.
        match &h with | cv rest end.
        match &rest with | e bx end.
        match &bx with | cx _ end.
        ipso (conjoin (conjoin &cv, (conjoin I, I)), (conjoin &cx, &e)).
      * intro h.
        match &h with | bv rest end.
        match &bv with | cv _ end.
        match &rest with | cx e end.
        ipso (conjoin &cv, (conjoin &e, (conjoin &cx, (conjoin I, I)))).
    + divide et impera.
      * intro h.
        match &h with | cv rest end.
        match &rest with | e b end.
        match (modus aequans &IH, &b) with | bw rest' end.
        match &rest' with | cx f end.
        ipso (conjoin (conjoin &cv, (conjoin &e, &bw)), (conjoin &cx, &f)).
      * intro h.
        match &h with | bv rest end.
        match &bv with | cv rest' end.
        match &rest' with | e bw end.
        match &rest with | cx f end.
        ipso (conjoin &cv, (conjoin &e, (modus aequans &IH, (conjoin &bw, (conjoin &cx, &f))))).
Qed.

(* Graph.Directed.walking.reversal *)
Local Lemma reversal
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (l : List K),
      Walk l g <-> Back (List.reverse l) g.
Proof.
  intros K compare g l.
  match &l with | | x l' by IH end per List.induction.
  - divide et impera.
    + intro h.
      ipso I.
    + intro h.
      ipso I.
  - lemma e : List.reverse (&x :: &l')%list = (List.reverse &l' ++ &x :: [])%list.
    {
      ipso (List.appending.specification (List.reverse &l') &x).
    }
    leibniz &e in |- *.
    let proof b := walking.extension &g (List.reverse &l') &x.
    leibniz (walking.head &l') in &b.
    match &l' with | | y l'' end.
    + divide et impera.
      * intro h.
        match &h with | cx _ end.
        ipso (modus aequans &b, (conjoin I, (conjoin &cx, I))).
      * intro h.
        match (modus aequans &b, &h) with | _ rest end.
        match &rest with | cx _ end.
        ipso (conjoin &cx, (conjoin I, I)).
    + divide et impera.
      * intro h.
        match &h with | cx rest end.
        match &rest with | f w end.
        ipso (modus aequans &b, (conjoin (modus aequans &IH, &w), (conjoin &cx, &f))).
      * intro h.
        match (modus aequans &b, &h) with | br rest end.
        match &rest with | cx f end.
        ipso (conjoin &cx, (conjoin &f, (modus aequans &IH, &br))).
Qed.

(* Graph.Directed.walking.length *)
Local Lemma length
  : forall {K : Type} (l : List K), List.length (List.reverse l) = List.length l.
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - lemma e : List.reverse (&x :: &l')%list = (List.reverse &l' ++ &x :: [])%list.
    {
      ipso (List.appending.specification (List.reverse &l') &x).
    }
    leibniz &e in |- *.
    leibniz (List.length.additivity.over.concatenation (List.reverse &l') (&x :: [])%list), &IH
      in |- *.
    lemma one
      : List.length (&x :: &l')%list = Nat0.Fast.increment (List.length &l').
    {
      ipso (Identity.reflexivity _).
    }
    lemma unit : List.length (&x :: [])%list = Nat0.Fast.increment Nat0.Fast.Zero.
    {
      ipso (Identity.reflexivity _).
    }
    leibniz &one, &unit in |- *.
    mutatis mutandis in |- *.
    let n := Nat0.Fast.convert.into.nat0 (List.length &l') in |- *.
    leibniz (Nat0.incrementation.specification &n),
      (Nat0.addition.commutativity &n (Nat0.increment Nat0.Zero)) in |- *.
    simpl Nat0.increment in |- *.
    quod idem est.
Qed.

(* A walk read backward, turned around, is a walk from its bottom to its head. *)
(* Graph.Directed.walking.forward *)
Local Lemma forward
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (p : List K)
      (u : K) (v : K),
      Back p g -> List.head p = Some v -> bottom p = Some u ->
      Walk (List.reverse p) g /\ List.head (List.reverse p) = Some u
      /\ List.last (List.reverse p) = Some v.
Proof.
  intros K compare g p u v b hp bp.
  divide et impera.
  - lemma b' : Back (List.reverse (List.reverse &p)) &g.
    {
      leibniz (List.reversal.involution &p) in |- *.
      ipso &b.
    }
    ipso (modus aequans (walking.reversal &g (List.reverse &p)), &b').
  - divide et impera.
    + let proof h := walking.head (List.reverse &p).
      leibniz (List.reversal.involution &p) in &h.
      leibniz <- &h in |- *.
      ipso &bp.
    + leibniz (walking.last (List.reverse &p)), (List.reversal.involution &p) in |- *.
      ipso &hp.
Qed.

(* A walk turned around is a walk read backward, from its last vertex to its first. *)
(* Graph.Directed.walking.backward *)
Local Lemma backward
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (l : List K)
      (u : K) (v : K),
      Walk l g -> List.head l = Some u -> List.last l = Some v ->
      Back (List.reverse l) g /\ List.head (List.reverse l) = Some v
      /\ bottom (List.reverse l) = Some u.
Proof.
  intros K compare g l u v w hl ll.
  divide et impera.
  - ipso (modus aequans (walking.reversal &g &l), &w).
  - divide et impera.
    + leibniz <- (walking.last &l) in |- *.
      ipso &ll.
    + leibniz (walking.head &l) in |- *.
      ipso &hl.
Qed.

End walking. (* Graph.Directed.walking *)

Module layering. (* Graph.Directed.layering *)

Module bounding. (* Graph.Directed.layering.bounding *)

(* Graph.Directed.layering.bounding.successor *)
Local Lemma successor
  : forall {K : Type} (q : List K) (y : K) (k : Nat0),
      Bounded q k -> Bounded (y :: q)%list (Nat0.increment k).
Proof.
  intros K q y k h.
  match &k with | | p end.
  - match &q with | | z q' end.
    + ipso I.
    + simpl Bounded in &h.
      ex &h quodlibet.
  - ipso &h.
Qed.

(* Graph.Directed.layering.bounding.descent *)
Local Lemma descent
  : forall {K : Type} (r : List K) (v : K) (k : Nat0),
      Bounded (v :: r)%list (Nat0.increment k) -> Bounded r k.
Proof.
  intros K r v k h.
  match &k with | | p end.
  - ipso &h.
  - ipso &h.
Qed.

(* Graph.Directed.layering.bounding.emptiness *)
Local Lemma emptiness
  : forall {K : Type} (a : List K) (y : K), Bounded a Nat0.Zero -> a contains_member y -> Falsum.
Proof.
  intros K a y b c.
  match &a with | | x a' end.
  - simpl Container.Contains, List.List_container, List.Contains in &c.
    ex &c quodlibet.
  - simpl Bounded in &b.
    ex &b quodlibet.
Qed.

(* A list of [x] and what [q] holds fits each bound that [r] meets, where [r]
 * misses [k] and [q] meets it.
 *)
(* Graph.Directed.layering.bounding.exchange *)
Local Lemma exchange
  : forall {K : Type} (r : List K) (n : Nat0) (k : Nat0) (q : List K) (x : K),
      Bounded r n -> ~ Bounded r k -> Bounded q k -> Bounded (x :: q)%list n.
Proof.
  intros K r.
  match &r with | | y r' by IH end per List.induction.
  - intros n k q x b nb bq.
    ex (&nb I) quodlibet.
  - intros n k q x b nb bq.
    match &n with | | m end.
    + simpl Bounded in &b.
      ex &b quodlibet.
    + match &q with | | z q' end.
      * ipso I.
      * match &k with | | j end.
        -- simpl Bounded in &bq.
          ex &bq quodlibet.
        -- match &m with | | m' end.
          ++ match &j with | | j' end.
            ** ipso (&IH Nat0.Zero Nat0.Zero &q' &z &b &nb &bq).
            ** ipso (&IH Nat0.Zero (Nat0.Positive &j') &q' &z &b &nb &bq).
          ++ match &j with | | j' end.
            ** ipso (&IH (Nat0.Positive &m') Nat0.Zero &q' &z &b &nb &bq).
            ** ipso (&IH (Nat0.Positive &m') (Nat0.Positive &j') &q' &z &b &nb &bq).
Qed.

(* Graph.Directed.layering.bounding.weakening *)
Local Lemma weakening
  : forall {K : Type} (q : K -> Bool) (q' : K -> Bool) (l : List K) (n : Nat0),
      (forall (x : K), q' x = true -> q x = true) ->
      Bounded (List.filter q l) n -> Bounded (List.filter q' l) n.
Proof.
  intros K q q' l.
  match &l with | | x l' by IH end per List.induction.
  - intros n s h.
    ipso I.
  - intros n s h.
    simpl List.filter in &h |- *.
    match (Bool.dichotomy (&q' &x)) with | t' | f' end.
    + leibniz &t' in |- *.
      leibniz (&s &x &t') in &h.
      match &n with | | p end.
      * simpl Bounded in &h.
        ex &h quodlibet.
      * match &p with | | p' end.
        -- ipso (&IH Nat0.Zero &s &h).
        -- ipso (&IH (Nat0.Positive &p') &s &h).
    + leibniz &f' in |- *.
      match (Bool.dichotomy (&q &x)) with | t | f end.
      * leibniz &t in &h.
        match &n with | | p end.
        -- simpl Bounded in &h.
          ex &h quodlibet.
        -- match &p with | | p' end.
          ++ ipso
              (&IH (Nat0.Positive Nat.One) &s
                (arranging.bounding.extension (List.filter &q &l') Nat0.Zero &h)).
          ++ ipso
              (&IH (Nat0.Positive (Nat.Successor &p')) &s
                (arranging.bounding.extension (List.filter &q &l') (Nat0.Positive &p') &h)).
      * leibniz &f in &h.
        ipso (&IH &n &s &h).
Qed.

(* A filter that drops a vertex the other keeps is bounded one lower. *)
(* Graph.Directed.layering.bounding.shrinking *)
Local Lemma shrinking
  : forall {K : Type} (q : K -> Bool) (q' : K -> Bool) (l : List K) (y : K) (n : Nat0),
      (forall (x : K), q' x = true -> q x = true) -> l contains_member y -> q y = true ->
      q' y = false -> Bounded (List.filter q l) (Nat0.increment n) ->
      Bounded (List.filter q' l) n.
Proof.
  intros K q q' l y.
  match &l with | | x l' by IH end per List.induction.
  - intros n s c.
    simpl Container.Contains, List.List_container, List.Contains in &c.
    ex &c quodlibet.
  - intros n s c qy q'y h.
    simpl List.filter in &h |- *.
    match (Bool.dichotomy (&q' &x)) with | t' | f' end.
    + leibniz &t' in |- *.
      leibniz (&s &x &t') in &h.
      lemma later : &l' contains_member &y.
      {
        match &c with | same | later end.
        - leibniz &same in &q'y.
          leibniz &t' in &q'y.
          ex &q'y quodlibet.
        - ipso &later.
      }
      match &n with | | p end.
      * lemma inside : List.filter &q &l' contains_member &y.
        {
          ipso (modus aequans (List.filtering.specification &q &y &l'), (conjoin &later, &qy)).
        }
        ex (layering.bounding.emptiness (List.filter &q &l') &y &h &inside) quodlibet.
      * match &p with | | p' end.
        -- ipso (&IH Nat0.Zero &s &later &qy &q'y &h).
        -- ipso (&IH (Nat0.Positive &p') &s &later &qy &q'y &h).
    + leibniz &f' in |- *.
      match (Bool.dichotomy (&q &x)) with | t | f end.
      * leibniz &t in &h.
        ipso
          (layering.bounding.weakening &q &q' &l' &n &s
            (layering.bounding.descent (List.filter &q &l') &x &n &h)).
      * leibniz &f in &h.
        lemma later : &l' contains_member &y.
        {
          match &c with | same | later end.
          - leibniz &same in &qy.
            leibniz &f in &qy.
            ex &qy quodlibet.
          - ipso &later.
        }
        ipso (&IH &n &s &later &qy &q'y &h).
Qed.

(* Graph.Directed.layering.bounding.appending *)
Local Lemma appending
  : forall {K : Type} (a : List K) (x : K) (k : Nat0),
      Bounded a k -> Bounded (a ++ x :: [])%list (Nat0.increment k).
Proof.
  intros K a x.
  match &a with | | y a' by IH end per List.induction.
  - intros k h.
    match &k with | | p end.
    + ipso I.
    + ipso I.
  - intros k h.
    match &k with | | j end.
    + simpl Bounded in &h.
      ex &h quodlibet.
    + match &j with | | j' end.
      * ipso (&IH Nat0.Zero &h).
      * ipso (&IH (Nat0.Positive &j') &h).
Qed.

(* Graph.Directed.layering.bounding.reversal *)
Local Lemma reversal
  : forall {K : Type} (l : List K) (n : Nat0), Bounded l n -> Bounded (List.reverse l) n.
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - intros n h.
    ipso I.
  - intros n h.
    lemma e : List.reverse (&x :: &l')%list = (List.reverse &l' ++ &x :: [])%list.
    {
      ipso (List.appending.specification (List.reverse &l') &x).
    }
    leibniz &e in |- *.
    match &n with | | m end.
    + simpl Bounded in &h.
      ex &h quodlibet.
    + match &m with | | m' end.
      * ipso (layering.bounding.appending (List.reverse &l') &x Nat0.Zero (&IH Nat0.Zero &h)).
      * ipso
          (layering.bounding.appending (List.reverse &l') &x (Nat0.Positive &m')
            (&IH (Nat0.Positive &m') &h)).
Qed.

(* Graph.Directed.layering.bounding.order *)
Local Lemma order
  : forall {K : Type} (l : List K) (n : Nat0),
      Bounded l n -> (Nat0.Fast.convert.into.nat0 (List.length l) <= n)%n0.
Proof.
  intros K l.
  match &l with | | x l' by IH end per List.induction.
  - intros n h.
    ipso (Nat0.order.bottom &n).
  - intros n h.
    lemma step
      : Nat0.Fast.convert.into.nat0 (List.length (&x :: &l')%list)
        = Nat0.increment (Nat0.Fast.convert.into.nat0 (List.length &l')).
    {
      ipso (Nat0.Fast.conversion.incrementation (List.length &l')).
    }
    leibniz &step in |- *.
    match &n with | | m end.
    + simpl Bounded in &h.
      ex &h quodlibet.
    + lemma climb
        : forall (a : Nat0) (b : Nat0), (a <= b)%n0 -> (Nat0.increment a <= Nat0.increment b)%n0.
      {
        intros a b ab.
        leibniz (Nat0.incrementation.specification &a), (Nat0.incrementation.specification &b)
          in |- *.
        ipso (Nat0.addition.order.monotonicity (Nat0.Positive Nat.One) &a &b &ab).
      }
      match &m with | | m' end.
      * ipso (&climb _ Nat0.Zero (&IH Nat0.Zero &h)).
      * ipso (&climb _ (Nat0.Positive &m') (&IH (Nat0.Positive &m') &h)).
Qed.

End bounding. (* Graph.Directed.layering.bounding *)

(* Graph.Directed.layering.membership *)
Local Lemma membership
  : forall {K : Type} {compare : K -> K -> Comparison} {V : Type} (k : K)
      (m : Map.Sorted compare V),
      Map.Sorted.test.member k m = true <-> forsome (v : V), Map.Sorted.find k m = Some v.
Proof.
  intros K compare V k m.
  simpl Map.Sorted.test.member in |- *.
  match (Map.Sorted.find &k &m) with | | v end |- e.
  - divide et impera.
    + intro h.
      ex &h quodlibet.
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

Module admitting. (* Graph.Directed.layering.admitting *)

(* Graph.Directed.layering.admitting.step *)
Local Lemma step
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (y : K) (s : List K)
      (c : List (List K)) (N : List (List K)) (T : Map.Sorted compare (List K)),
      admit g ((y :: s) :: c)%list N T
      = match Map.Sorted.test.member y g with
        | true  =>
            match Map.Sorted.test.member y T with
            | true  => admit g c N T
            | false => admit g c ((y :: s) :: N)%list (Map.Sorted.insert y (y :: s)%list T)
            end
        | false => admit g c N T
        end.
Proof.
  intros K compare lt C g y s c N T.
  ipso (Identity.reflexivity _).
Qed.

(* Graph.Directed.layering.admitting.insertion *)
Local Lemma insertion
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (T : Map.Sorted compare (List K)) (y : K) (q : List K) (v : K)
      (p : List K),
      Map.Sorted.test.member y T = false -> Map.Sorted.find v T = Some p ->
      Map.Sorted.find v (Map.Sorted.insert y q T) = Some p.
Proof.
  intros K compare lt C T y q v p n e.
  match (Bool.dichotomy (Ordered.equal_to &compare &v &y)) with | t | f end.
  - let proof same := modus aequans (Ordered.comparison.equality.reflection &v &y), &t.
    leibniz &same in &e.
    let proof mem := modus aequans (layering.membership &y &T), (Exists.introduction &p &e).
    leibniz &n in &mem.
    ex &mem quodlibet.
  - let proof other := modus aequans (Ordered.comparison.equality.refutation &v &y), &f.
    leibniz (Map.Sorted.insertion.independence &v &y &q &T &other) in |- *.
    ipso &e.
Qed.

(* Graph.Directed.layering.admitting.persistence *)
Local Lemma persistence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (c : List (List K)) (N : List (List K))
      (T : Map.Sorted compare (List K)) (v : K) (p : List K),
      Map.Sorted.find v T = Some p -> Map.Sorted.find v (Product.second (admit g c N T)) = Some p.
Proof.
  intros K compare lt C g c.
  match &c with | | q c' by IH end per List.induction.
  - intros N T v p e.
    ipso &e.
  - intros N T v p e.
    match &q with | | y s end.
    + ipso (&IH &N &T &v &p &e).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in |- *.
      match (Map.Sorted.test.member &y &g) with | | end |- m.
      * match (Map.Sorted.test.member &y &T) with | | end |- n.
        -- ipso (&IH &N &T &v &p &e).
        -- ipso
            (&IH ((&y :: &s) :: &N)%list (Map.Sorted.insert &y (&y :: &s)%list &T) &v &p
              (layering.admitting.insertion &T &y (&y :: &s)%list &v &p &n &e)).
      * ipso (&IH &N &T &v &p &e).
Qed.

(* Graph.Directed.layering.admitting.keeping *)
Local Lemma keeping
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (c : List (List K)) (N : List (List K))
      (T : Map.Sorted compare (List K)) (v : K),
      Map.Sorted.test.member v T = true ->
      Map.Sorted.test.member v (Product.second (admit g c N T)) = true.
Proof.
  intros K compare lt C g c N T v h.
  match (modus aequans (layering.membership &v &T), &h) with | introduction p e end.
  ipso
    (modus aequans (layering.membership &v (Product.second (admit &g &c &N &T))),
      (Exists.introduction &p (layering.admitting.persistence &g &c &N &T &v &p &e))).
Qed.

(* Graph.Directed.layering.admitting.origin *)
Local Lemma origin
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (c : List (List K)) (N : List (List K))
      (T : Map.Sorted compare (List K)) (v : K) (p : List K),
      Map.Sorted.find v (Product.second (admit g c N T)) = Some p ->
      Map.Sorted.find v T = Some p
      \/ (c contains_member p /\ List.head p = Some v /\ Contains v g
          /\ Map.Sorted.test.member v T = false).
Proof.
  intros K compare lt C g c.
  match &c with | | q c' by IH end per List.induction.
  - intros N T v p e.
    ipso (disjoin &e, _).
  - intros N T v p e.
    lemma shift
      : (&c' contains_member &p /\ List.head &p = Some &v /\ Contains &v &g
          /\ Map.Sorted.test.member &v &T = false) ->
        (&q :: &c')%list contains_member &p /\ List.head &p = Some &v /\ Contains &v &g
        /\ Map.Sorted.test.member &v &T = false.
    {
      intro h.
      match &h with | inside rest end.
      ipso (conjoin (disjoin _, &inside), &rest).
    }
    match &q with | | y s end.
    + match (&IH &N &T &v &p &e) with | old | new end.
      * ipso (disjoin &old, _).
      * ipso (disjoin _, (&shift &new)).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in &e.
      match (Map.Sorted.test.member &y &g) with | | end |- m.
      * match (Map.Sorted.test.member &y &T) with | | end |- n.
        -- match (&IH &N &T &v &p &e) with | old | new end.
          ++ ipso (disjoin &old, _).
          ++ ipso (disjoin _, (&shift &new)).
        -- match (&IH ((&y :: &s) :: &N)%list (Map.Sorted.insert &y (&y :: &s)%list &T) &v &p &e)
            with | old | new end.
          ++ match (Bool.dichotomy (Ordered.equal_to &compare &v &y)) with | t | f end.
            ** let proof same := modus aequans (Ordered.comparison.equality.reflection &v &y), &t.
              leibniz &same in &old |- *.
              leibniz (Map.Sorted.insertion.retrieval &y (&y :: &s)%list &T) in &old.
              let proof pe := Option.some.injectivity &old.
              leibniz <- &pe in |- *.
              ipso
                (disjoin _,
                  (conjoin (disjoin (refl _), _),
                    (conjoin (refl _), (conjoin &m, &n)))).
            ** let proof other := modus aequans (Ordered.comparison.equality.refutation &v &y), &f.
              leibniz (Map.Sorted.insertion.independence &v &y (&y :: &s)%list &T &other) in &old.
              ipso (disjoin &old, _).
          ++ match &new with | inside rest end.
            match &rest with | hd rest' end.
            match &rest' with | cv nv end.
            lemma nv' : Map.Sorted.test.member &v &T = false.
            {
              match (Bool.dichotomy (Map.Sorted.test.member &v &T)) with | t | f end.
              - lemma both
                  : Map.Sorted.test.member &v (Map.Sorted.insert &y (&y :: &s)%list &T) = true.
                {
                  ipso
                    (modus aequans
                      (Map.Sorted.insertion.membership &v &y (&y :: &s)%list &T), (disjoin _, &t)).
                }
                leibniz &nv in &both.
                ex &both quodlibet.
              - ipso &f.
            }
            ipso (disjoin _, (&shift (conjoin &inside, (conjoin &hd, (conjoin &cv, &nv'))))).
      * match (&IH &N &T &v &p &e) with | old | new end.
        -- ipso (disjoin &old, _).
        -- ipso (disjoin _, (&shift &new)).
Qed.

(* Graph.Directed.layering.admitting.absence *)
Local Lemma absence
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (T : Map.Sorted compare (List K)) (y : K) (q : List K) (v : K),
      Map.Sorted.test.member v (Map.Sorted.insert y q T) = false ->
      Map.Sorted.test.member v T = false.
Proof.
  intros K compare lt C T y q v h.
  match (Bool.dichotomy (Map.Sorted.test.member &v &T)) with | t | f end.
  - lemma both : Map.Sorted.test.member &v (Map.Sorted.insert &y &q &T) = true.
    {
      ipso (modus aequans (Map.Sorted.insertion.membership &v &y &q &T), (disjoin _, &t)).
    }
    leibniz &h in &both.
    ex &both quodlibet.
  - ipso &f.
Qed.

(* Graph.Directed.layering.admitting.frontier *)
Local Lemma frontier
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (c : List (List K)) (N : List (List K))
      (T : Map.Sorted compare (List K)) (q : List K),
      Product.first (admit g c N T) contains_member q ->
      N contains_member q
      \/ (c contains_member q
          /\ forsome (v : K),
                List.head q = Some v /\ Contains v g
                /\ Map.Sorted.find v (Product.second (admit g c N T)) = Some q
                /\ Map.Sorted.test.member v T = false).
Proof.
  intros K compare lt C g c.
  match &c with | | q0 c' by IH end per List.induction.
  - intros N T q h.
    ipso (disjoin &h, _).
  - intros N T q h.
    match &q0 with | | y s end.
    + match (&IH &N &T &q &h) with | old | new end.
      * ipso (disjoin &old, _).
      * match &new with | inside rest end.
        ipso (disjoin _, (conjoin (disjoin _, &inside), &rest)).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in &h |- *.
      match (Map.Sorted.test.member &y &g) with | | end |- m.
      * match (Map.Sorted.test.member &y &T) with | | end |- n.
        -- match (&IH &N &T &q &h) with | old | new end.
          ++ ipso (disjoin &old, _).
          ++ match &new with | inside rest end.
            ipso (disjoin _, (conjoin (disjoin _, &inside), &rest)).
        -- match (&IH ((&y :: &s) :: &N)%list (Map.Sorted.insert &y (&y :: &s)%list &T) &q &h)
            with | old | new end.
          ++ match &old with | same | older end.
            ** leibniz &same in |- *.
              let proof found
                := layering.admitting.persistence &g &c' ((&y :: &s) :: &N)%list
                    (Map.Sorted.insert &y (&y :: &s)%list &T) &y (&y :: &s)%list
                    (Map.Sorted.insertion.retrieval &y (&y :: &s)%list &T).
              ipso
                (disjoin _,
                  (conjoin (disjoin (refl _), _),
                    (Exists.introduction &y
                      (conjoin (refl _), (conjoin &m, (conjoin &found, &n)))))).
            ** ipso (disjoin &older, _).
          ++ match &new with | inside rest end.
            match &rest with | introduction v h' end.
            match &h' with | hd rest' end.
            match &rest' with | cv rest'' end.
            match &rest'' with | fv nv end.
            let proof nv'
              := layering.admitting.absence &T &y (&y :: &s)%list &v &nv.
            ipso
              (disjoin _,
                (conjoin (disjoin _, &inside),
                  (Exists.introduction &v (conjoin &hd, (conjoin &cv, (conjoin &fv, &nv')))))).
      * match (&IH &N &T &q &h) with | old | new end.
        -- ipso (disjoin &old, _).
        -- match &new with | inside rest end.
          ipso (disjoin _, (conjoin (disjoin _, &inside), &rest)).
Qed.

(* Graph.Directed.layering.admitting.coverage *)
Local Lemma coverage
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (c : List (List K)) (N : List (List K))
      (T : Map.Sorted compare (List K)) (q : List K) (y : K),
      c contains_member q -> List.head q = Some y -> Contains y g ->
      Map.Sorted.test.member y (Product.second (admit g c N T)) = true.
Proof.
  intros K compare lt C g c.
  match &c with | | q0 c' by IH end per List.induction.
  - intros N T q y h.
    simpl Container.Contains, List.List_container, List.Contains in &h.
    ex &h quodlibet.
  - intros N T q y h hd cy.
    match &q0 with | | z s end.
    + match &h with | same | later end.
      * leibniz &same in &hd.
        simpl List.head in &hd.
        ex &hd quodlibet.
      * ipso (&IH &N &T &q &y &later &hd &cy).
    + leibniz (layering.admitting.step &g &z &s &c' &N &T) in |- *.
      lemma yz : &q = (&z :: &s)%list -> &y = &z.
      {
        intro same.
        leibniz &same in &hd.
        ipso (symm (Option.some.injectivity &hd)).
      }
      match (Map.Sorted.test.member &z &g) with | | end |- m.
      * match (Map.Sorted.test.member &z &T) with | | end |- n.
        -- match &h with | same | later end.
          ++ leibniz (&yz &same) in |- *.
            ipso (layering.admitting.keeping &g &c' &N &T &z &n).
          ++ ipso (&IH &N &T &q &y &later &hd &cy).
        -- match &h with | same | later end.
          ++ leibniz (&yz &same) in |- *.
            ipso
              (layering.admitting.keeping &g &c' ((&z :: &s) :: &N)%list
                (Map.Sorted.insert &z (&z :: &s)%list &T) &z
                (modus aequans (Map.Sorted.insertion.membership &z &z (&z :: &s)%list &T),
                  (disjoin (refl &z), _))).
          ++ ipso (&IH ((&z :: &s) :: &N)%list (Map.Sorted.insert &z (&z :: &s)%list &T) &q &y
                    &later &hd &cy).
      * match &h with | same | later end.
        -- let proof e := &yz &same.
          leibniz &e in &cy.
          simpl Contains, test.member in &cy.
          leibniz &m in &cy.
          ex &cy quodlibet.
        -- ipso (&IH &N &T &q &y &later &hd &cy).
Qed.

(* Graph.Directed.layering.admitting.retention *)
Local Lemma retention
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (c : List (List K)) (N : List (List K))
      (T : Map.Sorted compare (List K)) (q : List K),
      N contains_member q -> Product.first (admit g c N T) contains_member q.
Proof.
  intros K compare lt C g c.
  match &c with | | q0 c' by IH end per List.induction.
  - intros N T q h.
    ipso &h.
  - intros N T q h.
    match &q0 with | | y s end.
    + ipso (&IH &N &T &q &h).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in |- *.
      match (Map.Sorted.test.member &y &g) with | | end |- m.
      * match (Map.Sorted.test.member &y &T) with | | end |- n.
        -- ipso (&IH &N &T &q &h).
        -- ipso
            (&IH ((&y :: &s) :: &N)%list (Map.Sorted.insert &y (&y :: &s)%list &T) &q
              (disjoin _, &h)).
      * ipso (&IH &N &T &q &h).
Qed.

(* Graph.Directed.layering.admitting.queue *)
Local Lemma queue
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (c : List (List K)) (N : List (List K))
      (T : Map.Sorted compare (List K)) (v : K) (p : List K),
      Map.Sorted.find v (Product.second (admit g c N T)) = Some p ->
      Map.Sorted.test.member v T = false -> Product.first (admit g c N T) contains_member p.
Proof.
  intros K compare lt C g c.
  match &c with | | q0 c' by IH end per List.induction.
  - intros N T v p e n.
    let proof mem := modus aequans (layering.membership &v &T), (Exists.introduction &p &e).
    leibniz &n in &mem.
    ex &mem quodlibet.
  - intros N T v p e n.
    match &q0 with | | y s end.
    + ipso (&IH &N &T &v &p &e &n).
    + leibniz (layering.admitting.step &g &y &s &c' &N &T) in &e |- *.
      match (Map.Sorted.test.member &y &g) with | | end |- m.
      * match (Map.Sorted.test.member &y &T) with | | end |- ny.
        -- ipso (&IH &N &T &v &p &e &n).
        -- match (Bool.dichotomy (Ordered.equal_to &compare &v &y)) with | t | f end.
          ++ let proof same := modus aequans (Ordered.comparison.equality.reflection &v &y), &t.
            leibniz &same in &e.
            let proof found
              := layering.admitting.persistence &g &c' ((&y :: &s) :: &N)%list
                  (Map.Sorted.insert &y (&y :: &s)%list &T) &y (&y :: &s)%list
                  (Map.Sorted.insertion.retrieval &y (&y :: &s)%list &T).
            leibniz &found in &e.
            let proof pe := Option.some.injectivity &e.
            leibniz <- &pe in |- *.
            ipso
              (layering.admitting.retention &g &c' ((&y :: &s) :: &N)%list
                (Map.Sorted.insert &y (&y :: &s)%list &T) (&y :: &s)%list (disjoin (refl _), _)).
          ++ let proof other := modus aequans (Ordered.comparison.equality.refutation &v &y), &f.
            lemma n' : Map.Sorted.test.member &v (Map.Sorted.insert &y (&y :: &s)%list &T) = false.
            {
              match (Bool.dichotomy
                      (Map.Sorted.test.member &v (Map.Sorted.insert &y (&y :: &s)%list &T)))
                with | t' | f' end.
              - modus aequans (Map.Sorted.insertion.membership &v &y (&y :: &s)%list &T), &t' |- d.
                match &d with | same | old end.
                + ex (&other &same) quodlibet.
                + leibniz &n in &old.
                  ex &old quodlibet.
              - ipso &f'.
            }
            ipso
              (&IH ((&y :: &s) :: &N)%list (Map.Sorted.insert &y (&y :: &s)%list &T) &v &p &e
                &n').
      * ipso (&IH &N &T &v &p &e &n).
Qed.

End admitting. (* Graph.Directed.layering.admitting *)

(* Graph.Directed.layering.candidacy *)
Local Lemma candidacy
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (F : List (List K)) (p : List K),
      candidates g F contains_member p ->
      forsome (q : List K),
        F contains_member q
        /\ forsome (y : K),
            p = (y :: q)%list /\ forsome (x : K), List.head q = Some x /\ Edge x y g.
Proof.
  intros K compare lt C g F p h.
  simpl candidates in &h.
  modus aequans
    (List.binding.membership &F
      (fun (q : List &K) .
        match q with
        | List.Nil      => List.Nil
        | List.Cons x _ =>
            List.map (fun (y : &K) . List.Cons y q)
              (Menge.Sorted.convert.into.list (successors x &g))
        end)
      &p), &h |- d.
  match &d with | introduction q h' end.
  match &h' with | inside m end.
  match &q with | | x s end.
  - simpl Container.Contains, List.List_container, List.Contains in &m.
    ex &m quodlibet.
  - modus aequans
      (List.mapping.membership.specification (fun (y : &K) . List.Cons y (&x :: &s)%list) &p
        (Menge.Sorted.convert.into.list (successors &x &g))), &m |- d'.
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
        -- ipso (Identity.reflexivity _).
        -- simpl Edge, test.edge in |- *.
          ipso (modus aequans (Menge.Sorted.conversion.membership &y (successors &x &g)), &iny).
Qed.

(* Graph.Directed.layering.offering *)
Local Lemma offering
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (F : List (List K)) (q : List K) (x : K)
      (y : K),
      F contains_member q -> List.head q = Some x -> Edge x y g ->
      candidates g F contains_member (y :: q)%list.
Proof.
  intros K compare lt C g F q x y inside hd f.
  simpl candidates in |- *.
  match &q with | | x' s end.
  - simpl List.head in &hd.
    ex &hd quodlibet.
  - let proof same := Option.some.injectivity &hd.
    leibniz &same in &inside |- *.
    simpl Edge, test.edge in &f.
    let proof listed
      := modus aequans (Menge.Sorted.conversion.membership &y (successors &x &g)), &f.
    let proof mapped
      := List.mapping.preservation.membership (fun (z : &K) . List.Cons z (&x :: &s)%list) &y
          (Menge.Sorted.convert.into.list (successors &x &g)) &listed.
    ipso
      (modus aequans
        (List.binding.membership &F
          (fun (q : List &K) .
            match q with
            | List.Nil      => List.Nil
            | List.Cons x _ =>
                List.map (fun (y : &K) . List.Cons y q)
                  (Menge.Sorted.convert.into.list (successors x &g))
            end)
          (&y :: &x :: &s)%list),
        (Exists.introduction (&x :: &s)%list (conjoin &inside, &mapped))).
Qed.

(* A walk of a new entry is a walk of [F] extended by one vertex. *)
(* Graph.Directed.layering.novelty *)
Local Lemma novelty
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (F : List (List K))
      (T : Map.Sorted compare (List K)) (v : K) (p : List K),
      Map.Sorted.find v (Product.second (admit g (candidates g F) List.Nil T)) = Some p ->
      Map.Sorted.test.member v T = false ->
      forsome (q : List K),
        F contains_member q /\ p = (v :: q)%list
        /\ forsome (x : K), List.head q = Some x /\ Edge x v g.
Proof.
  intros K compare lt C g F T v p e n.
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
    let proof yv := Option.some.injectivity &hd.
    leibniz &yv in &pe, &h3.
    exists &q.
    ipso (conjoin &inq, (conjoin &pe, &h3)).
Qed.

Module growth. (* Graph.Directed.layering.growth *)

(* Graph.Directed.layering.growth.soundness *)
Local Lemma soundness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (g : Directed compare) (F : List (List K))
      (T : Map.Sorted compare (List K)) (j : Nat),
      Sound u g T -> Front F T (Nat0.Positive j) ->
      Sound u g (Product.second (admit g (candidates g F) List.Nil T)).
Proof.
  intros K compare lt C u g F T j s f.
  simpl Sound in |- *.
  intros v p e.
  match (Bool.dichotomy (Map.Sorted.test.member &v &T)) with | t | n end.
  - match (modus aequans (layering.membership &v &T), &t) with | introduction p' e' end.
    let proof kept
      := layering.admitting.persistence &g (candidates &g &F) List.Nil &T &v &p' &e'.
    leibniz &kept in &e.
    let proof pe := Option.some.injectivity &e.
    leibniz <- &pe in |- *.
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
      * simpl List.head in &hq.
        ex &hq quodlibet.
      * let proof xx := Option.some.injectivity &hq.
        leibniz <- &xx in &exv.
        ipso
          (conjoin (Identity.reflexivity _), (conjoin (conjoin &cv, (conjoin &exv, &bq)), &botq)).
Qed.

(* Graph.Directed.layering.growth.leastness *)
Local Lemma leastness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (g : Directed compare) (F : List (List K))
      (T : Map.Sorted compare (List K)) (j : Nat),
      Least u g T -> Front F T (Nat0.Positive j) -> Near u g T (Nat0.Positive j) ->
      Least u g (Product.second (admit g (candidates g F) List.Nil T)).
Proof.
  intros K compare lt C u g F T j l f near.
  simpl Least in |- *.
  intros v p e r br hr botr n bound.
  match (Bool.dichotomy (Map.Sorted.test.member &v &T)) with | t | nv end.
  - match (modus aequans (layering.membership &v &T), &t) with | introduction p' e' end.
    let proof kept
      := layering.admitting.persistence &g (candidates &g &F) List.Nil &T &v &p' &e'.
    leibniz &kept in &e.
    let proof pe := Option.some.injectivity &e.
    leibniz <- &pe in |- *.
    ipso (&l &v &p' &e' &r &br &hr &botr &n &bound).
  - match (layering.novelty &g &F &T &v &p &e &nv) with | introduction q h end.
    match &h with | inq h' end.
    match &h' with | pe _ end.
    leibniz &pe in |- *.
    match (&f &q &inq) with | _ bq end.
    lemma missing : ~ Bounded &r (Nat0.Positive &j).
    {
      simpl (~ _) in |- *.
      intro b.
      let proof mem := &near &r &v &br &hr &botr &b.
      leibniz &nv in &mem.
      ex &mem quodlibet.
    }
    ipso (layering.bounding.exchange &r &n (Nat0.Positive &j) &q &v &bound &missing &bq).
Qed.

(* Graph.Directed.layering.growth.front *)
Local Lemma front
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (F : List (List K))
      (T : Map.Sorted compare (List K)) (j : Nat),
      Front F T (Nat0.Positive j) ->
      Front (Product.first (admit g (candidates g F) List.Nil T))
        (Product.second (admit g (candidates g F) List.Nil T)) (Nat0.Positive (Nat.Successor j)).
Proof.
  intros K compare lt C g F T j f.
  simpl Front in |- *.
  intros q h.
  match (layering.admitting.frontier &g (candidates &g &F) List.Nil &T &q &h) with | old | new end.
  - simpl Container.Contains, List.List_container, List.Contains in &old.
    ex &old quodlibet.
  - match &new with | inside rest end.
    match &rest with | introduction v h' end.
    match &h' with | hd rest' end.
    match &rest' with | _ rest'' end.
    match &rest'' with | fv _ end.
    divide et impera.
    + exists &v.
      ipso (conjoin &hd, &fv).
    + match (layering.candidacy &g &F &q &inside) with | introduction q0 h0 end.
      match &h0 with | inq h1 end.
      match &h1 with | introduction y h2 end.
      match &h2 with | qe _ end.
      match (&f &q0 &inq) with | _ bq end.
      leibniz &qe in |- *.
      ipso (layering.bounding.successor &q0 &y (Nat0.Positive &j) &bq).
Qed.

(* Graph.Directed.layering.growth.nearness *)
Local Lemma nearness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (g : Directed compare) (F : List (List K))
      (T : Map.Sorted compare (List K)) (j : Nat),
      Near u g T (Nat0.Positive j) -> Open g F T ->
      Near u g (Product.second (admit g (candidates g F) List.Nil T))
        (Nat0.Positive (Nat.Successor j)).
Proof.
  intros K compare lt C u g F T j near open.
  simpl Near in |- *.
  intros r v br hr botr bound.
  match &r with | | v' r' end.
  - simpl List.head in &hr.
    ex &hr quodlibet.
  - let proof vv := Option.some.injectivity &hr.
    leibniz &vv in &br, &botr, &bound.
    match &r' with | | w r'' end.
    + let proof uv := Option.some.injectivity &botr.
      lemma inside : Map.Sorted.test.member &v &T = true.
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

(* Graph.Directed.layering.growth.openness *)
Local Lemma openness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (F : List (List K))
      (T : Map.Sorted compare (List K)),
      Open g F T ->
      Open g (Product.first (admit g (candidates g F) List.Nil T))
        (Product.second (admit g (candidates g F) List.Nil T)).
Proof.
  intros K compare lt C g F T open.
  simpl Open in |- *.
  intros v p y e f cy.
  match (Bool.dichotomy (Map.Sorted.test.member &v &T)) with | t | nv end.
  - match (modus aequans (layering.membership &v &T), &t) with | introduction p' e' end.
    match (&open &v &p' &y &e' &f &cy) with | old | frontal end.
    + ipso (disjoin (layering.admitting.keeping &g (candidates &g &F) List.Nil &T &y &old), _).
    + match &frontal with | introduction q h end.
      match &h with | inq hq end.
      ipso
        (disjoin
          (layering.admitting.coverage &g (candidates &g &F) List.Nil &T (&y :: &q)%list &y
            (layering.offering &g &F &q &v &y &inq &hq &f) (Identity.reflexivity _) &cy),
          _).
  - match (layering.novelty &g &F &T &v &p &e &nv) with | introduction q h end.
    match &h with | _ h' end.
    match &h' with | pe _ end.
    let proof inn := layering.admitting.queue &g (candidates &g &F) List.Nil &T &v &p &e &nv.
    leibniz &pe in &inn.
    ipso
      (disjoin _, (Exists.introduction (&v :: &q)%list (conjoin &inn, (Identity.reflexivity _)))).
Qed.

End growth. (* Graph.Directed.layering.growth *)

(* A layer that adds a vertex leaves one vertex fewer unreached. *)
(* Graph.Directed.layering.shrinkage *)
Local Lemma shrinkage
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (F : List (List K))
      (T : Map.Sorted compare (List K)) (q : List K) (n : Nat0),
      Bounded (unreached g T) (Nat0.increment n) ->
      Product.first (admit g (candidates g F) List.Nil T) contains_member q ->
      Bounded (unreached g (Product.second (admit g (candidates g F) List.Nil T))) n.
Proof.
  intros K compare lt C g F T q n b inq.
  match (layering.admitting.frontier &g (candidates &g &F) List.Nil &T &q &inq)
    with | none | new end.
  - simpl Container.Contains, List.List_container, List.Contains in &none.
    ex &none quodlibet.
  - match &new with | _ rest end.
    match &rest with | introduction w h end.
    match &h with | _ rest' end.
    match &rest' with | cw rest'' end.
    match &rest'' with | fw nw end.
    lemma sub
      : forall (x : &K),
          Bool.negate
            (Map.Sorted.test.member x (Product.second (admit &g (candidates &g &F) List.Nil &T)))
          = true ->
          Bool.negate (Map.Sorted.test.member x &T) = true.
    {
      intros x h'.
      match (Bool.dichotomy (Map.Sorted.test.member x &T)) with | t | f end.
      - leibniz (layering.admitting.keeping &g (candidates &g &F) List.Nil &T x &t) in &h'.
        simpl Bool.negate in &h'.
        ex &h' quodlibet.
      - leibniz &f in |- *.
        simpl Bool.negate in |- *.
        quod idem est.
    }
    lemma inw : vertices &g contains_member &w.
    {
      ipso (modus aequans (vertices.membership &w &g), &cw).
    }
    lemma qw : Bool.negate (Map.Sorted.test.member &w &T) = true.
    {
      leibniz &nw in |- *.
      simpl Bool.negate in |- *.
      quod idem est.
    }
    lemma q'w
      : Bool.negate
          (Map.Sorted.test.member &w (Product.second (admit &g (candidates &g &F) List.Nil &T)))
        = false.
    {
      leibniz
        (modus aequans
          (layering.membership &w (Product.second (admit &g (candidates &g &F) List.Nil &T))),
          (Exists.introduction &q &fw))
        in |- *.
      simpl Bool.negate in |- *.
      quod idem est.
    }
    ipso
      (layering.bounding.shrinking (fun (x : &K) . Bool.negate (Map.Sorted.test.member x &T))
        (fun (x : &K) .
          Bool.negate
            (Map.Sorted.test.member x (Product.second (admit &g (candidates &g &F) List.Nil &T))))
        (vertices &g) &w &n &sub &inw &qw &q'w &b).
Qed.

Module unfolding. (* Graph.Directed.layering.unfolding *)

(* Graph.Directed.layering.unfolding.emptiness *)
Local Lemma emptiness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (p : Nat) (T : Map.Sorted compare (List K)),
      layers g (Nat0.Positive p) List.Nil T = T.
Proof.
  intros K compare lt C g p T.
  match &p with | | p' end.
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
Qed.

(* Graph.Directed.layering.unfolding.last *)
Local Lemma last
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (q : List K) (F : List (List K))
      (T : Map.Sorted compare (List K)),
      layers g (Nat0.Positive Nat.One) (q :: F)%list T
      = Product.second (admit g (candidates g (q :: F)%list) List.Nil T).
Proof.
  intros K compare lt C g q F T.
  ipso (Identity.reflexivity _).
Qed.

(* Graph.Directed.layering.unfolding.next *)
Local Lemma next
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (p : Nat) (q : List K)
      (F : List (List K)) (T : Map.Sorted compare (List K)),
      layers g (Nat0.Positive (Nat.Successor p)) (q :: F)%list T
      = match admit g (candidates g (q :: F)%list) List.Nil T with
        | Product.introduction N T' => layers g (Nat0.Positive p) N T'
        end.
Proof.
  intros K compare lt C g p q F T.
  ipso (Identity.reflexivity _).
Qed.

End unfolding. (* Graph.Directed.layering.unfolding *)

(* What the layers from a sound start end with: sound, least, closed, and
 * holding every key of the start.
 *)
(* Graph.Directed.layering.loop *)
Local Lemma loop
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (g : Directed compare) (p : Nat) (F : List (List K))
      (T : Map.Sorted compare (List K)) (j : Nat),
      Sound u g T -> Least u g T -> Front F T (Nat0.Positive j) -> Near u g T (Nat0.Positive j) ->
      Open g F T ->
      (forall (q : List K), F contains_member q -> Bounded (unreached g T) (Nat0.Positive p)) ->
      Sound u g (layers g (Nat0.Positive p) F T) /\ Least u g (layers g (Nat0.Positive p) F T)
      /\ Closed g (layers g (Nat0.Positive p) F T)
      /\ (forall (v : K),
            Map.Sorted.test.member v T = true ->
            Map.Sorted.test.member v (layers g (Nat0.Positive p) F T) = true).
Proof.
  intros K compare lt C u g p.
  match &p with | | p' by IH end per Nat.induction.
  - intros F T j s l f near open fuel.
    match &F with | | q0 F' end.
    + leibniz (layering.unfolding.emptiness &g Nat.One &T) in |- *.
      lemma closed : Closed &g &T.
      {
        simpl Closed in |- *.
        intros v p y e e' cy.
        match (&open &v &p &y &e &e' &cy) with | old | frontal end.
        - ipso &old.
        - match &frontal with | introduction q h end.
          match &h with | inq _ end.
          simpl Container.Contains, List.List_container, List.Contains in &inq.
          ex &inq quodlibet.
      }
      ipso
        (conjoin &s,
          (conjoin &l,
            (conjoin &closed, (fun (v : &K) (h : Map.Sorted.test.member v &T = true) . h)))).
    + leibniz (layering.unfolding.last &g &q0 &F' &T) in |- *.
      let proof s' := layering.growth.soundness &u &g (&q0 :: &F')%list &T &j &s &f.
      let proof l' := layering.growth.leastness &u &g (&q0 :: &F')%list &T &j &l &f &near.
      let proof open' := layering.growth.openness &g (&q0 :: &F')%list &T &open.
      lemma closed
        : Closed &g (Product.second (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)).
      {
        simpl Closed in |- *.
        intros v p y e e' cy.
        match (&open' &v &p &y &e &e' &cy) with | old | frontal end.
        - ipso &old.
        - match &frontal with | introduction q h end.
          match &h with | inq _ end.
          let proof none
            := layering.shrinkage &g (&q0 :: &F')%list &T &q Nat0.Zero
                (&fuel &q0 (disjoin (refl &q0), _)) &inq.
          match (Bool.dichotomy
                  (Map.Sorted.test.member &y
                    (Product.second (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T))))
            with | t | nt end.
          + ipso &t.
          + lemma iny
              : unreached &g
                  (Product.second (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T))
                contains_member &y.
            {
              simpl unreached in |- *.
              lemma kept
                : Bool.negate
                    (Map.Sorted.test.member &y
                      (Product.second (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)))
                  = true.
              {
                leibniz &nt in |- *.
                simpl Bool.negate in |- *.
                quod idem est.
              }
              ipso
                (modus aequans
                  (List.filtering.specification
                    (fun (x : &K) .
                      Bool.negate
                        (Map.Sorted.test.member x
                          (Product.second
                            (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T))))
                    &y (vertices &g)),
                  (conjoin (modus aequans (vertices.membership &y &g), &cy), &kept)).
            }
            ex
              (layering.bounding.emptiness
                (unreached &g
                  (Product.second (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)))
                &y &none &iny)
              quodlibet.
      }
      ipso
        (conjoin &s',
          (conjoin &l',
            (conjoin &closed,
              (fun (v : &K) (h : Map.Sorted.test.member v &T = true) .
                layering.admitting.keeping &g (candidates &g (&q0 :: &F')%list) List.Nil &T v
                  &h)))).
  - intros F T j s l f near open fuel.
    match &F with | | q0 F' end.
    + leibniz (layering.unfolding.emptiness &g (Nat.Successor &p') &T) in |- *.
      lemma closed : Closed &g &T.
      {
        simpl Closed in |- *.
        intros v p y e e' cy.
        match (&open &v &p &y &e &e' &cy) with | old | frontal end.
        - ipso &old.
        - match &frontal with | introduction q h end.
          match &h with | inq _ end.
          simpl Container.Contains, List.List_container, List.Contains in &inq.
          ex &inq quodlibet.
      }
      ipso
        (conjoin &s,
          (conjoin &l,
            (conjoin &closed, (fun (v : &K) (h : Map.Sorted.test.member v &T = true) . h)))).
    + leibniz (layering.unfolding.next &g &p' &q0 &F' &T) in |- *.
      let proof s' := layering.growth.soundness &u &g (&q0 :: &F')%list &T &j &s &f.
      let proof l' := layering.growth.leastness &u &g (&q0 :: &F')%list &T &j &l &f &near.
      let proof f' := layering.growth.front &g (&q0 :: &F')%list &T &j &f.
      let proof near' := layering.growth.nearness &u &g (&q0 :: &F')%list &T &j &near &open.
      let proof open' := layering.growth.openness &g (&q0 :: &F')%list &T &open.
      let proof keep := layering.admitting.keeping &g (candidates &g (&q0 :: &F')%list) List.Nil &T.
      lemma fuel'
        : forall (q : List &K),
            Product.first (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)
              contains_member q ->
            Bounded
              (unreached &g
                (Product.second (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T)))
              (Nat0.Positive &p').
      {
        intros q inq.
        ipso
          (layering.shrinkage &g (&q0 :: &F')%list &T q (Nat0.Positive &p')
            (&fuel &q0 (disjoin (refl &q0), _)) &inq).
      }
      match (admit &g (candidates &g (&q0 :: &F')%list) List.Nil &T) with | introduction N T' end
        |- e.
      match (&IH &N &T' (Nat.Successor &j) &s' &l' &f' &near' &open' &fuel') with | s'' rest end.
      match &rest with | l'' rest' end.
      match &rest' with | closed keep' end.
      ipso
        (conjoin &s'',
          (conjoin &l'',
            (conjoin &closed,
              (fun (v : &K) (h : Map.Sorted.test.member v &T = true) . &keep' v (&keep v &h))))).
Qed.

(* Graph.Directed.layering.beginning *)
Local Lemma beginning
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (p : List K),
      Map.Sorted.find v (Map.Sorted.insert u (u :: [])%list (Map.Sorted.empty compare)) = Some p ->
      v = u /\ p = (u :: [])%list.
Proof.
  intros K compare lt C u v p e.
  match (Bool.dichotomy (Ordered.equal_to &compare &v &u)) with | t | f end.
  - let proof same := modus aequans (Ordered.comparison.equality.reflection &v &u), &t.
    leibniz &same in &e |- *.
    leibniz (Map.Sorted.insertion.retrieval &u (&u :: [])%list (Map.Sorted.empty &compare)) in &e.
    ipso (conjoin (refl &u), (symm (Option.some.injectivity &e))).
  - let proof other := modus aequans (Ordered.comparison.equality.refutation &v &u), &f.
    leibniz
      (Map.Sorted.insertion.independence &v &u (&u :: [])%list (Map.Sorted.empty &compare) &other),
      (Map.Sorted.emptiness &compare (List &K) &v)
      in &e.
    ex &e quodlibet.
Qed.

(* What the breadth-first search from [u] ends with. *)
(* Graph.Directed.layering.result *)
Local Lemma result
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (g : Directed compare),
      Sound u g (reached u g) /\ Least u g (reached u g) /\ Closed g (reached u g)
      /\ (Contains u g -> Map.Sorted.test.member u (reached u g) = true).
Proof.
  intros K compare lt C u g.
  simpl reached in |- *.
  match (Map.Sorted.test.member &u &g) with | | end |- m.
  - lemma start : Bounded (vertices &g) (Nat0.Fast.convert.into.nat0 (count.vertices &g)).
    {
      leibniz (counting.vertices.specification &g) in |- *.
      ipso (arranging.bounding.length (vertices &g)).
    }
    lemma inu : vertices &g contains_member &u.
    {
      ipso (modus aequans (vertices.membership &u &g), &m).
    }
    match (Nat0.Fast.convert.into.nat0 (count.vertices &g)) with | | p end |- ev.
    + ex (layering.bounding.emptiness (vertices &g) &u &start &inu) quodlibet.
    + lemma s0 : Sound &u &g (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare)).
      {
        simpl Sound in |- *.
        intros v p0 e.
        match (layering.beginning &u &v &p0 &e) with | vu pu end.
        leibniz &vu, &pu in |- *.
        ipso (conjoin (refl _), (conjoin (conjoin &m, (conjoin I, I)), (refl _))).
      }
      lemma l0 : Least &u &g (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare)).
      {
        simpl Least in |- *.
        intros v p0 e r br hr botr n b.
        match (layering.beginning &u &v &p0 &e) with | _ pu end.
        leibniz &pu in |- *.
        match &r with | | x r' end.
        - simpl List.head in &hr.
          ex &hr quodlibet.
        - match &n with | | k end.
          + simpl Bounded in &b.
            ex &b quodlibet.
          + ipso I.
      }
      lemma f0
        : Front ((&u :: []) :: [])%list
            (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare))
            (Nat0.Positive Nat.One).
      {
        simpl Front in |- *.
        intros q inq.
        match &inq with | same | none end.
        - leibniz &same in |- *.
          divide et impera.
          + exists &u.
            ipso
              (conjoin (refl _),
                (Map.Sorted.insertion.retrieval &u (&u :: [])%list (Map.Sorted.empty &compare))).
          + ipso I.
        - simpl List.Contains in &none.
          ex &none quodlibet.
      }
      lemma n0
        : Near &u &g (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare))
            (Nat0.Positive Nat.One).
      {
        simpl Near in |- *.
        intros r v br hr botr b.
        match &r with | | x r' end.
        - simpl List.head in &hr.
          ex &hr quodlibet.
        - match &r' with | | w r'' end.
          + let proof xv := Option.some.injectivity &hr.
            let proof xu := Option.some.injectivity &botr.
            leibniz <- &xv in |- *.
            leibniz &xu in |- *.
            ipso
              (modus aequans
                (Map.Sorted.insertion.membership &u &u (&u :: [])%list (Map.Sorted.empty &compare)),
                (disjoin (refl &u), _)).
          + simpl Bounded in &b.
            ex &b quodlibet.
      }
      lemma o0
        : Open &g ((&u :: []) :: [])%list
            (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare)).
      {
        simpl Open in |- *.
        intros v p0 y e e' cy.
        match (layering.beginning &u &v &p0 &e) with | vu _ end.
        leibniz &vu in |- *.
        ipso
          (disjoin _,
            (Exists.introduction (&u :: [])%list (conjoin (disjoin (refl _), _), (refl _)))).
      }
      lemma fuel0
        : forall (q : List &K),
            ((&u :: []) :: [])%list contains_member q ->
            Bounded
              (unreached &g (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare)))
              (Nat0.Positive &p).
      {
        intros q inq.
        ipso
          (arranging.bounding.filtering
            (fun (x : &K) .
              Bool.negate
                (Map.Sorted.test.member x
                  (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare))))
            (vertices &g) (Nat0.Positive &p) &start).
      }
      match (layering.loop &u &g &p ((&u :: []) :: [])%list
              (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare)) Nat.One
              &s0 &l0 &f0 &n0 &o0 &fuel0)
        with | s rest end.
      match &rest with | l rest' end.
      match &rest' with | closed keep end.
      lemma inside
        : Map.Sorted.test.member &u
            (Map.Sorted.insert &u (&u :: [])%list (Map.Sorted.empty &compare))
          = true.
      {
        ipso
          (modus aequans
            (Map.Sorted.insertion.membership &u &u (&u :: [])%list (Map.Sorted.empty &compare)),
            (disjoin (refl &u), _)).
      }
      ipso
        (conjoin &s,
          (conjoin &l, (conjoin &closed, (fun (_ : Contains &u &g) . &keep &u &inside)))).
  - lemma nothing
      : forall (v : &K) (p : List &K),
          Map.Sorted.find v (Map.Sorted.empty &compare) = Some p -> Falsum.
    {
      intros v p e.
      leibniz (Map.Sorted.emptiness &compare (List &K) v) in &e.
      ex &e quodlibet.
    }
    divide et impera.
    + simpl Sound in |- *.
      intros v p e.
      ex (&nothing &v &p &e) quodlibet.
    + divide et impera.
      * simpl Least in |- *.
        intros v p e.
        ex (&nothing &v &p &e) quodlibet.
      * divide et impera.
        -- simpl Closed in |- *.
          intros v p y e.
          ex (&nothing &v &p &e) quodlibet.
        -- intro cu.
          simpl Contains, test.member in &cu.
          leibniz &m in &cu.
          ex &cu quodlibet.
Qed.

(* In a closed table holding [u], every walk from [u] ends at a key. *)
(* Graph.Directed.layering.completeness *)
Local Lemma completeness
  : forall {K : Type} {compare : K -> K -> Comparison} (u : K) (g : Directed compare)
      (T : Map.Sorted compare (List K)),
      Closed g T -> (Contains u g -> Map.Sorted.test.member u T = true) ->
      forall (r : List K) (v : K),
        Back r g -> List.head r = Some v -> bottom r = Some u -> Map.Sorted.test.member v T = true.
Proof.
  intros K compare u g T closed start r.
  match &r with | | x r' by IH end per List.induction.
  - intros v b hr.
    simpl List.head in &hr.
    ex &hr quodlibet.
  - intros v b hr br.
    let proof xv := Option.some.injectivity &hr.
    leibniz <- &xv in |- *.
    match &b with | cx rest end.
    match &rest with | e b' end.
    match &r' with | | w r'' end.
    + let proof xu := Option.some.injectivity &br.
      leibniz &xu in &cx |- *.
      ipso (&start &cx).
    + let proof mw := &IH &w &b' (Identity.reflexivity _) &br.
      match (modus aequans (layering.membership &w &T), &mw) with | introduction p f end.
      ipso (&closed &w &p &x &f &e &cx).
Qed.

End layering. (* Graph.Directed.layering *)

Module distances. (* Graph.Directed.distances *)

(* Graph.Directed.distances.soundness *)
Theorem soundness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare) (d : Nat0.Fast),
      Map.Sorted.find v (distances u g) = Some d ->
      forsome (l : List K),
        Walk l g /\ List.head l = Some u /\ List.last l = Some v
        /\ List.length l = (++ d)%nat0_fast.
Proof.
  intros K compare lt C u v g d e.
  simpl distances in &e.
  leibniz (Map.Sorted.mapping.search stretch &v (reached &u &g)) in &e.
  match (layering.result &u &g) with | sound _ end.
  match (Map.Sorted.find &v (reached &u &g)) with | | p end |- f.
  - simpl Option.map in &e.
    ex &e quodlibet.
  - simpl Option.map in &e.
    let proof dp := Option.some.injectivity &e.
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
        -- leibniz (walking.length &p) in |- *.
          match &p with | | x p' end.
          ++ simpl List.head in &hp.
            ex &hp quodlibet.
          ++ leibniz <- &dp in |- *.
            ipso (Identity.reflexivity _).
Qed.

(* Graph.Directed.distances.minimality *)
Theorem minimality
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare) (d : Nat0.Fast)
      (l : List K),
      Map.Sorted.find v (distances u g) = Some d ->
      Walk l g -> List.head l = Some u -> List.last l = Some v ->
      (d < List.length l)%nat0_fast.
Proof.
  intros K compare lt C u v g d l e w hl ll.
  simpl distances in &e.
  leibniz (Map.Sorted.mapping.search stretch &v (reached &u &g)) in &e.
  match (layering.result &u &g) with | sound rest end.
  match &rest with | least _ end.
  match (Map.Sorted.find &v (reached &u &g)) with | | p end |- f.
  - simpl Option.map in &e.
    ex &e quodlibet.
  - simpl Option.map in &e.
    let proof dp := Option.some.injectivity &e.
    match (walking.backward &g &l &u &v &w &hl &ll) with | br rest' end.
    match &rest' with | hr botr end.
    let proof bound
      := &least &v &p &f (List.reverse &l) &br &hr &botr
          (Nat0.Fast.convert.into.nat0 (List.length &l))
          (layering.bounding.reversal &l (Nat0.Fast.convert.into.nat0 (List.length &l))
            (arranging.bounding.length &l)).
    let proof order
      := layering.bounding.order &p (Nat0.Fast.convert.into.nat0 (List.length &l)) &bound.
    match (&sound &v &p &f) with | hp _ end.
    match &p with | | x p' end.
    + simpl List.head in &hp.
      ex &hp quodlibet.
    + lemma step
        : Nat0.Fast.convert.into.nat0 (List.length (&x :: &p')%list)
          = Nat0.increment (Nat0.Fast.convert.into.nat0 &d).
      {
        leibniz <- &dp in |- *.
        ipso (Nat0.Fast.conversion.incrementation (List.length &p')).
      }
      leibniz &step in &order.
      lemma below
        : (Nat0.Fast.convert.into.nat0 &d < Nat0.Fast.convert.into.nat0 (List.length &l))%n0.
      {
        let proof up := Nat0.incrementation.order.extensivity (Nat0.Fast.convert.into.nat0 &d).
        match &order with | same | smaller end.
        - leibniz <- &same in |- *.
          ipso &up.
        - ipso (Nat0.order.strict.transitivity &up &smaller).
      }
      ipso (modus aequans (Nat0.Fast.conversion.order &d (List.length &l)), &below).
Qed.

(* Graph.Directed.distances.failure *)
Theorem failure
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      Map.Sorted.find v (distances u g) = None
      <-> ~ (forsome (l : List K), Walk l g /\ List.head l = Some u /\ List.last l = Some v).
Proof.
  intros K compare lt C u v g.
  simpl distances in |- *.
  leibniz (Map.Sorted.mapping.search stretch &v (reached &u &g)) in |- *.
  match (layering.result &u &g) with | sound rest end.
  match &rest with | _ rest' end.
  match &rest' with | closed start end.
  match (Map.Sorted.find &v (reached &u &g)) with | | p end |- f.
  - divide et impera.
    + intro e.
      simpl (~ _) in |- *.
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
      simpl Option.map in |- *.
      quod idem est.
  - divide et impera.
    + intro e.
      simpl Option.map in &e.
      ex &e quodlibet.
    + intro n.
      match (&sound &v &p &f) with | hp rest3 end.
      match &rest3 with | bp botp end.
      ex (&n (Exists.introduction (List.reverse &p) (walking.forward &g &p &u &v &bp &hp &botp)))
        quodlibet.
Qed.

End distances. (* Graph.Directed.distances *)

Module lengthening. (* Graph.Directed.lengthening *)

Module fitting. (* Graph.Directed.lengthening.fitting *)

(* Graph.Directed.lengthening.fitting.soundness *)
Local Lemma soundness
  : forall {K : Type} (a : List K) (b : List K),
      fits a b = true -> forall (n : Nat0), Bounded b n -> Bounded a n.
Proof.
  intros K a.
  match &a with | | x a' by IH end per List.induction.
  - intros b h n bb.
    ipso I.
  - intros b h n bb.
    match &b with | | y b' end.
    + simpl fits in &h.
      ex &h quodlibet.
    + match &n with | | p end.
      * simpl Bounded in &bb.
        ex &bb quodlibet.
      * match &p with | | p' end.
        -- ipso (&IH &b' &h Nat0.Zero &bb).
        -- ipso (&IH &b' &h (Nat0.Positive &p') &bb).
Qed.

(* Graph.Directed.lengthening.fitting.totality *)
Local Lemma totality
  : forall {K : Type} (a : List K) (b : List K), fits a b = false -> fits b a = true.
Proof.
  intros K a.
  match &a with | | x a' by IH end per List.induction.
  - intros b h.
    simpl fits in &h.
    ex &h quodlibet.
  - intros b h.
    match &b with | | y b' end.
    + ipso (Identity.reflexivity _).
    + ipso (&IH &b' &h).
Qed.

End fitting. (* Graph.Directed.lengthening.fitting *)

(* Graph.Directed.lengthening.stepping *)
Local Lemma stepping
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (v : K) (x : K)
      (s : List K) (done : List (List K)) (best : List K),
      feeder g v ((x :: s) :: done)%list best
      = match Menge.Sorted.test.member v (successors x g) with
        | false => feeder g v done best
        | true  =>
            match fits (x :: s)%list best with
            | true  => feeder g v done best
            | false => feeder g v done (x :: s)%list
            end
        end.
Proof.
  intros K compare g v x s done best.
  ipso (Identity.reflexivity _).
Qed.

(* What [feeder] answers is [best] or a walk of [done] into [v], no shorter than
 * [best] and than every walk of [done] into [v].
 *)
(* Graph.Directed.lengthening.feeding *)
Local Lemma feeding
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (v : K)
      (done : List (List K)) (best : List K),
      (feeder g v done best = best
        \/ (done contains_member feeder g v done best
            /\ forsome (x : K), List.head (feeder g v done best) = Some x /\ Edge x v g))
      /\ (forall (n : Nat0), Bounded (feeder g v done best) n -> Bounded best n)
      /\ (forall (q : List K) (x : K),
            done contains_member q -> List.head q = Some x -> Edge x v g ->
            forall (n : Nat0), Bounded (feeder g v done best) n -> Bounded q n).
Proof.
  intros K compare g v done.
  match &done with | | q0 done' by IH end per List.induction.
  - intro best.
    divide et impera.
    + ipso (disjoin (refl &best), _).
    + divide et impera.
      * intros n h.
        ipso &h.
      * intros q x inq.
        simpl Container.Contains, List.List_container, List.Contains in &inq.
        ex &inq quodlibet.
  - intro best.
    match &q0 with | | x0 s end.
    + match (&IH &best) with | first rest end.
      match &rest with | second third end.
      divide et impera.
      * match &first with | same | inside end.
        -- ipso (disjoin &same, _).
        -- match &inside with | ins rest' end.
          ipso (disjoin _, (conjoin (disjoin _, &ins), &rest')).
      * divide et impera.
        -- ipso &second.
        -- intros q x inq hq exv.
          match &inq with | same | later end.
          ++ leibniz &same in &hq.
            simpl List.head in &hq.
            ex &hq quodlibet.
          ++ ipso (&third &q &x &later &hq &exv).
    + leibniz (lengthening.stepping &g &v &x0 &s &done' &best) in |- *.
      match (Menge.Sorted.test.member &v (successors &x0 &g)) with | | end |- m.
      * match (fits (&x0 :: &s)%list &best) with | | end |- fq.
        -- match (&IH &best) with | first rest end.
          match &rest with | second third end.
          divide et impera.
          ++ match &first with | same | inside end.
            ** ipso (disjoin &same, _).
            ** match &inside with | ins rest' end.
              ipso (disjoin _, (conjoin (disjoin _, &ins), &rest')).
          ++ divide et impera.
            ** ipso &second.
            ** intros q x inq hq exv n bound.
              match &inq with | same | later end.
              --- leibniz &same in |- *.
                ipso
                  (lengthening.fitting.soundness (&x0 :: &s)%list &best &fq &n
                    (&second &n &bound)).
              --- ipso (&third &q &x &later &hq &exv &n &bound).
        -- match (&IH (&x0 :: &s)%list) with | first rest end.
          match &rest with | second third end.
          lemma back
            : forall (n : Nat0),
                Bounded (feeder &g &v &done' (&x0 :: &s)%list) n -> Bounded &best n.
          {
            intros n bound.
            ipso
              (lengthening.fitting.soundness &best (&x0 :: &s)%list
                (lengthening.fitting.totality (&x0 :: &s)%list &best &fq) &n (&second &n &bound)).
          }
          divide et impera.
          ++ match &first with | same | inside end.
            ** leibniz &same in |- *.
              ipso
                (disjoin _,
                  (conjoin (disjoin (refl _), _),
                    (Exists.introduction &x0 (conjoin (Identity.reflexivity _), &m)))).
            ** match &inside with | ins rest' end.
              ipso (disjoin _, (conjoin (disjoin _, &ins), &rest')).
          ++ divide et impera.
            ** ipso &back.
            ** intros q x inq hq exv n bound.
              match &inq with | same | later end.
              --- leibniz &same in |- *.
                ipso (&second &n &bound).
              --- ipso (&third &q &x &later &hq &exv &n &bound).
      * match (&IH &best) with | first rest end.
        match &rest with | second third end.
        divide et impera.
        -- match &first with | same | inside end.
          ++ ipso (disjoin &same, _).
          ++ match &inside with | ins rest' end.
            ipso (disjoin _, (conjoin (disjoin _, &ins), &rest')).
        -- divide et impera.
          ++ ipso &second.
          ++ intros q x inq hq exv.
            match &inq with | same | later end.
            ** leibniz &same in &hq.
              let proof xx := Option.some.injectivity &hq.
              leibniz &xx in &m.
              simpl Edge, test.edge in &exv.
              leibniz &m in &exv.
              ex &exv quodlibet.
            ** ipso (&third &q &x &later &hq &exv).
Qed.

(* What [tallest] answers is [best] or a list of [done], no shorter than [best]
 * and than every list of [done].
 *)
(* Graph.Directed.lengthening.tallness *)
Local Lemma tallness
  : forall {K : Type} (done : List (List K)) (best : List K),
      (tallest done best = best \/ done contains_member tallest done best)
      /\ (forall (n : Nat0), Bounded (tallest done best) n -> Bounded best n)
      /\ (forall (q : List K),
            done contains_member q ->
            forall (n : Nat0), Bounded (tallest done best) n -> Bounded q n).
Proof.
  intros K done.
  match &done with | | q0 done' by IH end per List.induction.
  - intro best.
    divide et impera.
    + ipso (disjoin (refl &best), _).
    + divide et impera.
      * intros n h.
        ipso &h.
      * intros q inq.
        simpl Container.Contains, List.List_container, List.Contains in &inq.
        ex &inq quodlibet.
  - intro best.
    lemma step
      : tallest (&q0 :: &done')%list &best
        = match fits &q0 &best with
          | true  => tallest &done' &best
          | false => tallest &done' &q0
          end.
    {
      ipso (Identity.reflexivity _).
    }
    leibniz &step in |- *.
    match (fits &q0 &best) with | | end |- fq.
    + match (&IH &best) with | first rest end.
      match &rest with | second third end.
      divide et impera.
      * match &first with | same | inside end.
        -- ipso (disjoin &same, _).
        -- ipso (disjoin _, (disjoin _, &inside)).
      * divide et impera.
        -- ipso &second.
        -- intros q inq n bound.
          match &inq with | same | later end.
          ++ leibniz &same in |- *.
            ipso (lengthening.fitting.soundness &q0 &best &fq &n (&second &n &bound)).
          ++ ipso (&third &q &later &n &bound).
    + match (&IH &q0) with | first rest end.
      match &rest with | second third end.
      divide et impera.
      * match &first with | same | inside end.
        -- leibniz &same in |- *.
          ipso (disjoin _, (disjoin (refl _), _)).
        -- ipso (disjoin _, (disjoin _, &inside)).
      * divide et impera.
        -- intros n bound.
          ipso
            (lengthening.fitting.soundness &best &q0 (lengthening.fitting.totality &q0 &best &fq) &n
              (&second &n &bound)).
        -- intros q inq n bound.
          match &inq with | same | later end.
          ++ leibniz &same in |- *.
            ipso (&second &n &bound).
          ++ ipso (&third &q &later &n &bound).
Qed.

(* In a topological order, a vertex with an edge to [b] stands before [b]. *)
(* Graph.Directed.lengthening.precedence *)
Local Lemma precedence
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (order : List K)
      (a : K) (b : K) (l1 : List K) (l2 : List K),
      Topological order g -> Edge a b g -> order = (l1 ++ b :: l2)%list -> l1 contains_member a.
Proof.
  intros K compare g order a b l1 l2 h f e.
  match &h with | covered ordered end.
  let proof inside := modus aequans (&covered &a), (arranging.origin &a &b &g &f).
  leibniz &e in &inside.
  modus aequans (List.membership.distributivity.over.concatenation &a &l1 (&b :: &l2)%list),
    &inside |- d.
  match &d with | left | right end.
  - ipso &left.
  - match (&ordered &l1 &b &l2 &e) with | _ none end.
    ex (&none &a &right &f) quodlibet.
Qed.

(* The walks [chain] puts before [done], one for each vertex, read backward,
 * each no shorter than any walk to its vertex.
 *)
(* Graph.Directed.lengthening.chaining *)
Local Lemma chaining
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (order : List K)
      (rest : List K) (P : List K) (D : List (List K)),
      Topological order g -> order = (P ++ rest)%list ->
      (forall (q : List K), D contains_member q -> Back q g) ->
      (forall (x : K), P contains_member x ->
        forsome (q : List K), D contains_member q /\ List.head q = Some x) ->
      (forall (q : List K),
        D contains_member q ->
        forall (r : List K),
          Back r g -> List.head r = List.head q -> forall (n : Nat0), Bounded q n -> Bounded r n) ->
      (forall (q : List K), chain g rest D contains_member q -> Back q g)
      /\ (forall (x : K), order contains_member x ->
            forsome (q : List K), chain g rest D contains_member q /\ List.head q = Some x)
      /\ (forall (q : List K),
            chain g rest D contains_member q ->
            forall (r : List K),
              Back r g -> List.head r = List.head q ->
              forall (n : Nat0), Bounded q n -> Bounded r n).
Proof.
  intros K compare g order rest.
  match &rest with | | v rest' by IH end per List.induction.
  - intros P D t e backs entries longest.
    divide et impera.
    + ipso &backs.
    + divide et impera.
      * intros x inx.
        leibniz &e, (List.concatenation.right.identity &P) in &inx.
        ipso (&entries &x &inx).
      * ipso &longest.
  - intros P D t e backs entries longest.
    match (lengthening.feeding &g &v &D List.Nil) with | first rest end.
    match &rest with | second third end.
    lemma inv : &order contains_member &v.
    {
      leibniz &e in |- *.
      ipso
        (modus aequans
          (List.membership.distributivity.over.concatenation &v &P (&v :: &rest')%list),
          (disjoin _, (disjoin (refl &v), _))).
    }
    let proof t' := &t.
    match &t' with | covered _ end.
    let proof cv := modus aequans (&covered &v), &inv.
    lemma backs'
      : forall (q : List &K),
          ((&v :: feeder &g &v &D List.Nil) :: &D)%list contains_member q -> Back q &g.
    {
      intros q inq.
      match &inq with | same | later end.
      - leibniz &same in |- *.
        match &first with | none | some end.
        + leibniz &none in |- *.
          ipso (conjoin &cv, (conjoin I, I)).
        + match &some with | ins h end.
          match &h with | introduction x h' end.
          match &h' with | hx exv end.
          let proof bf := &backs (feeder &g &v &D List.Nil) &ins.
          match (feeder &g &v &D List.Nil) with | | x' f' end |- ef.
          * ipso (conjoin &cv, (conjoin I, I)).
          * let proof xx := Option.some.injectivity &hx.
            leibniz &xx in &bf |- *.
            ipso (conjoin &cv, (conjoin &exv, &bf)).
      - ipso (&backs &q &later).
    }
    lemma entries'
      : forall (x : &K),
          (&P ++ &v :: [])%list contains_member x ->
          forsome (q : List &K),
            ((&v :: feeder &g &v &D List.Nil) :: &D)%list contains_member q
            /\ List.head q = Some x.
    {
      intros x inx.
      modus aequans
        (List.membership.distributivity.over.concatenation &x &P (&v :: [])%list), &inx |- d.
      match &d with | inp | inv' end.
      - match (&entries &x &inp) with | introduction q h end.
        match &h with | inq hq end.
        exists &q.
        ipso (conjoin (disjoin _, &inq), &hq).
      - match &inv' with | same | none end.
        + leibniz &same in |- *.
          exists (&v :: feeder &g &v &D List.Nil)%list.
          ipso (conjoin (disjoin (refl _), _), (Identity.reflexivity _)).
        + simpl List.Contains in &none.
          ex &none quodlibet.
    }
    lemma longest'
      : forall (q : List &K),
          ((&v :: feeder &g &v &D List.Nil) :: &D)%list contains_member q ->
          forall (r : List &K),
            Back r &g -> List.head r = List.head q ->
            forall (n : Nat0), Bounded q n -> Bounded r n.
    {
      intros q inq.
      match &inq with | same | later end.
      - leibniz &same in |- *.
        intros r br hr n bound.
        match &r with | | v' r' end.
        + ipso I.
        + match &n with | | p end.
          * simpl Bounded in &bound.
            ex &bound quodlibet.
          * match &r' with | | x r'' end.
            -- match &p with | | p' end.
              ++ ipso I.
              ++ ipso I.
            -- match &br with | _ rest'' end.
              match &rest'' with | exv' br' end.
              let proof vv := Option.some.injectivity &hr.
              leibniz &vv in &exv'.
              lemma inp : &P contains_member &x.
              {
                ipso (lengthening.precedence &g &order &x &v &P &rest' &t &exv' &e).
              }
              match (&entries &x &inp) with | introduction qx h end.
              match &h with | inqx hqx end.
              lemma step
                : forall (m : Nat0),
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
      leibniz (List.concatenation.associativity &P (&v :: [])%list &rest') in |- *.
      ipso &e.
    }
    ipso
      (&IH (&P ++ &v :: [])%list ((&v :: feeder &g &v &D List.Nil) :: &D)%list &t &e' &backs'
        &entries' &longest').
Qed.

End lengthening. (* Graph.Directed.lengthening *)

Module paths. (* Graph.Directed.paths *)

Module shortest. (* Graph.Directed.paths.shortest *)

(* Graph.Directed.paths.shortest.soundness *)
Theorem soundness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare) (l : List K),
      path.shortest u v g = Some l ->
      Walk l g /\ List.head l = Some u /\ List.last l = Some v.
Proof.
  intros K compare lt C u v g l e.
  simpl path.shortest in &e.
  match (layering.result &u &g) with | sound _ end.
  match (Map.Sorted.find &v (reached &u &g)) with | | p end |- f.
  - simpl Option.map in &e.
    ex &e quodlibet.
  - simpl Option.map in &e.
    leibniz <- (Option.some.injectivity &e) in |- *.
    match (&sound &v &p &f) with | hp rest end.
    match &rest with | bp botp end.
    ipso (walking.forward &g &p &u &v &bp &hp &botp).
Qed.

(* Graph.Directed.paths.shortest.minimality *)
Theorem minimality
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare) (l : List K)
      (l' : List K),
      path.shortest u v g = Some l ->
      Walk l' g -> List.head l' = Some u -> List.last l' = Some v ->
      (List.length l <= List.length l')%nat0_fast.
Proof.
  intros K compare lt C u v g l l' e w hl ll.
  simpl path.shortest in &e.
  match (layering.result &u &g) with | _ rest end.
  match &rest with | least _ end.
  match (Map.Sorted.find &v (reached &u &g)) with | | p end |- f.
  - simpl Option.map in &e.
    ex &e quodlibet.
  - simpl Option.map in &e.
    leibniz <- (Option.some.injectivity &e) in |- *.
    match (walking.backward &g &l' &u &v &w &hl &ll) with | br rest' end.
    match &rest' with | hr botr end.
    let proof bound
      := &least &v &p &f (List.reverse &l') &br &hr &botr
          (Nat0.Fast.convert.into.nat0 (List.length &l'))
          (layering.bounding.reversal &l' (Nat0.Fast.convert.into.nat0 (List.length &l'))
            (arranging.bounding.length &l')).
    let proof order
      := layering.bounding.order (List.reverse &p) (Nat0.Fast.convert.into.nat0 (List.length &l'))
          (layering.bounding.reversal &p (Nat0.Fast.convert.into.nat0 (List.length &l')) &bound).
    ipso
      (modus aequans
        (Nat0.Fast.conversion.reflexive.order (List.length (List.reverse &p)) (List.length &l')),
        &order).
Qed.

(* Graph.Directed.paths.shortest.failure *)
Theorem failure
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (u : K) (v : K) (g : Directed compare),
      path.shortest u v g = None
      <-> ~ (forsome (l : List K), Walk l g /\ List.head l = Some u /\ List.last l = Some v).
Proof.
  intros K compare lt C u v g.
  lemma same : path.shortest &u &v &g = None <-> Map.Sorted.find &v (distances &u &g) = None.
  {
    simpl path.shortest, distances in |- *.
    leibniz (Map.Sorted.mapping.search stretch &v (reached &u &g)) in |- *.
    match (Map.Sorted.find &v (reached &u &g)) with | | p end.
    - simpl Option.map in |- *.
      divide et impera.
      + intro h.
        quod idem est.
      + intro h.
        quod idem est.
    - divide et impera.
      + intro h.
        simpl Option.map in &h.
        ex &h quodlibet.
      + intro h.
        simpl Option.map in &h.
        ex &h quodlibet.
  }
  divide et impera.
  - intro e.
    ipso (modus aequans (distances.failure &u &v &g), (modus aequans &same, &e)).
  - intro n.
    ipso (modus aequans &same, (modus aequans (distances.failure &u &v &g), &n)).
Qed.

End shortest. (* Graph.Directed.paths.shortest *)

Module longest. (* Graph.Directed.paths.longest *)

(* What [chain] answers along a topological order, from no walk at all. *)
(* Graph.Directed.paths.longest.start *)
Local Lemma start
  : forall {K : Type} {compare : K -> K -> Comparison} (g : Directed compare) (order : List K),
      Topological order g ->
      (forall (q : List K), chain g order List.Nil contains_member q -> Back q g)
      /\ (forall (x : K), order contains_member x ->
            forsome (q : List K), chain g order List.Nil contains_member q /\ List.head q = Some x)
      /\ (forall (q : List K),
            chain g order List.Nil contains_member q ->
            forall (r : List K),
              Back r g -> List.head r = List.head q ->
              forall (n : Nat0), Bounded q n -> Bounded r n).
Proof.
  intros K compare g order t.
  lemma backs : forall (q : List &K), @List.Nil (List &K) contains_member q -> Back q &g.
  {
    intros q inq.
    simpl Container.Contains, List.List_container, List.Contains in &inq.
    ex &inq quodlibet.
  }
  lemma entries
    : forall (x : &K),
        @List.Nil &K contains_member x ->
        forsome (q : List &K), @List.Nil (List &K) contains_member q /\ List.head q = Some x.
  {
    intros x inx.
    simpl Container.Contains, List.List_container, List.Contains in &inx.
    ex &inx quodlibet.
  }
  lemma longest
    : forall (q : List &K),
        @List.Nil (List &K) contains_member q ->
        forall (r : List &K),
          Back r &g -> List.head r = List.head q -> forall (n : Nat0), Bounded q n -> Bounded r n.
  {
    intros q inq.
    simpl Container.Contains, List.List_container, List.Contains in &inq.
    ex &inq quodlibet.
  }
  ipso
    (lengthening.chaining &g &order &order List.Nil List.Nil &t (Identity.reflexivity _) &backs
      &entries &longest).
Qed.

(* Graph.Directed.paths.longest.soundness *)
Theorem soundness
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (l : List K),
      path.longest g = Some l -> Walk l g.
Proof.
  intros K compare lt C g l e.
  simpl path.longest in &e.
  match (sort.topological &g) with | | order end |- s.
  - let proof e' : @None (List &K) = Some &l := &e.
    ex &e' quodlibet.
  - let proof e'
      : Some (List.reverse (tallest (chain &g &order List.Nil) List.Nil)) = Some &l
      := &e.
    leibniz <- (Option.some.injectivity &e') in |- *.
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
        leibniz (List.reversal.involution (tallest (chain &g &order List.Nil) List.Nil)) in |- *.
        ipso (&backs (tallest (chain &g &order List.Nil) List.Nil) &inside).
      }
      ipso
        (modus aequans
          (walking.reversal &g (List.reverse (tallest (chain &g &order List.Nil) List.Nil))),
          &b).
Qed.

(* Graph.Directed.paths.longest.maximality *)
Theorem maximality
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare) (l : List K) (l' : List K),
      path.longest g = Some l -> Walk l' g -> (List.length l' <= List.length l)%nat0_fast.
Proof.
  intros K compare lt C g l l' e w.
  simpl path.longest in &e.
  match (sort.topological &g) with | | order end |- s.
  - let proof e' : @None (List &K) = Some &l := &e.
    ex &e' quodlibet.
  - let proof e'
      : Some (List.reverse (tallest (chain &g &order List.Nil) List.Nil)) = Some &l
      := &e.
    leibniz <- (Option.some.injectivity &e') in |- *.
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
          (Nat0.Fast.conversion.reflexive.order Nat0.Fast.Zero
            (List.length (tallest (chain &g &order List.Nil) List.Nil))),
          (Nat0.order.bottom _)).
    + lemma final : forsome (v : &K), List.last (&y :: &l'')%list = Some v.
      {
        leibniz (walking.last (&y :: &l'')%list) in |- *.
        lemma re : List.reverse (&y :: &l'')%list = (List.reverse &l'' ++ &y :: [])%list.
        {
          ipso (List.appending.specification (List.reverse &l'') &y).
        }
        leibniz &re in |- *.
        match (List.reverse &l'') with | | z m end.
        - exists &y.
          ipso (Identity.reflexivity _).
        - exists &z.
          ipso (Identity.reflexivity _).
      }
      match &final with | introduction v lv end.
      match (walking.backward &g (&y :: &l'')%list &y &v &w (Identity.reflexivity _) &lv)
        with | br rest3 end.
      match &rest3 with | hr _ end.
      lemma cv : Contains &v &g.
      {
        match (List.reverse (&y :: &l'')%list) with | | v' r' end |- er.
        - simpl List.head in &hr.
          ex &hr quodlibet.
        - match &br with | cv' _ end.
          leibniz (Option.some.injectivity &hr) in &cv'.
          ipso &cv'.
      }
      match (&entries &v (modus aequans (&covered &v), &cv)) with | introduction q h end.
      match &h with | inq hq end.
      let proof hrq : List.head (List.reverse (&y :: &l'')%list) = List.head &q
        := trans &hr, (symm &hq).
      let proof bound
        := &longest &q &inq (List.reverse (&y :: &l'')%list) &br &hrq
            (Nat0.Fast.convert.into.nat0
              (List.length (tallest (chain &g &order List.Nil) List.Nil)))
            (&third &q &inq
              (Nat0.Fast.convert.into.nat0
                (List.length (tallest (chain &g &order List.Nil) List.Nil)))
              (arranging.bounding.length (tallest (chain &g &order List.Nil) List.Nil))).
      let proof below
        := layering.bounding.order (List.reverse (&y :: &l'')%list)
            (Nat0.Fast.convert.into.nat0
              (List.length (tallest (chain &g &order List.Nil) List.Nil)))
            &bound.
      leibniz (walking.length (&y :: &l'')%list) in &below.
      ipso
        (modus aequans
          (Nat0.Fast.conversion.reflexive.order (List.length (&y :: &l'')%list)
            (List.length (tallest (chain &g &order List.Nil) List.Nil))),
          &below).
Qed.

(* Graph.Directed.paths.longest.failure *)
Theorem failure
  : forall {K : Type} {compare : K -> K -> Comparison} {lt : K -> K -> Prop}
      {C : Ordered compare lt} (g : Directed compare),
      path.longest g = None <-> ~ Acyclic g.
Proof.
  intros K compare lt C g.
  lemma same : path.longest &g = None <-> sort.topological &g = None.
  {
    simpl path.longest in |- *.
    match (sort.topological &g) with | | order end.
    - divide et impera.
      + intro h.
        quod idem est.
      + intro h.
        ipso (Identity.reflexivity _).
    - divide et impera.
      + intro h.
        let proof h' : Some (List.reverse (tallest (chain &g &order List.Nil) List.Nil)) = None
          := &h.
        ex &h' quodlibet.
      + intro h.
        ex &h quodlibet.
  }
  divide et impera.
  - intro e.
    ipso (modus aequans (sorting.topological.failure &g), (modus aequans &same, &e)).
  - intro n.
    ipso (modus aequans &same, (modus aequans (sorting.topological.failure &g), &n)).
Qed.

End longest. (* Graph.Directed.paths.longest *)

End paths. (* Graph.Directed.paths *)

End Directed. (* Graph.Directed *)

Abbreviation Directed := Directed.T.

End Graph. (* Graph *)

(* A graph finds the instances of a graph, not those of the map it is. *)
#[export] Typeclasses Opaque Graph.Directed.T.

(* A graph contains its vertices, and counts them. *)
Instance Graph_Directed_sized
  : forall {K : Type} {compare : K -> K -> Comparison}, Sized (Graph.Directed compare) :=
  fun (K : Type) (compare : K -> K -> Comparison) .
    ({| Sized.cardinality := @Graph.Directed.count.vertices K compare |}).

Instance Graph_Directed_container
  : forall {K : Type} {compare : K -> K -> Comparison}, Container (Graph.Directed compare) K :=
  fun (K : Type) (compare : K -> K -> Comparison) .
    ({| Container.Contains := @Graph.Directed.Contains K compare |}).

Instance Graph_Directed_Equivalent_equivalence
  : forall {K : Type} {compare : K -> K -> Comparison},
      Equivalence (@Graph.Directed.Equivalent K compare) :=
  fun {K : Type} {compare : K -> K -> Comparison} .
    ({| Equivalence.reflexivity :=
          {| Reflexive.reflexivity := Graph.Directed.equivalence.reflexivity |}
      ; Equivalence.symmetry :=
          {| Symmetric.symmetry := Graph.Directed.equivalence.symmetry |}
      ; Equivalence.transitivity :=
          {| Transitive.transitivity := Graph.Directed.equivalence.transitivity |} |}).
