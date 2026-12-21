(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Transitive.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.Graph.Directed.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.Ordered.
From Principia Require Import Types.Collection.Menge.Ordered.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Module Graph. (* Graph *)

Module Directed. (* Graph.Directed *)

(* Topological sort: the vertices in an order where each comes before its
 * successors.
 *)
Module Topological. (* Graph.Directed.Topological *)

#[local]
Open Scope principia_list_scope.

(* Whether a vertex of [l] has an edge to [v]. *)
(* Graph.Directed.Topological.entered *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> K -> \List[K] -> \Bool]
 *)
#[local]
Fixpoint entered {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Graph.Directed K) (v : K)
  (l : \List[K]) : \Bool :=
  match l with
  | []      => false
  | u :: l' =>
      match Menge.Ordered.belongs_to v (Graph.Directed.successors u g) with
      | true  => true
      | false => entered g v l'
      end
  end.

(* The first vertex of [c] that no vertex of [l] has an edge to. *)
(* Graph.Directed.Topological.source *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \List[K] -> \List[K] -> Option K]
 *)
#[local]
Fixpoint source {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Graph.Directed K)
  (l : \List[K]) (c : \List[K]) : Option K :=
  match c with
  | []      => None
  | v :: c' =>
      match entered g v l with
      | true  => source g l c'
      | false => Some v
      end
  end.

(* The vertices of [l] other than [s]. *)
(* Graph.Directed.Topological.others *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> K -> \List[K] -> \List[K]]
 *)
#[local]
Definition others
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (s : K)
    (l : \List[K]) .
  List.filter (\fun (v : K) . \not (v == s)) l.

(* The empty list where [l] is empty, [None] otherwise. *)
(* Graph.Directed.Topological.finish *)
(* [\forall {K : \Universe}, \List[K] -> Option (\List[K])] *)
#[local]
Definition finish := \fun {K : \Universe} (l : \List[K]) .
  match l with
  | []     => Some (@List.Nil K)
  | _ :: _ => None
  end.

(* The vertices of [l], each before its successors, taken one at a time as a
 * source of those left, at most [fuel] of them; [None] where no vertex left is a
 * source, or where [fuel] runs out.
 *)
(* Graph.Directed.Topological.arrange *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \Nat0 -> \List[K] -> Option (\List[K])]
 *)
#[local]
Definition arrange
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (fuel : \Nat0)
      (l : \List[K]) .
  match fuel with
  | Nat0.Zero       => finish l
  | Nat0.Positive p =>
      (fix go (fuel : \Nat) (l : \List[K]) (acc : \List[K]) {struct fuel} : Option (\List[K]) :=
        match l with
        | []     => Some (List.reverse acc)
        | _ :: _ =>
            match source g l l with
            | None   => None
            | Some s =>
                match fuel with
                | Nat.One             =>
                    match finish (others s l) with
                    | None       => None
                    | Some order =>
                        Some (List.fold.left (\swap (::))
                          (s :: order) acc)
                    end
                | Nat.Successor fuel' => go fuel' (others s l) (s :: acc)
                end
            end
        end) p l []
  end.

(* The vertices, each before its successors, [None] exactly where [g] has a
 * cycle; found by taking, again and again, a vertex that no vertex left has an
 * edge to.
 *)
(* Graph.Directed.Topological.sort *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> Option (\List[K])]
 *)
Definition sort
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K) .
  arrange g ((\cardinality g) \into \Nat0) (Graph.Directed.vertices g).

Module test. (* Graph.Directed.Topological.test *)

(* Whether [g] has no cycle, found by its topological sort. *)
(* Graph.Directed.Topological.test.acyclic *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \Bool]
 *)
Definition acyclic
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K) .
  Option.test.some (sort g).

End test. (* Graph.Directed.Topological.test *)

(* Whether [a] has no more elements than [b]. *)
(* Graph.Directed.Topological.fits *)
(* [\forall {K : \Universe}, \List[K] -> \List[K] -> \Bool] *)
#[local]
Fixpoint fits {K : \Universe} (a : \List[K]) (b : \List[K]) : \Bool :=
  match a with
  | []      => true
  | _ :: a' =>
      match b with
      | []      => false
      | _ :: b' => fits a' b'
      end
  end.

(* The longest walk of [done], read backward, that ends at a vertex with an edge
 * to [v]; [best] where no such walk is longer.
 *)
(* Graph.Directed.Topological.feeder *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> K -> \List[\List[K]] -> \List[K] -> \List[K]]
 *)
#[local]
Fixpoint feeder {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Graph.Directed K) (v : K)
  (done : \List[\List[K]]) (best : \List[K]) : \List[K] :=
  match done with
  | []         => best
  | q :: done' =>
      match q with
      | []     => feeder g v done' best
      | x :: _ =>
          match Menge.Ordered.belongs_to v (Graph.Directed.successors x g) with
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
(* Graph.Directed.Topological.chain *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> \List[K] -> \List[\List[K]] -> \List[\List[K]]]
 *)
#[local]
Fixpoint chain {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
  (g : Graph.Directed K)
  (order : \List[K]) (done : \List[\List[K]]) : \List[\List[K]] :=
  match order with
  | []         => done
  | v :: order' =>
      chain g order' ((v :: (feeder g v done [])) :: done)
  end.

(* The longest list of [done]; [best] where no list of [done] is longer. *)
(* Graph.Directed.Topological.tallest *)
(* [\forall {K : \Universe}, \List[\List[K]] -> \List[K] -> \List[K]] *)
#[local]
Fixpoint tallest {K : \Universe} (done : \List[\List[K]]) (best : \List[K]) : \List[K] :=
  match done with
  | []         => best
  | q :: done' =>
      match fits q best with
      | true  => tallest done' best
      | false => tallest done' q
      end
  end.

Module path. (* Graph.Directed.Topological.path *)

(* A walk with the most edges, the critical path of [g], [None] exactly where
 * [g] has a cycle; found by taking the vertices in topological order, each with
 * the longest walk to it.
 *)
(* Graph.Directed.Topological.path.longest *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> Graph.Directed K -> Option (\List[K])]
 *)
Definition longest
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K) .
  match sort g with
  | None       => None
  | Some order => Some (List.reverse (tallest (chain g order []) []))
  end.

End path. (* Graph.Directed.Topological.path *)

Module Proposition. (* Graph.Directed.Topological.Proposition *)

(* [l] holds every vertex of [g] once, each before its successors. *)
(* Graph.Directed.Topological.Proposition.Ordering *)
(* [\forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop},
 *   Ordered R -> \List[K] -> Graph.Directed K -> \Prop]
 *)
Definition Ordering
  := \fun {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (l : \List[K])
      (g : Graph.Directed K) .
  (\forall (v : K), List.Proposition.BelongsTo v l \Biconditional Graph.Directed.Proposition.BelongsTo v g)
  \Conjunction (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
                  l = (l1 ++ v :: l2) ->
                  \neg (List.Proposition.BelongsTo v l2)
                  \Conjunction (\forall (u : K), List.Proposition.BelongsTo u (v :: l2)
                                -> \neg Graph.Directed.Proposition.Edge u v g)).

End Proposition. (* Graph.Directed.Topological.Proposition *)

Module Law. (* Graph.Directed.Topological.Law *)

Module arranging. (* Graph.Directed.Topological.Law.arranging *)

(* Graph.Directed.Topological.Law.arranging.origin *)
#[local]
Lemma origin
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R} (u : K) (v : K)
      (g : Graph.Directed K),
      Graph.Directed.Proposition.Edge u v g -> Graph.Directed.Proposition.BelongsTo u g.
Proof.
  intros K E R O u v g h.
  match g : Graph.Directed with | introduction m end.
  lemma found : Graph.Directed.belongs_to u (Graph.Directed.introduction m) = true.
  {
    unfold Graph.Directed.belongs_to, Map.Ordered.belongs_to in |- *.
    unfold Graph.Directed.Proposition.Edge, Graph.Directed.test.edge, Graph.Directed.successors in h.
    match (Map.Ordered.find u m) with | | s end.
    - unfold Option.unwrap.or in h.
      ex (Menge.Ordered.Law.empty.membership v h) quodlibet.
    - quod idem est.
  }
  ipso found.
Qed.

Module entering. (* Graph.Directed.Topological.Law.arranging.entering *)

(* Graph.Directed.Topological.Law.arranging.entering.absence *)
#[local]
Lemma absence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (v : K)
      (l : \List[K]),
      entered g v l = false -> \forall (u : K), List.Proposition.BelongsTo u l -> \neg Graph.Directed.Proposition.Edge u v g.
Proof.
  intros K E R O g v l.
  match l with | | x l' by IH end by List.induction.
  - quod est absurdum.
  - unfold entered in |- *.
    match (Menge.Ordered.belongs_to v (Graph.Directed.successors x g)) with | | end |- m.
    + quod est absurdum.
    + intros e u c.
      leibniz (List.Law.membership.case.recurrence u x l') in c.
      match c with | same | later end.
      * leibniz same in |- *.
        unfold (\neg _), Graph.Directed.Proposition.Edge, Graph.Directed.test.edge in |- *.
        intro f.
        leibniz m in f.
        ex f quodlibet.
      * ipso (IH e u later).
Qed.

(* Graph.Directed.Topological.Law.arranging.entering.presence *)
#[local]
Lemma presence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (v : K)
      (l : \List[K]),
      entered g v l = true -> \forsome (u : K), List.Proposition.BelongsTo u l \Conjunction Graph.Directed.Proposition.Edge u v g.
Proof.
  intros K E R O g v l.
  match l with | | x l' by IH end by List.induction.
  - unfold entered in |- *.
    quod est absurdum.
  - unfold entered in |- *.
    match (Menge.Ordered.belongs_to v (Graph.Directed.successors x g)) with | | end |- m.
    + intro e.
      exists x.
      divide et impera.
      * ipso ((refl x) \disj _).
      * unfold Graph.Directed.Proposition.Edge, Graph.Directed.test.edge in |- *.
        ipso m.
    + intro e.
      match (IH e) with | introduction u h end.
      match h with | inside f end.
      exists u.
      divide et impera.
      * disj _, inside.
      * ipso f.
Qed.

End entering. (* Graph.Directed.Topological.Law.arranging.entering *)

(* Graph.Directed.Topological.Law.arranging.selection *)
#[local]
Lemma selection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (l : \List[K])
      (c : \List[K]) (s : K),
      source g l c = Some s -> List.Proposition.BelongsTo s c \Conjunction entered g s l = false.
Proof.
  intros K E R O g l c s.
  match c with | | v c' by IH end by List.induction.
  - unfold source in |- *.
    quod est absurdum.
  - unfold source in |- *.
    match (entered g v l) with | | end |- n.
    + intro e.
      match (IH e) with | inside free end.
      divide et impera.
      * disj _, inside.
      * ipso free.
    + intro e.
      let proof same := Option.Law.some.injectivity e.
      leibniz (symm same) in |- *.
      divide et impera.
      * ipso ((refl v) \disj _).
      * ipso n.
Qed.

(* Graph.Directed.Topological.Law.arranging.exhaustion *)
#[local]
Lemma exhaustion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (l : \List[K])
      (c : \List[K]),
      source g l c = None -> \forall (v : K), List.Proposition.BelongsTo v c -> entered g v l = true.
Proof.
  intros K E R O g l c.
  match c with | | w c' by IH end by List.induction.
  - quod est absurdum.
  - unfold source in |- *.
    match (entered g w l) with | | end |- n.
    + intros e v inside.
      leibniz (List.Law.membership.case.recurrence v w c') in inside.
      match inside with | same | later end.
      * leibniz same in |- *.
        ipso n.
      * ipso (IH e v later).
    + quod est absurdum.
Qed.

(* Graph.Directed.Topological.Law.arranging.exclusion *)
#[local]
Lemma exclusion
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (s : K) (l : \List[K]) (v : K),
      List.Proposition.BelongsTo v (others s l) \Biconditional List.Proposition.BelongsTo v l \Conjunction (\neg (v = s)).
Proof.
  intros K E R O s l v.
  unfold others in |- *.
  let proof f
    := List.Law.filtering.specification
        (\fun (w : K) . \not (w == s)) v l.
  divide et impera.
  - intro h.
    modus aequans f, h |- d.
    match d with | inside kept end.
    let proof kept'
      : \not (v == s) = true
      := kept.
    divide et impera.
    + ipso inside.
    + match (v == s) with | true | false end |- q.
      * ex kept' quodlibet.
      * ipso (modus aequans (Setoid.Decidable.Law.equality.refutation v s), q).
  - intro h.
    match h with | inside other end.
    lemma q : (v == s) = false.
    {
      ipso (modus aequans (Setoid.Decidable.Law.equality.refutation v s), other).
    }
    lemma kept : \not (v == s) = true.
    {
      leibniz q in |- *.
      quod idem est.
    }
    ipso (modus aequans f, (inside \conj kept)).
Qed.

Module bounded. (* Graph.Directed.Topological.Law.arranging.bounded *)
(* [x :: l] without one of its vertices is bounded where [l] is. *)
(* Graph.Directed.Topological.Law.arranging.bounded.strictness *)
#[local]
Lemma strictness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (s : K) (l : \List[K]) (x : K) (fuel : \Nat0),
      List.Proposition.BelongsTo s (x :: l) -> List.Proposition.Bounded fuel l ->
      List.Proposition.Bounded fuel (others s (x :: l)).
Proof.
  intros K E R O s l.
  match l with | | y l' by IH end by List.induction.
  - intros x fuel c b.
    apply \delta-reduction others to |- *.
    apply \beta-reduction to |- *.
    leibniz (List.Law.filtering.case.recurrence (\fun (v : K) . \not (v == s)) x []) in |- *.
    apply \beta-reduction to |- *.
    match (x == s) with | true | false end |- q.
    + ipso \verum.
    + match c with | same | z end.
      * let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation x s), q.
        ex (other (symm same)) quodlibet.
      * ex z quodlibet.
  - intros x fuel c b.
    apply \delta-reduction others to |- *.
    apply \beta-reduction to |- *.
    leibniz
      (List.Law.filtering.case.recurrence (\fun (v : K) . \not (v == s)) x (y :: l'))
      in |- *.
    apply \beta-reduction to |- *.
    match (x == s) with | true | false end |- q.
    + ipso
        (List.Law.bounded.filtering
          (\fun (v : K) . \not (v == s)) fuel (y :: l')
          b).
    + leibniz (List.Law.membership.case.recurrence s x (y :: l')) in c.
      match c with | same | later end.
      * let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation x s), q.
        ex (other (symm same)) quodlibet.
      * match (List.Law.bounded.inversion b) with | r rest end.
        match rest with | er b' end.
        leibniz er in |- *.
        ipso (List.Law.bounded.ascent r x (others s (y :: l')) (IH y r later b')).
Qed.

End bounded. (* Graph.Directed.Topological.Law.arranging.bounded *)

Module finishing. (* Graph.Directed.Topological.Law.arranging.finishing *)

(* Graph.Directed.Topological.Law.arranging.finishing.boundedness *)
#[local]
Lemma boundedness
  : \forall {K : \Universe} (l : \List[K]), List.Proposition.Bounded Nat0.Zero l -> finish l = None -> \Falsum.
Proof.
  intros K l b e.
  match l with | | x l' end.
  - ex e quodlibet.
  - ex (List.Law.bounded.absurdity x l' b) quodlibet.
Qed.

(* Graph.Directed.Topological.Law.arranging.finishing.empty *)
#[local]
Lemma empty
  : \forall {K : \Universe} (l : \List[K]) (order : \List[K]),
      finish l = Some order -> l = [] \Conjunction order = [].
Proof.
  intros K l order e.
  match l with | | x l' end.
  - unfold finish in e.
    divide et impera.
    + quod idem est.
    + ipso (symm (Option.Law.some.injectivity e)).
  - ex e quodlibet.
Qed.

End finishing. (* Graph.Directed.Topological.Law.arranging.finishing *)

Module stepping. (* Graph.Directed.Topological.Law.arranging.stepping *)

(* The loop of [arrange] puts its accumulator, reversed, in front of the order [arrange]
 * finds.
 *)
#[local]
Lemma loop
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K) (p : \Nat) (l : \List[K]) (acc : \List[K]),
      (fix go (fuel : \Nat) (l : \List[K]) (acc : \List[K]) {struct fuel} : Option (\List[K]) :=
        match l with
        | []     => Some (List.reverse acc)
        | _ :: _ =>
            match source g l l with
            | None   => None
            | Some s =>
                match fuel with
                | Nat.One             =>
                    match finish (others s l) with
                    | None       => None
                    | Some order =>
                        Some (List.fold.left (\swap (::))
                          (s :: order) acc)
                    end
                | Nat.Successor fuel' => go fuel' (others s l) (s :: acc)
                end
            end
        end)
        p l acc
      = match arrange g (Nat0.Positive p) l with
        | None       => None
        | Some order => Some (List.fold.left (\swap (::)) order acc)
        end.
Proof.
  intros K E R O g p.
  match p with | One | Successor (p' by IH) end by Nat.induction;
    intros l acc; match l with | Nil | Cons x l' end; try? [quod idem est];
    apply \delta-reduction arrange to |- *;
    apply \beta-reduction to |- *;
    apply \iota-reduction to |- *;
    apply \beta-reduction to |- *;
    apply \iota-reduction to |- *;
    match (source g (x :: l') (x :: l')) with | | s end; try? [quod idem est].
  - match (finish (others s (x :: l'))) with | | order end; quod idem est.
  - leibniz
      -> (IH (others s (x :: l')) (s :: acc)),
      -> (IH (others s (x :: l')) (s :: []))
      in |- *.
    match (arrange g (Nat0.Positive p') (others s (x :: l'))) with | | order end;
      quod idem est.
Qed.

Module case. (* Graph.Directed.Topological.Law.arranging.stepping.case *)

(* Graph.Directed.Topological.Law.arranging.stepping.case.base *)
#[local]
Lemma base
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (fuel : \Nat0),
      arrange g fuel (@List.Nil K) = Some [].
Proof.
  intros K E R O g fuel.
  match fuel with | | p end.
  - quod idem est.
  - match p with | | p' end.
    + quod idem est.
    + quod idem est.
Qed.

(* Graph.Directed.Topological.Law.arranging.stepping.case.last *)
#[local]
Lemma last
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (x : K)
      (l : \List[K]),
      arrange g (Nat0.Positive Nat.One) (x :: l)
      = match source g (x :: l) (x :: l) with
        | None   => None
        | Some s =>
            match finish (others s (x :: l)) with
            | None       => None
            | Some order => Some (s :: order)
            end
        end.
Proof.
  intros K E R O g x l.
  quod idem est.
Qed.

(* Graph.Directed.Topological.Law.arranging.stepping.case.recurrence *)
#[local]
Lemma recurrence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (fuel : \Nat)
      (x : K) (l : \List[K]),
      arrange g (Nat0.Positive (Nat.Successor fuel)) (x :: l)
      = match source g (x :: l) (x :: l) with
        | None   => None
        | Some s =>
            match arrange g (Nat0.Positive fuel) (others s (x :: l)) with
            | None       => None
            | Some order => Some (s :: order)
            end
        end.
Proof.
  intros K E R O g fuel x l.
  apply \delta-reduction arrange to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (source g (x :: l) (x :: l)) with | | s end; try? [quod idem est].
  ipso (arranging.stepping.loop g fuel (others s (x :: l)) (s :: [])).
Qed.

End case. (* Graph.Directed.Topological.Law.arranging.stepping.case *)

End stepping. (* Graph.Directed.Topological.Law.arranging.stepping *)

(* Graph.Directed.Topological.Law.arranging.empty *)
#[local]
Lemma empty
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K),
      (\forall (v : K), List.Proposition.BelongsTo v (@List.Nil K) \Biconditional List.Proposition.BelongsTo v (@List.Nil K))
      \Conjunction (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
                      @List.Nil K = (l1 ++ v :: l2) ->
                      \neg (List.Proposition.BelongsTo v l2)
                      \Conjunction (\forall (u : K), List.Proposition.BelongsTo u (v :: l2)
                                    -> \neg Graph.Directed.Proposition.Edge u v g)).
Proof.
  intros K E R O g.
  divide et impera.
  - intro v.
    divide et impera.
    + ut supra.
    + intro h.
      ipso h.
  - intros l1 v l2.
    match l1 with | | y l1' end.
    + quod est absurdum.
    + leibniz (List.Law.concatenation.case.recurrence y l1' (v :: l2)) in |- *.
      quod est absurdum.
Qed.

(* [s] followed by what is left of [l] without [s] holds what [l] holds. *)
(* Graph.Directed.Topological.Law.arranging.covering *)
#[local]
Lemma covering
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (s : K) (rest : \List[K]) (l : \List[K]),
      List.Proposition.BelongsTo s l ->
      (\forall (v : K), List.Proposition.BelongsTo v rest \Biconditional List.Proposition.BelongsTo v (others s l)) ->
      \forall (v : K), List.Proposition.BelongsTo v (s :: rest) \Biconditional List.Proposition.BelongsTo v l.
Proof.
  intros K E R O s rest l inside covered v.
  divide et impera.
  - intro h.
    leibniz (List.Law.membership.case.recurrence v s rest) in h.
    match h with | same | later end.
    + leibniz same in |- *.
      ipso inside.
    + modus aequans (covered v), later |- o.
      match (modus aequans (arranging.exclusion s l v), o) with | i _ end.
      ipso i.
  - intro h.
    match (Bool.Law.dichotomy (v == s)) with | q | q end.
    + ipso ((modus aequans (Setoid.Decidable.reflection v s), q) \disj _).
    + let proof other := modus aequans (Setoid.Decidable.Law.equality.refutation v s), q.
      let proof o := modus aequans (arranging.exclusion s l v), (h \conj other).
      ipso (_ \disj (modus aequans (covered v), o)).
Qed.

(* A source [s] of [l] put before a sound order of the rest keeps every vertex
 * once and before its successors.
 *)
(* Graph.Directed.Topological.Law.arranging.ordering *)
#[local]
Lemma ordering
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (s : K) (rest : \List[K]) (l : \List[K]),
      (\forall (u : K), List.Proposition.BelongsTo u l -> \neg Graph.Directed.Proposition.Edge u s g) ->
      (\forall (v : K), List.Proposition.BelongsTo v rest \Biconditional List.Proposition.BelongsTo v (others s l)) ->
      (\forall (v : K), List.Proposition.BelongsTo v (s :: rest) \Biconditional List.Proposition.BelongsTo v l) ->
      (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
        rest = (l1 ++ v :: l2) ->
        \neg (List.Proposition.BelongsTo v l2)
        \Conjunction (\forall (u : K), List.Proposition.BelongsTo u (v :: l2) -> \neg Graph.Directed.Proposition.Edge u v g)) ->
      \forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
        (s :: rest) = (l1 ++ v :: l2) ->
        \neg (List.Proposition.BelongsTo v l2)
        \Conjunction (\forall (u : K), List.Proposition.BelongsTo u (v :: l2) -> \neg Graph.Directed.Proposition.Edge u v g).
Proof.
  intros K E R O g s rest l blocked covered coverage ordered l1 v l2.
  match l1 with | | y l1' end.
  - apply \delta-reduction (_ ++ _) to |- *.
    apply \beta-reduction to |- *.
    intro e.
    match (List.Law.cons.injectivity e) with | sv rl end.
    leibniz (symm sv) in |- *.
    leibniz (symm rl) in |- *.
    divide et impera.
    + intro c.
      modus aequans (covered s), c |- o.
      match (modus aequans (arranging.exclusion s l s), o) with | _ other end.
      ex (other (refl s)) quodlibet.
    + intros u c.
      ipso (blocked u (modus aequans (coverage u), c)).
  - intro e.
    let proof e'
      : (s :: rest) = (y :: (l1' ++ v :: l2))
      := trans e, (List.Law.concatenation.case.recurrence y l1' (v :: l2)).
    match (List.Law.cons.injectivity e') with | _ rl end.
    ipso (ordered l1' v l2 rl).
Qed.

(* A source [s] of [l] put before a sound order of the rest is a sound order of
 * [l].
 *)
(* Graph.Directed.Topological.Law.arranging.placing *)
#[local]
Lemma placing
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (l : \List[K]) (s : K) (rest : \List[K]),
      source g l l = Some s ->
      (\forall (v : K), List.Proposition.BelongsTo v rest \Biconditional List.Proposition.BelongsTo v (others s l)) ->
      (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
        rest = (l1 ++ v :: l2) ->
        \neg (List.Proposition.BelongsTo v l2)
        \Conjunction (\forall (u : K), List.Proposition.BelongsTo u (v :: l2) -> \neg Graph.Directed.Proposition.Edge u v g)) ->
      (\forall (v : K), List.Proposition.BelongsTo v (s :: rest) \Biconditional List.Proposition.BelongsTo v l)
      \Conjunction (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
                      (s :: rest) = (l1 ++ v :: l2) ->
                      \neg (List.Proposition.BelongsTo v l2)
                      \Conjunction (\forall (u : K), List.Proposition.BelongsTo u (v :: l2)
                                    -> \neg Graph.Directed.Proposition.Edge u v g)).
Proof.
  intros K E R O g l s rest choice covered ordered.
  match (arranging.selection g l l s choice) with | inside free end.
  let proof blocked := arranging.entering.absence g s l free.
  let proof coverage := arranging.covering s rest l inside covered.
  divide et impera.
  - ipso coverage.
  - ipso (arranging.ordering g s rest l blocked covered coverage ordered).
Qed.

(* What [arrange] answers holds the vertices of [l], each once and before its
 * successors.
 *)
(* Graph.Directed.Topological.Law.arranging.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (fuel : \Nat0) (l : \List[K])
      (order : \List[K]),
      arrange g fuel l = Some order ->
      (\forall (v : K), List.Proposition.BelongsTo v order \Biconditional List.Proposition.BelongsTo v l)
      \Conjunction (\forall (l1 : \List[K]) (v : K) (l2 : \List[K]),
                      order = (l1 ++ v :: l2) ->
                      \neg (List.Proposition.BelongsTo v l2)
                      \Conjunction (\forall (u : K), List.Proposition.BelongsTo u (v :: l2)
                                    -> \neg Graph.Directed.Proposition.Edge u v g)).
Proof.
  intros K E R O g fuel.
  match fuel with | | p end.
  - intros l order.
    match l with | | x l' end.
    + intro e.
      let proof e'
        : Some (@List.Nil K) = Some order
        := e.
      leibniz (symm (Option.Law.some.injectivity e')) in |- *.
      ipso (arranging.empty g).
    + intro e.
      let proof e'
        : @None (\List[K]) = Some order
        := e.
      ex e' quodlibet.
  - match p with | | q by IH end by Nat.induction.
    + intros l order.
      match l with | | x l' end.
      * intro e.
        leibniz (arranging.stepping.case.base g (Nat0.Positive Nat.One)) in e.
        leibniz (symm (Option.Law.some.injectivity e)) in |- *.
        ipso (arranging.empty g).
      * leibniz (arranging.stepping.case.last g x l') in |- *.
        match (source g (x :: l') (x :: l')) with | | s end |- choice.
        --
          quod est absurdum.
        --
          match (finish (others s (x :: l'))) with | | rest end |- r.
          ++
            quod est absurdum.
          ++
            intro e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            match (arranging.finishing.empty (others s (x :: l')) rest r)
              with | none empty end.
            leibniz &empty in |- *.
            match (arranging.empty g) with | _ ordered end.
            lemma covered
              : \forall (v : K),
                  List.Proposition.BelongsTo v (@List.Nil K)
                  \Biconditional List.Proposition.BelongsTo v (others s (x :: l')).
            {
              intro v.
              leibniz none in |- *.
              divide et impera.
              - ut supra.
              - intro h.
                ipso h.
            }
            ipso (arranging.placing g (x :: l') s [] choice covered ordered).
    + intros l order.
      match l with | | x l' end.
      * intro e.
        leibniz (arranging.stepping.case.base g (Nat0.Positive (Nat.Successor q))) in e.
        leibniz (symm (Option.Law.some.injectivity e)) in |- *.
        ipso (arranging.empty g).
      * leibniz (arranging.stepping.case.recurrence g q x l') in |- *.
        match (source g (x :: l') (x :: l')) with | | s end |- choice.
        --
          quod est absurdum.
        --
          match (arrange g (Nat0.Positive q) (others s (x :: l')))
          with | | rest end |- r.
          ++
            quod est absurdum.
          ++
            intro e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            match (IH (others s (x :: l')) rest r) with | covered ordered end.
            ipso (arranging.placing g (x :: l') s rest choice covered ordered).
Qed.

(* Where every vertex of [l] has a vertex of [l] before it on a path, some vertex
 * lies on a cycle.
 *)
(* Graph.Directed.Topological.Law.arranging.cycle *)
#[local]
Lemma cycle
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (l : \List[K]),
      (\forsome (w : K), List.Proposition.BelongsTo w l) ->
      (\forall (m : K), List.Proposition.BelongsTo m l ->
        \forsome (u : K),
          List.Proposition.BelongsTo u l \Conjunction Closure.Transitive
            (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g) u m) ->
      \forsome (v : K), Closure.Transitive (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g) v v.
Proof.
  intros K E R O g l.
  match l with | | x l' by IH end by List.induction.
  - intros w all.
    match w with | introduction w' inside end.
    ex inside quodlibet.
  - intros w all.
    match (all x ((refl x) \disj _)) with | introduction u h end.
    match h with | inside t end.
    leibniz (List.Law.membership.case.recurrence u x l') in inside.
    match inside with | same | later end.
    + leibniz same in t.
      exists x.
      ipso t.
    + lemma all'
        : \forall (m : K), List.Proposition.BelongsTo m l' ->
            \forsome (p : K),
              List.Proposition.BelongsTo p l'
              \Conjunction Closure.Transitive
                (\fun (a : K) (b : K) . Graph.Directed.Proposition.Edge a b g) p m.
      {
        intros m c.
        match (all m (_ \disj c)) with | introduction p hp end.
        match hp with | pin tp end.
        leibniz (List.Law.membership.case.recurrence p x l') in pin.
        match pin with | px | pl end.
        - leibniz px in tp.
          exists u.
          divide et impera.
          + ipso later.
          + ipso (Closure.Transitive.Law.transitivity u x m t tp).
        - exists p.
          divide et impera; ut supra.
      }
      ipso (IH (Exists.introduction u later) all').
Qed.

(* Where no vertex of [x :: l] is a source of it, [g] has a cycle. *)
(* Graph.Directed.Topological.Law.arranging.stuck *)
#[local]
Lemma stuck
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (x : K)
      (l : \List[K]),
      Graph.Directed.Proposition.Acyclic g -> source g (x :: l) (x :: l) = None -> \Falsum.
Proof.
  intros K E R O g x l a choice.
  let proof none := arranging.exhaustion g (x :: l) (x :: l) choice.
  lemma all
    : \forall (m : K), List.Proposition.BelongsTo m (x :: l) ->
        \forsome (u : K),
          List.Proposition.BelongsTo u (x :: l)
          \Conjunction Closure.Transitive (\fun (p : K) (q : K) . Graph.Directed.Proposition.Edge p q g) u m.
  {
    intros m c.
    match (arranging.entering.presence g m (x :: l) (none m c))
      with | introduction u h end.
    match h with | inside edge end.
    exists u.
    divide et impera.
    - ipso inside.
    - ipso (Closure.Transitive.Law.inclusion u m edge).
  }
  match (arranging.cycle g (x :: l) (Exists.introduction x ((refl x) \disj _)) all)
    with | introduction v t end.
  ex (a v t) quodlibet.
Qed.

(* Without a cycle, and with [fuel] no less than the length of [l], [arrange]
 * never gives [None].
 *)
(* Graph.Directed.Topological.Law.arranging.completeness *)
#[local]
Lemma completeness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (fuel : \Nat0) (l : \List[K]),
      Graph.Directed.Proposition.Acyclic g -> List.Proposition.Bounded fuel l -> arrange g fuel l = None -> \Falsum.
Proof.
  intros K E R O g fuel.
  match fuel with | | p end.
  - intros l a b e.
    ipso (arranging.finishing.boundedness l b e).
  - match p with | | q by IH end by Nat.induction.
    + intros l a b.
      match l with | | x l' end.
      * leibniz (arranging.stepping.case.base g (Nat0.Positive Nat.One)) in |- *.
        quod est absurdum.
      * leibniz (arranging.stepping.case.last g x l') in |- *.
        match (source g (x :: l') (x :: l')) with | | s end |- choice.
        --
          intro e.
          ipso (arranging.stuck g x l' a choice).
        --
          match (finish (others s (x :: l'))) with | | rest end |- r.
          ++
            intro e.
            match (arranging.selection g (x :: l') (x :: l') s choice)
              with | inside _ end.
            ipso
              (arranging.finishing.boundedness (others s (x :: l'))
                (arranging.bounded.strictness s l' x Nat0.Zero inside
                  (List.Law.bounded.descent (n := Nat0.Zero) b))
                r).
          ++
            quod est absurdum.
    + intros l a b.
      match l with | | x l' end.
      * leibniz (arranging.stepping.case.base g (Nat0.Positive (Nat.Successor q))) in |- *.
        quod est absurdum.
      * leibniz (arranging.stepping.case.recurrence g q x l') in |- *.
        match (source g (x :: l') (x :: l')) with | | s end |- choice.
        --
          intro e.
          ipso (arranging.stuck g x l' a choice).
        --
          match (arrange g (Nat0.Positive q) (others s (x :: l')))
          with | | rest end |- r.
          ++
            intro e.
            match (arranging.selection g (x :: l') (x :: l') s choice)
              with | inside _ end.
            ipso
              (IH (others s (x :: l')) a
                (arranging.bounded.strictness s l' x (Nat0.Positive q) inside
                  (List.Law.bounded.descent (n := Nat0.Positive q) b))
                r).
          ++
            quod est absurdum.
Qed.

(* A graph with a topological order has no cycle. *)
(* Graph.Directed.Topological.Law.arranging.acyclicity *)
#[local]
Lemma acyclicity
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (order : \List[K]),
      Proposition.Ordering order g -> Graph.Directed.Proposition.Acyclic g.
Proof.
  intros K E R O g order h.
  match h with | covered ordered end.
  lemma split
    : \forall (a : K) (l : \List[K]),
        List.Proposition.BelongsTo a l -> \forsome (q : \List[K]), \forsome (r : \List[K]), l = (q ++ a :: r).
  {
    intros a l.
    match l with | | y l' by IH end by List.induction.
    - quod est absurdum.
    - intro c.
      leibniz (List.Law.membership.case.recurrence a y l') in c.
      match c with | same | later end.
      + exists (@List.Nil K), l'.
        leibniz same in |- *.
        quod idem est.
      + match (IH later) with | introduction q h' end.
        match h' with | introduction r e end.
        exists (y :: q), r.
        leibniz e in |- *.
        ipso (List.Law.concatenation.case.recurrence y q (a :: r)).
  }
  lemma regroup
    : \forall (q : \List[K]) (a : K) (r : \List[K]) (b : K) (l2 : \List[K]),
        ((q ++ a :: r) ++ b :: l2) = (q ++ a :: (r ++ b :: l2)).
  {
    intros q a r b l2.
    leibniz
      -> (List.Law.concatenation.associativity q (a :: r) (b :: l2)),
      -> (List.Law.concatenation.case.recurrence a r (b :: l2))
      in |- *.
    quod idem est.
  }
  lemma before
    : \forall (a : K) (b : K), Graph.Directed.Proposition.Edge a b g ->
        \forall (l1 : \List[K]) (l2 : \List[K]), order = (l1 ++ b :: l2) -> List.Proposition.BelongsTo a l1.
  {
    intros a b f l1 l2 e.
    let proof inside := modus aequans (covered a), (arranging.origin a b g f).
    leibniz e in inside.
    modus aequans (List.Law.membership.distributivity.over.concatenation a l1 (b :: l2)),
      inside |- d.
    match d with | left | right end.
    - ipso left.
    - match (ordered l1 b l2 e) with | _ none end.
      ex (none a right f) quodlibet.
  }
  lemma beyond
    : \forall (a : K) (b : K) (c : K), Graph.Directed.Proposition.Edge a b g ->
        (\forall (l1 : \List[K]) (l2 : \List[K]),
          order = (l1 ++ c :: l2) -> List.Proposition.BelongsTo b l1) ->
        \forall (l1 : \List[K]) (l2 : \List[K]), order = (l1 ++ c :: l2) -> List.Proposition.BelongsTo a l1.
  {
    intros a b c f IH l1 l2 e.
    match (split b l1 (IH l1 l2 e)) with | introduction q h' end.
    match h' with | introduction r e' end.
    lemma whole : order = (q ++ b :: (r ++ c :: l2)).
    {
      leibniz
        -> e,
        -> e'
        in |- *.
      ipso (regroup q b r c l2).
    }
    let proof ina := before a b f q (r ++ c :: l2) whole.
    leibniz e' in |- *.
    ipso
      (modus aequans (List.Law.membership.distributivity.over.concatenation a q (b :: r)),
        (ina \disj _)).
  }
  lemma earlier
    : \forall (a : K) (b : K),
        Closure.Transitive (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g) a b ->
        \forall (l1 : \List[K]) (l2 : \List[K]), order = (l1 ++ b :: l2) -> List.Proposition.BelongsTo a l1.
  {
    ipso
      (Closure.Transitive.induction K (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g)
        (\fun (a : K) (b : K)
            (_ : Closure.Transitive
              (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g) a b) .
          \forall (l1 : \List[K]) (l2 : \List[K]),
            order = (l1 ++ b :: l2) -> List.Proposition.BelongsTo a l1)
        before
        (\fun (a : K) (b : K) (c : K) (f : Graph.Directed.Proposition.Edge a b g)
            (_ : Closure.Transitive (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g) b c)
            (IH : \forall (l1 : \List[K]) (l2 : \List[K]),
              order = (l1 ++ c :: l2) -> List.Proposition.BelongsTo b l1) .
          beyond a b c f IH)).
  }
  apply \delta-reduction Graph.Directed.Proposition.Acyclic to |- *.
  apply \beta-reduction to |- *.
  intro v.
  intro t.
  lemma vertex : Graph.Directed.Proposition.BelongsTo v g.
  {
    ipso
      (Closure.Transitive.induction K (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g)
        (\fun (a : K) (b : K)
            (_ : Closure.Transitive
              (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g) a b) .
          Graph.Directed.Proposition.BelongsTo a g)
        (\fun (a : K) (b : K) (f : Graph.Directed.Proposition.Edge a b g) . arranging.origin a b g f)
        (\fun (a : K) (b : K) (c : K) (f : Graph.Directed.Proposition.Edge a b g)
            (_ : Closure.Transitive (\fun (x : K) (y : K) . Graph.Directed.Proposition.Edge x y g) b c)
            (_ : Graph.Directed.Proposition.BelongsTo b g) .
          arranging.origin a b g f)
        v v t).
  }
  let proof inside := modus aequans (covered v), vertex.
  match (split v order inside) with | introduction l1 h1 end.
  match h1 with | introduction l2 e end.
  match (split v l1 (earlier v v t l1 l2 e)) with | introduction q h2 end.
  match h2 with | introduction r e' end.
  lemma whole : order = (q ++ v :: (r ++ v :: l2)).
  {
    leibniz
      -> e,
      -> e'
      in |- *.
    ipso (regroup q v r v l2).
  }
  match (ordered q v (r ++ v :: l2) whole) with | once _ end.
  apply \delta-reduction (\neg _) to once.
  apply \beta-reduction to once.
  ipso
    (once
      (modus aequans (List.Law.membership.distributivity.over.concatenation v r (v :: l2)),
        (_ \disj ((refl v) \disj _)))).
Qed.

End arranging. (* Graph.Directed.Topological.Law.arranging *)

Module sorting. (* Graph.Directed.Topological.Law.sorting *)

(* Graph.Directed.Topological.Law.sorting.soundness *)
Theorem soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (l : \List[K]),
      sort g = Some l -> Proposition.Ordering l g.
Proof.
  intros K E R O g l e.
  match
    (arranging.soundness g ((\cardinality g) \into \Nat0)
      (Graph.Directed.vertices g) l e)
    with | covered ordered end.
  unfold Proposition.Ordering in |- *.
  divide et impera.
  - intro v.
    divide et impera.
    + intro h.
      ipso (modus aequans (Graph.Directed.Law.vertices.membership v g),
        (modus aequans (covered v), h)).
    + intro h.
      ipso (modus aequans (covered v),
        (modus aequans (Graph.Directed.Law.vertices.membership v g), h)).
  - ipso ordered.
Qed.

(* Graph.Directed.Topological.Law.sorting.failure *)
Theorem failure
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K),
      sort g = None \Biconditional \neg Graph.Directed.Proposition.Acyclic g.
Proof.
  intros K E R O g.
  divide et impera.
  - intro e.
    intro a.
    lemma start : List.Proposition.Bounded ((\cardinality g) \into \Nat0)
      (Graph.Directed.vertices g).
    {
      leibniz (Graph.Directed.Law.counting.vertices.specification g) in |- *.
      ipso (List.Law.bounded.length (Graph.Directed.vertices g)).
    }
    ipso
      (arranging.completeness g ((\cardinality g) \into \Nat0)
        (Graph.Directed.vertices g)
        a start e).
  - intro n.
    match (sort g) with | | l end |- e.
    + quod idem est.
    + ex (n (arranging.acyclicity g l (sorting.soundness g l e))) quodlibet.
Qed.

End sorting. (* Graph.Directed.Topological.Law.sorting *)

Module acyclicity. (* Graph.Directed.Topological.Law.acyclicity *)

(* Graph.Directed.Topological.Law.acyclicity.reflection *)
Theorem reflection
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K),
      Assert (test.acyclic g) \Biconditional Graph.Directed.Proposition.Acyclic g.
Proof.
  intros K E R O g.
  unfold test.acyclic, Option.test.some in |- *.
  match (sort g) with | | l end |- e.
  - divide et impera.
    + quod est absurdum.
    + intro a.
      let proof n := modus aequans (sorting.failure g), e.
      ex (n a) quodlibet.
  - divide et impera.
    + intro h.
      ipso (arranging.acyclicity g l (sorting.soundness g l e)).
    + intro a.
      ipso (modus aequans (Assert.Law.specification true), (refl true)).
Qed.

End acyclicity. (* Graph.Directed.Topological.Law.acyclicity *)

Module lengthening. (* Graph.Directed.Topological.Law.lengthening *)

Module fitting. (* Graph.Directed.Topological.Law.lengthening.fitting *)

(* Graph.Directed.Topological.Law.lengthening.fitting.soundness *)
#[local]
Lemma soundness
  : \forall {K : \Universe} (a : \List[K]) (b : \List[K]),
      fits a b = true -> \forall (n : \Nat0), List.Proposition.Bounded n b -> List.Proposition.Bounded n a.
Proof.
  intros K a.
  match a with | | x a' by IH end by List.induction.
  - intros b h n bb.
    ipso \verum.
  - intros b h n bb.
    match b with | | y b' end.
    + ex h quodlibet.
    + match (List.Law.bounded.inversion bb) with | p rest end.
      match rest with | e bb' end.
      leibniz e in |- *.
      ipso (List.Law.bounded.ascent p x a' (IH b' h p bb')).
Qed.

(* Graph.Directed.Topological.Law.lengthening.fitting.totality *)
#[local]
Lemma totality
  : \forall {K : \Universe} (a : \List[K]) (b : \List[K]), fits a b = false -> fits b a = true.
Proof.
  intros K a.
  match a with | | x a' by IH end by List.induction.
  - quod est absurdum.
  - intros b h.
    match b with | | y b' end.
    + quod idem est.
    + ipso (IH b' h).
Qed.

End fitting. (* Graph.Directed.Topological.Law.lengthening.fitting *)

(* Graph.Directed.Topological.Law.lengthening.stepping *)
#[local]
Lemma stepping
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (v : K) (x : K)
      (s : \List[K]) (done : \List[\List[K]]) (best : \List[K]),
      feeder g v ((x :: s) :: done) best
      = match Menge.Ordered.belongs_to v (Graph.Directed.successors x g) with
        | false => feeder g v done best
        | true  =>
            match fits (x :: s) best with
            | true  => feeder g v done best
            | false => feeder g v done (x :: s)
            end
        end.
Proof.
  intros K E R O g v x s done best.
  quod idem est.
Qed.

(* What [feeder] answers is [best] or a walk of [done] into [v], no shorter than
 * [best] and than every walk of [done] into [v].
 *)
(* Graph.Directed.Topological.Law.lengthening.feeding *)
#[local]
Lemma feeding
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (v : K)
      (done : \List[\List[K]]) (best : \List[K]),
      (feeder g v done best = best
        \Disjunction (List.Proposition.BelongsTo (feeder g v done best) done
                      \Conjunction \forsome (x : K),
                        List.head (feeder g v done best) = Some x
                        \Conjunction Graph.Directed.Proposition.Edge x v g))
      \Conjunction (\forall (n : \Nat0), List.Proposition.Bounded n (feeder g v done best)
                    -> List.Proposition.Bounded n best)
      \Conjunction (\forall (q : \List[K]) (x : K),
                      List.Proposition.BelongsTo q done -> List.head q = Some x -> Graph.Directed.Proposition.Edge x v g ->
                      \forall (n : \Nat0),
                        List.Proposition.Bounded n (feeder g v done best) -> List.Proposition.Bounded n q).
Proof.
  intros K E R O g v done.
  match done with | | q0 done' by IH end by List.induction.
  - intro best.
    divide et impera.
    + ipso ((refl best) \disj _).
    + divide et impera.
      * ut supra.
      * intros q x inq.
        ex inq quodlibet.
  - intro best.
    match q0 with | | x0 s end.
    + match (IH best) with | first rest end.
      match rest with | second third end.
      divide et impera.
      * match first with | same | inside end.
        -- disj same, _.
        --
          match inside with | ins rest' end.
          ipso (_ \disj ((_ \disj ins) \conj rest')).
      * divide et impera.
        -- ipso second.
        --
          intros q x inq hq exv.
          leibniz (List.Law.membership.case.recurrence q [] done') in inq.
          match inq with | same | later end.
          ++
            leibniz same in hq.
            ex hq quodlibet.
          ++ ipso (third q x later hq exv).
    + leibniz (lengthening.stepping g v x0 s done' best) in |- *.
      match (Menge.Ordered.belongs_to v (Graph.Directed.successors x0 g)) with | | end |- m.
      * match (fits (x0 :: s) best) with | | end |- fq.
        --
          match (IH best) with | first rest end.
          match rest with | second third end.
          divide et impera.
          ++
            match first with | same | inside end.
            ** disj same, _.
            **
              match inside with | ins rest' end.
              ipso (_ \disj ((_ \disj ins) \conj rest')).
          ++
            divide et impera.
            ** ipso second.
            **
              intros q x inq hq exv n bound.
              leibniz (List.Law.membership.case.recurrence q (x0 :: s) done') in inq.
              match inq with | same | later end.
              --- leibniz same in |- *.
                ipso
                  (lengthening.fitting.soundness (x0 :: s) best fq n
                    (second n bound)).
              --- ipso (third q x later hq exv n bound).
        --
          match (IH (x0 :: s)) with | first rest end.
          match rest with | second third end.
          lemma back
            : \forall (n : \Nat0),
                List.Proposition.Bounded n (feeder g v done' (x0 :: s)) -> List.Proposition.Bounded n best.
          {
            intros n bound.
            ipso
              (lengthening.fitting.soundness best (x0 :: s)
                (lengthening.fitting.totality (x0 :: s) best fq) n (second n bound)).
          }
          divide et impera.
          ++
            match first with | same | inside end.
            **
              leibniz same in |- *.
              ipso
                (_ \disj
                  (((refl _) \disj _) \conj
                    (Exists.introduction x0 ((Identity.reflexivity _) \conj m)))).
            **
              match inside with | ins rest' end.
              ipso (_ \disj ((_ \disj ins) \conj rest')).
          ++
            divide et impera.
            ** ipso back.
            **
              intros q x inq hq exv n bound.
              leibniz (List.Law.membership.case.recurrence q (x0 :: s) done') in inq.
              match inq with | same | later end.
              --- leibniz same in |- *.
                ipso (second n bound).
              --- ipso (third q x later hq exv n bound).
      * match (IH best) with | first rest end.
        match rest with | second third end.
        divide et impera.
        --
          match first with | same | inside end.
          ++ disj same, _.
          ++
            match inside with | ins rest' end.
            ipso (_ \disj ((_ \disj ins) \conj rest')).
        --
          divide et impera.
          ++ ipso second.
          ++
            intros q x inq hq exv.
            leibniz (List.Law.membership.case.recurrence q (x0 :: s) done') in inq.
            match inq with | same | later end.
            **
              leibniz same in hq.
              let proof xx := Option.Law.some.injectivity hq.
              leibniz xx in m.
              unfold Graph.Directed.Proposition.Edge, Graph.Directed.test.edge in exv.
              leibniz m in exv.
              ex exv quodlibet.
            ** ipso (third q x later hq exv).
Qed.

(* What [tallest] answers is [best] or a list of [done], no shorter than [best]
 * and than every list of [done].
 *)
(* Graph.Directed.Topological.Law.lengthening.tallness *)
#[local]
Lemma tallness
  : \forall {K : \Universe} (done : \List[\List[K]]) (best : \List[K]),
      (tallest done best = best \Disjunction List.Proposition.BelongsTo (tallest done best) done)
      \Conjunction (\forall (n : \Nat0), List.Proposition.Bounded n (tallest done best) -> List.Proposition.Bounded n best)
      \Conjunction (\forall (q : \List[K]),
                      List.Proposition.BelongsTo q done ->
                      \forall (n : \Nat0), List.Proposition.Bounded n (tallest done best) -> List.Proposition.Bounded n q).
Proof.
  intros K done.
  match done with | | q0 done' by IH end by List.induction.
  - intro best.
    divide et impera.
    + ipso ((refl best) \disj _).
    + divide et impera.
      * ut supra.
      * intros q inq.
        ex inq quodlibet.
  - intro best.
    lemma step
      : tallest (q0 :: done') best
        = match fits q0 best with
          | true  => tallest done' best
          | false => tallest done' q0
          end.
    {
      quod idem est.
    }
    leibniz step in |- *.
    match (fits q0 best) with | | end |- fq.
    + match (IH best) with | first rest end.
      match rest with | second third end.
      divide et impera.
      * match first with | same | inside end.
        -- disj same, _.
        -- ipso (_ \disj (_ \disj inside)).
      * divide et impera.
        -- ipso second.
        --
          intros q inq n bound.
          leibniz (List.Law.membership.case.recurrence q q0 done') in inq.
          match inq with | same | later end.
          ++
            leibniz same in |- *.
            ipso (lengthening.fitting.soundness q0 best fq n (second n bound)).
          ++ ipso (third q later n bound).
    + match (IH q0) with | first rest end.
      match rest with | second third end.
      divide et impera.
      * match first with | same | inside end.
        --
          leibniz same in |- *.
          ipso (_ \disj ((refl _) \disj _)).
        -- ipso (_ \disj (_ \disj inside)).
      * divide et impera.
        --
          intros n bound.
          ipso
            (lengthening.fitting.soundness best q0 (lengthening.fitting.totality q0 best fq) n
              (second n bound)).
        --
          intros q inq n bound.
          leibniz (List.Law.membership.case.recurrence q q0 done') in inq.
          match inq with | same | later end.
          ++
            leibniz same in |- *.
            ipso (second n bound).
          ++ ipso (third q later n bound).
Qed.

(* In a topological order, a vertex with an edge to [b] stands before [b]. *)
(* Graph.Directed.Topological.Law.lengthening.precedence *)
#[local]
Lemma precedence
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (order : \List[K])
      (a : K) (b : K) (l1 : \List[K]) (l2 : \List[K]),
      Proposition.Ordering order g -> Graph.Directed.Proposition.Edge a b g -> order = (l1 ++ b :: l2) -> List.Proposition.BelongsTo a l1.
Proof.
  intros K E R O g order a b l1 l2 h f e.
  match h with | covered ordered end.
  let proof inside := modus aequans (covered a), (arranging.origin a b g f).
  leibniz e in inside.
  modus aequans (List.Law.membership.distributivity.over.concatenation a l1 (b :: l2)),
    inside |- d.
  match d with | left | right end.
  - ipso left.
  - match (ordered l1 b l2 e) with | _ none end.
    ex (none a right f) quodlibet.
Qed.

(* The walks [chain] puts before [done], one for each vertex, read backward,
 * each no shorter than any walk to its vertex.
 *)
(* Graph.Directed.Topological.Law.lengthening.chaining *)
#[local]
Lemma chaining
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (order : \List[K])
      (rest : \List[K]) (P : \List[K]) (D : \List[\List[K]]),
      Proposition.Ordering order g -> order = (P ++ rest) ->
      (\forall (q : \List[K]), List.Proposition.BelongsTo q D -> Graph.Directed.Walk.Reverse q g) ->
      (\forall (x : K), List.Proposition.BelongsTo x P ->
        \forsome (q : \List[K]), List.Proposition.BelongsTo q D \Conjunction List.head q = Some x) ->
      (\forall (q : \List[K]),
        List.Proposition.BelongsTo q D ->
        \forall (r : \List[K]),
          Graph.Directed.Walk.Reverse r g -> List.head r = List.head q -> \forall (n : \Nat0),
            List.Proposition.Bounded n q -> List.Proposition.Bounded n r) ->
      (\forall (q : \List[K]), List.Proposition.BelongsTo q (chain g rest D) -> Graph.Directed.Walk.Reverse q g)
      \Conjunction (\forall (x : K), List.Proposition.BelongsTo x order ->
                      \forsome (q : \List[K]),
                        List.Proposition.BelongsTo q (chain g rest D) \Conjunction List.head q = Some x)
      \Conjunction (\forall (q : \List[K]),
                      List.Proposition.BelongsTo q (chain g rest D) ->
                      \forall (r : \List[K]),
                        Graph.Directed.Walk.Reverse r g -> List.head r = List.head q ->
                        \forall (n : \Nat0), List.Proposition.Bounded n q -> List.Proposition.Bounded n r).
Proof.
  intros K E R O g order rest.
  match rest with | | v rest' by IH end by List.induction.
  - intros P D t e backs entries longest.
    divide et impera.
    + ipso backs.
    + divide et impera.
      * intros x inx.
        leibniz
          -> e,
          -> (List.Law.concatenation.right.identity P)
          in inx.
        ipso (entries x inx).
      * ipso longest.
  - intros P D t e backs entries longest.
    match (lengthening.feeding g v D []) with | first rest end.
    match rest with | second third end.
    lemma inv : List.Proposition.BelongsTo v order.
    {
      leibniz e in |- *.
      ipso
        (modus aequans
          (List.Law.membership.distributivity.over.concatenation v P (v :: rest')),
          (_ \disj ((refl v) \disj _))).
    }
    let proof t' := t.
    match t' with | covered _ end.
    let proof cv := modus aequans (covered v), inv.
    lemma backs'
      : \forall (q : \List[K]),
          List.Proposition.BelongsTo q ((v :: feeder g v D []) :: D) -> Graph.Directed.Walk.Reverse q g.
    {
      intros q inq.
      leibniz (List.Law.membership.case.recurrence q (v :: feeder g v D []) D) in inq.
      match inq with | same | later end.
      - leibniz same in |- *.
        match first with | none | some end.
        + leibniz none in |- *.
          ipso (Graph.Directed.Walk.Reverse.Singleton v g cv).
        + match some with | ins h end.
          match h with | introduction x h' end.
          match h' with | hx exv end.
          let proof bf := backs (feeder g v D []) ins.
          match (feeder g v D []) with | | x' f' end |- ef.
          * ipso (Graph.Directed.Walk.Reverse.Singleton v g cv).
          * let proof xx := Option.Law.some.injectivity hx.
            leibniz xx in bf |- *.
            ipso (Graph.Directed.Walk.Reverse.Step v x f' g cv exv bf).
      - ipso (backs q later).
    }
    lemma entries'
      : \forall (x : K),
          List.Proposition.BelongsTo x (P ++ v :: []) ->
          \forsome (q : \List[K]),
            List.Proposition.BelongsTo q ((v :: feeder g v D []) :: D)
            \Conjunction List.head q = Some x.
    {
      intros x inx.
      modus aequans
        (List.Law.membership.distributivity.over.concatenation x P (v :: [])), inx |- d.
      match d with | inp | inv' end.
      - match (entries x inp) with | introduction q h end.
        match h with | inq hq end.
        exists q.
        ipso ((_ \disj inq) \conj hq).
      - match inv' with | same | none end.
        + leibniz same in |- *.
          exists (v :: feeder g v D []).
          ipso (((refl _) \disj _) \conj (Identity.reflexivity _)).
        + ex none quodlibet.
    }
    lemma longest'
      : \forall (q : \List[K]),
          List.Proposition.BelongsTo q ((v :: feeder g v D []) :: D) ->
          \forall (r : \List[K]),
            Graph.Directed.Walk.Reverse r g -> List.head r = List.head q ->
            \forall (n : \Nat0), List.Proposition.Bounded n q -> List.Proposition.Bounded n r.
    {
      intros q inq.
      leibniz (List.Law.membership.case.recurrence q (v :: feeder g v D []) D) in inq.
      match inq with | same | later end.
      - leibniz same in |- *.
        intros r br hr n bound.
        match r with | | v' r' end.
        + ipso \verum.
        + match (List.Law.bounded.inversion bound) with | p rest0 end.
          match rest0 with | np bp end.
          leibniz np in |- *.
          match r' with | | x r'' end.
          * ipso (List.Law.bounded.ascent p v' [] \verum).
          * match (Graph.Directed.Law.walking.reverse.inversion br) with | _ rest'' end.
            match rest'' with | exv' br' end.
            let proof vv := Option.Law.some.injectivity hr.
            leibniz vv in exv'.
            lemma inp : List.Proposition.BelongsTo x P.
            {
              ipso (lengthening.precedence g order x v P rest' t exv' e).
            }
            match (entries x inp) with | introduction qx h end.
            match h with | inqx hqx end.
            lemma step
              : \forall (m : \Nat0),
                  List.Proposition.Bounded m (feeder g v D []) -> List.Proposition.Bounded m (x :: r'').
            {
              intros m bm.
              ipso
                (longest qx inqx (x :: r'') br' (symm hqx) m
                  (third qx x inqx hqx exv' m bm)).
            }
            ipso (List.Law.bounded.ascent p v' (x :: r'') (step p bp)).
      - ipso (longest q later).
    }
    lemma e' : order = ((P ++ v :: []) ++ rest').
    {
      leibniz (List.Law.concatenation.associativity P (v :: []) rest') in |- *.
      ipso e.
    }
    ipso
      (IH (P ++ v :: []) ((v :: feeder g v D []) :: D) t e' backs'
        entries' longest').
Qed.

End lengthening. (* Graph.Directed.Topological.Law.lengthening *)

Module paths. (* Graph.Directed.Topological.Law.paths *)

Module longest. (* Graph.Directed.Topological.Law.paths.longest *)

(* What [chain] answers along a topological order, from no walk at all. *)
(* Graph.Directed.Topological.Law.paths.longest.start *)
#[local]
Lemma start
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop} {O : Ordered R}
    (g : Graph.Directed K)
      (order : \List[K]),
      Proposition.Ordering order g ->
      (\forall (q : \List[K]), List.Proposition.BelongsTo q (chain g order []) -> Graph.Directed.Walk.Reverse q g)
      \Conjunction (\forall (x : K), List.Proposition.BelongsTo x order ->
                      \forsome (q : \List[K]),
                        List.Proposition.BelongsTo q (chain g order []) \Conjunction List.head q = Some x)
      \Conjunction (\forall (q : \List[K]),
                      List.Proposition.BelongsTo q (chain g order []) ->
                      \forall (r : \List[K]),
                        Graph.Directed.Walk.Reverse r g -> List.head r = List.head q ->
                        \forall (n : \Nat0), List.Proposition.Bounded n q -> List.Proposition.Bounded n r).
Proof.
  intros K E R O g order t.
  lemma backs : \forall (q : \List[K]),
    List.Proposition.BelongsTo q (@List.Nil (\List[K])) -> Graph.Directed.Walk.Reverse q g.
  {
    quod est absurdum.
  }
  lemma entries
    : \forall (x : K),
        List.Proposition.BelongsTo x (@List.Nil K) ->
        \forsome (q : \List[K]), List.Proposition.BelongsTo q (@List.Nil (\List[K])) \Conjunction List.head q = Some x.
  {
    quod est absurdum.
  }
  lemma longest
    : \forall (q : \List[K]),
        List.Proposition.BelongsTo q (@List.Nil (\List[K])) ->
        \forall (r : \List[K]),
          Graph.Directed.Walk.Reverse r g -> List.head r = List.head q -> \forall (n : \Nat0),
            List.Proposition.Bounded n q -> List.Proposition.Bounded n r.
  {
    quod est absurdum.
  }
  ipso
    (lengthening.chaining g order order [] [] t (Identity.reflexivity _) backs
      entries longest).
Qed.

(* Graph.Directed.Topological.Law.paths.longest.soundness *)
Theorem soundness
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (l : \List[K]),
      path.longest g = Some l -> Graph.Directed.Walk l g.
Proof.
  intros K E R O g l e.
  unfold path.longest in e.
  match (sort g) with | | order end |- s.
  - let proof e'
      : @None (\List[K]) = Some l
      := e.
    ex e' quodlibet.
  - let proof e'
      : Some (List.reverse (tallest (chain g order []) [])) = Some l
      := e.
    leibniz (symm (Option.Law.some.injectivity e')) in |- *.
    let proof t := sorting.soundness g order s.
    match (paths.longest.start g order t) with | backs _ end.
    match (lengthening.tallness (chain g order []) []) with | first _ end.
    match first with | none | inside end.
    + leibniz none in |- *.
      ipso (Graph.Directed.Walk.Empty g).
    + lemma b
        : Graph.Directed.Walk.Reverse
            (List.reverse (List.reverse (tallest (chain g order []) []))) g.
      {
        leibniz (List.Law.reversing.involution
          (tallest (chain g order []) [])) in |- *.
        ipso (backs (tallest (chain g order []) []) inside).
      }
      ipso
        (modus aequans
          (Graph.Directed.Law.walking.reversing g
            (List.reverse (tallest (chain g order []) []))),
          b).
Qed.

(* Graph.Directed.Topological.Law.paths.longest.maximality *)
Theorem maximality
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K) (l : \List[K]) (l' : \List[K]),
      path.longest g = Some l -> Graph.Directed.Walk l' g
        -> (\cardinality l' <= \cardinality l)%nat0_fast.
Proof.
  intros K E R O g l l' e w.
  apply \delta-reduction path.longest to e.
  apply \beta-reduction to e.
  match (sort g) with | | order end |- s.
  - let proof e'
      : @None (\List[K]) = Some l
      := e.
    ex e' quodlibet.
  - let proof e'
      : Some (List.reverse (tallest (chain g order []) [])) = Some l
      := e.
    leibniz (symm (Option.Law.some.injectivity e')) in |- *.
    leibniz (List.Law.reversing.preservation.length
      (tallest (chain g order []) [])) in |- *.
    let proof t := sorting.soundness g order s.
    let proof t' := t.
    match t' with | covered _ end.
    match (paths.longest.start g order t) with | _ rest end.
    match rest with | entries longest end.
    match (lengthening.tallness (chain g order []) []) with | _ rest' end.
    match rest' with | _ third end.
    match l' with | | y l'' end.
    + ipso
        (modus aequans
          (Nat0.Fast.Law.conversion.reflexive.order Nat0.Fast.Zero
            (\cardinality (tallest (chain g order []) []))),
          (Nat0.Law.order.bottom _)).
    + lemma final : \forsome (v : K), List.last (y :: l'') = Some v.
      {
        leibniz
          -> (List.Law.last.reversing (y :: l'')),
          -> (List.Law.reversing.case.recurrence y l'')
          in |- *.
        match (List.reverse l'') with | | z m end.
        - exists y.
          quod idem est.
        - exists z.
          ipso (congru List.head, (List.Law.concatenation.case.recurrence z m (y :: []))).
      }
      match final with | introduction v lv end.
      match (Graph.Directed.Law.walking.backward g (y :: l'') y v w
        (Identity.reflexivity _) lv)
        with | br rest3 end.
      match rest3 with | hr _ end.
      lemma cv : Graph.Directed.Proposition.BelongsTo v g.
      {
        match (List.reverse (y :: l'')) with | | v' r' end |- er.
        - ex hr quodlibet.
        - match (Graph.Directed.Law.walking.reverse.inversion br) with | cv' _ end.
          leibniz (Option.Law.some.injectivity hr) in cv'.
          ipso cv'.
      }
      match (entries v (modus aequans (covered v), cv)) with | introduction q h end.
      match h with | inq hq end.
      let proof hrq
        : List.head (List.reverse (y :: l'')) = List.head q
        := trans hr, (symm hq).
      let proof bound
        := longest q inq (List.reverse (y :: l'')) br hrq
            ((\cardinality (tallest (chain g order []) [])) \into \Nat0)
            (third q inq
              ((\cardinality (tallest (chain g order []) [])) \into \Nat0)
              (List.Law.bounded.length (tallest (chain g order []) []))).
      let proof below
        := List.Law.bounded.order
              ((\cardinality (tallest (chain g order []) [])) \into \Nat0)
            (List.reverse (y :: l''))
            bound.
      leibniz (List.Law.reversing.preservation.length (y :: l'')) in below.
      ipso
        (modus aequans
          (Nat0.Fast.Law.conversion.reflexive.order (\cardinality (y :: l''))
            (\cardinality (tallest (chain g order []) []))),
          below).
Qed.

(* Graph.Directed.Topological.Law.paths.longest.failure *)
Theorem failure
  : \forall {K : \Universe} {E : Comparable K} {R : K -> K -> \Prop}
      {O : Ordered R} (g : Graph.Directed K),
      path.longest g = None \Biconditional \neg Graph.Directed.Proposition.Acyclic g.
Proof.
  intros K E R O g.
  lemma same : path.longest g = None \Biconditional sort g = None.
  {
    unfold path.longest in |- *.
    match (sort g) with | | order end.
    - divide et impera.
      + intro h.
        quod idem est.
      + intro h.
        quod idem est.
    - divide et impera.
      + intro h.
        let proof h'
          : Some (List.reverse (tallest (chain g order []) [])) = None
          := h.
        ex h' quodlibet.
      + quod est absurdum.
  }
  divide et impera.
  - intro e.
    ipso (modus aequans (sorting.failure g), (modus aequans same, e)).
  - intro n.
    ipso (modus aequans same, (modus aequans (sorting.failure g), n)).
Qed.

End longest. (* Graph.Directed.Topological.Law.paths.longest *)

End paths. (* Graph.Directed.Topological.Law.paths *)
End Law. (* Graph.Directed.Topological.Law *)

End Topological. (* Graph.Directed.Topological *)

End Directed. (* Graph.Directed *)

End Graph. (* Graph *)
