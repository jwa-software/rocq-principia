(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Projection.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.Interval.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Menge.Ordered.
From Principia Require Import Types.Former.Extended.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

#[local]
Open Scope principia_list_scope.

#[local]
Open Scope principia_menge_ordered_scope.

Module Interval. (* Interval *)

(* Allen's thirteen relations between two intervals, each fixed by the order of their ends. *)
Module Allen. (* Interval.Allen *)

(* Interval.Allen.T *)
Inductive T : \Universe :=
  | before        : T
  | meets         : T
  | overlaps      : T
  | starts        : T
  | during        : T
  | finishes      : T
  | equals        : T
  | finished_by   : T
  | contains      : T
  | started_by    : T
  | overlapped_by : T
  | met_by        : T
  | after         : T.

#[export]
Abbreviation Allen := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Interval.Allen.induction *)
(* [\forall (P : Allen -> \Prop),
 *    P before -> P meets -> P overlaps -> P starts -> P during -> P finishes -> P equals ->
 *    P finished_by -> P contains -> P started_by -> P overlapped_by -> P met_by -> P after ->
 *    \forall (r : Allen), P r]
 *)
Definition induction
  : \forall (P : Allen -> \Prop),
      P Allen.before -> P Allen.meets -> P Allen.overlaps -> P Allen.starts -> P Allen.during ->
      P Allen.finishes -> P Allen.equals -> P Allen.finished_by -> P Allen.contains ->
      P Allen.started_by -> P Allen.overlapped_by -> P Allen.met_by -> P Allen.after ->
      \forall (r : Allen), P r
  := \fun (P : Allen -> \Prop)
      (p1 : P Allen.before) (p2 : P Allen.meets) (p3 : P Allen.overlaps) (p4 : P Allen.starts)
      (p5 : P Allen.during) (p6 : P Allen.finishes) (p7 : P Allen.equals)
      (p8 : P Allen.finished_by) (p9 : P Allen.contains) (p10 : P Allen.started_by)
      (p11 : P Allen.overlapped_by) (p12 : P Allen.met_by) (p13 : P Allen.after)
      (r : Allen) .
      match r with
      | Allen.before        => p1
      | Allen.meets         => p2
      | Allen.overlaps      => p3
      | Allen.starts        => p4
      | Allen.during        => p5
      | Allen.finishes      => p6
      | Allen.equals        => p7
      | Allen.finished_by   => p8
      | Allen.contains      => p9
      | Allen.started_by    => p10
      | Allen.overlapped_by => p11
      | Allen.met_by        => p12
      | Allen.after         => p13
      end.

(* The relation read the other way: [i] stands in relation [r] to [j] exactly when [j]
 * stands in relation [converse r] to [i].
 *)
(* Interval.Allen.converse *)
(* [Allen -> Allen] *)
Definition converse := \fun (r : Allen) .
  match r with
  | Allen.before        => Allen.after
  | Allen.meets         => Allen.met_by
  | Allen.overlaps      => Allen.overlapped_by
  | Allen.starts        => Allen.started_by
  | Allen.during        => Allen.contains
  | Allen.finishes      => Allen.finished_by
  | Allen.equals        => Allen.equals
  | Allen.finished_by   => Allen.finishes
  | Allen.contains      => Allen.during
  | Allen.started_by    => Allen.starts
  | Allen.overlapped_by => Allen.overlaps
  | Allen.met_by        => Allen.meets
  | Allen.after         => Allen.before
  end.

(* Interval.Allen.equal_to *)
(* [Allen -> Allen -> \Bool] *)
Definition equal_to := \fun (r : Allen) (s : Allen) .
  match r, s with
  | Allen.before,        Allen.before        => true
  | Allen.meets,         Allen.meets         => true
  | Allen.overlaps,      Allen.overlaps      => true
  | Allen.starts,        Allen.starts        => true
  | Allen.during,        Allen.during        => true
  | Allen.finishes,      Allen.finishes      => true
  | Allen.equals,        Allen.equals        => true
  | Allen.finished_by,   Allen.finished_by   => true
  | Allen.contains,      Allen.contains      => true
  | Allen.started_by,    Allen.started_by    => true
  | Allen.overlapped_by, Allen.overlapped_by => true
  | Allen.met_by,        Allen.met_by        => true
  | Allen.after,         Allen.after         => true
  | _,                   _                   => false
  end.

(* The place of [r] among the constructors, [before] at zero and [after] at twelve. *)
(* Interval.Allen.index *)
(* [Allen -> \Nat0] *)
#[local]
Definition index := \fun (r : Allen) .
  match r with
  | Allen.before        => 0%n0
  | Allen.meets         => 1%n0
  | Allen.overlaps      => 2%n0
  | Allen.starts        => 3%n0
  | Allen.during        => 4%n0
  | Allen.finishes      => 5%n0
  | Allen.equals        => 6%n0
  | Allen.finished_by   => 7%n0
  | Allen.contains      => 8%n0
  | Allen.started_by    => 9%n0
  | Allen.overlapped_by => 10%n0
  | Allen.met_by        => 11%n0
  | Allen.after         => 12%n0
  end.

Module hash. (* Interval.Allen.hash *)

(* [r] read into a hasher as its place among the constructors, by
 * [Nat0.hash.absorb].
 *)
(* Interval.Allen.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Allen -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (Nat0.hash.absorb \compose index : Allen -> S -> S).

End hash. (* Interval.Allen.hash *)

(* The order of the constructors, [before] first and [after] last. *)
(* Interval.Allen.precedes *)
(* [Allen -> Allen -> \Bool] *)
Definition precedes := \fun (r : Allen) (s : Allen) .
  ((index r) \precedes (index s)).

Module Proposition. (* Interval.Allen.Proposition *)

(* Interval.Allen.Proposition.Precedes *)
(* [Allen -> Allen -> \Prop] *)
Definition Precedes := \fun (r : Allen) (s : Allen) .
  (index r < index s)%n0.

(* An interval whose start lies strictly before its finish: the intervals that Allen's
 * relations are defined on.
 *)
(* Interval.Allen.Proposition.Proper *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Interval A -> \Prop]
 *)
Definition Proper
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
    (i : Interval A) .
  ((Interval.start i) <=> (Interval.finish i)) = Comparison.Less.

(* [i] stands in relation [r] to [j], by Allen's conditions on their ends. *)
(* Interval.Allen.Proposition.Holds *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Allen -> Interval A -> Interval A -> \Prop]
 *)
Definition Holds := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
                    (r : Allen) (i : Interval A) (j : Interval A) .
  match r with
  | Allen.before        =>
      ((Interval.finish i) <=> (Interval.start j)) = Comparison.Less
  | Allen.meets         =>
      Interval.finish i = Interval.start j
  | Allen.overlaps      =>
      ((Interval.start i) <=> (Interval.start j)) = Comparison.Less
      \Conjunction ((Interval.start j) <=> (Interval.finish i)) = Comparison.Less
      \Conjunction ((Interval.finish i) <=> (Interval.finish j)) = Comparison.Less
  | Allen.starts        =>
      Interval.start i = Interval.start j
      \Conjunction ((Interval.finish i) <=> (Interval.finish j)) = Comparison.Less
  | Allen.during        =>
      ((Interval.start j) <=> (Interval.start i)) = Comparison.Less
      \Conjunction ((Interval.finish i) <=> (Interval.finish j)) = Comparison.Less
  | Allen.finishes      =>
      ((Interval.start j) <=> (Interval.start i)) = Comparison.Less
      \Conjunction Interval.finish i = Interval.finish j
  | Allen.equals        =>
      Interval.start i = Interval.start j
      \Conjunction Interval.finish i = Interval.finish j
  | Allen.finished_by   =>
      ((Interval.start i) <=> (Interval.start j)) = Comparison.Less
      \Conjunction Interval.finish i = Interval.finish j
  | Allen.contains      =>
      ((Interval.start i) <=> (Interval.start j)) = Comparison.Less
      \Conjunction ((Interval.finish j) <=> (Interval.finish i)) = Comparison.Less
  | Allen.started_by    =>
      Interval.start i = Interval.start j
      \Conjunction ((Interval.finish j) <=> (Interval.finish i)) = Comparison.Less
  | Allen.overlapped_by =>
      ((Interval.start j) <=> (Interval.start i)) = Comparison.Less
      \Conjunction ((Interval.start i) <=> (Interval.finish j)) = Comparison.Less
      \Conjunction ((Interval.finish j) <=> (Interval.finish i)) = Comparison.Less
  | Allen.met_by        =>
      Interval.finish j = Interval.start i
  | Allen.after         =>
      ((Interval.finish j) <=> (Interval.start i)) = Comparison.Less
  end.

End Proposition. (* Interval.Allen.Proposition *)

(* The relation [r] such that [i] stands in relation [r] to [j], read off four comparisons
 * of their ends.
 *)
(* Interval.Allen.relate *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Interval A -> Interval A -> Allen]
 *)
Definition relate := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
                      (i : Interval A) (j : Interval A) .
  match ((Interval.finish i) <=> (Interval.start j)) with
  | Comparison.Less    => Allen.before
  | Comparison.Equal   => Allen.meets
  | Comparison.Greater =>
      match ((Interval.finish j) <=> (Interval.start i)) with
      | Comparison.Less    => Allen.after
      | Comparison.Equal   => Allen.met_by
      | Comparison.Greater =>
          match ((Interval.start i) <=> (Interval.start j)),
                ((Interval.finish i) <=> (Interval.finish j)) with
          | Comparison.Less,    Comparison.Less    => Allen.overlaps
          | Comparison.Less,    Comparison.Equal   => Allen.finished_by
          | Comparison.Less,    Comparison.Greater => Allen.contains
          | Comparison.Equal,   Comparison.Less    => Allen.starts
          | Comparison.Equal,   Comparison.Equal   => Allen.equals
          | Comparison.Equal,   Comparison.Greater => Allen.started_by
          | Comparison.Greater, Comparison.Less    => Allen.during
          | Comparison.Greater, Comparison.Equal   => Allen.finishes
          | Comparison.Greater, Comparison.Greater => Allen.overlapped_by
          end
      end
  end.

Module Law1. (* Interval.Allen.Law *)

(* Interval.Allen.Law.index_injectivity *)
#[local]
Lemma index_injectivity
  : \forall (r : Allen) (s : Allen), index r = index s -> r = s.
Proof.
  intros r s e.
  match r with
  | before | meets | overlaps | starts | during | finishes | equals
  | finished_by | contains | started_by | overlapped_by | met_by | after
  end;
    match s with
    | before | meets | overlaps | starts | during | finishes | equals
    | finished_by | contains | started_by | overlapped_by | met_by | after
    end;
    try [quod idem est | ex e quodlibet].
Qed.

Module equality. (* Interval.Allen.Law.equality *)

(* Interval.Allen.Law.equality.reflection *)
Theorem reflection : \forall (r : Allen) (s : Allen), equal_to r s = true \Biconditional r = s.
Proof.
  intros r s.
  match r with
  | before | meets | overlaps | starts | during | finishes | equals
  | finished_by | contains | started_by | overlapped_by | met_by | after
  end;
    match s with
    | before | meets | overlaps | starts | during | finishes | equals
    | finished_by | contains | started_by | overlapped_by | met_by | after
    end;
    simpl;
    divide et impera;
    intro e;
    try [quod idem est | ex e quodlibet].
Qed.

End equality. (* Interval.Allen.Law.equality *)

Module order. (* Interval.Allen.Law.order *)

Module strict. (* Interval.Allen.Law.order.strict *)

(* Interval.Allen.Law.order.strict.reflection *)
Theorem reflection : \forall (r : Allen) (s : Allen),
  precedes r s = true \Biconditional Proposition.Precedes r s.
Proof.
  intros r s.
  unfold precedes, Proposition.Precedes in |- *.
  ipso (Ordered.reflection (index r) (index s)).
Qed.

(* Interval.Allen.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (r : Allen), \neg (Proposition.Precedes r r).
Proof.
  intros r.
  unfold Proposition.Precedes in |- *.
  ipso (Ordered.irreflexivity (index r)).
Qed.

(* Interval.Allen.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {r : Allen} {s : Allen} {t : Allen}, Proposition.Precedes r s -> Proposition.Precedes s t -> Proposition.Precedes r t.
Proof.
  intros r s t h1 h2.
  unfold Proposition.Precedes in h1, h2 |- *.
  ipso (Nat0.Law.order.strict.transitivity h1 h2).
Qed.

(* Interval.Allen.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (r : Allen) (s : Allen), Proposition.Precedes r s \Disjunction r = s \Disjunction Proposition.Precedes s r.
Proof.
  intros r s.
  unfold Proposition.Precedes in |- *.
  match (Ordered.trichotomy (index r) (index s)) : Disjunction with
  | introduction_left l | introduction_right rest
  end.
  - disj l, _.
  - match rest : Disjunction with | introduction_left e | introduction_right g end.
    + ipso (_ \disj ((index_injectivity r s e) \disj _)).
    + ipso (_ \disj (_ \disj g)).
Qed.

End strict. (* Interval.Allen.Law.order.strict *)

End order. (* Interval.Allen.Law.order *)

End Law1. (* Interval.Allen.Law *)
Import Law1.

#[export]
Instance Interval_Allen_comparable
  : Comparable Allen :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := Interval.Allen.Law1.equality.reflection |}.

#[export]
Instance Interval_Allen_hash
  : Hash Allen :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Interval_Allen_ordered
  : Ordered Proposition.Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := Interval.Allen.Law1.order.strict.reflection
   ; Ordered.irreflexivity := Interval.Allen.Law1.order.strict.irreflexivity
   ; Ordered.transitivity  := @Interval.Allen.Law1.order.strict.transitivity
   ; Ordered.trichotomy    := Interval.Allen.Law1.order.strict.trichotomy |}.

(* Allen's composition table: [compose r s] is the set of the relations [t] such that some
 * [i], [j] and [k] have [i] in relation [r] to [j], [j] in relation [s] to [k], and [i] in
 * relation [t] to [k].
 *)
(* Interval.Allen.compose *)
(* [Allen -> Allen -> Menge.Ordered Allen] *)
Definition compose : Allen -> Allen -> Menge.Ordered Allen := \fun (r : Allen) (s : Allen) .
  match r with
  | Allen.before        =>
      match s with
      | Allen.before        =>
          { Allen.before }
      | Allen.meets         =>
          { Allen.before }
      | Allen.overlaps      =>
          { Allen.before }
      | Allen.starts        =>
          { Allen.before }
      | Allen.during        =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during }
      | Allen.finishes      =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during }
      | Allen.equals        =>
          { Allen.before }
      | Allen.finished_by   =>
          { Allen.before }
      | Allen.contains      =>
          { Allen.before }
      | Allen.started_by    =>
          { Allen.before }
      | Allen.overlapped_by =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during }
      | Allen.met_by        =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during }
      | Allen.after         =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during, Allen.finishes,
            Allen.equals, Allen.finished_by, Allen.contains, Allen.started_by, Allen.overlapped_by,
            Allen.met_by, Allen.after }
      end
  | Allen.meets         =>
      match s with
      | Allen.before        =>
          { Allen.before }
      | Allen.meets         =>
          { Allen.before }
      | Allen.overlaps      =>
          { Allen.before }
      | Allen.starts        =>
          { Allen.meets }
      | Allen.during        =>
          { Allen.overlaps, Allen.starts, Allen.during }
      | Allen.finishes      =>
          { Allen.overlaps, Allen.starts, Allen.during }
      | Allen.equals        =>
          { Allen.meets }
      | Allen.finished_by   =>
          { Allen.before }
      | Allen.contains      =>
          { Allen.before }
      | Allen.started_by    =>
          { Allen.meets }
      | Allen.overlapped_by =>
          { Allen.overlaps, Allen.starts, Allen.during }
      | Allen.met_by        =>
          { Allen.finishes, Allen.equals, Allen.finished_by }
      | Allen.after         =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by, Allen.met_by, Allen.after }
      end
  | Allen.overlaps      =>
      match s with
      | Allen.before        =>
          { Allen.before }
      | Allen.meets         =>
          { Allen.before }
      | Allen.overlaps      =>
          { Allen.before, Allen.meets, Allen.overlaps }
      | Allen.starts        =>
          { Allen.overlaps }
      | Allen.during        =>
          { Allen.overlaps, Allen.starts, Allen.during }
      | Allen.finishes      =>
          { Allen.overlaps, Allen.starts, Allen.during }
      | Allen.equals        =>
          { Allen.overlaps }
      | Allen.finished_by   =>
          { Allen.before, Allen.meets, Allen.overlaps }
      | Allen.contains      =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.started_by    =>
          { Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.overlapped_by =>
          { Allen.overlaps, Allen.starts, Allen.during, Allen.finishes, Allen.equals,
            Allen.finished_by, Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.met_by        =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.after         =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by, Allen.met_by, Allen.after }
      end
  | Allen.starts        =>
      match s with
      | Allen.before        =>
          { Allen.before }
      | Allen.meets         =>
          { Allen.before }
      | Allen.overlaps      =>
          { Allen.before, Allen.meets, Allen.overlaps }
      | Allen.starts        =>
          { Allen.starts }
      | Allen.during        =>
          { Allen.during }
      | Allen.finishes      =>
          { Allen.during }
      | Allen.equals        =>
          { Allen.starts }
      | Allen.finished_by   =>
          { Allen.before, Allen.meets, Allen.overlaps }
      | Allen.contains      =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.started_by    =>
          { Allen.starts, Allen.equals, Allen.started_by }
      | Allen.overlapped_by =>
          { Allen.during, Allen.finishes, Allen.overlapped_by }
      | Allen.met_by        =>
          { Allen.met_by }
      | Allen.after         =>
          { Allen.after }
      end
  | Allen.during        =>
      match s with
      | Allen.before        =>
          { Allen.before }
      | Allen.meets         =>
          { Allen.before }
      | Allen.overlaps      =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during }
      | Allen.starts        =>
          { Allen.during }
      | Allen.during        =>
          { Allen.during }
      | Allen.finishes      =>
          { Allen.during }
      | Allen.equals        =>
          { Allen.during }
      | Allen.finished_by   =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during }
      | Allen.contains      =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during, Allen.finishes,
            Allen.equals, Allen.finished_by, Allen.contains, Allen.started_by, Allen.overlapped_by,
            Allen.met_by, Allen.after }
      | Allen.started_by    =>
          { Allen.during, Allen.finishes, Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.overlapped_by =>
          { Allen.during, Allen.finishes, Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.met_by        =>
          { Allen.after }
      | Allen.after         =>
          { Allen.after }
      end
  | Allen.finishes      =>
      match s with
      | Allen.before        =>
          { Allen.before }
      | Allen.meets         =>
          { Allen.meets }
      | Allen.overlaps      =>
          { Allen.overlaps, Allen.starts, Allen.during }
      | Allen.starts        =>
          { Allen.during }
      | Allen.during        =>
          { Allen.during }
      | Allen.finishes      =>
          { Allen.finishes }
      | Allen.equals        =>
          { Allen.finishes }
      | Allen.finished_by   =>
          { Allen.finishes, Allen.equals, Allen.finished_by }
      | Allen.contains      =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.started_by    =>
          { Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.overlapped_by =>
          { Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.met_by        =>
          { Allen.after }
      | Allen.after         =>
          { Allen.after }
      end
  | Allen.equals        =>
      match s with
      | Allen.before        =>
          { Allen.before }
      | Allen.meets         =>
          { Allen.meets }
      | Allen.overlaps      =>
          { Allen.overlaps }
      | Allen.starts        =>
          { Allen.starts }
      | Allen.during        =>
          { Allen.during }
      | Allen.finishes      =>
          { Allen.finishes }
      | Allen.equals        =>
          { Allen.equals }
      | Allen.finished_by   =>
          { Allen.finished_by }
      | Allen.contains      =>
          { Allen.contains }
      | Allen.started_by    =>
          { Allen.started_by }
      | Allen.overlapped_by =>
          { Allen.overlapped_by }
      | Allen.met_by        =>
          { Allen.met_by }
      | Allen.after         =>
          { Allen.after }
      end
  | Allen.finished_by   =>
      match s with
      | Allen.before        =>
          { Allen.before }
      | Allen.meets         =>
          { Allen.meets }
      | Allen.overlaps      =>
          { Allen.overlaps }
      | Allen.starts        =>
          { Allen.overlaps }
      | Allen.during        =>
          { Allen.overlaps, Allen.starts, Allen.during }
      | Allen.finishes      =>
          { Allen.finishes, Allen.equals, Allen.finished_by }
      | Allen.equals        =>
          { Allen.finished_by }
      | Allen.finished_by   =>
          { Allen.finished_by }
      | Allen.contains      =>
          { Allen.contains }
      | Allen.started_by    =>
          { Allen.contains }
      | Allen.overlapped_by =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.met_by        =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.after         =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by, Allen.met_by, Allen.after }
      end
  | Allen.contains      =>
      match s with
      | Allen.before        =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.meets         =>
          { Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.overlaps      =>
          { Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.starts        =>
          { Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.during        =>
          { Allen.overlaps, Allen.starts, Allen.during, Allen.finishes, Allen.equals,
            Allen.finished_by, Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.finishes      =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.equals        =>
          { Allen.contains }
      | Allen.finished_by   =>
          { Allen.contains }
      | Allen.contains      =>
          { Allen.contains }
      | Allen.started_by    =>
          { Allen.contains }
      | Allen.overlapped_by =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.met_by        =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.after         =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by, Allen.met_by, Allen.after }
      end
  | Allen.started_by    =>
      match s with
      | Allen.before        =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.meets         =>
          { Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.overlaps      =>
          { Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.starts        =>
          { Allen.starts, Allen.equals, Allen.started_by }
      | Allen.during        =>
          { Allen.during, Allen.finishes, Allen.overlapped_by }
      | Allen.finishes      =>
          { Allen.overlapped_by }
      | Allen.equals        =>
          { Allen.started_by }
      | Allen.finished_by   =>
          { Allen.contains }
      | Allen.contains      =>
          { Allen.contains }
      | Allen.started_by    =>
          { Allen.started_by }
      | Allen.overlapped_by =>
          { Allen.overlapped_by }
      | Allen.met_by        =>
          { Allen.met_by }
      | Allen.after         =>
          { Allen.after }
      end
  | Allen.overlapped_by =>
      match s with
      | Allen.before        =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.meets         =>
          { Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.overlaps      =>
          { Allen.overlaps, Allen.starts, Allen.during, Allen.finishes, Allen.equals,
            Allen.finished_by, Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.starts        =>
          { Allen.during, Allen.finishes, Allen.overlapped_by }
      | Allen.during        =>
          { Allen.during, Allen.finishes, Allen.overlapped_by }
      | Allen.finishes      =>
          { Allen.overlapped_by }
      | Allen.equals        =>
          { Allen.overlapped_by }
      | Allen.finished_by   =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by }
      | Allen.contains      =>
          { Allen.contains, Allen.started_by, Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.started_by    =>
          { Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.overlapped_by =>
          { Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.met_by        =>
          { Allen.after }
      | Allen.after         =>
          { Allen.after }
      end
  | Allen.met_by        =>
      match s with
      | Allen.before        =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.finished_by, Allen.contains }
      | Allen.meets         =>
          { Allen.starts, Allen.equals, Allen.started_by }
      | Allen.overlaps      =>
          { Allen.during, Allen.finishes, Allen.overlapped_by }
      | Allen.starts        =>
          { Allen.during, Allen.finishes, Allen.overlapped_by }
      | Allen.during        =>
          { Allen.during, Allen.finishes, Allen.overlapped_by }
      | Allen.finishes      =>
          { Allen.met_by }
      | Allen.equals        =>
          { Allen.met_by }
      | Allen.finished_by   =>
          { Allen.met_by }
      | Allen.contains      =>
          { Allen.after }
      | Allen.started_by    =>
          { Allen.after }
      | Allen.overlapped_by =>
          { Allen.after }
      | Allen.met_by        =>
          { Allen.after }
      | Allen.after         =>
          { Allen.after }
      end
  | Allen.after         =>
      match s with
      | Allen.before        =>
          { Allen.before, Allen.meets, Allen.overlaps, Allen.starts, Allen.during, Allen.finishes,
            Allen.equals, Allen.finished_by, Allen.contains, Allen.started_by, Allen.overlapped_by,
            Allen.met_by, Allen.after }
      | Allen.meets         =>
          { Allen.during, Allen.finishes, Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.overlaps      =>
          { Allen.during, Allen.finishes, Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.starts        =>
          { Allen.during, Allen.finishes, Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.during        =>
          { Allen.during, Allen.finishes, Allen.overlapped_by, Allen.met_by, Allen.after }
      | Allen.finishes      =>
          { Allen.after }
      | Allen.equals        =>
          { Allen.after }
      | Allen.finished_by   =>
          { Allen.after }
      | Allen.contains      =>
          { Allen.after }
      | Allen.started_by    =>
          { Allen.after }
      | Allen.overlapped_by =>
          { Allen.after }
      | Allen.met_by        =>
          { Allen.after }
      | Allen.after         =>
          { Allen.after }
      end
  end.

(* The definitions that the laws of [compose] are proved by: the ends of three intervals are
 * replaced by their ranks, and every order of six ranks is checked by computation.
 *)
Module composition. (* Interval.Allen.composition *)

(* How many of the points [ps] lie strictly below [x]. *)
(* Interval.Allen.composition.rank *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Extended A -> \List[Extended A] -> \Nat0]
 *)
#[local]
Definition rank
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : Extended A)
      (ps : \List[Extended A]) .
  List.fold.right
    (\fun (p : Extended A) (n : \Nat0) .
      match (p <=> x) with
      | Comparison.Less => (\increment n)
      | _               => n
      end)
    0%n0 ps.

(* The ranks a point can take among the elements of [l]: from zero to their number. *)
(* Interval.Allen.composition.ranks *)
(* [\forall {B : \Universe}, \List[B] -> \List[\Nat0]] *)
#[local]
Definition ranks := \fun {B : \Universe} (l : \List[B]) .
  List.fold.right
    ((\left) ((::) 0%n0 \compose (\map) (\increment)))
    (0%n0 :: []) l.

(* The six ends of three intervals. *)
(* Interval.Allen.composition.ends *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> Interval A -> Interval A -> Interval A -> \List[Extended A]]
 *)
#[local]
Definition ends := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
                          (i : Interval A) (j : Interval A) (k : Interval A) .
  Interval.start i :: Interval.finish i :: Interval.start j :: Interval.finish j
  :: Interval.start k :: Interval.finish k :: [].

(* The interval of [Nat0] closed at [m] and at [n]. *)
(* Interval.Allen.composition.span *)
(* [\Nat0 -> \Nat0 -> Interval \Nat0] *)
Definition span := \fun (m : \Nat0) (n : \Nat0) .
  Interval.introduction (Interval.Endpoint.Closed m) (Interval.Endpoint.Closed n).

(* The interval of [Nat0] closed at the ranks of the ends of [i] among [ps]. *)
(* Interval.Allen.composition.ranking *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *   Ordered R -> \List[Extended A] -> Interval A -> Interval \Nat0]
 *)
#[local]
Definition ranking := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
                              (ps : \List[Extended A]) (i : Interval A) .
  composition.span
    (composition.rank (Interval.start i) ps)
    (composition.rank (Interval.finish i) ps).

(* The intervals of [Nat0] closed at two elements of [l], the first below the second. *)
(* Interval.Allen.composition.spans *)
(* [\List[\Nat0] -> \List[Interval \Nat0]] *)
Definition spans := \fun (l : \List[\Nat0]) .
  l
    \bind (\fun (m : \Nat0) .
      (composition.span m) \map (List.filter (\fun (n : \Nat0) . (m \precedes n)) l)).

(* The ranks of six points in a row. *)
(* Interval.Allen.composition.places *)
(* [\List[\Nat0]] *)
Definition places := 0%n0 :: 1%n0 :: 2%n0 :: 3%n0 :: 4%n0 :: 5%n0 :: [].

(* The point at place [n] among [q0] to [q5], counted from zero, and [q5] past five. *)
(* Interval.Allen.composition.position *)
(* [\forall {A : \Universe},
 *    Extended A -> Extended A -> Extended A -> Extended A -> Extended A -> Extended A -> \Nat0 ->
 *    Extended A]
 *)
#[local]
Definition position := \fun {A : \Universe} (q0 : Extended A) (q1 : Extended A)
                              (q2 : Extended A) (q3 : Extended A) (q4 : Extended A)
                              (q5 : Extended A) (n : \Nat0) .
  match n with
  | 0%n0 => q0
  | 1%n0 => q1
  | 2%n0 => q2
  | 3%n0 => q3
  | 4%n0 => q4
  | _    => q5
  end.

(* The interval of [A] open at the points [f m] and [f n]. *)
(* Interval.Allen.composition.lift *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> (\Nat0 -> Extended A) -> \Nat0 -> \Nat0 -> Interval A]
 *)
#[local]
Definition lift
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (f : \Nat0 -> Extended A)
      (m : \Nat0) (n : \Nat0) .
  Interval.introduction (Interval.Endpoint.Open (f m)) (Interval.Endpoint.Open (f n)).

End composition. (* Interval.Allen.composition *)

Module test. (* Interval.Allen.test *)

Module composition. (* Interval.Allen.test.composition *)

(* Whether every three intervals [i], [j] and [k] of [composition.spans l] have the relation of
 * [i] to [k] in [compose] of the relation of [i] to [j] and the relation of [j] to [k].
 *)
(* Interval.Allen.test.composition.sound *)
(* [\List[\Nat0] -> \Bool] *)
Definition sound := \fun (l : \List[\Nat0]) .
  List.test.all
    (\fun (i : Interval \Nat0) .
      List.test.all
        (\fun (j : Interval \Nat0) .
          List.test.all
            (\fun (k : Interval \Nat0) .
              Menge.Ordered.belongs_to (relate i k) (compose (relate i j) (relate j k)))
            (composition.spans l))
        (composition.spans l))
    (composition.spans l).

(* Whether some three intervals [i], [j] and [k] of [composition.spans l] have [i] in relation
 * [r] to [j], [j] in relation [s] to [k] and [i] in relation [t] to [k].
 *)
(* Interval.Allen.test.composition.realizable *)
(* [\List[\Nat0] -> Allen -> Allen -> Allen -> \Bool] *)
Definition realizable := \fun (l : \List[\Nat0]) (r : Allen) (s : Allen) (t : Allen) .
  List.test.any
    (\fun (i : Interval \Nat0) .
      List.test.any
        (\fun (j : Interval \Nat0) .
          (((relate i j) == r)
            \and List.test.any
              (\fun (k : Interval \Nat0) .
                ((relate j k) == s) \and ((relate i k) == t))
              (composition.spans l)))
        (composition.spans l))
    (composition.spans l).

(* Whether every relation in [compose r s] is [realizable] with ends among six places. *)
(* Interval.Allen.test.composition.complete *)
(* [Allen -> Allen -> \Bool] *)
Definition complete := \fun (r : Allen) (s : Allen) .
  List.test.all (test.composition.realizable composition.places r s)
    ((compose r s) \into \List[Allen]).

End composition. (* Interval.Allen.test.composition *)

End test. (* Interval.Allen.test *)

Module Law2. (* Interval.Allen.Law *)

(* The four turns between a comparison and the order or the equality it decides,
 * shared by the two directions of [relation.specification].
 *)
(* Interval.Allen.Law.reversal *)
#[local]
Lemma reversal
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Extended A) (y : Extended A),
        (x <=> y) = Comparison.Less
        -> (y <=> x) = Comparison.Greater.
Proof.
  intros A E R O x y h.
  leibniz
    -> (Ordered.Law.comparison.antisymmetry y x),
    -> h
    in |- *.
  unfold Comparison.transpose in |- *.
  quod idem est.
Qed.

(* Interval.Allen.Law.inversion *)
#[local]
Lemma inversion
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Extended A) (y : Extended A),
        (x <=> y) = Comparison.Greater
        -> (y <=> x) = Comparison.Less.
Proof.
  intros A E R O x y h.
  leibniz
    -> (Ordered.Law.comparison.antisymmetry y x),
    -> h
    in |- *.
  unfold Comparison.transpose in |- *.
  quod idem est.
Qed.

(* Interval.Allen.Law.coincidence *)
#[local]
Lemma coincidence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Extended A) (y : Extended A),
        x = y -> (x <=> y) = Comparison.Equal.
Proof.
  intros A E R O x y e.
  let proof s := Ordered.Law.comparison.equality.specification x y.
  ipso (modus aequans s, e).
Qed.

(* Interval.Allen.Law.identification *)
#[local]
Lemma identification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Extended A) (y : Extended A),
        (x <=> y) = Comparison.Equal -> x = y.
Proof.
  intros A E R O x y e.
  let proof s := Ordered.Law.comparison.equality.specification x y.
  ipso (modus aequans s, e).
Qed.

Module relation. (* Interval.Allen.Law.relation *)

(* Between two proper intervals, [Proposition.Holds r] holds for the one relation [relate] reads, and
 * for no other.
 *)
(* Interval.Allen.Law.relation.specification *)
Theorem specification
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (r : Allen) (i : Interval A) (j : Interval A),
        Proposition.Proper i -> Proposition.Proper j -> (Proposition.Holds r i j \Biconditional relate i j = r).
Proof.
  intros A E R O r i j pi pj.
  unfold Proposition.Proper in pi, pj.
  unfold Proposition.Holds, relate in |- *.
  extros pi pj.
  let sa := Interval.start i in |- *.
  let proof sa := sa.
  extro sa.
  let fa := Interval.finish i in |- *.
  let proof fa := fa.
  extro fa.
  let sb := Interval.start j in |- *.
  let proof sb := sb.
  extro sb.
  let fb := Interval.finish j in |- *.
  let proof fb := fb.
  extro fb.
  intros fb sb fa sa pi pj.
  divide et impera.
  - intro h.
    match r with
    | before | meets | overlaps | starts | during | finishes | equals
    | finished_by | contains | started_by | overlapped_by | met_by | after
    end.
    + leibniz h in |- *.
      ipso (refl Allen.before).
    + leibniz (coincidence fa sb h) in |- *.
      ipso (refl Allen.meets).
    + match h with | h1 h23 end.
      match h23 with | h2 h3 end.
      let proof c1 := reversal sb fa h2.
      let proof c2
        := reversal sa fb (Ordered.Law.comparison.strict.transitivity sa sb fb h1 pj).
      leibniz
        -> c1,
        -> c2,
        -> h1,
        -> h3
        in |- *.
      ipso (refl Allen.overlaps).
    + match h with | e h2 end.
      let proof sbfa := pi.
      leibniz e in sbfa.
      let proof safb := pj.
      leibniz (symm e) in safb.
      leibniz
        -> (reversal sb fa sbfa),
        -> (reversal sa fb safb)
        in |- *.
      leibniz
        -> (coincidence sa sb e),
        -> h2
        in |- *.
      ipso (refl Allen.starts).
    + match h with | h1 h2 end.
      let proof c1
        := reversal sb fa (Ordered.Law.comparison.strict.transitivity sb sa fa h1 pi).
      let proof c2
        := reversal sa fb (Ordered.Law.comparison.strict.transitivity sa fa fb pi h2).
      leibniz
        -> c1,
        -> c2,
        -> (reversal sb sa h1),
        -> h2
        in |- *.
      ipso (refl Allen.during).
    + match h with | h1 e end.
      let proof c1
        := reversal sb fa (Ordered.Law.comparison.strict.transitivity sb sa fa h1 pi).
      let proof safb := pi.
      leibniz e in safb.
      leibniz
        -> c1,
        -> (reversal sa fb safb),
        -> (reversal sb sa h1)
        in |- *.
      leibniz (coincidence fa fb e) in |- *.
      ipso (refl Allen.finishes).
    + match h with | e1 e2 end.
      let proof sbfa := pi.
      leibniz e1 in sbfa.
      let proof safb := pj.
      leibniz (symm e1) in safb.
      leibniz
        -> (reversal sb fa sbfa),
        -> (reversal sa fb safb)
        in |- *.
      leibniz
        -> (coincidence sa sb e1),
        -> (coincidence fa fb e2)
        in |- *.
      ipso (refl Allen.equals).
    + match h with | h1 e end.
      let proof sbfa := pj.
      leibniz (symm e) in sbfa.
      let proof safb := pi.
      leibniz e in safb.
      leibniz
        -> (reversal sb fa sbfa),
        -> (reversal sa fb safb)
        in |- *.
      leibniz
        -> h1,
        -> (coincidence fa fb e)
        in |- *.
      ipso (refl Allen.finished_by).
    + match h with | h1 h2 end.
      let proof c1
        := reversal sb fa (Ordered.Law.comparison.strict.transitivity sb fb fa pj h2).
      let proof c2
        := reversal sa fb (Ordered.Law.comparison.strict.transitivity sa sb fb h1 pj).
      leibniz
        -> c1,
        -> c2,
        -> h1,
        -> (reversal fb fa h2)
        in |- *.
      ipso (refl Allen.contains).
    + match h with | e h2 end.
      let proof sbfa := pi.
      leibniz e in sbfa.
      let proof safb := pj.
      leibniz (symm e) in safb.
      leibniz
        -> (reversal sb fa sbfa),
        -> (reversal sa fb safb)
        in |- *.
      leibniz
        -> (coincidence sa sb e),
        -> (reversal fb fa h2)
        in |- *.
      ipso (refl Allen.started_by).
    + match h with | h1 h23 end.
      match h23 with | h2 h3 end.
      let proof c1
        := reversal sb fa (Ordered.Law.comparison.strict.transitivity sb sa fa h1 pi).
      leibniz
        -> c1,
        -> (reversal sa fb h2),
        -> (reversal sb sa h1)
        in |- *.
      leibniz (reversal fb fa h3) in |- *.
      ipso (refl Allen.overlapped_by).
    + let proof sbsa := pj.
      leibniz h in sbsa.
      let proof c1
        := reversal sb fa (Ordered.Law.comparison.strict.transitivity sb sa fa sbsa pi).
      leibniz
        -> c1,
        -> (coincidence fb sa h)
        in |- *.
      ipso (refl Allen.met_by).
    + let proof sbsa := Ordered.Law.comparison.strict.transitivity sb fb sa pj h.
      let proof c1
        := reversal sb fa (Ordered.Law.comparison.strict.transitivity sb sa fa sbsa pi).
      leibniz
        -> c1,
        -> h
        in |- *.
      ipso (refl Allen.after).
  - intro e.
    leibniz (symm e) in |- *.
    match (fa <=> sb) with | Less | Equal | Greater end |- c1.
    + quod idem est.
    + ipso (identification fa sb c1).
    + match (fb <=> sa) with | Less | Equal | Greater end |- c2.
      * quod idem est.
      * ipso (identification fb sa c2).
      * let proof sbfa := inversion fa sb c1.
        let proof safb := inversion fb sa c2.
        match (sa <=> sb) with | Less | Equal | Greater end |- c3;
          match (fa <=> fb) with | Less | Equal | Greater end |- c4.
        -- conj (refl Comparison.Less), (sbfa \conj (refl Comparison.Less)).
        -- conj (refl Comparison.Less), (identification fa fb c4).
        -- conj (refl Comparison.Less), (inversion fa fb c4).
        -- conj (identification sa sb c3), (refl Comparison.Less).
        -- conj (identification sa sb c3), (identification fa fb c4).
        -- conj (identification sa sb c3), (inversion fa fb c4).
        -- conj (inversion sa sb c3), (refl Comparison.Less).
        -- conj (inversion sa sb c3), (identification fa fb c4).
        -- conj (inversion sa sb c3), (safb \conj (inversion fa fb c4)).
Qed.

(* Interval.Allen.Law.relation.converse *)
Theorem converse
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (i : Interval A) (j : Interval A),
        Proposition.Proper i -> Proposition.Proper j -> relate j i = Allen.converse (relate i j).
Proof.
  intros A E R O i j pi pj.
  let proof h
    := modus aequans (specification (relate i j) i j pi pj), (refl (relate i j)).
  lemma facto : Proposition.Holds (Allen.converse (relate i j)) j i.
  {
    match (relate i j) with
    | before | meets | overlaps | starts | during | finishes | equals
    | finished_by | contains | started_by | overlapped_by | met_by | after
    end;
      unfold Proposition.Holds in h |- *.
    - ipso h.
    - ipso h.
    - ipso h.
    - match h with | e l end.
      conj e, l.
    - ipso h.
    - match h with | l e end.
      conj l, e.
    - match h with | e1 e2 end.
      conj e1, e2.
    - match h with | l e end.
      conj l, e.
    - ipso h.
    - match h with | e l end.
      conj e, l.
    - ipso h.
    - ipso h.
    - ipso h.
  }
  ipso (modus aequans (specification (Allen.converse (relate i j)) j i pj pi), facto).
Qed.

End relation. (* Interval.Allen.Law.relation *)

Module composition. (* Interval.Allen.Law.composition *)

(* Interval.Allen.Law.composition.increment_order *)
#[local]
Lemma increment_order
  : \forall (a : \Nat0) (b : \Nat0), (a <= b)%n0 -> ((\increment a) <= (\increment b))%n0.
Proof.
  intros a b h.
  leibniz
    -> (Nat0.Law.incrementation.specification a),
    -> (Nat0.Law.incrementation.specification b)
    in |- *.
  ipso (Nat0.Law.addition.order.monotonicity (Nat0.Positive Nat.One) a b h).
Qed.

(* Interval.Allen.Law.composition.increment_strict *)
#[local]
Lemma increment_strict
  : \forall (a : \Nat0) (b : \Nat0), (a < b)%n0 -> ((\increment a) < (\increment b))%n0.
Proof.
  intros a b h.
  leibniz
    -> (Nat0.Law.incrementation.specification a),
    -> (Nat0.Law.incrementation.specification b)
    in |- *.
  ipso (Nat0.Law.addition.order.strict.monotonicity (Nat0.Positive Nat.One) a b h).
Qed.

(* Interval.Allen.Law.composition.increment_lift *)
#[local]
Lemma increment_lift
  : \forall (a : \Nat0) (b : \Nat0), (a <= b)%n0 -> (a < (\increment b))%n0.
Proof.
  intros a b h.
  let proof s := Nat0.Law.incrementation.order.extensivity b.
  unfold Nat0.Proposition.LessThanOrEqualTo in h.
  match h with | e | l end.
  - leibniz e in |- *.
    ipso s.
  - ipso (Nat0.Law.order.strict.transitivity l s).
Qed.

(* Interval.Allen.Law.composition.rank_recurrence *)
#[local]
Lemma rank_recurrence
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : Extended A) (p : Extended A) (ps : \List[Extended A]),
      composition.rank x (p :: ps)
      = match (p <=> x) with
        | Comparison.Less => (\increment composition.rank x ps)
        | _               => composition.rank x ps
        end.
Proof.
  intros A E R O x p ps.
  ipso (List.Law.folding.right.case.recurrence _ _ p ps).
Qed.

(* Interval.Allen.Law.composition.ranks_recurrence *)
#[local]
Lemma ranks_recurrence
  : \forall {B : \Universe} (q : B) (l : \List[B]),
      composition.ranks (q :: l)
      = 0%n0 :: ((\fun (n : \Nat0) . (\increment n)) \map (composition.ranks l)).
Proof.
  intros B q l.
  ipso (List.Law.folding.right.case.recurrence _ _ q l).
Qed.

(* Interval.Allen.Law.composition.rank_monotonicity *)
#[local]
Lemma rank_monotonicity
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (ps : \List[Extended A]) (x : Extended A) (y : Extended A),
        (x <=> y) = Comparison.Less
        -> (composition.rank x ps <= composition.rank y ps)%n0.
Proof.
  intros A E R O ps x y h.
  match ps with | Nil | Cons p (ps' by IH) end by List.induction.
  - unfold composition.rank in |- *.
    ipso (Closure.Reflexive.Same (refl 0%n0)).
  - leibniz
      -> (rank_recurrence x p ps'),
      -> (rank_recurrence y p ps')
      in |- *.
    match (p <=> x) with | Less | Equal | Greater end |- c.
    + let proof py
        : (p <=> y) = Comparison.Less
        := Ordered.Law.comparison.strict.transitivity p x y c h.
      leibniz py in |- *.
      ipso (increment_order _ _ IH).
    + match (p <=> y) with | Less | Equal | Greater end.
      * ipso (Closure.Reflexive.Step (increment_lift _ _ IH)).
      * ipso IH.
      * ipso IH.
    + match (p <=> y) with | Less | Equal | Greater end.
      * ipso (Closure.Reflexive.Step (increment_lift _ _ IH)).
      * ipso IH.
      * ipso IH.
Qed.

(* Interval.Allen.Law.composition.rank_strictness *)
#[local]
Lemma rank_strictness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (ps : \List[Extended A]) (x : Extended A) (y : Extended A),
        (x <=> y) = Comparison.Less -> List.Proposition.BelongsTo x ps
        -> (composition.rank x ps < composition.rank y ps)%n0.
Proof.
  intros A E R O ps x y h.
  match ps with | Nil | Cons p (ps' by IH) end by List.induction.
  - quod est absurdum.
  - intro m.
    leibniz
      -> (rank_recurrence x p ps'),
      -> (rank_recurrence y p ps')
      in |- *.
    leibniz (List.Law.membership.case.recurrence x p ps') in m.
    match m with | e | m' end.
    + leibniz (symm e) in |- *.
      leibniz
        -> (coincidence x x (refl x)),
        -> h
        in |- *.
      ipso (increment_lift _ _ (rank_monotonicity ps' x y h)).
    + let proof l := IH m'.
      let proof s := Nat0.Law.incrementation.order.extensivity (composition.rank y ps').
      match (p <=> x) with | Less | Equal | Greater end |- c.
      * let proof py
          : (p <=> y) = Comparison.Less
          := Ordered.Law.comparison.strict.transitivity p x y c h.
        leibniz py in |- *.
        ipso (increment_strict _ _ l).
      * match (p <=> y) with | Less | Equal | Greater end.
        -- ipso (Nat0.Law.order.strict.transitivity l s).
        -- ipso l.
        -- ipso l.
      * match (p <=> y) with | Less | Equal | Greater end.
        -- ipso (Nat0.Law.order.strict.transitivity l s).
        -- ipso l.
        -- ipso l.
Qed.

(* Interval.Allen.Law.composition.rank_preservation *)
#[local]
Lemma rank_preservation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (ps : \List[Extended A]) (x : Extended A) (y : Extended A),
        List.Proposition.BelongsTo x ps -> List.Proposition.BelongsTo y ps
        -> ((composition.rank x ps) <=> (composition.rank y ps))
          = (x <=> y).
Proof.
  intros A E R O ps x y mx my.
  match (x <=> y) with | Less | Equal | Greater end |- c.
  - let proof s
      := Ordered.Law.comparison.strict.specification
        (composition.rank x ps) (composition.rank y ps).
    ipso (modus aequans s, (rank_strictness ps x y c mx)).
  - leibniz (identification x y c) in |- *.
    ipso (Ordered.Law.comparison.reflexivity (composition.rank y ps)).
  - let proof s
      := Ordered.Law.comparison.strict.transposition.specification
        (composition.rank x ps) (composition.rank y ps).
    ipso (modus aequans s, (rank_strictness ps y x (inversion x y c) my)).
Qed.

(* Interval.Allen.Law.composition.ranks_widening *)
#[local]
Lemma ranks_widening
  : \forall {B : \Universe} (q : B) (l : \List[B]) (n : \Nat0),
      List.Proposition.BelongsTo n (composition.ranks l) -> List.Proposition.BelongsTo n (composition.ranks (q :: l)).
Proof.
  intros B q l.
  match l with | Nil | Cons q' (l' by IH) end by List.induction.
  - intros n h.
    unfold composition.ranks in h.
    match h with | e | f end.
    + ipso (e \disj _).
    + ex f quodlibet.
  - intros n h.
    leibniz (ranks_recurrence q' l') in h.
    leibniz (ranks_recurrence q (q' :: l')) in |- *.
    let proof h'
      : n = 0%n0
        \Disjunction List.Proposition.BelongsTo n ((\fun (m : \Nat0) . (\increment m)) \map (composition.ranks l'))
      := h.
    match h' with | e | g end.
    + ipso (e \disj _).
    + let proof s
        := List.Law.mapping.membership.specification
          (\fun (m : \Nat0) . (\increment m)) n (composition.ranks l').
      modus aequans s, g |- w.
      match w with | m  d end.
      match d with | dm e end.
      leibniz e in |- *.
      let proof k := IH m dm.
      leibniz (ranks_recurrence q l') in k.
      leibniz (symm (ranks_recurrence q' l')) in k.
      let proof facto
        := List.Law.mapping.preservation.membership
          (\fun (m : \Nat0) . (\increment m)) m (composition.ranks (q' :: l')) k.
      ipso (_ \disj facto).
Qed.

(* Interval.Allen.Law.composition.rank_boundedness *)
#[local]
Lemma rank_boundedness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (ps : \List[Extended A]) (x : Extended A),
      List.Proposition.BelongsTo (composition.rank x ps) (composition.ranks ps).
Proof.
  intros A E R O ps x.
  match ps with | Nil | Cons p (ps' by IH) end by List.induction.
  - ipso ((refl 0%n0) \disj _).
  - leibniz (rank_recurrence x p ps') in |- *.
    match (p <=> x) with | Less | Equal | Greater end.
    + leibniz (ranks_recurrence p ps') in |- *.
      let proof facto
        := List.Law.mapping.preservation.membership
          (\fun (m : \Nat0) . (\increment m)) _ (composition.ranks ps') IH.
      ipso (_ \disj facto).
    + ipso (ranks_widening p ps' _ IH).
    + ipso (ranks_widening p ps' _ IH).
Qed.

(* Interval.Allen.Law.composition.transfer *)
#[local]
Lemma transfer
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} {B : \Universe}
      {E2 : Comparable B} {R2 : B -> B -> \Prop} {O2 : Ordered R2}
      (i : Interval A) (j : Interval A) (i' : Interval B) (j' : Interval B),
      ((Interval.finish i') <=> (Interval.start j'))
        = ((Interval.finish i) <=> (Interval.start j))
      -> ((Interval.finish j') <=> (Interval.start i'))
        = ((Interval.finish j) <=> (Interval.start i))
      -> ((Interval.start i') <=> (Interval.start j'))
        = ((Interval.start i) <=> (Interval.start j))
      -> ((Interval.finish i') <=> (Interval.finish j'))
        = ((Interval.finish i) <=> (Interval.finish j))
      -> relate i' j' = relate i j.
Proof.
  intros A E R O B E2 R2 O2 i j i' j' h1 h2 h3 h4.
  unfold relate in |- *.
  leibniz
    -> h1,
    -> h2,
    -> h3,
    -> h4
    in |- *.
  quod idem est.
Qed.

(* Interval.Allen.Law.composition.ranking_relation *)
#[local]
Lemma ranking_relation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (ps : \List[Extended A]) (i : Interval A) (j : Interval A),
        List.Proposition.BelongsTo (Interval.start i) ps -> List.Proposition.BelongsTo (Interval.finish i) ps
        -> List.Proposition.BelongsTo (Interval.start j) ps -> List.Proposition.BelongsTo (Interval.finish j) ps
        -> relate (composition.ranking ps i) (composition.ranking ps j) = relate i j.
Proof.
  intros A E R O ps i j si fi sj fj.
  let proof facto
    := transfer i j (composition.ranking ps i) (composition.ranking ps j)
      (rank_preservation ps _ _ fi sj)
      (rank_preservation ps _ _ fj si)
      (rank_preservation ps _ _ si sj)
      (rank_preservation ps _ _ fi fj).
  ipso facto.
Qed.

(* Interval.Allen.Law.composition.spans_membership *)
#[local]
Lemma spans_membership
  : \forall (l : \List[\Nat0]) (m : \Nat0) (n : \Nat0),
      List.Proposition.BelongsTo m l -> List.Proposition.BelongsTo n l -> (m <=> n) = Comparison.Less
      -> List.Proposition.BelongsTo (composition.span m n) (composition.spans l).
Proof.
  intros l m n hm hn c.
  let proof below
    : (m \precedes n) = true
    := modus aequans (Ordered.reflection m n),
        (modus aequans (Ordered.Law.comparison.strict.specification m n), c).
  let proof f
    : List.Proposition.BelongsTo n (List.filter (\fun (k : \Nat0) . (m \precedes k)) l)
    := List.Law.filtering.backward.specification (hn \conj below).
  let proof g
    : List.Proposition.BelongsTo (composition.span m n) ((composition.span m)
              \map (List.filter (\fun (k : \Nat0) . (m \precedes k)) l))
    := List.Law.mapping.preservation.membership (composition.span m) n _ f.
  let proof s
    := List.Law.binding.membership l
      (\fun (q : \Nat0) .
        (composition.span q) \map (List.filter (\fun (k : \Nat0) . (q \precedes k)) l))
      (composition.span m n).
  unfold composition.spans in |- *.
  ipso (modus aequans s, (Exists.introduction m (hm \conj g))).
Qed.

(* Interval.Allen.Law.composition.ranking_membership *)
#[local]
Lemma ranking_membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (ps : \List[Extended A]) (i : Interval A),
        Proposition.Proper i -> List.Proposition.BelongsTo (Interval.start i) ps -> List.Proposition.BelongsTo (Interval.finish i) ps
        -> List.Proposition.BelongsTo (composition.ranking ps i) (composition.spans (composition.ranks ps)).
Proof.
  intros A E R O ps i p si fi.
  unfold Proposition.Proper in p.
  let proof c := rank_preservation ps _ _ si fi.
  leibniz p in c.
  let proof facto
    := spans_membership (composition.ranks ps)
      (composition.rank (Interval.start i) ps)
      (composition.rank (Interval.finish i) ps)
      (rank_boundedness ps (Interval.start i))
      (rank_boundedness ps (Interval.finish i))
      c.
  ipso facto.
Qed.

(* Interval.Allen.Law.composition.every_specification *)
#[local]
Lemma every_specification
  : \forall {B : \Universe} (p : B -> \Bool) (l : \List[B]) (x : B),
      List.test.all p l = true -> List.Proposition.BelongsTo x l -> p x = true.
Proof.
  intros B p l x h m.
  let proof a := modus aequans (List.Law.quantification.all.reflection p l), h.
  ipso (List.Law.quantification.all.forward.specification a x m).
Qed.

(* The ranks of the ends of any three intervals pass [test.composition.sound]. *)
(* Interval.Allen.Law.composition.checking *)
#[local]
Lemma checking
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (i : Interval A) (j : Interval A) (k : Interval A),
      test.composition.sound (composition.ranks (composition.ends i j k)) = true.
Proof.
  intros A E R O i j k.
  quod idem est.
Qed.

(* Between three proper intervals, the relation of [i] to [k] is one that [compose] gives for
 * the relation of [i] to [j] and the relation of [j] to [k].
 *)
(* Interval.Allen.Law.composition.soundness *)
Theorem soundness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (i : Interval A) (j : Interval A) (k : Interval A),
        Proposition.Proper i -> Proposition.Proper j -> Proposition.Proper k
        -> Menge.Ordered.Proposition.BelongsTo (relate i k) (compose (relate i j) (relate j k)).
Proof.
  intros A E R O i j k pi pj pk.
  let proof si
    : List.Proposition.BelongsTo (Interval.start i) (composition.ends i j k)
    := (refl (Interval.start i)) \disj _.
  let proof fi
    : List.Proposition.BelongsTo (Interval.finish i) (composition.ends i j k)
    := _ \disj ((refl (Interval.finish i)) \disj _).
  let proof sj
    : List.Proposition.BelongsTo (Interval.start j) (composition.ends i j k)
    := _ \disj (_ \disj ((refl (Interval.start j)) \disj _)).
  let proof fj
    : List.Proposition.BelongsTo (Interval.finish j) (composition.ends i j k)
    := _ \disj (_ \disj (_ \disj ((refl (Interval.finish j)) \disj _))).
  let proof sk
    : List.Proposition.BelongsTo (Interval.start k) (composition.ends i j k)
    := _ \disj (_ \disj (_ \disj (_ \disj ((refl (Interval.start k)) \disj _)))).
  let proof fk
    : List.Proposition.BelongsTo (Interval.finish k) (composition.ends i j k)
    := _ \disj
      (_ \disj (_ \disj (_ \disj (_ \disj ((refl (Interval.finish k)) \disj _))))).
  let ps := composition.ends i j k.
  let i' := composition.ranking ps i.
  let j' := composition.ranking ps j.
  let k' := composition.ranking ps k.
  let proof rij
    : relate i' j' = relate i j
    := ranking_relation ps i j si fi sj fj.
  let proof rjk
    : relate j' k' = relate j k
    := ranking_relation ps j k sj fj sk fk.
  let proof rik
    : relate i' k' = relate i k
    := ranking_relation ps i k si fi sk fk.
  let proof h1
    := every_specification _ _ _ (checking i j k) (ranking_membership ps i pi si fi).
  let proof h2
    := every_specification _ _ _ h1 (ranking_membership ps j pj sj fj).
  let proof h3
    : Menge.Ordered.belongs_to (relate i' k') (compose (relate i' j') (relate j' k')) = true
    := every_specification _ _ _ h2 (ranking_membership ps k pk sk fk).
  euclid Menge.Ordered.belongs_to (relate i k) (compose (relate i j) (relate j k))
    = Menge.Ordered.belongs_to (relate i' k') (compose (relate i' j') (relate j' k'))
        per rij, rjk, rik
    = true per h3.
Qed.

(* Interval.Allen.Law.composition.any_specification *)
#[local]
Lemma any_specification
  : \forall {B : \Universe} (p : B -> \Bool) (l : \List[B]),
      List.test.any p l = true -> \forsome (x : B), List.Proposition.BelongsTo x l \Conjunction p x = true.
Proof.
  intros B p l h.
  let proof a := modus aequans (List.Law.quantification.any.reflection p l), h.
  ipso (List.Law.quantification.any.forward.specification a).
Qed.

(* Interval.Allen.Law.composition.spans_inversion *)
#[local]
Lemma spans_inversion
  : \forall (l : \List[\Nat0]) (i : Interval \Nat0),
      List.Proposition.BelongsTo i (composition.spans l)
      -> \forsome (m : \Nat0) (n : \Nat0),
          List.Proposition.BelongsTo m l \Conjunction List.Proposition.BelongsTo n l \Conjunction (m <=> n) = Comparison.Less
          \Conjunction i = composition.span m n.
Proof.
  intros l i h.
  unfold composition.spans in h.
  let proof s
    := List.Law.binding.membership l
      (\fun (q : \Nat0) .
        (composition.span q) \map (List.filter (\fun (k : \Nat0) . (q \precedes k)) l))
      i.
  modus aequans s, h |- w.
  match w with | m  d end.
  match d with | dm g end.
  let proof t
    := List.Law.mapping.membership.specification (composition.span m) i
      (List.filter (\fun (k : \Nat0) . (m \precedes k)) l).
  modus aequans t, g |- v.
  match v with | n  f end.
  match f with | fn e end.
  match (List.Law.filtering.forward.specification fn) with | dn below end.
  let proof c
    : (m <=> n) = Comparison.Less
    := modus aequans (Ordered.Law.comparison.strict.specification m n),
        (modus aequans (Ordered.reflection m n), below).
  exists m, n.
  conj dm, (dn \conj (c \conj e)).
Qed.

(* The relations of every two intervals of [Nat0] are passed on to the intervals of [A] at the
 * points [f] gives, where [f] keeps the order of six places.
 *)
(* Interval.Allen.Law.composition.lifting_relation *)
#[local]
Lemma lifting_relation
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (f : \Nat0 -> Extended A),
      (\forall (m : \Nat0) (n : \Nat0),
        List.Proposition.BelongsTo m composition.places -> List.Proposition.BelongsTo n composition.places
        -> ((f m) <=> (f n)) = (m <=> n))
      -> \forall (a : \Nat0) (b : \Nat0) (c : \Nat0) (d : \Nat0),
          List.Proposition.BelongsTo a composition.places -> List.Proposition.BelongsTo b composition.places
          -> List.Proposition.BelongsTo c composition.places -> List.Proposition.BelongsTo d composition.places
          -> relate (composition.lift f a b) (composition.lift f c d)
            = relate (composition.span a b) (composition.span c d).
Proof.
  intros A E R O f e a b c d ha hb hc hd.
  let proof facto
    := transfer (composition.span a b) (composition.span c d)
      (composition.lift f a b) (composition.lift f c d)
      (e b c hb hc) (e d a hd ha) (e a c ha hc) (e b d hb hd).
  ipso facto.
Qed.

(* Interval.Allen.Law.composition.completing *)
#[local]
Lemma completing : \forall (r : Allen) (s : Allen), test.composition.complete r s = true.
Proof.
  intros r s.
  match r with
  | before | meets | overlaps | starts | during | finishes | equals
  | finished_by | contains | started_by | overlapped_by | met_by | after
  end;
    match s with
    | before | meets | overlaps | starts | during | finishes | equals
    | finished_by | contains | started_by | overlapped_by | met_by | after
    end;
    quod idem est.
Qed.

(* Interval.Allen.Law.composition.lifting_properness *)
#[local]
Lemma lifting_properness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (f : \Nat0 -> Extended A),
      (\forall (m : \Nat0) (n : \Nat0),
        List.Proposition.BelongsTo m composition.places -> List.Proposition.BelongsTo n composition.places
        -> ((f m) <=> (f n)) = (m <=> n))
      -> \forall (m : \Nat0) (n : \Nat0),
          List.Proposition.BelongsTo m composition.places -> List.Proposition.BelongsTo n composition.places
          -> (m <=> n) = Comparison.Less -> Proposition.Proper (composition.lift f m n).
Proof.
  intros A E R O f e m n hm hn c.
  ipso (trans (e m n hm hn), c).
Qed.

(* For every relation [t] in [compose r s], three intervals at the points [f] gives, each of
 * them [P], stand in relations [r], [s] and [t], where [f] keeps the order of six places and
 * every interval from a place to a later one is [P].
 *)
(* Interval.Allen.Law.composition.realization *)
#[local]
Lemma realization
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (f : \Nat0 -> Extended A)
      (P : Interval A -> \Prop),
      (\forall (m : \Nat0) (n : \Nat0),
        List.Proposition.BelongsTo m composition.places -> List.Proposition.BelongsTo n composition.places
        -> ((f m) <=> (f n)) = (m <=> n))
      -> (\forall (m : \Nat0) (n : \Nat0),
          List.Proposition.BelongsTo m composition.places -> List.Proposition.BelongsTo n composition.places
          -> (m <=> n) = Comparison.Less -> P (composition.lift f m n))
      -> \forall (r : Allen) (s : Allen) (t : Allen),
          Menge.Ordered.Proposition.BelongsTo t (compose r s)
          -> \forsome (i : Interval A) (j : Interval A) (k : Interval A),
              P i
                \Conjunction P j
                \Conjunction P k
                \Conjunction relate i j = r
                \Conjunction relate j k = s
                \Conjunction relate i k = t.
Proof.
  intros A E R O f P e p r s t h.
  let proof l := modus aequans (Menge.Ordered.Law.conversion.membership t (compose r s)), h.
  let proof w := every_specification _ _ _ (completing r s) l.
  match (any_specification _ _ w) with | i' wi end.
  match wi with | si wj end.
  match (any_specification _ _ wj) with | j' wj' end.
  match wj' with | sj wk end.
  match (modus aequans (Bool.Law.and.truth.specification _ _), wk) with | qr wk' end.
  match (any_specification _ _ wk') with | k' wk'' end.
  match wk'' with | sk q end.
  match (modus aequans (Bool.Law.and.truth.specification _ _), q) with | qs qt end.
  let proof rr := modus aequans (Setoid.Decidable.reflection _ _), qr.
  let proof rs := modus aequans (Setoid.Decidable.reflection _ _), qs.
  let proof rt := modus aequans (Setoid.Decidable.reflection _ _), qt.
  match (spans_inversion _ _ si) with | a  xa end.
  match xa with | b  xb end.
  match xb with | ha xc end.
  match xc with | hb xd end.
  match xd with | ab ei end.
  match (spans_inversion _ _ sj) with | c  xc' end.
  match xc' with | d  xd' end.
  match xd' with | hc xe end.
  match xe with | hd xf end.
  match xf with | cd ej end.
  match (spans_inversion _ _ sk) with | g  xg end.
  match xg with | g' xh end.
  match xh with | hg xi end.
  match xi with | hg' xj end.
  match xj with | gg ek end.
  leibniz
    -> ei,
    -> ej
    in rr.
  leibniz
    -> ej,
    -> ek
    in rs.
  leibniz
    -> ei,
    -> ek
    in rt.
  exists (composition.lift f a b), (composition.lift f c d),
    (composition.lift f g g').
  conj
    (p a b ha hb ab),
    ((p c d hc hd cd) \conj
      ((p g g' hg hg' gg) \conj
        ((trans (lifting_relation f e a b c d ha hb hc hd), rr) \conj
          ((trans (lifting_relation f e c d g g' hc hd hg hg'), rs) \conj
            (trans (lifting_relation f e a b g g' ha hb hg hg'), rt))))).
Qed.

(* Interval.Allen.Law.composition.places_cases *)
#[local]
Lemma places_cases
  : \forall (P : \Nat0 -> \Prop),
      P 0%n0 -> P 1%n0 -> P 2%n0 -> P 3%n0 -> P 4%n0 -> P 5%n0
      -> \forall (n : \Nat0), List.Proposition.BelongsTo n composition.places -> P n.
Proof.
  intros P p0 p1 p2 p3 p4 p5 n h.
  let proof a
    : List.Proposition.All P composition.places
    := p0 \conj (p1 \conj (p2 \conj (p3 \conj (p4 \conj (p5 \conj \verum))))).
  ipso (List.Law.quantification.all.forward.specification a n h).
Qed.

(* Interval.Allen.Law.composition.places_pairs *)
#[local]
Lemma places_pairs
  : \forall (P : \Nat0 -> \Nat0 -> \Prop),
      P 0%n0 0%n0 -> P 0%n0 1%n0 -> P 0%n0 2%n0 -> P 0%n0 3%n0 -> P 0%n0 4%n0 -> P 0%n0 5%n0
      -> P 1%n0 0%n0 -> P 1%n0 1%n0 -> P 1%n0 2%n0 -> P 1%n0 3%n0 -> P 1%n0 4%n0 -> P 1%n0 5%n0
      -> P 2%n0 0%n0 -> P 2%n0 1%n0 -> P 2%n0 2%n0 -> P 2%n0 3%n0 -> P 2%n0 4%n0 -> P 2%n0 5%n0
      -> P 3%n0 0%n0 -> P 3%n0 1%n0 -> P 3%n0 2%n0 -> P 3%n0 3%n0 -> P 3%n0 4%n0 -> P 3%n0 5%n0
      -> P 4%n0 0%n0 -> P 4%n0 1%n0 -> P 4%n0 2%n0 -> P 4%n0 3%n0 -> P 4%n0 4%n0 -> P 4%n0 5%n0
      -> P 5%n0 0%n0 -> P 5%n0 1%n0 -> P 5%n0 2%n0 -> P 5%n0 3%n0 -> P 5%n0 4%n0 -> P 5%n0 5%n0
      -> \forall (m : \Nat0) (n : \Nat0),
          List.Proposition.BelongsTo m composition.places -> List.Proposition.BelongsTo n composition.places -> P m n.
Proof.
  intros P p00 p01 p02 p03 p04 p05 p10 p11 p12 p13 p14 p15 p20 p21 p22 p23 p24 p25
    p30 p31 p32 p33 p34 p35 p40 p41 p42 p43 p44 p45 p50 p51 p52 p53 p54 p55 m n hm hn.
  let proof facto
    := places_cases (\fun (k : \Nat0) . P k n)
      (places_cases (P 0%n0) p00 p01 p02 p03 p04 p05 n hn)
      (places_cases (P 1%n0) p10 p11 p12 p13 p14 p15 n hn)
      (places_cases (P 2%n0) p20 p21 p22 p23 p24 p25 n hn)
      (places_cases (P 3%n0) p30 p31 p32 p33 p34 p35 n hn)
      (places_cases (P 4%n0) p40 p41 p42 p43 p44 p45 n hn)
      (places_cases (P 5%n0) p50 p51 p52 p53 p54 p55 n hn)
      m hm.
  ipso facto.
Qed.

(* [position] keeps the order of six places when its six points stand in a row. *)
(* Interval.Allen.Law.composition.placement *)
#[local]
Lemma placement
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (q0 : Extended A) (q1 : Extended A) (q2 : Extended A) (q3 : Extended A)
        (q4 : Extended A) (q5 : Extended A),
        (q0 <=> q1) = Comparison.Less -> (q1 <=> q2) = Comparison.Less
        -> (q2 <=> q3) = Comparison.Less -> (q3 <=> q4) = Comparison.Less
        -> (q4 <=> q5) = Comparison.Less
        -> \forall (m : \Nat0) (n : \Nat0),
            List.Proposition.BelongsTo m composition.places -> List.Proposition.BelongsTo n composition.places
            -> ((composition.position q0 q1 q2 q3 q4 q5 m) <=>
                (composition.position q0 q1 q2 q3 q4 q5 n))
              = (m <=> n).
Proof.
  intros A E R O q0 q1 q2 q3 q4 q5 l01 l12 l23 l34 l45.
  let proof l02 := Ordered.Law.comparison.strict.transitivity q0 q1 q2 l01 l12.
  let proof l03 := Ordered.Law.comparison.strict.transitivity q0 q2 q3 l02 l23.
  let proof l04 := Ordered.Law.comparison.strict.transitivity q0 q3 q4 l03 l34.
  let proof l05 := Ordered.Law.comparison.strict.transitivity q0 q4 q5 l04 l45.
  let proof l13 := Ordered.Law.comparison.strict.transitivity q1 q2 q3 l12 l23.
  let proof l14 := Ordered.Law.comparison.strict.transitivity q1 q3 q4 l13 l34.
  let proof l15 := Ordered.Law.comparison.strict.transitivity q1 q4 q5 l14 l45.
  let proof l24 := Ordered.Law.comparison.strict.transitivity q2 q3 q4 l23 l34.
  let proof l25 := Ordered.Law.comparison.strict.transitivity q2 q4 q5 l24 l45.
  let proof l35 := Ordered.Law.comparison.strict.transitivity q3 q4 q5 l34 l45.
  let proof g10 := reversal q0 q1 l01.
  let proof g20 := reversal q0 q2 l02.
  let proof g30 := reversal q0 q3 l03.
  let proof g40 := reversal q0 q4 l04.
  let proof g50 := reversal q0 q5 l05.
  let proof g21 := reversal q1 q2 l12.
  let proof g31 := reversal q1 q3 l13.
  let proof g41 := reversal q1 q4 l14.
  let proof g51 := reversal q1 q5 l15.
  let proof g32 := reversal q2 q3 l23.
  let proof g42 := reversal q2 q4 l24.
  let proof g52 := reversal q2 q5 l25.
  let proof g43 := reversal q3 q4 l34.
  let proof g53 := reversal q3 q5 l35.
  let proof g54 := reversal q4 q5 l45.
  let proof e00 := coincidence q0 q0 (refl q0).
  let proof e11 := coincidence q1 q1 (refl q1).
  let proof e22 := coincidence q2 q2 (refl q2).
  let proof e33 := coincidence q3 q3 (refl q3).
  let proof e44 := coincidence q4 q4 (refl q4).
  let proof e55 := coincidence q5 q5 (refl q5).
  let proof pairs
    := places_pairs
      (\fun (m : \Nat0) (n : \Nat0) .
        ((composition.position q0 q1 q2 q3 q4 q5 m) <=>
          (composition.position q0 q1 q2 q3 q4 q5 n))
        = (m <=> n)).
  let proof facto
    := pairs
      e00 l01 l02 l03 l04 l05
      g10 e11 l12 l13 l14 l15
      g20 g21 e22 l23 l24 l25
      g30 g31 g32 e33 l34 l35
      g40 g41 g42 g43 e44 l45
      g50 g51 g52 g53 g54 e55.
  ipso facto.
Qed.

(* Where six points stand in a row, every relation [t] in [compose r s] is the relation of [i]
 * to [k] for some proper intervals [i], [j] and [k] with [i] in relation [r] to [j] and [j] in
 * relation [s] to [k].
 *)
(* Interval.Allen.Law.composition.completeness *)
Theorem completeness
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (q0 : Extended A) (q1 : Extended A) (q2 : Extended A) (q3 : Extended A)
        (q4 : Extended A) (q5 : Extended A),
        (q0 <=> q1) = Comparison.Less -> (q1 <=> q2) = Comparison.Less
        -> (q2 <=> q3) = Comparison.Less -> (q3 <=> q4) = Comparison.Less
        -> (q4 <=> q5) = Comparison.Less
        -> \forall (r : Allen) (s : Allen) (t : Allen),
            Menge.Ordered.Proposition.BelongsTo t (compose r s)
            -> \forsome (i : Interval A) (j : Interval A) (k : Interval A),
                Proposition.Proper i \Conjunction Proposition.Proper j \Conjunction Proposition.Proper k
                \Conjunction relate i j = r \Conjunction relate j k = s \Conjunction relate i k = t.
Proof.
  intros A E R O q0 q1 q2 q3 q4 q5 l01 l12 l23 l34 l45.
  let f := composition.position q0 q1 q2 q3 q4 q5.
  let proof e := placement q0 q1 q2 q3 q4 q5 l01 l12 l23 l34 l45.
  ipso (realization f Proposition.Proper e (lifting_properness f e)).
Qed.

Module completeness. (* Interval.Allen.Law.composition.completeness *)

(* [completeness] with bounded intervals, where six values of [A] stand in a row. *)
(* Interval.Allen.Law.composition.completeness.bounded *)
Theorem bounded
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a0 : A) (a1 : A) (a2 : A) (a3 : A) (a4 : A) (a5 : A),
        R a0 a1 -> R a1 a2 -> R a2 a3 -> R a3 a4 -> R a4 a5
        -> \forall (r : Allen) (s : Allen) (t : Allen),
            Menge.Ordered.Proposition.BelongsTo t (compose r s)
            -> \forsome (i : Interval A) (j : Interval A) (k : Interval A),
                (Proposition.Proper i \Conjunction Interval.Proposition.Bounded i)
                  \Conjunction (Proposition.Proper j \Conjunction Interval.Proposition.Bounded j)
                \Conjunction (Proposition.Proper k \Conjunction Interval.Proposition.Bounded k)
                \Conjunction relate i j = r \Conjunction relate j k = s \Conjunction relate i k = t.
Proof.
  intros A E R O a0 a1 a2 a3 a4 a5 l01 l12 l23 l34 l45.
  let f := composition.position (Finite a0) (Finite a1) (Finite a2) (Finite a3)
    (Finite a4) (Finite a5).
  let proof e
    := placement (Finite a0) (Finite a1) (Finite a2) (Finite a3) (Finite a4) (Finite a5)
      (modus aequans (Ordered.Law.comparison.strict.specification (Finite a0) (Finite a1)), l01)
      (modus aequans (Ordered.Law.comparison.strict.specification (Finite a1) (Finite a2)), l12)
      (modus aequans (Ordered.Law.comparison.strict.specification (Finite a2) (Finite a3)), l23)
      (modus aequans (Ordered.Law.comparison.strict.specification (Finite a3) (Finite a4)), l34)
      (modus aequans (Ordered.Law.comparison.strict.specification (Finite a4) (Finite a5)), l45).
  lemma finite
    : \forall (m : \Nat0), List.Proposition.BelongsTo m composition.places -> \forsome (x : A), f m = Finite x.
  {
    let proof facto
      := places_cases (\fun (m : \Nat0) . \forsome (x : A), f m = Finite x)
        (Exists.introduction a0 (refl (Finite a0)))
        (Exists.introduction a1 (refl (Finite a1)))
        (Exists.introduction a2 (refl (Finite a2)))
        (Exists.introduction a3 (refl (Finite a3)))
        (Exists.introduction a4 (refl (Finite a4)))
        (Exists.introduction a5 (refl (Finite a5))).
    ipso facto.
  }
  lemma boundedness
    : \forall (m : \Nat0) (n : \Nat0),
        List.Proposition.BelongsTo m composition.places -> List.Proposition.BelongsTo n composition.places
        -> (m <=> n) = Comparison.Less
        -> Proposition.Proper (composition.lift f m n)
          \Conjunction Interval.Proposition.Bounded (composition.lift f m n).
  {
    intros m n hm hn c.
    match (finite m hm) with | x ex end.
    match (finite n hn) with | y ey end.
    conj
      (lifting_properness f e m n hm hn c),
      (Exists.introduction x (Exists.introduction y (ex \conj ey))).
  }
  let proof facto
    := realization f
      (\fun (i : Interval A) . Proposition.Proper i \Conjunction Interval.Proposition.Bounded i) e boundedness.
  ipso facto.
Qed.

(* [completeness] with [\ninf] and [\pinf] among the ends, where four values of [A] stand in a
 * row.
 *)
(* Interval.Allen.Law.composition.completeness.unbounded *)
Theorem unbounded
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (a0 : A) (a1 : A) (a2 : A) (a3 : A),
        R a0 a1 -> R a1 a2 -> R a2 a3
        -> \forall (r : Allen) (s : Allen) (t : Allen),
            Menge.Ordered.Proposition.BelongsTo t (compose r s)
            -> \forsome (i : Interval A) (j : Interval A) (k : Interval A),
                Proposition.Proper i \Conjunction Proposition.Proper j \Conjunction Proposition.Proper k
                \Conjunction relate i j = r \Conjunction relate j k = s \Conjunction relate i k = t.
Proof.
  intros A E R O a0 a1 a2 a3 l01 l12 l23.
  let proof facto
    := composition.completeness \ninf (Finite a0) (Finite a1) (Finite a2) (Finite a3) \pinf
      (refl Comparison.Less)
      (modus aequans (Ordered.Law.comparison.strict.specification (Finite a0) (Finite a1)), l01)
      (modus aequans (Ordered.Law.comparison.strict.specification (Finite a1) (Finite a2)), l12)
      (modus aequans (Ordered.Law.comparison.strict.specification (Finite a2) (Finite a3)), l23)
      (refl Comparison.Less).
  ipso facto.
Qed.

End completeness. (* Interval.Allen.Law.composition.completeness *)

End composition. (* Interval.Allen.Law.composition *)

End Law2. (* Interval.Allen.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Interval.Allen.Law *)

End Allen. (* Interval.Allen *)

#[export]
Abbreviation Allen := Allen.T.

End Interval. (* Interval *)

#[export]
Existing Instance Interval.Allen.Interval_Allen_comparable.
#[export]
Existing Instance Interval.Allen.Interval_Allen_hash.
#[export]
Existing Instance Interval.Allen.Interval_Allen_ordered.
