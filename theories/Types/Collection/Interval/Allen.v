(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.Interval.
From Principia Require Import Types.Former.Extended.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Interval. (* Interval *)

(* Allen's thirteen relations between two intervals, each fixed by the order of their ends. *)
Module Allen. (* Interval.Allen *)

(* Interval.Allen.T *)
Inductive T : Type :=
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

Abbreviation Allen := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Interval.Allen.induction *)
(* [forall (P : Allen -> Prop),
 *    P before -> P meets -> P overlaps -> P starts -> P during -> P finishes -> P equals ->
 *    P finished_by -> P contains -> P started_by -> P overlapped_by -> P met_by -> P after ->
 *    forall (r : Allen), P r]
 *)
Definition induction
  : forall (P : Allen -> Prop),
      P Allen.before -> P Allen.meets -> P Allen.overlaps -> P Allen.starts -> P Allen.during ->
      P Allen.finishes -> P Allen.equals -> P Allen.finished_by -> P Allen.contains ->
      P Allen.started_by -> P Allen.overlapped_by -> P Allen.met_by -> P Allen.after ->
      forall (r : Allen), P r
  := fun (P : Allen -> Prop)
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
Definition converse := fun (r : Allen) .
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

(* An interval whose start lies strictly before its finish: the intervals that Allen's
 * relations are defined on.
 *)
(* Interval.Allen.Proper *)
(* [forall {A : Type} {compare : A -> A -> Comparison}, Interval compare -> Prop] *)
Definition Proper := fun {A : Type} {compare : A -> A -> Comparison} (i : Interval compare) .
  Extended.LessThan compare (Interval.start i) (Interval.finish i).

(* The relation [r] such that [i] stands in relation [r] to [j], read off four comparisons
 * of their ends.
 *)
(* Interval.Allen.relate *)
(* [forall {A : Type} {compare : A -> A -> Comparison},
 *    Interval compare -> Interval compare -> Allen]
 *)
Definition relate := fun {A : Type} {compare : A -> A -> Comparison}
                      (i : Interval compare) (j : Interval compare) .
  match Extended.compare compare (Interval.finish i) (Interval.start j) with
  | Comparison.Less    => Allen.before
  | Comparison.Equal   => Allen.meets
  | Comparison.Greater =>
      match Extended.compare compare (Interval.finish j) (Interval.start i) with
      | Comparison.Less    => Allen.after
      | Comparison.Equal   => Allen.met_by
      | Comparison.Greater =>
          match Extended.compare compare (Interval.start i) (Interval.start j),
                Extended.compare compare (Interval.finish i) (Interval.finish j) with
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

(* [i] stands in relation [r] to [j], by Allen's conditions on their ends. *)
(* Interval.Allen.Holds *)
(* [forall {A : Type} {compare : A -> A -> Comparison},
 *    Allen -> Interval compare -> Interval compare -> Prop]
 *)
Definition Holds := fun {A : Type} {compare : A -> A -> Comparison}
                    (r : Allen) (i : Interval compare) (j : Interval compare) .
  match r with
  | Allen.before        => Extended.LessThan compare (Interval.finish i) (Interval.start j)
  | Allen.meets         => Interval.finish i = Interval.start j
  | Allen.overlaps      =>
      Extended.LessThan compare (Interval.start i) (Interval.start j)
      /\ Extended.LessThan compare (Interval.start j) (Interval.finish i)
      /\ Extended.LessThan compare (Interval.finish i) (Interval.finish j)
  | Allen.starts        =>
      Interval.start i = Interval.start j
      /\ Extended.LessThan compare (Interval.finish i) (Interval.finish j)
  | Allen.during        =>
      Extended.LessThan compare (Interval.start j) (Interval.start i)
      /\ Extended.LessThan compare (Interval.finish i) (Interval.finish j)
  | Allen.finishes      =>
      Extended.LessThan compare (Interval.start j) (Interval.start i)
      /\ Interval.finish i = Interval.finish j
  | Allen.equals        =>
      Interval.start i = Interval.start j
      /\ Interval.finish i = Interval.finish j
  | Allen.finished_by   =>
      Extended.LessThan compare (Interval.start i) (Interval.start j)
      /\ Interval.finish i = Interval.finish j
  | Allen.contains      =>
      Extended.LessThan compare (Interval.start i) (Interval.start j)
      /\ Extended.LessThan compare (Interval.finish j) (Interval.finish i)
  | Allen.started_by    =>
      Interval.start i = Interval.start j
      /\ Extended.LessThan compare (Interval.finish j) (Interval.finish i)
  | Allen.overlapped_by =>
      Extended.LessThan compare (Interval.start j) (Interval.start i)
      /\ Extended.LessThan compare (Interval.start i) (Interval.finish j)
      /\ Extended.LessThan compare (Interval.finish j) (Interval.finish i)
  | Allen.met_by        => Interval.finish j = Interval.start i
  | Allen.after         => Extended.LessThan compare (Interval.finish j) (Interval.start i)
  end.

Module Law. (* Interval.Allen.Law *)

(* The four turns between a comparison and the order or the equality it decides,
 * shared by the two directions of [relation.specification].
 *)
(* Interval.Allen.Law.reversal *)
Local Lemma reversal
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (x : Extended A) (y : Extended A),
        Extended.compare compare x y = Comparison.Less
        -> Extended.compare compare y x = Comparison.Greater.
Proof.
  intros A compare lt C x y h.
  leibniz (Extended.Law.comparison.antisymmetry &C &y &x), &h in |- *.
  simpl Comparison.transpose in |- *.
  quod idem est.
Qed.

(* Interval.Allen.Law.inversion *)
Local Lemma inversion
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (x : Extended A) (y : Extended A),
        Extended.compare compare x y = Comparison.Greater
        -> Extended.compare compare y x = Comparison.Less.
Proof.
  intros A compare lt C x y h.
  leibniz (Extended.Law.comparison.antisymmetry &C &y &x), &h in |- *.
  simpl Comparison.transpose in |- *.
  quod idem est.
Qed.

(* Interval.Allen.Law.coincidence *)
Local Lemma coincidence
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (x : Extended A) (y : Extended A),
        x = y -> Extended.compare compare x y = Comparison.Equal.
Proof.
  intros A compare lt C x y e.
  match (Extended.Law.comparison.specification &C &x &y) with | _ s end.
  ipso (modus aequans &s, &e).
Qed.

(* Interval.Allen.Law.identification *)
Local Lemma identification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (x : Extended A) (y : Extended A),
        Extended.compare compare x y = Comparison.Equal -> x = y.
Proof.
  intros A compare lt C x y e.
  match (Extended.Law.comparison.specification &C &x &y) with | _ s end.
  ipso (modus aequans &s, &e).
Qed.

Module relation. (* Interval.Allen.Law.relation *)

(* Between two proper intervals, [Holds r] holds for the one relation [relate] reads, and
 * for no other.
 *)
(* Interval.Allen.Law.relation.specification *)
Theorem specification
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (r : Allen) (i : Interval compare) (j : Interval compare),
        Proper i -> Proper j -> (Holds r i j <-> relate i j = r).
Proof.
  intros A compare lt C r i j pi pj.
  simpl Proper, Extended.LessThan in &pi, &pj.
  simpl Holds, relate, Extended.LessThan in |- *.
  extros &pi &pj.
  let sa := Interval.start &i in |- *.
  let proof sa := &sa.
  extro &sa.
  let fa := Interval.finish &i in |- *.
  let proof fa := &fa.
  extro &fa.
  let sb := Interval.start &j in |- *.
  let proof sb := &sb.
  extro &sb.
  let fb := Interval.finish &j in |- *.
  let proof fb := &fb.
  extro &fb.
  intros fb sb fa sa pi pj.
  divide et impera.
  - intro h.
    match &r with
    | before | meets | overlaps | starts | during | finishes | equals
    | finished_by | contains | started_by | overlapped_by | met_by | after
    end.
    + leibniz &h in |- *.
      ipso (refl Allen.before).
    + leibniz (coincidence &C &fa &sb &h) in |- *.
      ipso (refl Allen.meets).
    + match &h with | h1 h23 end.
      match &h23 with | h2 h3 end.
      let proof c1 := reversal &C &sb &fa &h2.
      let proof c2 :=
        reversal &C &sa &fb (Extended.Law.comparison.transitivity &C &sa &sb &fb &h1 &pj).
      leibniz &c1, &c2, &h1, &h3 in |- *.
      ipso (refl Allen.overlaps).
    + match &h with | e h2 end.
      let proof sbfa := &pi.
      leibniz &e in &sbfa.
      let proof safb := &pj.
      leibniz <- &e in &safb.
      leibniz (reversal &C &sb &fa &sbfa), (reversal &C &sa &fb &safb) in |- *.
      leibniz (coincidence &C &sa &sb &e), &h2 in |- *.
      ipso (refl Allen.starts).
    + match &h with | h1 h2 end.
      let proof c1 :=
        reversal &C &sb &fa (Extended.Law.comparison.transitivity &C &sb &sa &fa &h1 &pi).
      let proof c2 :=
        reversal &C &sa &fb (Extended.Law.comparison.transitivity &C &sa &fa &fb &pi &h2).
      leibniz &c1, &c2, (reversal &C &sb &sa &h1), &h2 in |- *.
      ipso (refl Allen.during).
    + match &h with | h1 e end.
      let proof c1 :=
        reversal &C &sb &fa (Extended.Law.comparison.transitivity &C &sb &sa &fa &h1 &pi).
      let proof safb := &pi.
      leibniz &e in &safb.
      leibniz &c1, (reversal &C &sa &fb &safb), (reversal &C &sb &sa &h1) in |- *.
      leibniz (coincidence &C &fa &fb &e) in |- *.
      ipso (refl Allen.finishes).
    + match &h with | e1 e2 end.
      let proof sbfa := &pi.
      leibniz &e1 in &sbfa.
      let proof safb := &pj.
      leibniz <- &e1 in &safb.
      leibniz (reversal &C &sb &fa &sbfa), (reversal &C &sa &fb &safb) in |- *.
      leibniz (coincidence &C &sa &sb &e1), (coincidence &C &fa &fb &e2) in |- *.
      ipso (refl Allen.equals).
    + match &h with | h1 e end.
      let proof sbfa := &pj.
      leibniz <- &e in &sbfa.
      let proof safb := &pi.
      leibniz &e in &safb.
      leibniz (reversal &C &sb &fa &sbfa), (reversal &C &sa &fb &safb) in |- *.
      leibniz &h1, (coincidence &C &fa &fb &e) in |- *.
      ipso (refl Allen.finished_by).
    + match &h with | h1 h2 end.
      let proof c1 :=
        reversal &C &sb &fa (Extended.Law.comparison.transitivity &C &sb &fb &fa &pj &h2).
      let proof c2 :=
        reversal &C &sa &fb (Extended.Law.comparison.transitivity &C &sa &sb &fb &h1 &pj).
      leibniz &c1, &c2, &h1, (reversal &C &fb &fa &h2) in |- *.
      ipso (refl Allen.contains).
    + match &h with | e h2 end.
      let proof sbfa := &pi.
      leibniz &e in &sbfa.
      let proof safb := &pj.
      leibniz <- &e in &safb.
      leibniz (reversal &C &sb &fa &sbfa), (reversal &C &sa &fb &safb) in |- *.
      leibniz (coincidence &C &sa &sb &e), (reversal &C &fb &fa &h2) in |- *.
      ipso (refl Allen.started_by).
    + match &h with | h1 h23 end.
      match &h23 with | h2 h3 end.
      let proof c1 :=
        reversal &C &sb &fa (Extended.Law.comparison.transitivity &C &sb &sa &fa &h1 &pi).
      leibniz &c1, (reversal &C &sa &fb &h2), (reversal &C &sb &sa &h1) in |- *.
      leibniz (reversal &C &fb &fa &h3) in |- *.
      ipso (refl Allen.overlapped_by).
    + let proof sbsa := &pj.
      leibniz &h in &sbsa.
      let proof c1 :=
        reversal &C &sb &fa (Extended.Law.comparison.transitivity &C &sb &sa &fa &sbsa &pi).
      leibniz &c1, (coincidence &C &fb &sa &h) in |- *.
      ipso (refl Allen.met_by).
    + let proof sbsa := Extended.Law.comparison.transitivity &C &sb &fb &sa &pj &h.
      let proof c1 :=
        reversal &C &sb &fa (Extended.Law.comparison.transitivity &C &sb &sa &fa &sbsa &pi).
      leibniz &c1, &h in |- *.
      ipso (refl Allen.after).
  - intro e.
    leibniz <- &e in |- *.
    match (Extended.compare &compare &fa &sb) with | Less | Equal | Greater end |- c1.
    + quod idem est.
    + ipso (identification &C &fa &sb &c1).
    + match (Extended.compare &compare &fb &sa) with | Less | Equal | Greater end |- c2.
      * quod idem est.
      * ipso (identification &C &fb &sa &c2).
      * let proof sbfa := inversion &C &fa &sb &c1.
        let proof safb := inversion &C &fb &sa &c2.
        match (Extended.compare &compare &sa &sb) with | Less | Equal | Greater end |- c3;
          match (Extended.compare &compare &fa &fb) with | Less | Equal | Greater end |- c4.
        -- conj (refl Comparison.Less), (conjoin &sbfa, (refl Comparison.Less)).
        -- conj (refl Comparison.Less), (identification &C &fa &fb &c4).
        -- conj (refl Comparison.Less), (inversion &C &fa &fb &c4).
        -- conj (identification &C &sa &sb &c3), (refl Comparison.Less).
        -- conj (identification &C &sa &sb &c3), (identification &C &fa &fb &c4).
        -- conj (identification &C &sa &sb &c3), (inversion &C &fa &fb &c4).
        -- conj (inversion &C &sa &sb &c3), (refl Comparison.Less).
        -- conj (inversion &C &sa &sb &c3), (identification &C &fa &fb &c4).
        -- conj (inversion &C &sa &sb &c3), (conjoin &safb, (inversion &C &fa &fb &c4)).
Qed.

(* Interval.Allen.Law.relation.converse *)
Theorem converse
  : forall {A : Type} {compare : A -> A -> Comparison} {lt : A -> A -> Prop},
      Ordered compare lt ->
      forall (i : Interval compare) (j : Interval compare),
        Proper i -> Proper j -> relate j i = Allen.converse (relate i j).
Proof.
  intros A compare lt C i j pi pj.
  let proof h :=
    modus aequans (specification &C (relate &i &j) &i &j &pi &pj), (refl (relate &i &j)).
  lemma facto : Holds (Allen.converse (relate &i &j)) &j &i.
  {
    match (relate &i &j) with
    | before | meets | overlaps | starts | during | finishes | equals
    | finished_by | contains | started_by | overlapped_by | met_by | after
    end;
      simpl Holds in &h |- *.
    - ipso &h.
    - ipso &h.
    - ipso &h.
    - match &h with | e l end.
      conj &e, &l.
    - ipso &h.
    - match &h with | l e end.
      conj &l, &e.
    - match &h with | e1 e2 end.
      conj &e1, &e2.
    - match &h with | l e end.
      conj &l, &e.
    - ipso &h.
    - match &h with | e l end.
      conj &e, &l.
    - ipso &h.
    - ipso &h.
    - ipso &h.
  }
  ipso (modus aequans (specification &C (Allen.converse (relate &i &j)) &j &i &pj &pi), facto).
Qed.

End relation. (* Interval.Allen.Law.relation *)

End Law. (* Interval.Allen.Law *)

End Allen. (* Interval.Allen *)

Abbreviation Allen := Allen.T.

End Interval. (* Interval *)
