(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

(* A time of day, counted in nanoseconds from midnight; every day has the
 * same length, so there is no leap second.
 *)
Module Time. (* Time *)

#[local]
Open Scope principia_nat0_fast_scope.
#[local]
Open Scope principia_nat_fast_decimal_scope.

(* The constructor asserts [test.valid], which reads the length of a day, so
 * the lengths of the units and the test come first. No length is zero, so
 * each is a [Nat.Fast] and can divide.
 *)

Module second's. (* Time.second's *)

(* Time.second's.nanoseconds *)
(* [\Nat.Fast] *)
Definition nanoseconds : \Nat.Fast := 1000000000.

End second's. (* Time.second's *)

Module minute's. (* Time.minute's *)

(* Time.minute's.seconds *)
(* [\Nat.Fast] *)
Definition seconds : \Nat.Fast := 60.

(* Time.minute's.nanoseconds *)
(* [\Nat.Fast] *)
Definition nanoseconds : \Nat.Fast := (second's.nanoseconds \mul minute's.seconds).

End minute's. (* Time.minute's *)

Module hour's. (* Time.hour's *)

(* Time.hour's.minutes *)
(* [\Nat.Fast] *)
Definition minutes : \Nat.Fast := 60.

(* Time.hour's.nanoseconds *)
(* [\Nat.Fast] *)
Definition nanoseconds : \Nat.Fast := (minute's.nanoseconds \mul hour's.minutes).

End hour's. (* Time.hour's *)

Module day's. (* Time.day's *)

(* Time.day's.hours *)
(* [\Nat.Fast] *)
Definition hours : \Nat.Fast := 24.

(* Time.day's.nanoseconds *)
(* [\Nat.Fast] *)
Definition nanoseconds : \Nat.Fast := (hour's.nanoseconds \mul day's.hours).

End day's. (* Time.day's *)

Module test. (* Time.test *)

(* [n] nanoseconds from midnight are still in the day. *)
(* Time.test.valid *)
(* [\Nat0.Fast -> \Bool] *)
Definition valid := \fun (n : \Nat0.Fast) . (n \precedes (day's.nanoseconds \into \Nat0.Fast)).

End test. (* Time.test *)

(* The nanoseconds from midnight, with the proof that they are fewer than a
 * day has, so no other value can be built.
 *)
(* Time.T *)
Inductive T : \Universe :=
  | introduction
    : \forall (n : \Nat0.Fast), Assert (test.valid n) -> T.

#[export]
Abbreviation Time := T.

Module represent. (* Time.represent *)

(* The nanoseconds from midnight to the time, midnight itself being 0. *)
(* Time.represent.nanoseconds *)
(* [Time -> \Nat0.Fast] *)
Definition nanoseconds := \fun (x : Time) .
  match x with
  | Time.introduction n _ => n
  end.

End represent. (* Time.represent *)

Module interpret. (* Time.interpret *)

(* The time [n] nanoseconds after midnight, [None] when [n] is a day or
 * more.
 *)
(* Time.interpret.nanoseconds *)
(* [\Nat0.Fast -> Option Time] *)
Definition nanoseconds := \fun (n : \Nat0.Fast) .
  Assert.guard (test.valid n) (Time.introduction n).

End interpret. (* Time.interpret *)

(* Time.hour *)
(* [Time -> \Nat0.Fast] *)
Definition hour := \fun (x : Time) . (represent.nanoseconds x \div hour's.nanoseconds).

(* The minute of the hour. *)
(* Time.minute *)
(* [Time -> \Nat0.Fast] *)
Definition minute := \fun (x : Time) .
  ((represent.nanoseconds x \modulo hour's.nanoseconds) \div minute's.nanoseconds).

(* The second of the minute. *)
(* Time.second *)
(* [Time -> \Nat0.Fast] *)
Definition second := \fun (x : Time) .
  ((represent.nanoseconds x \modulo minute's.nanoseconds) \div second's.nanoseconds).

(* The nanosecond of the second. *)
(* Time.nanosecond *)
(* [Time -> \Nat0.Fast] *)
Definition nanosecond := \fun (x : Time) .
  (represent.nanoseconds x \modulo second's.nanoseconds).

(* The time [h] hours, [m] minutes, [s] seconds and [ns] nanoseconds after
 * midnight, [None] when a part is not less than what its unit holds.
 *)
(* Time.make *)
(* [\Nat0.Fast -> \Nat0.Fast -> \Nat0.Fast -> \Nat0.Fast -> Option Time] *)
Definition make := \fun (h : \Nat0.Fast) (m : \Nat0.Fast) (s : \Nat0.Fast) (ns : \Nat0.Fast) .
  let n :=
    (h \mul (hour's.nanoseconds \into \Nat0.Fast))
      \add (m \mul (minute's.nanoseconds \into \Nat0.Fast))
      \add (s \mul (second's.nanoseconds \into \Nat0.Fast)) \add ns in
  match
    ((h \precedes (day's.hours \into \Nat0.Fast))
      \and (m \precedes (hour's.minutes \into \Nat0.Fast))
      \and (s \precedes (minute's.seconds \into \Nat0.Fast))
      \and (ns \precedes (second's.nanoseconds \into \Nat0.Fast)))
  with
  | true  => interpret.nanoseconds n
  | false => None
  end.

(* Time.midnight *)
(* [Time] *)
Definition midnight : Time := Time.introduction 0%nat0_fast \verum.

(* Time.equal_to *)
(* [Time -> Time -> \Bool] *)
Definition equal_to := \fun (x1 : Time) (x2 : Time) .
  ((represent.nanoseconds x1) == (represent.nanoseconds x2)).

Module hash. (* Time.hash *)

(* [x] read into a hasher as its nanoseconds since midnight, by
 * [Nat0.Fast.hash.absorb].
 *)
(* Time.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Time -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (Nat0.Fast.hash.absorb \compose represent.nanoseconds : Time -> S -> S).

End hash. (* Time.hash *)

(* The order of time within the day. *)
(* Time.precedes *)
(* [Time -> Time -> \Bool] *)
Definition precedes := \fun (x1 : Time) (x2 : Time) .
  ((represent.nanoseconds x1) \precedes (represent.nanoseconds x2)).


Module Proposition. (* Time.Proposition *)

(* [x1] comes before [x2] in the day. *)
(* Time.Proposition.Precedes *)
(* [Time -> Time -> \Prop] *)
Definition Precedes := \fun (x1 : Time) (x2 : Time) .
  represent.nanoseconds x1 < represent.nanoseconds x2.

(* Time.Proposition.PrecedesOrEqualTo *)
(* [Time -> Time -> \Prop] *)
Definition PrecedesOrEqualTo := Closure.Reflexive Proposition.Precedes.

End Proposition. (* Time.Proposition *)

#[global]
Notation "x1 < x2" := (Proposition.Precedes x1 x2) (only parsing)
  : principia_time_scope.

#[global]
Notation "x1 <= x2" := (Proposition.PrecedesOrEqualTo x1 x2) (only parsing)
  : principia_time_scope.

#[global]
Notation "x1 > x2" := (Proposition.Precedes x2 x1) (only parsing)
  : principia_time_scope.
#[global]
Notation "x1 >= x2" := (Proposition.PrecedesOrEqualTo x2 x1) (only parsing)
  : principia_time_scope.

#[global]
Notation "'(<)'" := Proposition.Precedes (only parsing)
  : principia_time_scope.
#[global]
Notation "'(<=)'" := Proposition.PrecedesOrEqualTo (only parsing)
  : principia_time_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.Precedes) (only parsing)
  : principia_time_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.PrecedesOrEqualTo) (only parsing)
  : principia_time_scope.

Module Law. (* Time.Law *)

(* Two proofs of one validity are equal, so a time is its nanoseconds from
 * midnight.
 *)
(* Time.Law.extensionality *)
Theorem extensionality
  : \forall (x1 : Time) (x2 : Time),
      represent.nanoseconds x1 = represent.nanoseconds x2 -> x1 = x2.
Proof.
  intros x1 x2.
  match x1 with | introduction n1 a1 end.
  match x2 with | introduction n2 a2 end.
  unfold represent.nanoseconds in |- *.
  intro e.
  extro a2.
  match e with | end.
  intro a2.
  leibniz (Assert.Law.uniqueness _ a1 a2) in |- *.
  quod idem est.
Qed.

(* The laws of [Nat0]'s division that the laws of the parts read, stated for
 * [Nat0.Fast].
 *)

(* Time.Law.division_reconstruction *)
#[local]
Lemma division_reconstruction
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast),
      ((n \div d) \mul (d \into \Nat0.Fast)) \add (n \modulo d) = n.
Proof.
  intros n d.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.division.dividend.reconstruction _ _).
Qed.

(* Time.Law.division_remainder_boundedness *)
#[local]
Lemma division_remainder_boundedness
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast), n \modulo d < (d \into \Nat0.Fast).
Proof.
  intros n d.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.division.remainder.boundedness _ _).
Qed.

(* Time.Law.division_uniqueness *)
#[local]
Lemma division_uniqueness
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast) (q : \Nat0.Fast) (r : \Nat0.Fast),
      (q \mul (d \into \Nat0.Fast)) \add r = n -> r < (d \into \Nat0.Fast)
        -> (n \div d = q) \Conjunction (n \modulo d = r).
Proof.
  intros n d q r e h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in e, h.
  match (Nat0.Law.division.uniqueness _ _ _ _ (e \conj h)) with | quotient remainder end.
  divide et impera.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso quotient.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso remainder.
Qed.

(* Time.Law.division_nesting *)
#[local]
Lemma division_nesting
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast) (k : \Nat.Fast),
      (n \modulo (d \mul k)) \modulo d = n \modulo d.
Proof.
  intros n d k.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
  ipso (Nat0.Law.modulo.nesting _ _ _).
Qed.

(* A number below [d \mul k] has a quotient by [d] below [k]: otherwise [k \mul d]
 * would fit in it.
 *)
(* Time.Law.division_quotient_boundedness *)
#[local]
Lemma division_quotient_boundedness
  : \forall (n : \Nat0.Fast) (d : \Nat.Fast) (k : \Nat.Fast),
      n < ((d \mul k) \into \Nat0.Fast) -> n \div d < (k \into \Nat0.Fast).
Proof.
  intros n d k h.
  match (Ordered.trichotomy (n \div d) (k \into \Nat0.Fast)) with | smaller | rest end.
  - ipso smaller.
  - lemma above : (k \into \Nat0.Fast) <= n \div d.
    {
      match rest with | same | greater end.
      - leibniz same in |- *.
        ipso (Closure.Reflexive.Law.reflexivity _).
      - ipso (Closure.Reflexive.Step greater).
    }
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation (d \mul k)) in h.
    leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation k) in above.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in above, h.
    let proof fits := modus aequans (Nat0.Law.division.characterization _ _ _), above.
    leibniz
      <- (Nat0.Law.conversion.from.nat.computation (k \into \Nat)),
      <- (Nat0.Law.conversion.from.nat.computation (d \into \Nat))
      in fits.
    leibniz
      (Nat0.Law.multiplication.commutativity
        (k \into \Nat \into \Nat0) (d \into \Nat \into \Nat0))
      in fits.
    let proof loop := Closure.Reflexive.Law.left.absorption fits h.
    ex (Nat0.Law.order.strict.irreflexivity _ loop) quodlibet.
Qed.

(* A quotient below [k] and a remainder below [d] give a number below
 * [d \mul k].
 *)
(* Time.Law.division_position *)
#[local]
Lemma division_position
  : \forall (q : \Nat0.Fast) (r : \Nat0.Fast) (d : \Nat.Fast) (k : \Nat.Fast),
      q < (k \into \Nat0.Fast) -> r < (d \into \Nat0.Fast)
        -> (q \mul (d \into \Nat0.Fast)) \add r < ((d \mul k) \into \Nat0.Fast).
Proof.
  intros q r d k hq hr.
  leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation k) in hq.
  leibniz (Nat0.Fast.Law.conversion.from.nat.fast.computation d) in hr.
  leibniz
    -> (Nat0.Fast.Law.conversion.from.nat.fast.computation d),
    -> (Nat0.Fast.Law.conversion.from.nat.fast.computation (d \mul k))
    in |- *.
  mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in hq, hr |- *.
  leibniz (symm (Nat0.Law.conversion.from.nat.computation (d \into \Nat))) in |- *.
  leibniz
    (Nat0.Law.multiplication.commutativity
      (q \into \Nat0) (d \into \Nat \into \Nat0))
    in |- *.
  ipso (Nat0.Law.order.positional.boundedness _ _ _ _ hq hr).
Qed.

Module representation. (* Time.Law.representation *)

Module nanoseconds. (* Time.Law.representation.nanoseconds *)

(* Time.Law.representation.nanoseconds.boundedness *)
Theorem boundedness
  : \forall (x : Time), represent.nanoseconds x < (day's.nanoseconds \into \Nat0.Fast).
Proof.
  intro x.
  match x with | introduction n a end.
  unfold represent.nanoseconds in |- *.
  unfold test.valid in a.
  let proof facto
    := modus aequans (Ordered.reflection n (day's.nanoseconds \into \Nat0.Fast)),
    (modus aequans (Assert.Law.specification _), a).
  ipso facto.
Qed.

(* Time.Law.representation.nanoseconds.decomposition *)
Theorem decomposition
  : \forall (x : Time),
      represent.nanoseconds x
      = (hour x \mul (hour's.nanoseconds \into \Nat0.Fast))
        \add (minute x \mul (minute's.nanoseconds \into \Nat0.Fast))
        \add (second x \mul (second's.nanoseconds \into \Nat0.Fast)) \add nanosecond x.
Proof.
  intro x.
  let n := represent.nanoseconds x in |- *.
  lemma hours : (hour x \mul (hour's.nanoseconds \into \Nat0.Fast))
    \add (n \modulo hour's.nanoseconds)
    = n.
  {
    ipso (division_reconstruction n hour's.nanoseconds).
  }
  lemma minutes
    : (minute x \mul (minute's.nanoseconds \into \Nat0.Fast)) \add (n \modulo minute's.nanoseconds)
      = n \modulo hour's.nanoseconds.
  {
    lemma nested
      : (n \modulo hour's.nanoseconds) \modulo minute's.nanoseconds
          = n \modulo minute's.nanoseconds.
    {
      ipso (division_nesting n minute's.nanoseconds hour's.minutes).
    }
    let proof r := division_reconstruction (n \modulo hour's.nanoseconds) minute's.nanoseconds.
    leibniz nested in r.
    ipso r.
  }
  lemma seconds
    : (second x \mul (second's.nanoseconds \into \Nat0.Fast)) \add nanosecond x
        = n \modulo minute's.nanoseconds.
  {
    lemma nested
      : (n \modulo minute's.nanoseconds) \modulo second's.nanoseconds
          = n \modulo second's.nanoseconds.
    {
      ipso (division_nesting n second's.nanoseconds minute's.seconds).
    }
    let proof r :=
      division_reconstruction (n \modulo minute's.nanoseconds) second's.nanoseconds.
    leibniz nested in r.
    ipso r.
  }
  symm in |- *.
  euclid (hour x \mul (hour's.nanoseconds \into \Nat0.Fast))
    \add (minute x \mul (minute's.nanoseconds \into \Nat0.Fast))
          \add (second x \mul (second's.nanoseconds \into \Nat0.Fast)) \add nanosecond x
    = (hour x \mul (hour's.nanoseconds \into \Nat0.Fast))
      \add (minute x \mul (minute's.nanoseconds \into \Nat0.Fast))
        \add ((second x \mul (second's.nanoseconds \into \Nat0.Fast)) \add nanosecond x)
        per Nat0.Fast.Law.addition.associativity
              ((hour x \mul (hour's.nanoseconds \into \Nat0.Fast))
                \add (minute x \mul (minute's.nanoseconds \into \Nat0.Fast)))
              (second x \mul (second's.nanoseconds \into \Nat0.Fast)) (nanosecond x)
    = (hour x \mul (hour's.nanoseconds \into \Nat0.Fast))
      \add (minute x \mul (minute's.nanoseconds \into \Nat0.Fast))
        \add (n \modulo minute's.nanoseconds)
        per seconds
    = (hour x \mul (hour's.nanoseconds \into \Nat0.Fast))
        \add
          ((minute x \mul (minute's.nanoseconds \into \Nat0.Fast))
            \add (n \modulo minute's.nanoseconds))
        per Nat0.Fast.Law.addition.associativity
              (hour x \mul (hour's.nanoseconds \into \Nat0.Fast))
                (minute x \mul (minute's.nanoseconds \into \Nat0.Fast))
              (n \modulo minute's.nanoseconds)
    = (hour x \mul (hour's.nanoseconds \into \Nat0.Fast)) \add (n \modulo hour's.nanoseconds)
        per minutes
    = n
        per hours.
Qed.

End nanoseconds. (* Time.Law.representation.nanoseconds *)

End representation. (* Time.Law.representation *)

Module interpretation. (* Time.Law.interpretation *)

Module nanoseconds. (* Time.Law.interpretation.nanoseconds *)

(* Time.Law.interpretation.nanoseconds.retraction *)
Theorem retraction
  : \forall (x : Time), interpret.nanoseconds (represent.nanoseconds x) = Some x.
Proof.
  intro x.
  match x with | introduction n a end.
  unfold represent.nanoseconds, interpret.nanoseconds in |- *.
  ipso (Assert.Law.guarding.evaluation (test.valid n) (Time.introduction n) a).
Qed.

(* Time.Law.interpretation.nanoseconds.specification *)
Theorem specification
  : \forall (n : \Nat0.Fast) (x : Time),
      interpret.nanoseconds n = Some x \Biconditional represent.nanoseconds x = n.
Proof.
  intros n x.
  divide et impera.
  - intro h.
    unfold interpret.nanoseconds in h.
    match (Assert.Law.guarding.inversion _ _ _ h) with | a e end.
    leibniz (symm e) in |- *.
    quod idem est.
  - intro e.
    leibniz (symm e) in |- *.
    ipso (retraction x).
Qed.

End nanoseconds. (* Time.Law.interpretation.nanoseconds *)

End interpretation. (* Time.Law.interpretation *)

Module hour. (* Time.Law.hour *)

(* Time.Law.hour.boundedness *)
Theorem boundedness : \forall (x : Time), hour x < (day's.hours \into \Nat0.Fast).
Proof.
  intro x.
  let proof facto := division_quotient_boundedness
    (represent.nanoseconds x) hour's.nanoseconds day's.hours
    (representation.nanoseconds.boundedness x).
  ipso facto.
Qed.

End hour. (* Time.Law.hour *)

Module minute. (* Time.Law.minute *)

(* Time.Law.minute.boundedness *)
Theorem boundedness : \forall (x : Time), minute x < (hour's.minutes \into \Nat0.Fast).
Proof.
  intro x.
  let proof facto := division_quotient_boundedness
    (represent.nanoseconds x \modulo hour's.nanoseconds)
    minute's.nanoseconds hour's.minutes
    (division_remainder_boundedness (represent.nanoseconds x) hour's.nanoseconds).
  ipso facto.
Qed.

End minute. (* Time.Law.minute *)

Module second. (* Time.Law.second *)

(* Time.Law.second.boundedness *)
Theorem boundedness : \forall (x : Time), second x < (minute's.seconds \into \Nat0.Fast).
Proof.
  intro x.
  let proof facto := division_quotient_boundedness
    (represent.nanoseconds x \modulo minute's.nanoseconds)
    second's.nanoseconds minute's.seconds
    (division_remainder_boundedness (represent.nanoseconds x) minute's.nanoseconds).
  ipso facto.
Qed.

End second. (* Time.Law.second *)

Module nanosecond. (* Time.Law.nanosecond *)

(* Time.Law.nanosecond.boundedness *)
Theorem boundedness
  : \forall (x : Time), nanosecond x < (second's.nanoseconds \into \Nat0.Fast).
Proof.
  intro x.
  ipso (division_remainder_boundedness (represent.nanoseconds x) second's.nanoseconds).
Qed.

End nanosecond. (* Time.Law.nanosecond *)

Module making. (* Time.Law.making *)

(* Time.Law.making.retraction *)
Theorem retraction
  : \forall (x : Time), make (hour x) (minute x) (second x) (nanosecond x) = Some x.
Proof.
  intro x.
  lemma tests
    : (((hour x) \precedes (day's.hours \into \Nat0.Fast))
        \and ((minute x) \precedes (hour's.minutes \into \Nat0.Fast))
        \and ((second x) \precedes (minute's.seconds \into \Nat0.Fast))
        \and ((nanosecond x) \precedes (second's.nanoseconds \into \Nat0.Fast)))
      = true.
  {
    leibniz
      -> (modus aequans (Ordered.reflection (hour x) (day's.hours \into \Nat0.Fast)),
        (hour.boundedness x)),
      -> (modus aequans (Ordered.reflection (minute x) (hour's.minutes \into \Nat0.Fast)),
        (minute.boundedness x)),
      -> (modus aequans (Ordered.reflection (second x) (minute's.seconds \into \Nat0.Fast)),
        (second.boundedness x)),
      -> (modus aequans
        (Ordered.reflection (nanosecond x) (second's.nanoseconds \into \Nat0.Fast)),
        (nanosecond.boundedness x))
      in |- *.
    quod idem est.
  }
  unfold make in |- *.
  leibniz tests in |- *.
  leibniz (symm (representation.nanoseconds.decomposition x)) in |- *.
  ipso (interpretation.nanoseconds.retraction x).
Qed.

(* Time.Law.making.specification *)
Theorem specification
  : \forall (h : \Nat0.Fast) (m : \Nat0.Fast) (s : \Nat0.Fast) (ns : \Nat0.Fast) (x : Time),
      make h m s ns = Some x
      \Biconditional hour x = h \Conjunction minute x = m \Conjunction second x = s
        \Conjunction nanosecond x = ns.
Proof.
  intros h m s ns x.
  divide et impera.
  - intro e.
    unfold make in e.
    extro e.
    match
      ((h \precedes (day's.hours \into \Nat0.Fast))
        \and (m \precedes (hour's.minutes \into \Nat0.Fast))
        \and (s \precedes (minute's.seconds \into \Nat0.Fast))
        \and (ns \precedes (second's.nanoseconds \into \Nat0.Fast)))
    with | | end |- tests.
    + intro e.
      match (modus aequans (Bool.Law.and.truth.specification _ _), tests) with | upper tn end.
      match (modus aequans (Bool.Law.and.truth.specification _ _), upper) with | top ts end.
      match (modus aequans (Bool.Law.and.truth.specification _ _), top) with | _ tm end.
      let proof bm
        := modus aequans (Ordered.reflection m (hour's.minutes \into \Nat0.Fast)), tm.
      let proof bs
        := modus aequans (Ordered.reflection s (minute's.seconds \into \Nat0.Fast)), ts.
      let proof bn
        := modus aequans (Ordered.reflection ns (second's.nanoseconds \into \Nat0.Fast)), tn.
      let proof c := modus aequans (interpretation.nanoseconds.specification _ x), e.
      leibniz
        -> (Nat0.Fast.Law.addition.associativity
          ((h \mul (hour's.nanoseconds \into \Nat0.Fast))
            \add (m \mul (minute's.nanoseconds \into \Nat0.Fast)))
          (s \mul (second's.nanoseconds \into \Nat0.Fast)) ns),
        -> (Nat0.Fast.Law.addition.associativity
          (h \mul (hour's.nanoseconds \into \Nat0.Fast))
            (m \mul (minute's.nanoseconds \into \Nat0.Fast))
          ((s \mul (second's.nanoseconds \into \Nat0.Fast)) \add ns))
        in c.
      lemma low
        : (s \mul (second's.nanoseconds \into \Nat0.Fast)) \add ns
          < (minute's.nanoseconds \into \Nat0.Fast).
      {
        ipso (division_position s ns second's.nanoseconds minute's.seconds bs bn).
      }
      lemma middle
        : (m \mul (minute's.nanoseconds \into \Nat0.Fast))
            \add ((s \mul (second's.nanoseconds \into \Nat0.Fast)) \add ns)
            < (hour's.nanoseconds \into \Nat0.Fast).
      {
        let proof facto := division_position
          m ((s \mul (second's.nanoseconds \into \Nat0.Fast)) \add ns) minute's.nanoseconds
            hour's.minutes
          bm low.
        ipso facto.
      }
      match (division_uniqueness _ hour's.nanoseconds _ _ (symm c) middle) with | qh rh end.
      match (division_uniqueness _ minute's.nanoseconds _ _ (symm rh) low) with | qm rm end.
      lemma inner
        : (represent.nanoseconds x \modulo hour's.nanoseconds) \modulo minute's.nanoseconds
          = represent.nanoseconds x \modulo minute's.nanoseconds.
      {
        let proof facto := division_nesting
          (represent.nanoseconds x) minute's.nanoseconds hour's.minutes.
        ipso facto.
      }
      leibniz inner in rm.
      match (division_uniqueness _ second's.nanoseconds _ _ (symm rm) bn) with | qs rs end.
      lemma innermost
        : (represent.nanoseconds x \modulo minute's.nanoseconds) \modulo second's.nanoseconds
          = represent.nanoseconds x \modulo second's.nanoseconds.
      {
        let proof facto := division_nesting
          (represent.nanoseconds x) second's.nanoseconds minute's.seconds.
        ipso facto.
      }
      leibniz innermost in rs.
      ipso (qh \conj (qm \conj (qs \conj rs))).
    + quod est absurdum.
  - intro c.
    match c with | eh rest end.
    match rest with | em parts end.
    match parts with | es ens end.
    leibniz
      <- eh,
      <- em,
      <- es,
      <- ens
      in |- *.
    ipso (retraction x).
Qed.

End making. (* Time.Law.making *)

Module equality. (* Time.Law.equality *)

(* Time.Law.equality.reflection *)
Theorem reflection : \forall (x1 : Time) (x2 : Time), equal_to x1 x2 = true \Biconditional x1 = x2.
Proof.
  intros x1 x2.
  unfold equal_to in |- *.
  let proof r :=
    Setoid.Decidable.reflection (represent.nanoseconds x1) (represent.nanoseconds x2).
  divide et impera.
  - intro c.
    ipso (extensionality x1 x2 (modus aequans r, c)).
  - intro e.
    ipso (modus aequans r, (congru represent.nanoseconds, e)).
Qed.

End equality. (* Time.Law.equality *)

Module order. (* Time.Law.order *)

Module strict. (* Time.Law.order.strict *)

(* Time.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {x1 : Time} {x2 : Time} {x3 : Time},
      (x1 < x2)%time -> (x2 < x3)%time -> (x1 < x3)%time.
Proof.
  intros x1 x2 x3 h1 h2.
  unfold Proposition.Precedes in h1, h2 |- *.
  ipso (Nat0.Fast.Law.order.strict.transitivity h1 h2).
Qed.


(* Time.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (x : Time), \neg (Proposition.Precedes x x).
Proof.
  intro x.
  unfold Proposition.Precedes in |- *.
  ipso (Nat0.Fast.Law.order.strict.irreflexivity (represent.nanoseconds x)).
Qed.

(* Time.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (x1 : Time) (x2 : Time),
      Proposition.Precedes x1 x2 \Disjunction x1 = x2 \Disjunction Proposition.Precedes x2 x1.
Proof.
  intros x1 x2.
  let proof t :=
    Nat0.Fast.Law.order.strict.trichotomy (represent.nanoseconds x1)
      (represent.nanoseconds x2).
  match t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj less, _.
  - match rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((extensionality x1 x2 equal) \disj _)).
    + ipso (_ \disj (_ \disj greater)).
Qed.

(* Time.Law.order.strict.reflection *)
Theorem reflection : \forall (x1 : Time) (x2 : Time),
  precedes x1 x2 = true \Biconditional Proposition.Precedes x1 x2.
Proof.
  intros x1 x2.
  unfold precedes, Proposition.Precedes in |- *.
  ipso (Ordered.reflection (represent.nanoseconds x1) (represent.nanoseconds x2)).
Qed.

End strict. (* Time.Law.order.strict *)

End order. (* Time.Law.order *)

End Law. (* Time.Law *)

#[export]
Instance Time_comparable
  : Comparable Time :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := Time.Law.equality.reflection |}.

#[export]
Instance Time_hash
  : Hash Time :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Time_ordered
  : Ordered Proposition.Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := Time.Law.order.strict.reflection
   ; Ordered.irreflexivity := Time.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @Time.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Time.Law.order.strict.trichotomy |}.

(* A moment as the nanoseconds from 1970-01-01 00:00 to it, negative before
 * it; every day has the same length, so there is no leap second.
 *)
Module Unix. (* Time.Unix *)

(* Time.Unix.T *)
Inductive T : \Universe :=
  | introduction
    : Bin.Signed -> T.

#[export]
Abbreviation Unix := T.

Module represent. (* Time.Unix.represent *)

(* Time.Unix.represent.nanoseconds *)
(* [Unix -> Bin.Signed] *)
Definition nanoseconds := \fun (u : Unix) .
  match u with
  | Unix.introduction n => n
  end.

End represent. (* Time.Unix.represent *)

(* The laws of [Integer]'s division that rounds down, stated for
 * [Bin.Signed].
 *)

(* The day of the moment, 1970-01-01 being day 0 and the days before it
 * negative.
 *)
(* Time.Unix.day *)
(* [Unix -> Bin.Signed] *)
Definition day := \fun (u : Unix) .
  Bin.Signed.divide.floored (represent.nanoseconds u) day's.nanoseconds.

(* The moment at time [t] of day [d]. *)
(* Time.Unix.make *)
(* [Bin.Signed -> Time -> Unix] *)
Definition make := \fun (d : Bin.Signed) (t : Time) .
  Unix.introduction
    ((d \mul (day's.nanoseconds \into Bin.Signed))
      \add (Time.represent.nanoseconds t \into Bin.Signed)).

(* Time.Unix.equal_to *)
(* [Unix -> Unix -> \Bool] *)
Definition equal_to := \fun (u1 : Unix) (u2 : Unix) .
  ((represent.nanoseconds u1) == (represent.nanoseconds u2)).

Module hash. (* Time.Unix.hash *)

(* [u] read into a hasher as its nanoseconds since the epoch, by
 * [Bin.Signed.hash.absorb].
 *)
(* Time.Unix.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Unix -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (Bin.Signed.hash.absorb \compose represent.nanoseconds : Unix -> S -> S).

End hash. (* Time.Unix.hash *)

(* Time.Unix.precedes *)
(* [Unix -> Unix -> \Bool] *)
Definition precedes := \fun (u1 : Unix) (u2 : Unix) .
  ((represent.nanoseconds u1) \precedes (represent.nanoseconds u2)).


Module Proposition. (* Time.Unix.Proposition *)

(* [u1] comes before [u2]. *)
(* Time.Unix.Proposition.Precedes *)
(* [Unix -> Unix -> \Prop] *)
Definition Precedes := \fun (u1 : Unix) (u2 : Unix) .
  (represent.nanoseconds u1 < represent.nanoseconds u2)%b.

(* Time.Unix.Proposition.PrecedesOrEqualTo *)
(* [Unix -> Unix -> \Prop] *)
Definition PrecedesOrEqualTo := Closure.Reflexive Proposition.Precedes.

End Proposition. (* Time.Unix.Proposition *)

#[global]
Notation "u1 < u2" := (Proposition.Precedes u1 u2) (only parsing)
  : principia_unix_scope.

#[global]
Notation "u1 <= u2" := (Proposition.PrecedesOrEqualTo u1 u2) (only parsing)
  : principia_unix_scope.

#[global]
Notation "u1 > u2" := (Proposition.Precedes u2 u1) (only parsing)
  : principia_unix_scope.
#[global]
Notation "u1 >= u2" := (Proposition.PrecedesOrEqualTo u2 u1) (only parsing)
  : principia_unix_scope.

#[global]
Notation "'(<)'" := Proposition.Precedes (only parsing)
  : principia_unix_scope.
#[global]
Notation "'(<=)'" := Proposition.PrecedesOrEqualTo (only parsing)
  : principia_unix_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.Precedes) (only parsing)
  : principia_unix_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.PrecedesOrEqualTo) (only parsing)
  : principia_unix_scope.

Module Law1. (* Time.Unix.Law *)

(* Time.Unix.Law.floored_reconstruction *)
#[local]
Lemma floored_reconstruction
  : \forall (n : Bin.Signed) (d : \Nat.Fast),
      ((Bin.Signed.divide.floored n d \mul (d \into Bin.Signed))
        \add (Bin.Signed.modulo.floored n d \into Bin.Signed))
        = n.
Proof.
  intros n d.
  leibniz (Bin.Signed.Law.conversion.from.nat.fast.computation d) in |- *.
  mutatis mutandis (Bin.Signed -> \Integer) in |- *.
  let proof facto
    := Integer.Law.division.floored.dividend.reconstruction
      (n \into \Integer) (d \into \Nat).
  ipso facto.
Qed.

(* Time.Unix.Law.floored_remainder_boundedness *)
#[local]
Lemma floored_remainder_boundedness
  : \forall (n : Bin.Signed) (d : \Nat.Fast),
      Bin.Signed.modulo.floored n d < (d \into \Nat0.Fast).
Proof.
  intros n d.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
  ipso (Integer.Law.division.floored.remainder.boundedness _ _).
Qed.

(* Time.Unix.Law.floored_uniqueness *)
#[local]
Lemma floored_uniqueness
  : \forall (n : Bin.Signed) (d : \Nat.Fast) (q : Bin.Signed) (r : \Nat0.Fast),
      ((q \mul (d \into Bin.Signed)) \add (r \into Bin.Signed)) = n -> r < (d \into \Nat0.Fast)
      -> Bin.Signed.divide.floored n d = q \Conjunction Bin.Signed.modulo.floored n d = r.
Proof.
  intros n d q r e h.
  leibniz (Bin.Signed.Law.conversion.from.nat.fast.computation d) in e.
  mutatis mutandis (Bin.Signed -> \Integer), (\Nat0.Fast -> \Nat0) in e, h.
  match (Integer.Law.division.floored.uniqueness _ _ _ _ e h) with | quotient remainder end.
  divide et impera.
  - mutatis mutandis (Bin.Signed -> \Integer) in |- *.
    ipso quotient.
  - mutatis mutandis (\Nat0.Fast -> \Nat0) in |- *.
    ipso remainder.
Qed.

(* The remainder of a moment by a day is a time of day; [time] gives this
 * proof to its constructor, so it stands above it.
 *)
(* Time.Unix.Law.validity *)
Theorem validity
  : \forall (n : Bin.Signed),
      Assert (test.valid (Bin.Signed.modulo.floored n day's.nanoseconds)).
Proof.
  intro n.
  unfold test.valid in |- *.
  let proof facto := modus aequans (Assert.Law.specification _),
    (modus aequans
      (Ordered.reflection
        (Bin.Signed.modulo.floored n day's.nanoseconds) (day's.nanoseconds \into \Nat0.Fast)),
      (floored_remainder_boundedness n day's.nanoseconds)).
  ipso facto.
Qed.

End Law1. (* Time.Unix.Law *)
Import Law1.

(* The time of day of the moment. *)
(* Time.Unix.time *)
(* [Unix -> Time] *)
Definition time := \fun (u : Unix) .
  Time.introduction
    (Bin.Signed.modulo.floored (represent.nanoseconds u) day's.nanoseconds)
    (validity (represent.nanoseconds u)).

Module Law2. (* Time.Unix.Law *)

(* Time.Unix.Law.extensionality *)
Theorem extensionality
  : \forall (u1 : Unix) (u2 : Unix),
      represent.nanoseconds u1 = represent.nanoseconds u2 -> u1 = u2.
Proof.
  intros u1 u2.
  match u1 with | introduction n1 end.
  match u2 with | introduction n2 end.
  unfold represent.nanoseconds in |- *.
  intro e.
  ipso (congru Unix.introduction, e).
Qed.

Module making. (* Time.Unix.Law.making *)

(* Time.Unix.Law.making.retraction *)
Theorem retraction : \forall (u : Unix), make (day u) (time u) = u.
Proof.
  intro u.
  match u with | introduction n end.
  ipso (congru Unix.introduction, (Law1.floored_reconstruction n day's.nanoseconds)).
Qed.

(* Time.Unix.Law.making.specification *)
Theorem specification
  : \forall (d : Bin.Signed) (t : Time) (u : Unix),
      make d t = u \Biconditional day u = d \Conjunction time u = t.
Proof.
  intros d t u.
  divide et impera.
  - intro e.
    leibniz (symm e) in |- *.
    match
      (Law1.floored_uniqueness
        ((d \mul (day's.nanoseconds \into Bin.Signed))
          \add (Time.represent.nanoseconds t \into Bin.Signed))
        day's.nanoseconds d (Time.represent.nanoseconds t)
        (refl _) (Time.Law.representation.nanoseconds.boundedness t))
    with | quotient remainder end.
    divide et impera.
    + ipso quotient.
    + ipso (Time.Law.extensionality (time (make d t)) t remainder).
  - intro c.
    match c with | ed et end.
    leibniz
      <- ed,
      <- et
      in |- *.
    ipso (retraction u).
Qed.

End making. (* Time.Unix.Law.making *)

Module equality. (* Time.Unix.Law.equality *)

(* Time.Unix.Law.equality.reflection *)
Theorem reflection : \forall (u1 : Unix) (u2 : Unix), equal_to u1 u2 = true \Biconditional u1 = u2.
Proof.
  intros u1 u2.
  unfold equal_to in |- *.
  let proof r :=
    Setoid.Decidable.reflection (represent.nanoseconds u1) (represent.nanoseconds u2).
  divide et impera.
  - intro c.
    ipso (extensionality u1 u2 (modus aequans r, c)).
  - intro e.
    ipso (modus aequans r, (congru represent.nanoseconds, e)).
Qed.

End equality. (* Time.Unix.Law.equality *)

Module order. (* Time.Unix.Law.order *)

Module strict. (* Time.Unix.Law.order.strict *)

(* Time.Unix.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {u1 : Unix} {u2 : Unix} {u3 : Unix},
      (u1 < u2)%unix -> (u2 < u3)%unix -> (u1 < u3)%unix.
Proof.
  intros u1 u2 u3 h1 h2.
  unfold Proposition.Precedes in h1, h2 |- *.
  ipso (Bin.Signed.Law.order.strict.transitivity h1 h2).
Qed.


(* Time.Unix.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (u : Unix), \neg (Proposition.Precedes u u).
Proof.
  intro u.
  unfold Proposition.Precedes in |- *.
  ipso (Bin.Signed.Law.order.strict.irreflexivity (represent.nanoseconds u)).
Qed.

(* Time.Unix.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (u1 : Unix) (u2 : Unix),
      Proposition.Precedes u1 u2 \Disjunction u1 = u2 \Disjunction Proposition.Precedes u2 u1.
Proof.
  intros u1 u2.
  let proof t :=
    Bin.Signed.Law.order.strict.trichotomy (represent.nanoseconds u1)
      (represent.nanoseconds u2).
  match t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj less, _.
  - match rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((extensionality u1 u2 equal) \disj _)).
    + ipso (_ \disj (_ \disj greater)).
Qed.

(* Time.Unix.Law.order.strict.reflection *)
Theorem reflection : \forall (u1 : Unix) (u2 : Unix),
  precedes u1 u2 = true \Biconditional Proposition.Precedes u1 u2.
Proof.
  intros u1 u2.
  unfold precedes, Proposition.Precedes in |- *.
  ipso (Ordered.reflection (represent.nanoseconds u1) (represent.nanoseconds u2)).
Qed.

End strict. (* Time.Unix.Law.order.strict *)

End order. (* Time.Unix.Law.order *)

End Law2. (* Time.Unix.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Time.Unix.Law *)

#[export]
Instance Time_Unix_comparable
  : Comparable Unix :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := Time.Unix.Law.equality.reflection |}.

#[export]
Instance Time_Unix_hash
  : Hash Unix :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Time_Unix_ordered
  : Ordered Proposition.Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := Time.Unix.Law.order.strict.reflection
   ; Ordered.irreflexivity := Time.Unix.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @Time.Unix.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Time.Unix.Law.order.strict.trichotomy |}.

End Unix. (* Time.Unix *)

#[export]
Abbreviation Unix := Unix.T.

End Time. (* Time *)

#[export]
Abbreviation Time := Time.T.

Export (notations) Time.
Export (notations) Time.Unix.

#[export]
Existing Instance Time.Time_comparable.
#[export]
Existing Instance Time.Time_hash.
#[export]
Existing Instance Time.Time_ordered.

#[export]
Instance Time_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Time.Proposition.Precedes) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.
#[export]
Existing Instance Time.Unix.Time_Unix_comparable.
#[export]
Existing Instance Time.Unix.Time_Unix_hash.
#[export]
Existing Instance Time.Unix.Time_Unix_ordered.

#[export]
Instance Time_Unix_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Time.Unix.Proposition.Precedes) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.
