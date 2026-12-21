(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

(* The twelve months of the year. *)
Module Month. (* Month *)

(* The constructors in the order of the year. *)
(* Month.T *)
Inductive T : \Universe :=
  | January   : T
  | February  : T
  | March     : T
  | April     : T
  | May       : T
  | June      : T
  | July      : T
  | August    : T
  | September : T
  | October   : T
  | November  : T
  | December  : T.

#[export]
Abbreviation Month := T.

(* A month's place is written in decimal. *)
#[local]
Open Scope principia_nat_fast_decimal_scope.

Module year's. (* Month.year's *)

(* Month.year's.months *)
(* [\Nat.Fast] *)
Definition months : \Nat.Fast := 12.

End year's. (* Month.year's *)

Module represent. (* Month.represent *)

Module nat. (* Month.represent.nat *)

(* The month's place in the year, [January] being 1. *)
(* Month.represent.nat.fast *)
(* [Month -> \Nat.Fast] *)
Definition fast := \fun (m : Month) .
  match m with
  | January   =>  1
  | February  =>  2
  | March     =>  3
  | April     =>  4
  | May       =>  5
  | June      =>  6
  | July      =>  7
  | August    =>  8
  | September =>  9
  | October   => 10
  | November  => 11
  | December  => 12
  end.

End nat. (* Month.represent.nat *)

Module nat0. (* Month.represent.nat0 *)

(* The month's place in the year counted from 0, [January] being 0. *)
(* Month.represent.nat0.fast *)
(* [Month -> \Nat0.Fast] *)
Definition fast := \fun (m : Month) .
  match m with
  | January   =>  0%nat0_fast_decimal
  | February  =>  1%nat0_fast_decimal
  | March     =>  2%nat0_fast_decimal
  | April     =>  3%nat0_fast_decimal
  | May       =>  4%nat0_fast_decimal
  | June      =>  5%nat0_fast_decimal
  | July      =>  6%nat0_fast_decimal
  | August    =>  7%nat0_fast_decimal
  | September =>  8%nat0_fast_decimal
  | October   =>  9%nat0_fast_decimal
  | November  => 10%nat0_fast_decimal
  | December  => 11%nat0_fast_decimal
  end.

End nat0. (* Month.represent.nat0 *)

End represent. (* Month.represent *)

Module interpret. (* Month.interpret *)

Module nat. (* Month.interpret.nat *)

(* The month at a place in the year, [None] past 12. *)
(* Month.interpret.nat.fast *)
(* [\Nat.Fast -> Option Month] *)
Definition fast := \fun (n : \Nat.Fast) .
  match n with
  |  1 => Some January
  |  2 => Some February
  |  3 => Some March
  |  4 => Some April
  |  5 => Some May
  |  6 => Some June
  |  7 => Some July
  |  8 => Some August
  |  9 => Some September
  | 10 => Some October
  | 11 => Some November
  | 12 => Some December
  | _  => None
  end.

End nat. (* Month.interpret.nat *)

Module nat0. (* Month.interpret.nat0 *)

(* The month at a place in the year counted from 0, [None] past 11. *)
(* Month.interpret.nat0.fast *)
(* [\Nat0.Fast -> Option Month] *)
Definition fast := \fun (k : \Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero        => Some January
  | Nat0.Fast.Positive  1 => Some February
  | Nat0.Fast.Positive  2 => Some March
  | Nat0.Fast.Positive  3 => Some April
  | Nat0.Fast.Positive  4 => Some May
  | Nat0.Fast.Positive  5 => Some June
  | Nat0.Fast.Positive  6 => Some July
  | Nat0.Fast.Positive  7 => Some August
  | Nat0.Fast.Positive  8 => Some September
  | Nat0.Fast.Positive  9 => Some October
  | Nat0.Fast.Positive 10 => Some November
  | Nat0.Fast.Positive 11 => Some December
  | Nat0.Fast.Positive  _ => None
  end.

End nat0. (* Month.interpret.nat0 *)

End interpret. (* Month.interpret *)

(* The month after, [January] after [December]. *)
(* Month.next *)
(* [Month -> Month] *)
Definition next := \fun (m : Month) .
  match m with
  | January   => February
  | February  => March
  | March     => April
  | April     => May
  | May       => June
  | June      => July
  | July      => August
  | August    => September
  | September => October
  | October   => November
  | November  => December
  | December  => January
  end.

(* The month before, [December] before [January]. *)
(* Month.prev *)
(* [Month -> Month] *)
Definition prev := \fun (m : Month) .
  match m with
  | January   => December
  | February  => January
  | March     => February
  | April     => March
  | May       => April
  | June      => May
  | July      => June
  | August    => July
  | September => August
  | October   => September
  | November  => October
  | December  => November
  end.

(* Month.equal_to *)
(* [Month -> Month -> \Bool] *)
Definition equal_to := \fun (m1 : Month) (m2 : Month) .
  ((represent.nat.fast m1) == (represent.nat.fast m2)).

Module hash. (* Month.hash *)

(* [m] read into a hasher as its place in the year, by
 * [Nat.Fast.hash.absorb].
 *)
(* Month.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Month -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (Nat.Fast.hash.absorb \compose represent.nat.fast : Month -> S -> S).

End hash. (* Month.hash *)

(* The order of the year, read off the months' places. *)
(* Month.precedes *)
(* [Month -> Month -> \Bool] *)
Definition precedes := \fun (m1 : Month) (m2 : Month) .
  ((represent.nat.fast m1) \precedes (represent.nat.fast m2)).


Module Proposition. (* Month.Proposition *)

(* Month.Proposition.Precedes *)
(* [Month -> Month -> \Prop] *)
Definition Precedes := \fun (m1 : Month) (m2 : Month) .
  (represent.nat.fast m1 < represent.nat.fast m2)%nat_fast.

End Proposition. (* Month.Proposition *)

Module Law. (* Month.Law *)

Module interpretation. (* Month.Law.interpretation *)

Module nat. (* Month.Law.interpretation.nat *)

Module fast. (* Month.Law.interpretation.nat.fast *)

(* Month.Law.interpretation.nat.fast.retraction *)
Theorem retraction : \forall (m : Month), interpret.nat.fast (represent.nat.fast m) = Some m.
Proof.
  intro m.
  match m with
  | January | February | March | April | May | June
  | July | August | September | October | November | December
  end; quod idem est.
Qed.

(* Every [n] that [interpret.nat.fast] does not map to a month is refused within
 * four bits, so the case analysis on [n] ends there.
 *)
(* Month.Law.interpretation.nat.fast.specification *)
Theorem specification
  : \forall (n : \Nat.Fast) (m : Month),
        interpret.nat.fast n = Some m \Biconditional represent.nat.fast m = n.
Proof.
  intros n m.
  divide et impera.
  - intro e.
    match n with | Unity | AppendZero n1 | AppendOne n1 end.
    + simpl e.
      leibniz (symm (Option.Law.some.injectivity e)) in |- *.
      quod idem est.
    + match n1 with | Unity | AppendZero n2 | AppendOne n2 end.
      * simpl e.
        leibniz (symm (Option.Law.some.injectivity e)) in |- *.
        quod idem est.
      * match n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl e.
          leibniz (symm (Option.Law.some.injectivity e)) in |- *.
          quod idem est.
        --
          match n3 with | Unity | AppendZero n4 | AppendOne n4 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++ ex e quodlibet.
          ++ ex e quodlibet.
        --
          match n3 with | Unity | AppendZero n4 | AppendOne n4 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++ ex e quodlibet.
          ++ ex e quodlibet.
      * match n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl e.
          leibniz (symm (Option.Law.some.injectivity e)) in |- *.
          quod idem est.
        --
          match n3 with | Unity | AppendZero n4 | AppendOne n4 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++ ex e quodlibet.
          ++ ex e quodlibet.
        -- ex e quodlibet.
    + match n1 with | Unity | AppendZero n2 | AppendOne n2 end.
      * simpl e.
        leibniz (symm (Option.Law.some.injectivity e)) in |- *.
        quod idem est.
      * match n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl e.
          leibniz (symm (Option.Law.some.injectivity e)) in |- *.
          quod idem est.
        --
          match n3 with | Unity | AppendZero n4 | AppendOne n4 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++ ex e quodlibet.
          ++ ex e quodlibet.
        -- ex e quodlibet.
      * match n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl e.
          leibniz (symm (Option.Law.some.injectivity e)) in |- *.
          quod idem est.
        --
          match n3 with | Unity | AppendZero n4 | AppendOne n4 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++ ex e quodlibet.
          ++ ex e quodlibet.
        -- ex e quodlibet.
  - intro e.
    leibniz (symm e) in |- *.
    ipso (interpretation.nat.fast.retraction m).
Qed.

End fast. (* Month.Law.interpretation.nat.fast *)

End nat. (* Month.Law.interpretation.nat *)

Module nat0. (* Month.Law.interpretation.nat0 *)

Module fast. (* Month.Law.interpretation.nat0.fast *)

(* Month.Law.interpretation.nat0.fast.retraction *)
Theorem retraction : \forall (m : Month),
  interpret.nat0.fast (represent.nat0.fast m) = Some m.
Proof.
  intro m.
  match m with
  | January | February | March | April | May | June
  | July | August | September | October | November | December
  end; quod idem est.
Qed.

(* Every [k] that [interpret.nat0.fast] does not map to a month is refused within
 * four bits, so the case analysis on [k] ends there.
 *)
(* Month.Law.interpretation.nat0.fast.specification *)
Theorem specification
  : \forall (k : \Nat0.Fast) (m : Month),
        interpret.nat0.fast k = Some m \Biconditional represent.nat0.fast m = k.
Proof.
  intros k m.
  divide et impera.
  - intro e.
    match k with | | p end.
    + simpl e.
      leibniz (symm (Option.Law.some.injectivity e)) in |- *.
      quod idem est.
    + match p with | Unity | AppendZero p1 | AppendOne p1 end.
      * simpl e.
        leibniz (symm (Option.Law.some.injectivity e)) in |- *.
        quod idem est.
      * match p1 with | Unity | AppendZero p2 | AppendOne p2 end.
        --
          simpl e.
          leibniz (symm (Option.Law.some.injectivity e)) in |- *.
          quod idem est.
        --
          match p2 with | Unity | AppendZero p3 | AppendOne p3 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++
            match p3 with | Unity | AppendZero p4 | AppendOne p4 end.
            **
              simpl e.
              leibniz (symm (Option.Law.some.injectivity e)) in |- *.
              quod idem est.
            ** ex e quodlibet.
            ** ex e quodlibet.
          ++ ex e quodlibet.
        --
          match p2 with | Unity | AppendZero p3 | AppendOne p3 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++
            match p3 with | Unity | AppendZero p4 | AppendOne p4 end.
            **
              simpl e.
              leibniz (symm (Option.Law.some.injectivity e)) in |- *.
              quod idem est.
            ** ex e quodlibet.
            ** ex e quodlibet.
          ++ ex e quodlibet.
      * match p1 with | Unity | AppendZero p2 | AppendOne p2 end.
        --
          simpl e.
          leibniz (symm (Option.Law.some.injectivity e)) in |- *.
          quod idem est.
        --
          match p2 with | Unity | AppendZero p3 | AppendOne p3 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++
            match p3 with | Unity | AppendZero p4 | AppendOne p4 end.
            **
              simpl e.
              leibniz (symm (Option.Law.some.injectivity e)) in |- *.
              quod idem est.
            ** ex e quodlibet.
            ** ex e quodlibet.
          ++ ex e quodlibet.
        --
          match p2 with | Unity | AppendZero p3 | AppendOne p3 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++
            match p3 with | Unity | AppendZero p4 | AppendOne p4 end.
            **
              simpl e.
              leibniz (symm (Option.Law.some.injectivity e)) in |- *.
              quod idem est.
            ** ex e quodlibet.
            ** ex e quodlibet.
          ++ ex e quodlibet.
  - intro e.
    leibniz (symm e) in |- *.
    ipso (interpretation.nat0.fast.retraction m).
Qed.

End fast. (* Month.Law.interpretation.nat0.fast *)

End nat0. (* Month.Law.interpretation.nat0 *)

End interpretation. (* Month.Law.interpretation *)

Module representation. (* Month.Law.representation *)

Module nat. (* Month.Law.representation.nat *)

Module fast. (* Month.Law.representation.nat.fast *)

(* Month.Law.representation.nat.fast.injectivity *)
Theorem injectivity
  : \forall {m1 : Month} {m2 : Month},
        represent.nat.fast m1 = represent.nat.fast m2 -> m1 = m2.
Proof.
  intros m1 m2 e.
  congru interpret.nat.fast, e |- f.
  leibniz
    -> (interpretation.nat.fast.retraction m1),
    -> (interpretation.nat.fast.retraction m2)
    in f.
  ipso (Option.Law.some.injectivity f).
Qed.

End fast. (* Month.Law.representation.nat.fast *)

End nat. (* Month.Law.representation.nat *)

Module nat0. (* Month.Law.representation.nat0 *)

Module fast. (* Month.Law.representation.nat0.fast *)

(* Month.Law.representation.nat0.fast.injectivity *)
Theorem injectivity
  : \forall {m1 : Month} {m2 : Month},
        represent.nat0.fast m1 = represent.nat0.fast m2 -> m1 = m2.
Proof.
  intros m1 m2 e.
  congru interpret.nat0.fast, e |- f.
  leibniz
    -> (interpretation.nat0.fast.retraction m1),
    -> (interpretation.nat0.fast.retraction m2)
    in f.
  ipso (Option.Law.some.injectivity f).
Qed.

End fast. (* Month.Law.representation.nat0.fast *)

End nat0. (* Month.Law.representation.nat0 *)

End representation. (* Month.Law.representation *)

Module succession. (* Month.Law.succession *)

Module forward. (* Month.Law.succession.forward *)

(* Month.Law.succession.forward.inverse *)
Theorem inverse : \forall (m : Month), prev (next m) = m.
Proof.
  intro m.
  match m with
  | January | February | March | April | May | June
  | July | August | September | October | November | December
  end; quod idem est.
Qed.

End forward. (* Month.Law.succession.forward *)

Module backward. (* Month.Law.succession.backward *)

(* Month.Law.succession.backward.inverse *)
Theorem inverse : \forall (m : Month), next (prev m) = m.
Proof.
  intro m.
  match m with
  | January | February | March | April | May | June
  | July | August | September | October | November | December
  end; quod idem est.
Qed.

End backward. (* Month.Law.succession.backward *)

End succession. (* Month.Law.succession *)

Module equality. (* Month.Law.equality *)

(* Month.Law.equality.reflection *)
Theorem reflection : \forall (m1 : Month) (m2 : Month),
  equal_to m1 m2 = true \Biconditional m1 = m2.
Proof.
  intros m1 m2.
  unfold equal_to in |- *.
  let proof r :=
    Setoid.Decidable.reflection (represent.nat.fast m1) (represent.nat.fast m2).
  divide et impera.
  - intro c.
    ipso (representation.nat.fast.injectivity (modus aequans r, c)).
  - intro e.
    ipso (modus aequans r, (congru represent.nat.fast, e)).
Qed.

End equality. (* Month.Law.equality *)

Module order. (* Month.Law.order *)

Module strict. (* Month.Law.order.strict *)

(* Month.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {m1 : Month} {m2 : Month} {m3 : Month},
      Proposition.Precedes m1 m2 -> Proposition.Precedes m2 m3 -> Proposition.Precedes m1 m3.
Proof.
  intros m1 m2 m3 h1 h2.
  unfold Proposition.Precedes in h1, h2 |- *.
  ipso (Nat.Fast.Law.order.strict.transitivity h1 h2).
Qed.


(* Month.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (m : Month), \neg (Proposition.Precedes m m).
Proof.
  intro m.
  unfold Proposition.Precedes in |- *.
  ipso (Nat.Fast.Law.order.strict.irreflexivity (represent.nat.fast m)).
Qed.

(* Month.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (m1 : Month) (m2 : Month),
        Proposition.Precedes m1 m2 \Disjunction m1 = m2 \Disjunction Proposition.Precedes m2 m1.
Proof.
  intros m1 m2.
  let proof t
    := Nat.Fast.Law.order.strict.trichotomy (represent.nat.fast m1) (represent.nat.fast m2).
  match t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj less, _.
  - match rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((representation.nat.fast.injectivity equal) \disj _)).
    + ipso (_ \disj (_ \disj greater)).
Qed.

(* Month.Law.order.strict.reflection *)
Theorem reflection : \forall (m1 : Month) (m2 : Month),
  precedes m1 m2 = true \Biconditional Proposition.Precedes m1 m2.
Proof.
  intros m1 m2.
  unfold precedes, Proposition.Precedes in |- *.
  ipso (Ordered.reflection (represent.nat.fast m1) (represent.nat.fast m2)).
Qed.

End strict. (* Month.Law.order.strict *)

End order. (* Month.Law.order *)

End Law. (* Month.Law *)

#[export]
Instance Month_comparable
  : Comparable Month :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := Month.Law.equality.reflection |}.

#[export]
Instance Month_hash
  : Hash Month :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Month_ordered
  : Ordered Proposition.Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := Month.Law.order.strict.reflection
   ; Ordered.irreflexivity := Month.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @Month.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Month.Law.order.strict.trichotomy |}.

End Month. (* Month *)

#[export]
Abbreviation Month := Month.T.

#[export]
Existing Instance Month.Month_comparable.
#[export]
Existing Instance Month.Month_hash.
#[export]
Existing Instance Month.Month_ordered.

#[export]
Instance Month_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Month.Proposition.Precedes) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.
