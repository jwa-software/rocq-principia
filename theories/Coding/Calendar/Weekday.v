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

(* The seven days of the week, numbered as ISO 8601 does. *)
Module Weekday. (* Weekday *)

(* The constructors in the order of the week, [Monday] first. *)
(* Weekday.T *)
Inductive T : \Universe :=
  | Monday    : T
  | Tuesday   : T
  | Wednesday : T
  | Thursday  : T
  | Friday    : T
  | Saturday  : T
  | Sunday    : T.

#[export]
Abbreviation Weekday := T.

(* A weekday's place is written in decimal. *)
#[local]
Open Scope principia_nat_fast_decimal_scope.

Module week's. (* Weekday.week's *)

(* Weekday.week's.days *)
(* [\Nat.Fast] *)
Definition days : \Nat.Fast := 7.

End week's. (* Weekday.week's *)

Module represent. (* Weekday.represent *)

Module nat. (* Weekday.represent.nat *)

(* The weekday's place in the week, [Monday] being 1. *)
(* Weekday.represent.nat.fast *)
(* [Weekday -> \Nat.Fast] *)
Definition fast := \fun (w : Weekday) .
  match w with
  | Monday    => 1
  | Tuesday   => 2
  | Wednesday => 3
  | Thursday  => 4
  | Friday    => 5
  | Saturday  => 6
  | Sunday    => 7
  end.

End nat. (* Weekday.represent.nat *)

Module nat0. (* Weekday.represent.nat0 *)

(* The weekday's place in the week counted from 0, [Monday] being 0. *)
(* Weekday.represent.nat0.fast *)
(* [Weekday -> \Nat0.Fast] *)
Definition fast := \fun (w : Weekday) .
  match w with
  | Monday    => 0%nat0_fast_decimal
  | Tuesday   => 1%nat0_fast_decimal
  | Wednesday => 2%nat0_fast_decimal
  | Thursday  => 3%nat0_fast_decimal
  | Friday    => 4%nat0_fast_decimal
  | Saturday  => 5%nat0_fast_decimal
  | Sunday    => 6%nat0_fast_decimal
  end.

End nat0. (* Weekday.represent.nat0 *)

End represent. (* Weekday.represent *)

Module interpret. (* Weekday.interpret *)

Module nat. (* Weekday.interpret.nat *)

(* The weekday at a place in the week, [None] past 7. *)
(* Weekday.interpret.nat.fast *)
(* [\Nat.Fast -> Option Weekday] *)
Definition fast := \fun (n : \Nat.Fast) .
  match n with
  | 1 => Some Monday
  | 2 => Some Tuesday
  | 3 => Some Wednesday
  | 4 => Some Thursday
  | 5 => Some Friday
  | 6 => Some Saturday
  | 7 => Some Sunday
  | _ => None
  end.

End nat. (* Weekday.interpret.nat *)

Module nat0. (* Weekday.interpret.nat0 *)

(* The weekday at a place in the week counted from 0, [None] past 6. *)
(* Weekday.interpret.nat0.fast *)
(* [\Nat0.Fast -> Option Weekday] *)
Definition fast := \fun (k : \Nat0.Fast) .
  match k with
  | Nat0.Fast.Zero       => Some Monday
  | Nat0.Fast.Positive 1 => Some Tuesday
  | Nat0.Fast.Positive 2 => Some Wednesday
  | Nat0.Fast.Positive 3 => Some Thursday
  | Nat0.Fast.Positive 4 => Some Friday
  | Nat0.Fast.Positive 5 => Some Saturday
  | Nat0.Fast.Positive 6 => Some Sunday
  | Nat0.Fast.Positive _ => None
  end.

End nat0. (* Weekday.interpret.nat0 *)

End interpret. (* Weekday.interpret *)

(* The weekday after, [Monday] after [Sunday]. *)
(* Weekday.next *)
(* [Weekday -> Weekday] *)
Definition next := \fun (w : Weekday) .
  match w with
  | Monday    => Tuesday
  | Tuesday   => Wednesday
  | Wednesday => Thursday
  | Thursday  => Friday
  | Friday    => Saturday
  | Saturday  => Sunday
  | Sunday    => Monday
  end.

(* The weekday before, [Sunday] before [Monday]. *)
(* Weekday.prev *)
(* [Weekday -> Weekday] *)
Definition prev := \fun (w : Weekday) .
  match w with
  | Monday    => Sunday
  | Tuesday   => Monday
  | Wednesday => Tuesday
  | Thursday  => Wednesday
  | Friday    => Thursday
  | Saturday  => Friday
  | Sunday    => Saturday
  end.

(* Weekday.equal_to *)
(* [Weekday -> Weekday -> \Bool] *)
Definition equal_to := \fun (w1 : Weekday) (w2 : Weekday) .
  ((represent.nat.fast w1) == (represent.nat.fast w2)).

Module hash. (* Weekday.hash *)

(* [w] read into a hasher as its place in the week, by
 * [Nat.Fast.hash.absorb].
 *)
(* Weekday.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Weekday -> S -> S] *)
Definition absorb := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} .
    (Nat.Fast.hash.absorb \compose represent.nat.fast : Weekday -> S -> S).

End hash. (* Weekday.hash *)

(* The order of the week, [Monday] first, read off the weekdays' places. *)
(* Weekday.precedes *)
(* [Weekday -> Weekday -> \Bool] *)
Definition precedes := \fun (w1 : Weekday) (w2 : Weekday) .
  ((represent.nat.fast w1) \precedes (represent.nat.fast w2)).


Module Proposition. (* Weekday.Proposition *)

(* Weekday.Proposition.Precedes *)
(* [Weekday -> Weekday -> \Prop] *)
Definition Precedes := \fun (w1 : Weekday) (w2 : Weekday) .
  (represent.nat.fast w1 < represent.nat.fast w2)%nat_fast.

End Proposition. (* Weekday.Proposition *)

Module Law. (* Weekday.Law *)

Module interpretation. (* Weekday.Law.interpretation *)

Module nat. (* Weekday.Law.interpretation.nat *)

Module fast. (* Weekday.Law.interpretation.nat.fast *)

(* Weekday.Law.interpretation.nat.fast.retraction *)
Theorem retraction
  : \forall (w : Weekday), interpret.nat.fast (represent.nat.fast w) = Some w.
Proof.
  intro w.
  match w with
  | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
  end; quod idem est.
Qed.

(* Every [n] that [interpret.nat.fast] does not map to a weekday is refused within
 * three bits, so the case analysis on [n] ends there.
 *)
(* Weekday.Law.interpretation.nat.fast.specification *)
Theorem specification
  : \forall (n : \Nat.Fast) (w : Weekday), interpret.nat.fast n = Some w
    \Biconditional represent.nat.fast w = n.
Proof.
  intros n w.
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
        -- ex e quodlibet.
        -- ex e quodlibet.
      * match n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl e.
          leibniz (symm (Option.Law.some.injectivity e)) in |- *.
          quod idem est.
        -- ex e quodlibet.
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
        -- ex e quodlibet.
        -- ex e quodlibet.
      * match n2 with | Unity | AppendZero n3 | AppendOne n3 end.
        --
          simpl e.
          leibniz (symm (Option.Law.some.injectivity e)) in |- *.
          quod idem est.
        -- ex e quodlibet.
        -- ex e quodlibet.
  - intro e.
    leibniz (symm e) in |- *.
    ipso (interpretation.nat.fast.retraction w).
Qed.

End fast. (* Weekday.Law.interpretation.nat.fast *)

End nat. (* Weekday.Law.interpretation.nat *)

Module nat0. (* Weekday.Law.interpretation.nat0 *)

Module fast. (* Weekday.Law.interpretation.nat0.fast *)

(* Weekday.Law.interpretation.nat0.fast.retraction *)
Theorem retraction
  : \forall (w : Weekday), interpret.nat0.fast (represent.nat0.fast w) = Some w.
Proof.
  intro w.
  match w with
  | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
  end; quod idem est.
Qed.

(* Every [k] that [interpret.nat0.fast] does not map to a weekday is refused within
 * three bits, so the case analysis on [k] ends there.
 *)
(* Weekday.Law.interpretation.nat0.fast.specification *)
Theorem specification
  : \forall (k : \Nat0.Fast) (w : Weekday), interpret.nat0.fast k = Some w
    \Biconditional represent.nat0.fast w = k.
Proof.
  intros k w.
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
          ++ ex e quodlibet.
          ++ ex e quodlibet.
        --
          match p2 with | Unity | AppendZero p3 | AppendOne p3 end.
          ++
            simpl e.
            leibniz (symm (Option.Law.some.injectivity e)) in |- *.
            quod idem est.
          ++ ex e quodlibet.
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
          ++ ex e quodlibet.
          ++ ex e quodlibet.
        -- ex e quodlibet.
  - intro e.
    leibniz (symm e) in |- *.
    ipso (interpretation.nat0.fast.retraction w).
Qed.

End fast. (* Weekday.Law.interpretation.nat0.fast *)

End nat0. (* Weekday.Law.interpretation.nat0 *)

End interpretation. (* Weekday.Law.interpretation *)

Module representation. (* Weekday.Law.representation *)

Module nat. (* Weekday.Law.representation.nat *)

Module fast. (* Weekday.Law.representation.nat.fast *)

(* Weekday.Law.representation.nat.fast.injectivity *)
Theorem injectivity
  : \forall {w1 : Weekday} {w2 : Weekday}, represent.nat.fast w1 = represent.nat.fast w2
    -> w1 = w2.
Proof.
  intros w1 w2 e.
  congru interpret.nat.fast, e |- f.
  leibniz
    -> (interpretation.nat.fast.retraction w1),
    -> (interpretation.nat.fast.retraction w2)
    in f.
  ipso (Option.Law.some.injectivity f).
Qed.

End fast. (* Weekday.Law.representation.nat.fast *)

End nat. (* Weekday.Law.representation.nat *)

Module nat0. (* Weekday.Law.representation.nat0 *)

Module fast. (* Weekday.Law.representation.nat0.fast *)

(* Weekday.Law.representation.nat0.fast.injectivity *)
Theorem injectivity
  : \forall {w1 : Weekday} {w2 : Weekday}, represent.nat0.fast w1 = represent.nat0.fast w2
    -> w1 = w2.
Proof.
  intros w1 w2 e.
  congru interpret.nat0.fast, e |- f.
  leibniz
    -> (interpretation.nat0.fast.retraction w1),
    -> (interpretation.nat0.fast.retraction w2)
    in f.
  ipso (Option.Law.some.injectivity f).
Qed.

End fast. (* Weekday.Law.representation.nat0.fast *)

End nat0. (* Weekday.Law.representation.nat0 *)

End representation. (* Weekday.Law.representation *)

Module succession. (* Weekday.Law.succession *)

Module forward. (* Weekday.Law.succession.forward *)

(* Weekday.Law.succession.forward.inverse *)
Theorem inverse : \forall (w : Weekday), prev (next w) = w.
Proof.
  intro w.
  match w with
  | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
  end; quod idem est.
Qed.

End forward. (* Weekday.Law.succession.forward *)

Module backward. (* Weekday.Law.succession.backward *)

(* Weekday.Law.succession.backward.inverse *)
Theorem inverse : \forall (w : Weekday), next (prev w) = w.
Proof.
  intro w.
  match w with
  | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
  end; quod idem est.
Qed.

End backward. (* Weekday.Law.succession.backward *)

End succession. (* Weekday.Law.succession *)

Module equality. (* Weekday.Law.equality *)

(* Weekday.Law.equality.reflection *)
Theorem reflection
  : \forall (w1 : Weekday) (w2 : Weekday), equal_to w1 w2 = true \Biconditional w1 = w2.
Proof.
  intros w1 w2.
  unfold equal_to in |- *.
  let proof r
    := Setoid.Decidable.reflection (represent.nat.fast w1) (represent.nat.fast w2).
  divide et impera.
  - intro c.
    ipso (representation.nat.fast.injectivity (modus aequans r, c)).
  - intro e.
    ipso (modus aequans r, (congru represent.nat.fast, e)).
Qed.

End equality. (* Weekday.Law.equality *)

Module order. (* Weekday.Law.order *)

Module strict. (* Weekday.Law.order.strict *)

(* Weekday.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {w1 : Weekday} {w2 : Weekday} {w3 : Weekday},
      Proposition.Precedes w1 w2 -> Proposition.Precedes w2 w3 -> Proposition.Precedes w1 w3.
Proof.
  intros w1 w2 w3 h1 h2.
  unfold Proposition.Precedes in h1, h2 |- *.
  ipso (Nat.Fast.Law.order.strict.transitivity h1 h2).
Qed.


(* Weekday.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (w : Weekday), \neg (Proposition.Precedes w w).
Proof.
  intro w.
  unfold Proposition.Precedes in |- *.
  ipso (Nat.Fast.Law.order.strict.irreflexivity (represent.nat.fast w)).
Qed.

(* Weekday.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (w1 : Weekday) (w2 : Weekday), Proposition.Precedes w1 w2 \Disjunction w1 = w2
    \Disjunction Proposition.Precedes w2 w1.
Proof.
  intros w1 w2.
  let proof t
    := Nat.Fast.Law.order.strict.trichotomy (represent.nat.fast w1) (represent.nat.fast w2).
  match t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj less, _.
  - match rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((representation.nat.fast.injectivity equal) \disj _)).
    + ipso (_ \disj (_ \disj greater)).
Qed.

(* Weekday.Law.order.strict.reflection *)
Theorem reflection
  : \forall (w1 : Weekday) (w2 : Weekday), precedes w1 w2 = true \Biconditional Proposition.Precedes w1 w2.
Proof.
  intros w1 w2.
  unfold precedes, Proposition.Precedes in |- *.
  ipso (Ordered.reflection (represent.nat.fast w1) (represent.nat.fast w2)).
Qed.

End strict. (* Weekday.Law.order.strict *)

End order. (* Weekday.Law.order *)

End Law. (* Weekday.Law *)

#[export]
Instance Weekday_comparable
  : Comparable Weekday :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := Weekday.Law.equality.reflection |}.

#[export]
Instance Weekday_hash
  : Hash Weekday :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Weekday_ordered
  : Ordered Proposition.Precedes :=
  {| Ordered.precedes      := precedes
   ; Ordered.reflection    := Weekday.Law.order.strict.reflection
   ; Ordered.irreflexivity := Weekday.Law.order.strict.irreflexivity
   ; Ordered.transitivity  := @Weekday.Law.order.strict.transitivity
   ; Ordered.trichotomy    := Weekday.Law.order.strict.trichotomy |}.

End Weekday. (* Weekday *)

#[export]
Abbreviation Weekday := Weekday.T.

#[export]
Existing Instance Weekday.Weekday_comparable.
#[export]
Existing Instance Weekday.Weekday_hash.
#[export]
Existing Instance Weekday.Weekday_ordered.

#[export]
Instance Weekday_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Weekday.Proposition.Precedes) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.
