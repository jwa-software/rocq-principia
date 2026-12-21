(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Order.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Unset Elimination Schemes.

(* Kleene's three-valued logic. *)
Module Kleene3. (* Kleene3 *)

(* The constructors in the truth order, from the greatest to the least. *)
(* Kleene3.T *)
Inductive T : \Universe :=
  | true    : T
  | unknown : T
  | false   : T.

#[export]
Abbreviation Kleene3 := T.

(* Kleene3.not *)
(* [Kleene3 -> Kleene3] *)
Definition not := \fun (v : Kleene3) .
  match v with
  | true    => false
  | unknown => unknown
  | false   => true
  end.

#[export]
Instance Kleene3_not
  : Not Kleene3 Kleene3 :=
  {| Not.not := not |}.

#[local]
Open Scope principia_kleene3_scope.

(* The decision, when the value is known: the partial inverse of the conversion from [Bool]. *)
#[export]
Instance Kleene3_into_option_bool
  : Kleene3 \Into Option \Bool :=
  {| Into.into :=
      \fun (v : Kleene3) .
        match v with
        | true    => Some Bool.true
        | unknown => None
        | false   => Some Bool.false
        end |}.

(* The known values, [Bool.true] to [true] and [Bool.false] to [false]. *)
#[export]
Instance Bool_into_kleene3
  : \Bool \Into Kleene3 :=
  {| Into.into :=
      \fun (b : \Bool) .
        match b with
        | Bool.true  => true
        | Bool.false => false
        end |}.

(* The constructors are qualified here, since past [test.true] a bare [true]
 * in a pattern would bind a variable.
 *)
Module test. (* Kleene3.test *)

(* Kleene3.test.true *)
(* [Kleene3 -> \Bool] *)
Definition true := \fun (v : Kleene3) .
  match v with
  | Kleene3.true    => Bool.true
  | Kleene3.unknown => Bool.false
  | Kleene3.false   => Bool.false
  end.

Module not. (* Kleene3.test.not *)

(* Kleene3.test.not.false *)
(* [Kleene3 -> \Bool] *)
Definition false := \fun (v : Kleene3) .
  match v with
  | Kleene3.true    => Bool.true
  | Kleene3.unknown => Bool.true
  | Kleene3.false   => Bool.false
  end.

End not. (* Kleene3.test.not *)

End test. (* Kleene3.test *)

(* Kleene3.equal_to *)
(* [Kleene3 -> Kleene3 -> \Bool] *)
Definition equal_to := \fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1, v2 with
  | true,    true    => Bool.true
  | unknown, unknown => Bool.true
  | false,   false   => Bool.true
  | _,       _       => Bool.false
  end.

Module hash. (* Kleene3.hash *)

(* [v] read into a hasher as two bits: [true] as 00, [unknown] as 01 and
 * [false] as 10.
 *)
(* Kleene3.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Kleene3 -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (v : Kleene3) (s : S) .
  match v with
  | true    => Hasher.absorb Bool.false (Hasher.absorb Bool.false s)
  | unknown => Hasher.absorb Bool.true (Hasher.absorb Bool.false s)
  | false   => Hasher.absorb Bool.false (Hasher.absorb Bool.true s)
  end.

End hash. (* Kleene3.hash *)

(* Whether [v1] is below [v2] in the truth order, [false] below [unknown] below [true]. *)
(* Kleene3.precedes *)
(* [Kleene3 -> Kleene3 -> \Bool] *)
Definition precedes := \fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1, v2 with
  | false,   unknown => Bool.true
  | false,   true    => Bool.true
  | unknown, true    => Bool.true
  | _,       _       => Bool.false
  end.


Module Proposition. (* Kleene3.Proposition *)

(* The strict truth order, [false < unknown < true]. *)
(* Kleene3.Proposition.TruthPrecedes *)
(* [Kleene3 -> Kleene3 -> \Prop] *)
Definition TruthPrecedes := \fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | true    => \Falsum
  | unknown =>
      match v2 with
      | true    => \Verum
      | unknown => \Falsum
      | false   => \Falsum
      end
  | false   =>
      match v2 with
      | true    => \Verum
      | unknown => \Verum
      | false   => \Falsum
      end
  end.

(* The truth order, [false <= unknown <= true]. *)
(* Kleene3.Proposition.TruthPrecedesOrEqualTo *)
(* [Kleene3 -> Kleene3 -> \Prop] *)
Definition TruthPrecedesOrEqualTo := Closure.Reflexive Proposition.TruthPrecedes.

(* The information order: [unknown] lies below the two known values, which
 * are not comparable, so the order is not total.
 *)
(* Kleene3.Proposition.InformationPrecedesOrEqualTo *)
(* [Kleene3 -> Kleene3 -> \Prop] *)
Definition InformationPrecedesOrEqualTo := \fun (v1 : Kleene3) (v2 : Kleene3) .
  v1 = unknown \Disjunction v1 = v2.

End Proposition. (* Kleene3.Proposition *)

#[global]
Notation "v1 < v2" := (Proposition.TruthPrecedes v1 v2) (only parsing)
  : principia_kleene3_scope.

#[global]
Notation "v1 <= v2" := (Proposition.TruthPrecedesOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_scope.

#[global]
Notation "v1 > v2" := (Proposition.TruthPrecedes v2 v1) (only parsing)
  : principia_kleene3_scope.
#[global]
Notation "v1 >= v2" := (Proposition.TruthPrecedesOrEqualTo v2 v1) (only parsing)
  : principia_kleene3_scope.

#[global]
Notation "'(<)'" := Proposition.TruthPrecedes (only parsing)
  : principia_kleene3_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.TruthPrecedes) (only parsing)
  : principia_kleene3_scope.
#[global]
Notation "'(<=)'" := Proposition.TruthPrecedesOrEqualTo (only parsing)
  : principia_kleene3_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.TruthPrecedesOrEqualTo) (only parsing)
  : principia_kleene3_scope.

#[global]
Notation "v1 [= v2" := (Proposition.InformationPrecedesOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_scope.
#[global]
Notation "( [= )" := Proposition.InformationPrecedesOrEqualTo (only parsing)
  : principia_kleene3_scope.

Module Law. (* Kleene3.Law *)

Module not. (* Kleene3.Law.not *)

(* Kleene3.Law.not.involution *)
Theorem involution : \forall (v : Kleene3), \not \not v = v.
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

Module truth. (* Kleene3.Law.not.truth *)

(* Kleene3.Law.not.truth.specification *)
Theorem specification : \forall (v : Kleene3), \not v = true \Biconditional v = false.
Proof.
  intros v.
  match v with | true | unknown | false end; unfold (\not _) in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

End truth. (* Kleene3.Law.not.truth *)

Module falsity. (* Kleene3.Law.not.falsity *)

(* Kleene3.Law.not.falsity.specification *)
Theorem specification : \forall (v : Kleene3), \not v = false \Biconditional v = true.
Proof.
  intros v.
  match v with | true | unknown | false end; unfold (\not _) in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

End falsity. (* Kleene3.Law.not.falsity *)

Module unknown. (* Kleene3.Law.not.unknown *)

(* Kleene3.Law.not.unknown.specification *)
Theorem specification : \forall (v : Kleene3), \not v = unknown \Biconditional v = unknown.
Proof.
  intros v.
  match v with | true | unknown | false end; unfold (\not _) in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

End unknown. (* Kleene3.Law.not.unknown *)

End not. (* Kleene3.Law.not *)

Module conversion. (* Kleene3.Law.conversion *)

(* Kleene3.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {b1 : \Bool} {b2 : \Bool},
      (b1 \into Kleene3) = (b2 \into Kleene3) -> b1 = b2.
Proof.
  intros b1 b2 falso.
  match b1 with | true | false end; match b2 with | true | false end;
    try [ex falso quodlibet | quod idem est].
Qed.

(* Kleene3.Law.conversion.exclusion *)
Theorem exclusion : \forall (b : \Bool), \neg ((b \into Kleene3) = unknown).
Proof.
  intros b.
  intro e.
  match b with | true | false end; ex e quodlibet.
Qed.

(* Kleene3.Law.conversion.not *)
Theorem not : \forall (b : \Bool), ((\not b) \into Kleene3) = \not (b \into Kleene3).
Proof.
  intros b.
  match b with | true | false end; quod idem est.
Qed.

Module truth. (* Kleene3.Law.conversion.truth *)

(* Kleene3.Law.conversion.truth.specification *)
Theorem specification
  : \forall (b : \Bool),
      (b \into Kleene3) = true \Biconditional b = Bool.true.
Proof.
  intros b.
  match b with | true | false end;
  divide et impera;
  intro falso;
  try [ex falso quodlibet | quod idem est].
Qed.

End truth. (* Kleene3.Law.conversion.truth *)

Module falsity. (* Kleene3.Law.conversion.falsity *)

(* Kleene3.Law.conversion.falsity.specification *)
Theorem specification
  : \forall (b : \Bool),
      (b \into Kleene3) = false \Biconditional b = Bool.false.
Proof.
  intros b.
  match b with | true | false end;
  divide et impera;
  intro falso;
  try [ex falso quodlibet | quod idem est].
Qed.

End falsity. (* Kleene3.Law.conversion.falsity *)

(* Kleene3.Law.conversion.retraction *)
Theorem retraction : \forall (b : \Bool), (b \into Kleene3 \into Option \Bool) = Some b.
Proof.
  intros b.
  match b with | true | false end; quod idem est.
Qed.

(* A known [v] gives its decision, which the conversion from [Bool] puts back; the
 * other way is [retraction].
 *)
(* Kleene3.Law.conversion.inversion *)
Theorem inversion
  : \forall (v : Kleene3) (b : \Bool),
      (v \into Option \Bool) = Some b
      \Biconditional v = (b \into Kleene3).
Proof.
  intros v b.
  divide et impera.
  - intro e.
    match v with | true | unknown | false end.
    + leibniz (symm (Option.Law.some.injectivity e)) in |- *.
      quod idem est.
    + ex e quodlibet.
    + leibniz (symm (Option.Law.some.injectivity e)) in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (conversion.retraction b).
Qed.

Module unknown. (* Kleene3.Law.conversion.unknown *)

(* Kleene3.Law.conversion.unknown.specification *)
Theorem specification
  : \forall (v : Kleene3),
      (v \into Option \Bool) = None \Biconditional v = unknown.
Proof.
  intros v.
  match v with | true | unknown | false end;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

End unknown. (* Kleene3.Law.conversion.unknown *)

End conversion. (* Kleene3.Law.conversion *)

Module testing. (* Kleene3.Law.testing *)

Module truth. (* Kleene3.Law.testing.truth *)

(* Kleene3.Law.testing.truth.specification *)
Theorem specification : \forall (v : Kleene3), test.true v = Bool.true \Biconditional v = true.
Proof.
  intros v.
  match v with | true | unknown | false end; simpl;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

(* Kleene3.Law.testing.truth.conversion *)
Theorem conversion : \forall (b : \Bool), test.true (b \into Kleene3) = b.
Proof.
  intros b.
  match b with | true | false end; quod idem est.
Qed.

(* Kleene3.Law.testing.truth.not *)
Theorem not : \forall (v : Kleene3), test.true (\not v) = \not (test.not.false v).
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

End truth. (* Kleene3.Law.testing.truth *)

Module falsity. (* Kleene3.Law.testing.falsity *)

(* Kleene3.Law.testing.falsity.specification *)
Theorem specification
  : \forall (v : Kleene3),
      test.not.false v = Bool.false \Biconditional v = false.
Proof.
  intros v.
  match v with | true | unknown | false end; simpl;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

(* Kleene3.Law.testing.falsity.conversion *)
Theorem conversion : \forall (b : \Bool), test.not.false (b \into Kleene3) = b.
Proof.
  intros b.
  match b with | true | false end; quod idem est.
Qed.

(* Kleene3.Law.testing.falsity.not *)
Theorem not : \forall (v : Kleene3), test.not.false (\not v) = \not (test.true v).
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

End falsity. (* Kleene3.Law.testing.falsity *)

(* Kleene3.Law.testing.weakening *)
Theorem weakening : \forall (v : Kleene3), test.true v = Bool.true -> test.not.false v = Bool.true.
Proof.
  intros v falso.
  match v with | true | unknown | false end; try [ex falso quodlibet | quod idem est].
Qed.

(* Kleene3.Law.testing.absorption *)
Theorem absorption
  : \forall (v : Kleene3), (test.not.false v) \and (test.true v) = test.true v.
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

End testing. (* Kleene3.Law.testing *)

Module truth. (* Kleene3.Law.truth *)

Module strict. (* Kleene3.Law.truth.strict *)

(* Kleene3.Law.truth.strict.transitivity *)
Theorem transitivity
  : \forall {v1 : Kleene3} {v2 : Kleene3} {v3 : Kleene3}, v1 < v2 -> v2 < v3 -> v1 < v3.
Proof.
  intros v1 v2 v3 h1 h2.
  match v2 with | true | unknown | false end.
  - ex h2 quodlibet.
  - match v1 with | true | unknown | false end.
    + ex h1 quodlibet.
    + ex h1 quodlibet.
    + match v3 with | true | unknown | false end.
      * simpl.
        ipso \verum.
      * ex h2 quodlibet.
      * ex h2 quodlibet.
  - match v1 with | true | unknown | false end; ex h1 quodlibet.
Qed.

(* Kleene3.Law.truth.strict.irreflexivity *)
Theorem irreflexivity : \forall (v : Kleene3), \neg (v < v).
Proof.
  intros v.
  match v with | true | unknown | false end; quod est absurdum.
Qed.

(* Kleene3.Law.truth.strict.trichotomy *)
Theorem trichotomy
  : \forall (v1 : Kleene3) (v2 : Kleene3), (v1 < v2) \Disjunction (v1 = v2) \Disjunction (v2 < v1).
Proof.
  intros v1 v2.
  match v1 with | true | unknown | false end;
    match v2 with | true | unknown | false end.
  - ipso (_ \disj ((refl true) \disj _)).
  - ipso (_ \disj (_ \disj \verum)).
  - ipso (_ \disj (_ \disj \verum)).
  - ipso (\verum \disj _).
  - ipso (_ \disj ((refl unknown) \disj _)).
  - ipso (_ \disj (_ \disj \verum)).
  - ipso (\verum \disj _).
  - ipso (\verum \disj _).
  - ipso (_ \disj ((refl false) \disj _)).
Qed.

(* Kleene3.Law.truth.strict.reflection *)
Theorem reflection
  : \forall (v1 : Kleene3) (v2 : Kleene3), precedes v1 v2 = Bool.true \Biconditional v1 < v2.
Proof.
  intros v1 v2.
  divide et impera; intro h.
  - match v1 with | true | unknown | false end;
      match v2 with | true | unknown | false end;
      unfold precedes in h;
      unfold Proposition.TruthPrecedes in |- *; try [ipso \verum | ex h quodlibet].
  - match v1 with | true | unknown | false end;
      match v2 with | true | unknown | false end;
      unfold Proposition.TruthPrecedes in h;
      unfold precedes in |- *; try [quod idem est | ex h quodlibet].
Qed.

End strict. (* Kleene3.Law.truth.strict *)

(* Kleene3.Law.truth.bottom *)
Theorem bottom : \forall (v : Kleene3), false <= v.
Proof.
  intros v.
  unfold Proposition.TruthPrecedesOrEqualTo in |- *.
  match v with | true | unknown | false end;
    try [ipso (Closure.Reflexive.Step \verum) | ipso (Closure.Reflexive.Same (refl false))].
Qed.

(* Kleene3.Law.truth.top *)
Theorem top : \forall (v : Kleene3), v <= true.
Proof.
  intros v.
  unfold Proposition.TruthPrecedesOrEqualTo in |- *.
  match v with | true | unknown | false end;
    try [ipso (Closure.Reflexive.Step \verum) | ipso (Closure.Reflexive.Same (refl true))].
Qed.

End truth. (* Kleene3.Law.truth *)

Module equality. (* Kleene3.Law.equality *)

(* Kleene3.Law.equality.reflection *)
Theorem reflection
  : \forall (v1 : Kleene3) (v2 : Kleene3), equal_to v1 v2 = Bool.true \Biconditional v1 = v2.
Proof.
  intros v1 v2.
  divide et impera; intro h.
  - match v1 with | true | unknown | false end;
      match v2 with | true | unknown | false end;
      unfold equal_to in h;
      try [quod idem est | ex h quodlibet].
  - leibniz h in |- *.
    match v2 with | true | unknown | false end; quod idem est.
Qed.

End equality. (* Kleene3.Law.equality *)

Module information. (* Kleene3.Law.information *)

(* Kleene3.Law.information.reflexivity *)
Theorem reflexivity : \forall (v : Kleene3), v [= v.
Proof.
  intros v.
  unfold (_ [= _) in |- *.
  ipso (_ \disj (refl v)).
Qed.

(* Kleene3.Law.information.antisymmetry *)
Theorem antisymmetry : \forall {v1 : Kleene3} {v2 : Kleene3}, v1 [= v2 -> v2 [= v1 -> v1 = v2.
Proof.
  intros v1 v2 h1 h2.
  unfold (_ [= _) in h1, h2.
  match h1 : Disjunction with | introduction_left a1 | introduction_right e1 end.
  - match h2 : Disjunction with | introduction_left a2 | introduction_right e2 end.
    + leibniz
        -> a1,
        -> a2
        in |- *.
      quod idem est.
    + ipso e2.
  - ipso e1.
Qed.

(* Kleene3.Law.information.transitivity *)
Theorem transitivity
  : \forall {v1 : Kleene3} {v2 : Kleene3} {v3 : Kleene3}, v1 [= v2 -> v2 [= v3 -> v1 [= v3.
Proof.
  intros v1 v2 v3 h1 h2.
  unfold (_ [= _) in h1, h2 |- *.
  match h1 : Disjunction with | introduction_left a1 | introduction_right e1 end.
  - disj a1, _.
  - leibniz e1 in |- *.
    ipso h2.
Qed.

(* Kleene3.Law.information.bottom *)
Theorem bottom : \forall (v : Kleene3), unknown [= v.
Proof.
  intros v.
  unfold (_ [= _) in |- *.
  ipso ((refl unknown) \disj _).
Qed.

(* Kleene3.Law.information.incomparability *)
Theorem incomparability : (\neg (true [= false)) \Conjunction (\neg (false [= true)).
Proof.
  divide et impera; unfold (\neg _) in |- *; intro h; unfold (_ [= _) in h;
    match h : Disjunction with | introduction_left e | introduction_right e end; ex e quodlibet.
Qed.

Module monotonicity. (* Kleene3.Law.information.monotonicity *)

(* Kleene3.Law.information.monotonicity.not *)
Theorem not : \forall {v1 : Kleene3} {v2 : Kleene3}, v1 [= v2 -> \not v1 [= \not v2.
Proof.
  intros v1 v2 h.
  unfold (_ [= _) in h |- *.
  match h : Disjunction with | introduction_left a | introduction_right e end.
  - leibniz a in |- *.
    unfold (\not _) in |- *.
    ipso ((refl unknown) \disj _).
  - leibniz e in |- *.
    ipso (_ \disj (refl (\not v2))).
Qed.

End monotonicity. (* Kleene3.Law.information.monotonicity *)

End information. (* Kleene3.Law.information *)

End Law. (* Kleene3.Law *)

#[export]
Instance Kleene3_comparable
  : Comparable Kleene3 :=
  {| Setoid.Decidable.equal_to   := Kleene3.equal_to
   ; Setoid.Decidable.reflection := Kleene3.Law.equality.reflection |}.

#[export]
Instance Kleene3_hash
  : Hash Kleene3 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Kleene3_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := Kleene3.precedes
   ; Ordered.reflection    := Kleene3.Law.truth.strict.reflection
   ; Ordered.irreflexivity := Kleene3.Law.truth.strict.irreflexivity
   ; Ordered.transitivity  := @Kleene3.Law.truth.strict.transitivity
   ; Ordered.trichotomy    := Kleene3.Law.truth.strict.trichotomy |}.

End Kleene3. (* Kleene3 *)

#[export]
Abbreviation Kleene3 := Kleene3.T.

Export (notations) Kleene3.

#[export]
Existing Instance Kleene3.Kleene3_into_option_bool.
#[export]
Existing Instance Kleene3.Bool_into_kleene3.
#[export]
Existing Instance Kleene3.Kleene3_comparable.
#[export]
Existing Instance Kleene3.Kleene3_hash.
#[export]
Existing Instance Kleene3.Kleene3_not.
#[export]
Existing Instance Kleene3.Kleene3_ordered.

#[export]
Instance Kleene3_information_partial_order
  : Order.Partial Kleene3.Proposition.InformationPrecedesOrEqualTo :=
  {| Order.Partial.pre_order :=
      {| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := Kleene3.Law.information.reflexivity |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity := @Kleene3.Law.information.transitivity |} |}
  ; Order.Partial.antisymmetry :=
      {| Antisymmetric.antisymmetry := @Kleene3.Law.information.antisymmetry |} |}.

(* In the truth order [false] is below every value, and every value is below [true]. *)
#[export]
Instance Kleene3_min_max_bounded_lattice
  : Lattice.Bounded (Closure.Reflexive Kleene3.Proposition.TruthPrecedes) (\min) (\max)
      Kleene3.false Kleene3.true :=
  {| Lattice.Bounded.bounded_below_lattice :=
      {| Lattice.Bounded.Below.lattice := Ordered.Law.lattice
      ; Lattice.Bounded.Below.bottom := Kleene3.Law.truth.bottom |}
  ; Lattice.Bounded.bounded_above_lattice :=
      {| Lattice.Bounded.Above.lattice := Ordered.Law.lattice
      ; Lattice.Bounded.Above.top := Kleene3.Law.truth.top |} |}.

#[export]
Instance Kleene3_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Kleene3.Proposition.TruthPrecedes) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.
