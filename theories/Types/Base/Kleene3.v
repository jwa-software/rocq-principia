(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Order.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

(* Kleene's three-valued logic. *)
Module Kleene3. (* Kleene3 *)

(* The constructors in the truth order, from the greatest to the least. *)
(* Kleene3.T *)
Inductive T : Type :=
  | true    : T
  | unknown : T
  | false   : T.

Abbreviation Kleene3 := T.

(* Kleene3.negate *)
(* [Kleene3 -> Kleene3] *)
Definition negate := fun (v : Kleene3) .
  match v with
  | true    => false
  | unknown => unknown
  | false   => true
  end.

Notation "! v" := (negate v) (only parsing)
  : principia_kleene3_scope.

Local Open Scope principia_kleene3_scope.

Module convert. (* Kleene3.convert *)

Module into. (* Kleene3.convert.into *)

(* The decision, when the value is known: the partial inverse of
 * [convert.from.bool].
 *)
(* Kleene3.convert.into.bool *)
(* [Kleene3 -> Option Bool] *)
Definition bool := fun (v : Kleene3) .
  match v with
  | true    => Some Bool.true
  | unknown => None
  | false   => Some Bool.false
  end.

End into. (* Kleene3.convert.into *)

Module from. (* Kleene3.convert.from *)

(* The known values, [Bool.true] to [true] and [Bool.false] to [false]. *)
(* Kleene3.convert.from.bool *)
(* [Bool -> Kleene3] *)
Definition bool := fun (b : Bool) .
  match b with
  | Bool.true  => true
  | Bool.false => false
  end.

End from. (* Kleene3.convert.from *)

End convert. (* Kleene3.convert *)

(* The constructors are qualified here, since past [test.true] a bare [true]
 * in a pattern would bind a variable.
 *)
Module test. (* Kleene3.test *)

(* Kleene3.test.true *)
(* [Kleene3 -> Bool] *)
Definition true := fun (v : Kleene3) .
  match v with
  | Kleene3.true    => Bool.true
  | Kleene3.unknown => Bool.false
  | Kleene3.false   => Bool.false
  end.

Module not. (* Kleene3.test.not *)

(* Kleene3.test.not.false *)
(* [Kleene3 -> Bool] *)
Definition false := fun (v : Kleene3) .
  match v with
  | Kleene3.true    => Bool.true
  | Kleene3.unknown => Bool.true
  | Kleene3.false   => Bool.false
  end.

End not. (* Kleene3.test.not *)

End test. (* Kleene3.test *)

(* Kleene3.equal_to *)
(* [Kleene3 -> Kleene3 -> Bool] *)
Definition equal_to := fun (v1 : Kleene3) (v2 : Kleene3) .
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
(* [forall {S : Type} {Code : Type}, Hasher S Code -> Kleene3 -> S -> S] *)
Definition absorb := fun {S : Type} {Code : Type} {H : Hasher S Code} (v : Kleene3) (s : S) .
  match v with
  | true    => Hasher.absorb Bool.false (Hasher.absorb Bool.false s)
  | unknown => Hasher.absorb Bool.true (Hasher.absorb Bool.false s)
  | false   => Hasher.absorb Bool.false (Hasher.absorb Bool.true s)
  end.

End hash. (* Kleene3.hash *)

(* Whether [v1] is below [v2] in the truth order, [false] below [unknown] below [true]. *)
(* Kleene3.less_than *)
(* [Kleene3 -> Kleene3 -> Bool] *)
Definition less_than := fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1, v2 with
  | false,   unknown => Bool.true
  | false,   true    => Bool.true
  | unknown, true    => Bool.true
  | _,       _       => Bool.false
  end.


(* The strict truth order, [false < unknown < true]. *)
(* Kleene3.TruthLessThan *)
(* [Kleene3 -> Kleene3 -> Prop] *)
Definition TruthLessThan := fun (v1 : Kleene3) (v2 : Kleene3) .
  match v1 with
  | true    => Falsum
  | unknown =>
      match v2 with
      | true    => Verum
      | unknown => Falsum
      | false   => Falsum
      end
  | false   =>
      match v2 with
      | true    => Verum
      | unknown => Verum
      | false   => Falsum
      end
  end.

Notation "v1 < v2" := (TruthLessThan v1 v2) (only parsing)
  : principia_kleene3_scope.

(* The truth order, [false <= unknown <= true]. *)
(* Kleene3.TruthLessThanOrEqualTo *)
(* [Kleene3 -> Kleene3 -> Prop] *)
Definition TruthLessThanOrEqualTo := Closure.Reflexive TruthLessThan.

Notation "v1 <= v2" := (TruthLessThanOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_scope.

Notation "v1 > v2" := (TruthLessThan v2 v1) (only parsing)
  : principia_kleene3_scope.
Notation "v1 >= v2" := (TruthLessThanOrEqualTo v2 v1) (only parsing)
  : principia_kleene3_scope.

Notation "'(<)'" := TruthLessThan (only parsing)
  : principia_kleene3_scope.
Notation "'(<=)'" := TruthLessThanOrEqualTo (only parsing)
  : principia_kleene3_scope.

(* The information order: [unknown] lies below the two known values, which
 * are not comparable, so the order is not total.
 *)
(* Kleene3.InformationLessThanOrEqualTo *)
(* [Kleene3 -> Kleene3 -> Prop] *)
Definition InformationLessThanOrEqualTo := fun (v1 : Kleene3) (v2 : Kleene3) .
  v1 = unknown \/ v1 = v2.

Notation "v1 [= v2" := (InformationLessThanOrEqualTo v1 v2) (only parsing)
  : principia_kleene3_scope.

Module Law. (* Kleene3.Law *)

Module negation. (* Kleene3.Law.negation *)

(* Kleene3.Law.negation.involution *)
Theorem involution : forall (v : Kleene3), ! ! v = v.
Proof.
  intros v.
  match v with | true | unknown | false end; quod idem est.
Qed.

Module truth. (* Kleene3.Law.negation.truth *)

(* Kleene3.Law.negation.truth.specification *)
Theorem specification : forall (v : Kleene3), ! v = true <-> v = false.
Proof.
  intros v.
  match v with | true | unknown | false end; simpl in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

End truth. (* Kleene3.Law.negation.truth *)

Module falsity. (* Kleene3.Law.negation.falsity *)

(* Kleene3.Law.negation.falsity.specification *)
Theorem specification : forall (v : Kleene3), ! v = false <-> v = true.
Proof.
  intros v.
  match v with | true | unknown | false end; simpl in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

End falsity. (* Kleene3.Law.negation.falsity *)

Module unknown. (* Kleene3.Law.negation.unknown *)

(* Kleene3.Law.negation.unknown.specification *)
Theorem specification : forall (v : Kleene3), ! v = unknown <-> v = unknown.
Proof.
  intros v.
  match v with | true | unknown | false end; simpl in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

End unknown. (* Kleene3.Law.negation.unknown *)

End negation. (* Kleene3.Law.negation *)

Module conversion. (* Kleene3.Law.conversion *)

(* Kleene3.Law.conversion.injectivity *)
Theorem injectivity : forall {b1 : Bool} {b2 : Bool}, convert.from.bool b1 = convert.from.bool b2 -> b1 = b2.
Proof.
  intros b1 b2 falso.
  match b1 with | true | false end; match b2 with | true | false end;
    try [ex falso quodlibet | quod idem est].
Qed.

(* Kleene3.Law.conversion.exclusion *)
Theorem exclusion : forall (b : Bool), ~ (convert.from.bool b = unknown).
Proof.
  intros b.
  simpl (~ _) in |- *.
  intro e.
  match b with | true | false end; ex &e quodlibet.
Qed.

(* Kleene3.Law.conversion.negation *)
Theorem negation : forall (b : Bool), convert.from.bool (Bool.negate b) = ! convert.from.bool b.
Proof.
  intros b.
  match b with | true | false end; quod idem est.
Qed.

Module truth. (* Kleene3.Law.conversion.truth *)

(* Kleene3.Law.conversion.truth.specification *)
Theorem specification : forall (b : Bool), convert.from.bool b = true <-> b = Bool.true.
Proof.
  intros b.
  match b with | true | false end;
  simpl in |- *;
  divide et impera;
  intro falso;
  try [ex falso quodlibet | quod idem est].
Qed.

End truth. (* Kleene3.Law.conversion.truth *)

Module falsity. (* Kleene3.Law.conversion.falsity *)

(* Kleene3.Law.conversion.falsity.specification *)
Theorem specification : forall (b : Bool), convert.from.bool b = false <-> b = Bool.false.
Proof.
  intros b.
  match b with | true | false end;
  simpl in |- *;
  divide et impera;
  intro falso;
  try [ex falso quodlibet | quod idem est].
Qed.

End falsity. (* Kleene3.Law.conversion.falsity *)

(* Kleene3.Law.conversion.retraction *)
Theorem retraction : forall (b : Bool), convert.into.bool (convert.from.bool b) = Some b.
Proof.
  intros b.
  match &b with | true | false end; quod idem est.
Qed.

(* A known [v] gives its decision, which [convert.from.bool] puts back; the
 * other way is [retraction].
 *)
(* Kleene3.Law.conversion.inversion *)
Theorem inversion
  : forall (v : Kleene3) (b : Bool), convert.into.bool v = Some b <-> v = convert.from.bool b.
Proof.
  intros v b.
  divide et impera.
  - intro e.
    match &v with | true | unknown | false end.
    + simpl in &e.
      leibniz <- (Option.Law.some.injectivity &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + simpl in &e.
      leibniz <- (Option.Law.some.injectivity &e) in |- *.
      quod idem est.
  - intro e.
    leibniz &e in |- *.
    ipso (conversion.retraction &b).
Qed.

Module unknown. (* Kleene3.Law.conversion.unknown *)

(* Kleene3.Law.conversion.unknown.specification *)
Theorem specification : forall (v : Kleene3), convert.into.bool v = None <-> v = unknown.
Proof.
  intros v.
  match v with | true | unknown | false end; simpl in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

End unknown. (* Kleene3.Law.conversion.unknown *)

End conversion. (* Kleene3.Law.conversion *)

Module testing. (* Kleene3.Law.testing *)

Module truth. (* Kleene3.Law.testing.truth *)

(* Kleene3.Law.testing.truth.specification *)
Theorem specification : forall (v : Kleene3), test.true v = Bool.true <-> v = true.
Proof.
  intros v.
  match v with | true | unknown | false end; simpl in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

(* Kleene3.Law.testing.truth.conversion *)
Theorem conversion : forall (b : Bool), test.true (convert.from.bool b) = b.
Proof.
  intros b.
  match &b with | true | false end; quod idem est.
Qed.

(* Kleene3.Law.testing.truth.negation *)
Theorem negation : forall (v : Kleene3), test.true (! v) = Bool.negate (test.not.false v).
Proof.
  intros v.
  match &v with | true | unknown | false end; quod idem est.
Qed.

End truth. (* Kleene3.Law.testing.truth *)

Module falsity. (* Kleene3.Law.testing.falsity *)

(* Kleene3.Law.testing.falsity.specification *)
Theorem specification : forall (v : Kleene3), test.not.false v = Bool.false <-> v = false.
Proof.
  intros v.
  match v with | true | unknown | false end; simpl in |- *;
  divide et impera; intro falso; try [ex falso quodlibet | quod idem est].
Qed.

(* Kleene3.Law.testing.falsity.conversion *)
Theorem conversion : forall (b : Bool), test.not.false (convert.from.bool b) = b.
Proof.
  intros b.
  match &b with | true | false end; quod idem est.
Qed.

(* Kleene3.Law.testing.falsity.negation *)
Theorem negation : forall (v : Kleene3), test.not.false (! v) = Bool.negate (test.true v).
Proof.
  intros v.
  match &v with | true | unknown | false end; quod idem est.
Qed.

End falsity. (* Kleene3.Law.testing.falsity *)

(* Kleene3.Law.testing.weakening *)
Theorem weakening : forall (v : Kleene3), test.true v = Bool.true -> test.not.false v = Bool.true.
Proof.
  intros v falso.
  match v with | true | unknown | false end; try [ex falso quodlibet | quod idem est].
Qed.

(* Kleene3.Law.testing.absorption *)
Theorem absorption
  : forall (v : Kleene3), Bool.and (test.not.false v) (test.true v) = test.true v.
Proof.
  intros v.
  match &v with | true | unknown | false end; quod idem est.
Qed.

End testing. (* Kleene3.Law.testing *)

Module truth. (* Kleene3.Law.truth *)

Module strict. (* Kleene3.Law.truth.strict *)

(* Kleene3.Law.truth.strict.transitivity *)
Theorem transitivity
  : forall {v1 : Kleene3} {v2 : Kleene3} {v3 : Kleene3}, v1 < v2 -> v2 < v3 -> v1 < v3.
Proof.
  intros v1 v2 v3 h1 h2.
  match &v2 with | true | unknown | false end.
  - ex &h2 quodlibet.
  - match &v1 with | true | unknown | false end.
    + ex &h1 quodlibet.
    + ex &h1 quodlibet.
    + match &v3 with | true | unknown | false end.
      * simpl in |- *.
        ipso I.
      * ex &h2 quodlibet.
      * ex &h2 quodlibet.
  - match &v1 with | true | unknown | false end; ex &h1 quodlibet.
Qed.

(* Kleene3.Law.truth.strict.irreflexivity *)
Theorem irreflexivity : forall (v : Kleene3), ~ (v < v).
Proof.
  intros v.
  match &v with | true | unknown | false end; quod est absurdum.
Qed.

(* Kleene3.Law.truth.strict.trichotomy *)
Theorem trichotomy
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 < v2) \/ (v1 = v2) \/ (v2 < v1).
Proof.
  intros v1 v2.
  match &v1 with | true | unknown | false end;
    match &v2 with | true | unknown | false end.
  - ipso (disjoin _, (disjoin (refl true), _)).
  - ipso (disjoin _, (disjoin _, I)).
  - ipso (disjoin _, (disjoin _, I)).
  - ipso (disjoin I, _).
  - ipso (disjoin _, (disjoin (refl unknown), _)).
  - ipso (disjoin _, (disjoin _, I)).
  - ipso (disjoin I, _).
  - ipso (disjoin I, _).
  - ipso (disjoin _, (disjoin (refl false), _)).
Qed.

(* Kleene3.Law.truth.strict.reflection *)
Theorem reflection
  : forall (v1 : Kleene3) (v2 : Kleene3), less_than v1 v2 = Bool.true <-> v1 < v2.
Proof.
  intros v1 v2.
  divide et impera; intro h.
  - match &v1 with | true | unknown | false end;
      match &v2 with | true | unknown | false end;
      simpl less_than in &h;
      simpl TruthLessThan in |- *; try [ipso I | ex &h quodlibet].
  - match &v1 with | true | unknown | false end;
      match &v2 with | true | unknown | false end;
      simpl TruthLessThan in &h;
      simpl less_than in |- *; try [quod idem est | ex &h quodlibet].
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Kleene3.Law.truth.strict.reflection) :: known ().

End strict. (* Kleene3.Law.truth.strict *)

(* Kleene3.Law.truth.bottom *)
Theorem bottom : forall (v : Kleene3), false <= v.
Proof.
  intros v.
  simpl TruthLessThanOrEqualTo, Closure.Reflexive in |- *.
  match &v with | true | unknown | false end; simpl in |- *;
    try [ipso (disjoin _, I) | ipso (disjoin (refl false), _)].
Qed.

(* Kleene3.Law.truth.top *)
Theorem top : forall (v : Kleene3), v <= true.
Proof.
  intros v.
  simpl TruthLessThanOrEqualTo, Closure.Reflexive in |- *.
  match &v with | true | unknown | false end; simpl in |- *;
    try [ipso (disjoin _, I) | ipso (disjoin (refl true), _)].
Qed.

End truth. (* Kleene3.Law.truth *)

Module equality. (* Kleene3.Law.equality *)

(* Kleene3.Law.equality.reflection *)
Theorem reflection
  : forall (v1 : Kleene3) (v2 : Kleene3), equal_to v1 v2 = Bool.true <-> v1 = v2.
Proof.
  intros v1 v2.
  divide et impera; intro h.
  - match &v1 with | true | unknown | false end;
      match &v2 with | true | unknown | false end;
      simpl equal_to in &h;
      try [quod idem est | ex &h quodlibet].
  - leibniz &h in |- *.
    match &v2 with | true | unknown | false end; quod idem est.
Qed.

End equality. (* Kleene3.Law.equality *)

Module information. (* Kleene3.Law.information *)

(* Kleene3.Law.information.reflexivity *)
Theorem reflexivity : forall (v : Kleene3), v [= v.
Proof.
  intros v.
  simpl (_ [= _) in |- *.
  ipso (disjoin _, (refl &v)).
Qed.

(* Kleene3.Law.information.antisymmetry *)
Theorem antisymmetry : forall {v1 : Kleene3} {v2 : Kleene3}, v1 [= v2 -> v2 [= v1 -> v1 = v2.
Proof.
  intros v1 v2 h1 h2.
  simpl (_ [= _) in &h1, &h2.
  match &h1 : Disjunction with | introduction_left a1 | introduction_right e1 end.
  - match &h2 : Disjunction with | introduction_left a2 | introduction_right e2 end.
    + leibniz &a1, &a2 in |- *.
      quod idem est.
    + ipso &e2.
  - ipso &e1.
Qed.

(* Kleene3.Law.information.transitivity *)
Theorem transitivity
  : forall {v1 : Kleene3} {v2 : Kleene3} {v3 : Kleene3}, v1 [= v2 -> v2 [= v3 -> v1 [= v3.
Proof.
  intros v1 v2 v3 h1 h2.
  simpl (_ [= _) in &h1, &h2 |- *.
  match &h1 : Disjunction with | introduction_left a1 | introduction_right e1 end.
  - disj &a1, _.
  - leibniz &e1 in |- *.
    ipso &h2.
Qed.

(* Kleene3.Law.information.bottom *)
Theorem bottom : forall (v : Kleene3), unknown [= v.
Proof.
  intros v.
  simpl (_ [= _) in |- *.
  ipso (disjoin (refl unknown), _).
Qed.

(* Kleene3.Law.information.incomparability *)
Theorem incomparability : ~ (true [= false) /\ ~ (false [= true).
Proof.
  divide et impera; simpl (~ _) in |- *; intro h; simpl (_ [= _) in &h;
    match &h : Disjunction with | introduction_left e | introduction_right e end; ex &e quodlibet.
Qed.

Module monotonicity. (* Kleene3.Law.information.monotonicity *)

(* Kleene3.Law.information.monotonicity.negation *)
Theorem negation : forall {v1 : Kleene3} {v2 : Kleene3}, v1 [= v2 -> ! v1 [= ! v2.
Proof.
  intros v1 v2 h.
  simpl (_ [= _) in &h |- *.
  match &h : Disjunction with | introduction_left a | introduction_right e end.
  - leibniz &a in |- *.
    simpl in |- *.
    ipso (disjoin (refl unknown), _).
  - leibniz &e in |- *.
    ipso (disjoin _, (refl (! &v2))).
Qed.

End monotonicity. (* Kleene3.Law.information.monotonicity *)

End information. (* Kleene3.Law.information *)

End Law. (* Kleene3.Law *)

Instance Kleene3_comparable
  : Comparable Kleene3 :=
  {| Comparable.equal_to   := Kleene3.equal_to
   ; Comparable.reflection := Kleene3.Law.equality.reflection |}.

Instance Kleene3_hash
  : Hash Kleene3 :=
  {| Hash.absorb := fun (S : Type) (Code : Type) (H : Hasher S Code) . hash.absorb |}.

Instance Kleene3_ordered
  : Ordered (<) :=
  {| Ordered.less_than     := Kleene3.less_than
   ; Ordered.reflection    := Kleene3.Law.truth.strict.reflection
   ; Ordered.irreflexivity := Kleene3.Law.truth.strict.irreflexivity
   ; Ordered.transitivity  := @Kleene3.Law.truth.strict.transitivity
   ; Ordered.trichotomy    := Kleene3.Law.truth.strict.trichotomy |}.

End Kleene3. (* Kleene3 *)

Abbreviation Kleene3 := Kleene3.T.

Export (notations) Kleene3.

Existing Instance Kleene3.Kleene3_comparable.
Existing Instance Kleene3.Kleene3_hash.
Existing Instance Kleene3.Kleene3_ordered.

Instance Kleene3_information_partial_order
  : Order.Partial Kleene3.InformationLessThanOrEqualTo :=
  {| Order.Partial.pre :=
      {| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := Kleene3.Law.information.reflexivity |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity := @Kleene3.Law.information.transitivity |} |}
  ; Order.Partial.antisymmetry :=
      {| Antisymmetric.antisymmetry := @Kleene3.Law.information.antisymmetry |} |}.

(* In the truth order [false] is below every value, and every value is below [true]. *)
#[export] Instance Kleene3_min_max_bounded_lattice
  : Lattice.Bounded (Closure.Reflexive Kleene3.TruthLessThan) Ordered.min Ordered.max
      Kleene3.false Kleene3.true :=
  {| Lattice.Bounded.below :=
      {| Lattice.Bounded.Below.lattice := Ordered_min_max_lattice
      ; Lattice.Bounded.Below.bottom := Kleene3.Law.truth.bottom |}
  ; Lattice.Bounded.above :=
      {| Lattice.Bounded.Above.lattice := Ordered_min_max_lattice
      ; Lattice.Bounded.Above.top := Kleene3.Law.truth.top |} |}.
