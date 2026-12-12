(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Core.All.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.WF.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Base.Unit.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Derived.Support.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Module List. (* List *)

#[local]
Open Scope principia_list_scope.
#[local]
Open Scope principia_nat0_fast_scope.

Module Heterogeneous. (* List.Heterogeneous *)

(* A list whose every place has a type of its own, the one [types] gives it:
 * the n-ary product, a [Product] of the first element and the rest, ending in
 * [Unit].
 *)
(* List.Heterogeneous.T *)
(* [\List[\Universe] -> \Universe] *)
Fixpoint T (types : \List[\Universe]) : \Universe :=
  match types with
  | []          => Unit
  | A :: types' => Product A (T types')
  end.

#[export]
Abbreviation Heterogeneous := T.

(* Parsing only: the constructors are [Product]'s and [Unit]'s, which print by
 * their own notations everywhere else.
 *)
#[global]
Notation "[]" := Unit.introduction (only parsing)
  : principia_list_heterogeneous_scope.

#[global]
Notation "a :: x" := (a \product x) (only parsing)
  : principia_list_heterogeneous_scope.

(* The type at place [i], counted from [Nat0.Zero]; past the end it is [Unit],
 * a place where [get] answers [None].
 *)
(* List.Heterogeneous.Element *)
(* [\List[\Universe] -> Nat0 -> \Universe] *)
Fixpoint Element (types : \List[\Universe]) (i : Nat0) : \Universe :=
  match types with
  | []          => Unit
  | A :: types' =>
      match i with
      | Nat0.Zero                        => A
      | Nat0.Positive Nat.One            => Element types' Nat0.Zero
      | Nat0.Positive (Nat.Successor i') => Element types' i'
      end
  end.

(* The element at place [i], [None] past the end; the index is peeled as
 * [List.nth] peels it.
 *)
(* List.Heterogeneous.get *)
(* [\forall {types : \List[\Universe]},
 *    Heterogeneous types -> \forall (i : Nat0), Option (Element types i)]
 *)
Fixpoint get {types : \List[\Universe]}
  : Heterogeneous types -> \forall (i : Nat0), Option (Element types i) :=
  match types return Heterogeneous types -> \forall (i : Nat0), Option (Element types i) with
  | []          => \fun (_ : Unit) (i : Nat0) . None
  | A :: types' =>
      \fun (x : Product A (Heterogeneous types')) (i : Nat0) .
        match x with
        | a \product x' =>
            match i return Option (Element (A :: types') i) with
            | Nat0.Zero                        => Some a
            | Nat0.Positive Nat.One            => get x' Nat0.Zero
            | Nat0.Positive (Nat.Successor i') => get x' i'
            end
        end
  end.

(* List.Heterogeneous.concat *)
(* [\forall {types1 : \List[\Universe]} {types2 : \List[\Universe]},
 *    Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2)]
 *)
Fixpoint concat {types1 : \List[\Universe]} {types2 : \List[\Universe]}
  : Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2) :=
  match types1 return
    Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2) with
  | []           => \fun (_ : Unit) (y : Heterogeneous types2) . y
  | A :: types1' =>
      \fun (x : Product A (Heterogeneous types1')) (y : Heterogeneous types2) .
        match x with
        | a \product x' => (a \product (concat x' y))
        end
  end.

(* The inverse of [concat]: the first [\cardinality types1] places, and the rest. *)
(* List.Heterogeneous.split *)
(* [\forall {types1 : \List[\Universe]} {types2 : \List[\Universe]},
 *    Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2)]
 *)
Fixpoint split {types1 : \List[\Universe]} {types2 : \List[\Universe]}
  : Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2) :=
  match types1 return
    Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2) with
  | []           => \fun (z : Heterogeneous types2) . (Unit.introduction \product z)
  | A :: types1' =>
      \fun (z : Product A (Heterogeneous (types1' ++ types2))) .
        match z with
        | a \product z' =>
            match split (types1 := types1') (types2 := types2) z' with
            | x \product y => ((a \product x) \product y)
            end
        end
  end.

Module convert. (* List.Heterogeneous.convert *)

Module into. (* List.Heterogeneous.convert.into *)

(* List.Heterogeneous.convert.into.product *)
(* [\forall {A : \Universe} {B : \Universe}, Heterogeneous (A :: B :: []) -> Product A B] *)
Definition product
  : \forall {A : \Universe} {B : \Universe}, Heterogeneous (A :: B :: []) -> Product A B
  := \fun {A : \Universe} {B : \Universe} (x : Heterogeneous (A :: B :: [])) .
      match x with
      | a \product (b \product _) => (a \product b)
      end.

End into. (* List.Heterogeneous.convert.into *)

Module from. (* List.Heterogeneous.convert.from *)

(* List.Heterogeneous.convert.from.product *)
(* [\forall {A : \Universe} {B : \Universe}, Product A B -> Heterogeneous (A :: B :: [])] *)
Definition product
  : \forall {A : \Universe} {B : \Universe}, Product A B -> Heterogeneous (A :: B :: [])
  := \fun {A : \Universe} {B : \Universe} (p : Product A B) .
      match p with
      | a \product b =>
          (a \product (b \product Unit.introduction))
      end.

End from. (* List.Heterogeneous.convert.from *)

End convert. (* List.Heterogeneous.convert *)

Module Law. (* List.Heterogeneous.Law *)

Module conversion. (* List.Heterogeneous.Law.conversion *)

Module product. (* List.Heterogeneous.Law.conversion.product *)

(* List.Heterogeneous.Law.conversion.product.retraction *)
Theorem retraction
  : \forall {A : \Universe} {B : \Universe} (p : Product A B),
      convert.into.product (convert.from.product p) = p.
Proof.
  intros A B p.
  match &p with | a b end.
  quod idem est.
Qed.

(* List.Heterogeneous.Law.conversion.product.section *)
Theorem section
  : \forall {A : \Universe} {B : \Universe} (x : Heterogeneous (A :: B :: [])),
      convert.from.product (convert.into.product x) = x.
Proof.
  intros A B x.
  match &x with | a rest end.
  match &rest with | b u end.
  match &u with | end.
  quod idem est.
Qed.

End product. (* List.Heterogeneous.Law.conversion.product *)

End conversion. (* List.Heterogeneous.Law.conversion *)

Module retrieval. (* List.Heterogeneous.Law.retrieval *)

(* List.Heterogeneous.Law.retrieval.first *)
Theorem first
  : \forall {A : \Universe} {types : \List[\Universe]} (a : A) (x : Heterogeneous types),
      get (types := A :: types) (a \product x) Nat0.Zero = Some a.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* List.Heterogeneous.Law.retrieval.boundary *)
Theorem boundary
  : \forall {types : \List[\Universe]} (x : Heterogeneous types),
      get x (Nat0.Fast.convert.into.nat0 (\cardinality types)) = None.
Proof.
  intro types.
  match types with | | A types' by IH end per List.induction.
  - intro x.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    lemma cons
      : Nat0.Fast.convert.into.nat0 (\cardinality (&A :: &types'))
        = \increment (Nat0.Fast.convert.into.nat0 (\cardinality &types')).
    {
      ipso (Nat0.Fast.Law.conversion.incrementation (\cardinality &types')).
    }
    leibniz &cons in |- *.
    match (Nat0.Fast.convert.into.nat0 (\cardinality &types')) with | | p end.
    + simpl.
      ipso (&IH &x').
    + simpl.
      ipso (&IH &x').
Qed.

End retrieval. (* List.Heterogeneous.Law.retrieval *)

Module concatenation. (* List.Heterogeneous.Law.concatenation *)

Module inversion. (* List.Heterogeneous.Law.concatenation.inversion *)

(* List.Heterogeneous.Law.concatenation.inversion.splitting *)
Theorem splitting
  : \forall {types1 : \List[\Universe]} {types2 : \List[\Universe]} (z : Heterogeneous (types1 ++ types2)),
      concat (\pi_1 (split z)) (\pi_2 (split z)) = z.
Proof.
  intros types1 types2.
  match types1 with | | A types1' by IH end per List.induction.
  - intro z.
    quod idem est.
  - intro z.
    match &z with | a z' end.
    simpl.
    let proof h := &IH &z'.
    match (split (types1 := &types1') (types2 := &types2) &z') with | x y end.
    simpl &h |- *.
    leibniz &h in |- *.
    (* The two pairs differ only in how their second type is written,
     * [Heterogeneous (types1' ++ types2)] against its unfolding.
     *)
    quod idem est.
Qed.

End inversion. (* List.Heterogeneous.Law.concatenation.inversion *)

End concatenation. (* List.Heterogeneous.Law.concatenation *)

Module splitting. (* List.Heterogeneous.Law.splitting *)

Module inversion. (* List.Heterogeneous.Law.splitting.inversion *)

(* List.Heterogeneous.Law.splitting.inversion.concatenation *)
Theorem concatenation
  : \forall {types1 : \List[\Universe]} {types2 : \List[\Universe]}
      (x : Heterogeneous types1) (y : Heterogeneous types2),
      split (concat x y) = (x \product y).
Proof.
  intros types1 types2.
  match types1 with | | A types1' by IH end per List.induction.
  - intros x y.
    match &x with | end.
    quod idem est.
  - intros x y.
    match &x with | a x' end.
    simpl.
    leibniz (&IH &x' &y) in |- *.
    quod idem est.
Qed.

End inversion. (* List.Heterogeneous.Law.splitting.inversion *)

End splitting. (* List.Heterogeneous.Law.splitting *)

End Law. (* List.Heterogeneous.Law *)

End Heterogeneous. (* List.Heterogeneous *)

#[export]
Abbreviation Heterogeneous := Heterogeneous.T.

End List. (* List *)

Export (notations) List.Heterogeneous.
