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
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

Module List. (* List *)

Local Open Scope principia_list_scope.
Local Open Scope principia_nat0_fast_scope.
Local Open Scope principia_bool_scope.
Local Open Scope principia_container_scope.

Module Heterogeneous. (* List.Heterogeneous *)

(* A list whose every place has a type of its own, the one [types] gives it:
 * the n-ary product, a [Product] of the first element and the rest, ending in
 * [Unit].
 *)
(* List.Heterogeneous.T *)
(* [List Type -> Type] *)
Fixpoint T (types : List Type) : Type :=
  match types with
  | []          => Unit
  | A :: types' => Product A (T types')
  end.

Abbreviation Heterogeneous := T.

(* Parsing only: the constructors are [Product]'s and [Unit]'s, which print by
 * their own notations everywhere else.
 *)
Notation "[]" := Unit.introduction (only parsing)
  : principia_list_heterogeneous_scope.

Notation "a :: x" := (Product.introduction a x) (only parsing)
  : principia_list_heterogeneous_scope.

(* The type at place [i], counted from [Nat0.Zero]; past the end it is [Unit],
 * a place where [get] answers [None].
 *)
(* List.Heterogeneous.Element *)
(* [List Type -> Nat0 -> Type] *)
Fixpoint Element (types : List Type) (i : Nat0) : Type :=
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
(* [forall {types : List Type},
 *    Heterogeneous types -> forall (i : Nat0), Option (Element types i)]
 *)
Fixpoint get {types : List Type}
  : Heterogeneous types -> forall (i : Nat0), Option (Element types i) :=
  match types return Heterogeneous types -> forall (i : Nat0), Option (Element types i) with
  | []          => fun (_ : Unit) (i : Nat0) . None
  | A :: types' =>
      fun (x : Product A (Heterogeneous types')) (i : Nat0) .
        match x with
        | Product.introduction a x' =>
            match i return Option (Element (A :: types') i) with
            | Nat0.Zero                        => Some a
            | Nat0.Positive Nat.One            => get x' Nat0.Zero
            | Nat0.Positive (Nat.Successor i') => get x' i'
            end
        end
  end.

(* List.Heterogeneous.concat *)
(* [forall {types1 : List Type} {types2 : List Type},
 *    Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2)]
 *)
Fixpoint concat {types1 : List Type} {types2 : List Type}
  : Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2) :=
  match types1 return
    Heterogeneous types1 -> Heterogeneous types2 -> Heterogeneous (types1 ++ types2) with
  | []           => fun (_ : Unit) (y : Heterogeneous types2) . y
  | A :: types1' =>
      fun (x : Product A (Heterogeneous types1')) (y : Heterogeneous types2) .
        match x with
        | Product.introduction a x' => Product.introduction a (concat x' y)
        end
  end.

(* The inverse of [concat]: the first [length types1] places, and the rest. *)
(* List.Heterogeneous.split *)
(* [forall {types1 : List Type} {types2 : List Type},
 *    Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2)]
 *)
Fixpoint split {types1 : List Type} {types2 : List Type}
  : Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2) :=
  match types1 return
    Heterogeneous (types1 ++ types2) -> Product (Heterogeneous types1) (Heterogeneous types2) with
  | []           => fun (z : Heterogeneous types2) . Product.introduction Unit.introduction z
  | A :: types1' =>
      fun (z : Product A (Heterogeneous (types1' ++ types2))) .
        match z with
        | Product.introduction a z' =>
            match split (types1 := types1') (types2 := types2) z' with
            | Product.introduction x y => Product.introduction (Product.introduction a x) y
            end
        end
  end.

Module convert. (* List.Heterogeneous.convert *)

Module into. (* List.Heterogeneous.convert.into *)

(* List.Heterogeneous.convert.into.product *)
(* [forall {A : Type} {B : Type}, Heterogeneous (A :: B :: []) -> Product A B] *)
Definition product
  : forall {A : Type} {B : Type}, Heterogeneous (A :: B :: []) -> Product A B
  := fun {A : Type} {B : Type} (x : Heterogeneous (A :: B :: [])) .
       match x with
       | Product.introduction a (Product.introduction b _) => Product.introduction a b
       end.

End into. (* List.Heterogeneous.convert.into *)

Module from. (* List.Heterogeneous.convert.from *)

(* List.Heterogeneous.convert.from.product *)
(* [forall {A : Type} {B : Type}, Product A B -> Heterogeneous (A :: B :: [])] *)
Definition product
  : forall {A : Type} {B : Type}, Product A B -> Heterogeneous (A :: B :: [])
  := fun {A : Type} {B : Type} (p : Product A B) .
       match p with
       | Product.introduction a b =>
           Product.introduction a (Product.introduction b Unit.introduction)
       end.

End from. (* List.Heterogeneous.convert.from *)

End convert. (* List.Heterogeneous.convert *)

Module Law. (* List.Heterogeneous.Law *)

Module conversion. (* List.Heterogeneous.Law.conversion *)

Module product. (* List.Heterogeneous.Law.conversion.product *)

(* List.Heterogeneous.Law.conversion.product.retraction *)
Theorem retraction
  : forall {A : Type} {B : Type} (p : Product A B),
      convert.into.product (convert.from.product p) = p.
Proof.
  intros A B p.
  match &p with | a b end.
  quod idem est.
Qed.

(* List.Heterogeneous.Law.conversion.product.section *)
Theorem section
  : forall {A : Type} {B : Type} (x : Heterogeneous (A :: B :: [])),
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
  : forall {A : Type} {types : List Type} (a : A) (x : Heterogeneous types),
      get (types := A :: types) (Product.introduction a x) Nat0.Zero = Some a.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* List.Heterogeneous.Law.retrieval.boundary *)
Theorem boundary
  : forall {types : List Type} (x : Heterogeneous types),
      get x (Nat0.Fast.convert.into.nat0 (List.length types)) = None.
Proof.
  intro types.
  match types with | | A types' by IH end per List.induction.
  - intro x.
    quod idem est.
  - intro x.
    match &x with | a x' end.
    lemma cons
      : Nat0.Fast.convert.into.nat0 (List.length (&A :: &types'))
        = Nat0.increment (Nat0.Fast.convert.into.nat0 (List.length &types')).
    {
      ipso (Nat0.Fast.Law.conversion.incrementation (List.length &types')).
    }
    leibniz &cons in |- *.
    match (Nat0.Fast.convert.into.nat0 (List.length &types')) with | | p end.
    + simpl in |- *.
      ipso (&IH &x').
    + simpl in |- *.
      ipso (&IH &x').
Qed.

End retrieval. (* List.Heterogeneous.Law.retrieval *)

Module concatenation. (* List.Heterogeneous.Law.concatenation *)

Module inversion. (* List.Heterogeneous.Law.concatenation.inversion *)

(* List.Heterogeneous.Law.concatenation.inversion.splitting *)
Theorem splitting
  : forall {types1 : List Type} {types2 : List Type} (z : Heterogeneous (types1 ++ types2)),
      concat (Product.first (split z)) (Product.second (split z)) = z.
Proof.
  intros types1 types2.
  match types1 with | | A types1' by IH end per List.induction.
  - intro z.
    quod idem est.
  - intro z.
    match &z with | a z' end.
    simpl in |- *.
    let proof h := &IH &z'.
    match (split (types1 := &types1') (types2 := &types2) &z') with | x y end.
    simpl in &h |- *.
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
  : forall {types1 : List Type} {types2 : List Type}
      (x : Heterogeneous types1) (y : Heterogeneous types2),
      split (concat x y) = Product.introduction x y.
Proof.
  intros types1 types2.
  match types1 with | | A types1' by IH end per List.induction.
  - intros x y.
    match &x with | end.
    quod idem est.
  - intros x y.
    match &x with | a x' end.
    simpl in |- *.
    leibniz (&IH &x' &y) in |- *.
    quod idem est.
Qed.

End inversion. (* List.Heterogeneous.Law.splitting.inversion *)

End splitting. (* List.Heterogeneous.Law.splitting *)

End Law. (* List.Heterogeneous.Law *)

End Heterogeneous. (* List.Heterogeneous *)

Abbreviation Heterogeneous := Heterogeneous.T.

End List. (* List *)

Export (notations) List.Heterogeneous.
