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
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module List. (* List *)

#[local]
Open Scope principia_list_scope.
#[local]
Open Scope principia_nat0_fast_scope.

Module Heterogeneous. (* List.Heterogeneous *)

(* The type of the first place of [types]; [\Falsum] where there is none, so
 * that nothing stands first in an empty list.
 *)
(* List.Heterogeneous.Head *)
(* [\List[\Universe] -> \Universe] *)
Definition Head := \fun (types : \List[\Universe]) .
  match types return \Universe with
  | []     => \Falsum
  | A :: _ => A
  end.

(* [types] without its first place; an empty [types] stays empty. *)
(* List.Heterogeneous.tail *)
(* [\List[\Universe] -> \List[\Universe]] *)
Definition tail := \fun (types : \List[\Universe]) .
  match types with
  | []          => []
  | _ :: types' => types'
  end.

(* [types] has no place. *)
(* List.Heterogeneous.Ended *)
(* [\List[\Universe] -> \Prop] *)
Definition Ended := \fun (types : \List[\Universe]) .
  match types with
  | []     => \Verum
  | _ :: _ => \Falsum
  end.

(* A list whose every place has a type of its own, the one [types] gives it:
 * empty where [types] is, else an element of the first type in front of a
 * list of the rest. [types] is the same in every constructor's result, so
 * that the type sits at the level of the types it holds.
 *)
(* List.Heterogeneous.T *)
Inductive T | (types : \List[\Universe]) : \Universe :=
  | Nil  : Ended types -> T types
  | Cons : Head types -> T (tail types) -> T types.

#[global]
Arguments Nil {types} & e.
#[global]
Arguments Cons {types} & a x.

#[export]
Abbreviation Heterogeneous := T.

(* A heterogeneous list written as a list is. *)
#[global]
Notation "[]" := (Nil I) (only parsing)
  : principia_list_heterogeneous_scope.

#[global]
Notation "a :: x" := (Cons a x) (only parsing)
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
  | []          => \fun (_ : Heterogeneous []) (i : Nat0) . None
  | A :: types' =>
      \fun (x : Heterogeneous (A :: types')) (i : Nat0) .
        match x with
        | Nil e     => match e with end
        | Cons a x' =>
            match i return Option (Element (A :: types') i) with
            | Nat0.Zero                        => Some a
            | Nat0.Positive Nat.One            => get (types := types') x' Nat0.Zero
            | Nat0.Positive (Nat.Successor i') => get (types := types') x' i'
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
  | []           => \fun (_ : Heterogeneous []) (y : Heterogeneous types2) . y
  | A :: types1' =>
      \fun (x : Heterogeneous (A :: types1')) (y : Heterogeneous types2) .
        match x with
        | Nil e     => match e with end
        | Cons a x' => Cons (types := A :: (types1' ++ types2)) a (concat (types1 := types1') x' y)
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
  | []           => \fun (z : Heterogeneous types2) . ((Nil (types := []) I) \product z)
  | A :: types1' =>
      \fun (z : Heterogeneous (A :: (types1' ++ types2))) .
        match z with
        | Nil e     => match e with end
        | Cons a z' =>
            match split (types1 := types1') (types2 := types2) z' with
            | x \product y => ((Cons (types := A :: types1') a x) \product y)
            end
        end
  end.

(* Whether [x] and [y] agree: their first elements by [first], and the rest by
 * [rest].
 *)
(* List.Heterogeneous.equal_to *)
(* [\forall {A : \Universe} {types : \List[\Universe]},
 *    (A -> A -> Bool) -> (Heterogeneous types -> Heterogeneous types -> Bool) ->
 *    Heterogeneous (A :: types) -> Heterogeneous (A :: types) -> Bool]
 *)
Definition equal_to := \fun {A : \Universe} {types : \List[\Universe]} (first : A -> A -> Bool)
                        (rest : Heterogeneous types -> Heterogeneous types -> Bool)
                        (x : Heterogeneous (A :: types)) (y : Heterogeneous (A :: types)) .
  match x return Bool with
  | Nil e     => match e with end
  | Cons a x' =>
      match y return Bool with
      | Nil e     => match e with end
      | Cons b y' => (first a b) \and (rest x' y')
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
      | Nil e     => match e with end
      | Cons a x' =>
          match x' with
          | Nil e    => match e with end
          | Cons b _ => (a \product b)
          end
      end.

End into. (* List.Heterogeneous.convert.into *)

Module from. (* List.Heterogeneous.convert.from *)

(* List.Heterogeneous.convert.from.product *)
(* [\forall {A : \Universe} {B : \Universe}, Product A B -> Heterogeneous (A :: B :: [])] *)
Definition product
  : \forall {A : \Universe} {B : \Universe}, Product A B -> Heterogeneous (A :: B :: [])
  := \fun {A : \Universe} {B : \Universe} (p : Product A B) .
      match p with
      | a \product b => Cons (types := A :: B :: []) a (Cons (types := B :: []) b (Nil (types := []) I))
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
  match &x with | e | a x' end.
  - match &e with end.
  - match &x' with | e | b x'' end.
    + match &e with end.
    + match &x'' with | e | c x''' end.
      * match &e with | end.
        quod idem est.
      * match &c with end.
Qed.

End product. (* List.Heterogeneous.Law.conversion.product *)

End conversion. (* List.Heterogeneous.Law.conversion *)

Module retrieval. (* List.Heterogeneous.Law.retrieval *)

(* List.Heterogeneous.Law.retrieval.first *)
Theorem first
  : \forall {A : \Universe} {types : \List[\Universe]} (a : A) (x : Heterogeneous types),
      get (types := A :: types) (a :: x)%list_heterogeneous Nat0.Zero = Some a.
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
    match &x with | e | a x' end.
    { match &e with end. }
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
    match &z with | e | a z' end.
    { match &e with end. }
    simpl.
    let proof h := &IH &z'.
    match (split (types1 := &types1') (types2 := &types2) &z') with | x y end.
    simpl &h |- *.
    leibniz &h in |- *.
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
    match &x with | e | a x' end.
    + match &e with | end.
      quod idem est.
    + match &a with end.
  - intros x y.
    match &x with | e | a x' end.
    { match &e with end. }
    simpl.
    leibniz (&IH &x' &y) in |- *.
    quod idem est.
Qed.

End inversion. (* List.Heterogeneous.Law.splitting.inversion *)

End splitting. (* List.Heterogeneous.Law.splitting *)

Module equality. (* List.Heterogeneous.Law.equality *)

(* List.Heterogeneous.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {types : \List[\Universe]} {CA : Comparable A}
      {CT : Comparable (Heterogeneous types)} (x : Heterogeneous (A :: types))
      (y : Heterogeneous (A :: types)),
      equal_to (==) (==) x y = true \Biconditional x = y.
Proof.
  intros A types CA CT x y.
  match &x with | e | a x' end.
  { match &e with end. }
  match &y with | e | b y' end.
  { match &e with end. }
  unfold equal_to in |- *.
  simpl &a, &b, &x', &y'.
  let proof ra := Setoid.Decidable.reflection &a &b.
  let proof rx
    : (&x' == &y') = true \Biconditional &x' = &y'
    := Setoid.Decidable.reflection &x' &y'.
  match (&a == &b) with | | end.
  - unfold (_ \and _) in |- *.
    let proof ea := modus aequans &ra, (Identity.reflexivity true).
    divide et impera.
    + intro e.
      let proof ex := modus aequans &rx, &e.
      leibniz
        -> &ea,
        -> &ex
        in |- *.
      quod idem est.
    + intro e.
      exue &e |- ea' ex.
      ipso (modus aequans &rx, &ex).
  - unfold (_ \and _) in |- *.
    divide et impera.
    + quod est absurdum.
    + intro e.
      exue &e |- ea ex.
      let proof t := modus aequans &ra, &ea.
      ex &t quodlibet.
Qed.

Module empty. (* List.Heterogeneous.Law.equality.empty *)

(* List.Heterogeneous.Law.equality.empty.reflection *)
Theorem reflection
  : \forall (x : Heterogeneous []) (y : Heterogeneous []), true = true \Biconditional x = y.
Proof.
  intros x y.
  match &x with | e | a x' end.
  - match &y with | e' | b y' end.
    + match &e with | end.
      match &e' with | end.
      divide et impera.
      * intro t.
        quod idem est.
      * intro t.
        quod idem est.
    + match &b with end.
  - match &a with end.
Qed.

End empty. (* List.Heterogeneous.Law.equality.empty *)

End equality. (* List.Heterogeneous.Law.equality *)

End Law. (* List.Heterogeneous.Law *)

End Heterogeneous. (* List.Heterogeneous *)

#[export]
Abbreviation Heterogeneous := Heterogeneous.T.

End List. (* List *)

Export (notations) List.Heterogeneous.

(* An empty heterogeneous list has one value. *)
#[export]
Instance List_Heterogeneous_empty_comparable
  : Comparable (List.Heterogeneous []%list) :=
  ({| Setoid.Decidable.equal_to :=
        \fun (_ : List.Heterogeneous []%list) (_ : List.Heterogeneous []%list) . true
    ; Setoid.Decidable.reflection := List.Heterogeneous.Law.equality.empty.reflection |}).

(* A heterogeneous list tells its values apart when its first type and the rest do. *)
#[export]
Instance List_Heterogeneous_comparable
  : \forall {A : \Universe} {types : \List[\Universe]} {CA : Comparable A}
      {CT : Comparable (List.Heterogeneous types)}, Comparable (List.Heterogeneous (A :: types)%list) :=
  \fun (A : \Universe) (types : \List[\Universe]) (CA : Comparable A)
    (CT : Comparable (List.Heterogeneous types)) .
    ({| Setoid.Decidable.equal_to := List.Heterogeneous.equal_to (==) (==)
      ; Setoid.Decidable.reflection := List.Heterogeneous.Law.equality.reflection |}).

(* The count is the number of types, which the type fixes. *)
#[export]
Instance List_Heterogeneous_sized
  : \forall {types : \List[\Universe]}, Sized (List.Heterogeneous types) :=
  \fun (types : \List[\Universe]) .
    ({| Sized.cardinality := \fun (_ : List.Heterogeneous types) . \cardinality types |}).
