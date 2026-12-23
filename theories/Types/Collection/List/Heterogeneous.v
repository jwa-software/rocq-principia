(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Projection.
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
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Membership.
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

(* A list whose every place has a type of its own, the one [types] gives it:
 * empty where [types] is, else an element of the first type in front of a
 * list of the rest. [types] is the same in every constructor's result, so
 * that the type sits at the level of the types it holds.
 *)
(* List.Heterogeneous.T *)
Inductive T | (types : \List[\Universe]) : \Universe :=
  | Nil  : List.Proposition.Empty types -> T types
  | Cons : Head types -> T (tail types) -> T types.

#[global]
Arguments Nil {types} & e.
#[global]
Arguments Cons {types} & a x.

#[export]
Abbreviation Heterogeneous := T.

(* A list of the types written out, one element only with a comma after it. *)
#[global]
Notation "\List.Heterogeneous[ x , y , .. , z ]" := (T (x :: (y :: .. (z :: []) ..)))
  (only parsing, x at level 200, y at level 200, z at level 200)
  : principia_type_scope.

#[global]
Notation "\List.Heterogeneous[ x , ]" := (T (x :: []))
  (only parsing, x at level 200)
  : principia_type_scope.

#[global]
Notation "\List.Heterogeneous[ ]" := (T [])
  (only parsing)
  : principia_type_scope.

#[global]
Notation "[]" := List.Nil
  (only parsing)
  : principia_list_heterogeneous_types_scope.

#[global]
Notation "a :: l" := (List.Cons a l)
  (only parsing)
  : principia_list_heterogeneous_types_scope.
#[global]
Notation "( :: )" := List.Cons (only parsing)
  : principia_list_heterogeneous_types_scope.

(* [types] itself, a list of types. *)
#[global]
Notation "\List.Heterogeneous[ types ]" := (T (types)%list_heterogeneous_types)
  (only parsing, types at level 200)
  : principia_type_scope.

(* A value written as a tuple, one element only with a comma after it; [a :: x] puts [a]
 * in front of the heterogeneous list [x].
 *)
#[global]
Notation "( x , y , .. , z )" := (Cons x (Cons y .. (Cons z (Nil \verum)) ..))
  (only parsing)
  : principia_list_heterogeneous_scope.

#[global]
Notation "( x , )" := (Cons x (Nil \verum))
  (only parsing)
  : principia_list_heterogeneous_scope.

#[global]
Notation "( )" := (Nil \verum)
  (only parsing)
  : principia_list_heterogeneous_scope.

#[global]
Notation "a :: x" := (Cons a x) (only parsing)
  : principia_list_heterogeneous_scope.
#[global]
Notation "( :: )" := Cons (only parsing)
  : principia_list_heterogeneous_scope.

#[export]
Instance List_Heterogeneous_emptiable
  : Emptiable \List.Heterogeneous[] :=
  ({| Emptiable.empty := List.Heterogeneous.Nil (types := []) \verum |}).

(* The type at place [i], counted from [Nat0.Zero]; past the end it is [Unit],
 * a place where [get] answers [None].
 *)
(* List.Heterogeneous.Element *)
(* [\Nat0 -> \List[\Universe] -> \Universe] *)
Fixpoint Element (i : \Nat0) (types : \List[\Universe]) {struct types} : \Universe :=
  match types with
  | []          => \Unit
  | A :: types' =>
      match i with
      | Nat0.Zero                        => A
      | Nat0.Positive Nat.One            => Element Nat0.Zero types'
      | Nat0.Positive (Nat.Successor i') => Element (i' \into \Nat0) types'
      end
  end.

(* The element at place [i], [None] past the end; the index is peeled as
 * [List.get] peels it.
 *)
(* List.Heterogeneous.get *)
(* [\forall {types : \List[\Universe]} (i : \Nat0),
 *    \List.Heterogeneous[types] -> Option (Element i types)]
 *)
Fixpoint get {types : \List[\Universe]}
  : \forall (i : \Nat0), \List.Heterogeneous[types] -> Option (Element i types) :=
  match types return \forall (i : \Nat0), \List.Heterogeneous[types] ->
    Option (Element i types) with
  | []          => \fun (i : \Nat0) (_ : \List.Heterogeneous[]) . None
  | A :: types' =>
      \fun (i : \Nat0) (x : \List.Heterogeneous[A :: types']) .
        match x with
        | Nil e     => match e with end
        | Cons a x' =>
            match i return Option (Element i (A :: types')) with
            | Nat0.Zero                        => Some a
            | Nat0.Positive Nat.One            => get (types := types') Nat0.Zero x'
            | Nat0.Positive (Nat.Successor i') => get (types := types') (i' \into \Nat0) x'
            end
        end
  end.

Module concat. (* List.Heterogeneous.concat *)

(* The types of a concatenation: those of [types1], then those of [types2]. *)
(* List.Heterogeneous.concat.types *)
(* [\List[\Universe] -> \List[\Universe] -> \List[\Universe]] *)
Fixpoint types (types1 : \List[\Universe]) (types2 : \List[\Universe]) : \List[\Universe] :=
  match types1 with
  | []           => types2
  | A :: types1' => A :: types types1' types2
  end.

End concat. (* List.Heterogeneous.concat *)

#[global]
Notation "types1 ++ types2" := (concat.types types1 types2)
  : principia_list_heterogeneous_types_scope.
#[global]
Notation "( ++ )" := concat.types (only parsing)
  : principia_list_heterogeneous_types_scope.

(* List.Heterogeneous.concat *)
(* [\forall {types1 : \List[\Universe]} {types2 : \List[\Universe]},
 *    \List.Heterogeneous[types1] -> \List.Heterogeneous[types2] -> \List.Heterogeneous[types1 ++
 *    types2]]
 *)
Fixpoint concat {types1 : \List[\Universe]} {types2 : \List[\Universe]}
  : \List.Heterogeneous[types1]
    -> \List.Heterogeneous[types2]
    -> \List.Heterogeneous[types1 ++ types2] :=
  match types1 return
    \List.Heterogeneous[types1]
      -> \List.Heterogeneous[types2]
      -> \List.Heterogeneous[types1 ++ types2] with
  | []           => (\right)
  | A :: types1' =>
      \fun (x : \List.Heterogeneous[A :: types1']) (y : \List.Heterogeneous[types2]) .
        match x with
        | Nil e     => match e with end
        | Cons a x' =>
            Cons (types := (A :: (types1' ++ types2))%list_heterogeneous_types) a (concat (types1 := types1') x' y)
        end
  end.

(* The inverse of [concat]: the first [\cardinality types1] places, and the rest. *)
(* List.Heterogeneous.split *)
(* [\forall {types1 : \List[\Universe]} {types2 : \List[\Universe]},
 *    \List.Heterogeneous[types1 ++ types2] -> (\List.Heterogeneous[types1]) \Product
 *    (\List.Heterogeneous[types2])]
 *)
Fixpoint split {types1 : \List[\Universe]} {types2 : \List[\Universe]}
  : \List.Heterogeneous[types1 ++ types2]
    -> (\List.Heterogeneous[types1]) \Product (\List.Heterogeneous[types2]) :=
  match types1 return
    \List.Heterogeneous[types1 ++ types2]
      -> (\List.Heterogeneous[types1]) \Product (\List.Heterogeneous[types2]) with
  | []           => \fun (z : \List.Heterogeneous[types2]) . ((Nil (types := []) \verum) \product z)
  | A :: types1' =>
      \fun (z : \List.Heterogeneous[A :: (types1' ++ types2)]) .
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
 *    (A -> A -> \Bool) -> (\List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Bool) ->
 *    \List.Heterogeneous[A :: types] -> \List.Heterogeneous[A :: types] -> \Bool]
 *)
Definition equal_to := \fun {A : \Universe} {types : \List[\Universe]} (first : A -> A -> \Bool)
                        (rest : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Bool)
                        (x : \List.Heterogeneous[A :: types])
                          (y : \List.Heterogeneous[A :: types]) .
  match x return \Bool with
  | Nil e     => match e with end
  | Cons a x' =>
      match y return \Bool with
      | Nil e     => match e with end
      | Cons b y' => (first a b) \and (rest x' y')
      end
  end.

Module hash. (* List.Heterogeneous.hash *)

(* The first element by [first], then the rest by [rest]. *)
(* List.Heterogeneous.hash.absorb *)
(* [\forall {A : \Universe} {types : \List[\Universe]} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> (\List.Heterogeneous[types] -> S -> S) ->
 *    \List.Heterogeneous[A :: types] -> S -> S]
 *)
Definition absorb := \fun {A : \Universe} {types : \List[\Universe]} {S : \Universe}
                    {Code : \Universe} {H : Hasher S Code} (first : A -> S -> S)
                    (rest : \List.Heterogeneous[types] -> S -> S)
                    (x : \List.Heterogeneous[A :: types]) (s : S) .
  match x return S with
  | Nil e     => match e with end
  | Cons a x' => rest x' (first a s)
  end.

End hash. (* List.Heterogeneous.hash *)

(* Lexicographic: the first elements by their order, the rests by theirs only
 * when the first elements are equal.
 *)
(* List.Heterogeneous.precedes *)
(* [\forall {A : \Universe} {types : \List[\Universe]} {EA : Comparable A} {RA : A -> A -> \Prop},
 *    Ordered RA ->
 *    \forall {ET : Comparable (\List.Heterogeneous[types])}
 *      {RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop},
 *    Ordered RT -> \List.Heterogeneous[A :: types] -> \List.Heterogeneous[A :: types] -> \Bool]
 *)
Definition precedes := \fun {A : \Universe} {types : \List[\Universe]}
                        {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
                        {ET : Comparable (\List.Heterogeneous[types])}
                        {RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop}
                          {OT : Ordered RT}
                        (x : \List.Heterogeneous[A :: types])
                          (y : \List.Heterogeneous[A :: types]) .
  match x return \Bool with
  | Nil e     => match e with end
  | Cons a x' =>
      match y return \Bool with
      | Nil e     => match e with end
      | Cons b y' =>
          match (a \precedes b) with
          | true  => true
          | false =>
              match (a == b) with
              | true  => (x' \precedes y')
              | false => false
              end
          end
      end
  end.

Module Proposition. (* List.Heterogeneous.Proposition *)

(* [x] precedes [y] when its first element precedes, or the first elements are
 * equal and its rest precedes.
 *)
(* List.Heterogeneous.Proposition.Precedes *)
(* [\forall {A : \Universe} {types : \List[\Universe]},
 *    (A -> A -> \Prop) -> (\List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop) ->
 *    \List.Heterogeneous[A :: types] -> \List.Heterogeneous[A :: types] -> \Prop]
 *)
Definition Precedes := \fun {A : \Universe} {types : \List[\Universe]} (RA : A -> A -> \Prop)
                      (RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop)
                      (x : \List.Heterogeneous[A :: types]) (y : \List.Heterogeneous[A :: types]) .
  match x return \Prop with
  | Nil e     => match e with end
  | Cons a x' =>
      match y return \Prop with
      | Nil e     => match e with end
      | Cons b y' => RA a b \Disjunction (a = b \Conjunction RT x' y')
      end
  end.

End Proposition. (* List.Heterogeneous.Proposition *)


(* List.Heterogeneous.List_Heterogeneous_into_product *)
#[export]
Instance List_Heterogeneous_into_product
  : \forall {A : \Universe} {B : \Universe}, \List.Heterogeneous[A, B] \Into A \Product B :=
  \fun (A : \Universe) (B : \Universe) .
    ({| Into.into :=
        \fun (x : \List.Heterogeneous[A, B]) .
          match x with
          | Nil e     => match e with end
          | Cons a x' =>
              match x' with
              | Nil e    => match e with end
              | Cons b _ => (a \product b)
              end
          end |}).

(* List.Heterogeneous.Product_into_list_heterogeneous *)
#[export]
Instance Product_into_list_heterogeneous
  : \forall {A : \Universe} {B : \Universe}, A \Product B \Into \List.Heterogeneous[A, B] :=
  \fun (A : \Universe) (B : \Universe) .
    ({| Into.into :=
        \fun (p : A \Product B) .
          match p return \List.Heterogeneous[A, B] with
          | a \product b => (a, b)%list_heterogeneous
          end |}).

(* The first element of [x]. *)
(* List.Heterogeneous.first *)
(* [\forall {A : \Universe} {types : \List[\Universe]}, \List.Heterogeneous[A :: types] -> A] *)
Definition first
  := \fun {A : \Universe} {types : \List[\Universe]} (x : \List.Heterogeneous[A :: types]) .
  match x return A with
  | Nil e    => match e with end
  | Cons a _ => a
  end.

(* [x] without its first element. *)
(* List.Heterogeneous.rest *)
(* [\forall {A : \Universe} {types : \List[\Universe]},
 *    \List.Heterogeneous[A :: types] -> \List.Heterogeneous[types]]
 *)
Definition rest
  := \fun {A : \Universe} {types : \List[\Universe]} (x : \List.Heterogeneous[A :: types]) .
  match x return \List.Heterogeneous[types] with
  | Nil e     => match e with end
  | Cons _ x' => x'
  end.

(* [x] with the element at place [i] made [b], an element of the type of that
 * place; past the end, [x] itself. The index is peeled as [get] peels it.
 *)
(* List.Heterogeneous.set *)
(* [\forall {types : \List[\Universe]} (i : \Nat0),
 *    Element i types -> \List.Heterogeneous[types] -> \List.Heterogeneous[types]]
 *)
Fixpoint set {types : \List[\Universe]}
  : \forall (i : \Nat0), Element i types -> \List.Heterogeneous[types] -> \List.Heterogeneous[types] :=
  match types return \forall (i : \Nat0), Element i types -> \List.Heterogeneous[types] ->
    \List.Heterogeneous[types] with
  | []          => \fun (i : \Nat0) (_ : Element i []) (x : \List.Heterogeneous[]) . x
  | A :: types' =>
      \fun (i : \Nat0) .
        match i return Element i (A :: types') -> \List.Heterogeneous[A :: types'] ->
          \List.Heterogeneous[A :: types'] with
        | Nat0.Zero                        =>
            \fun (b : A) (x : \List.Heterogeneous[A :: types']) .
              match x with
              | Nil e     => match e with end
              | Cons _ x' => Cons (types := A :: types') b x'
              end
        | Nat0.Positive Nat.One            =>
            \fun (b : Element Nat0.Zero types') (x : \List.Heterogeneous[A :: types']) .
              match x with
              | Nil e     => match e with end
              | Cons a x' => Cons (types := A :: types') a (set (types := types') Nat0.Zero b x')
              end
        | Nat0.Positive (Nat.Successor i') =>
            \fun (b : Element (i' \into \Nat0) types') (x : \List.Heterogeneous[A :: types']) .
              match x with
              | Nil e     => match e with end
              | Cons a x' =>
                  Cons (types := A :: types') a (set (types := types') (i' \into \Nat0) b x')
              end
        end
  end.

(* The type of the result is read first: it gives [types], which the type of [b] needs. *)
#[global]
Arguments set {types} & i b x.

Module Law. (* List.Heterogeneous.Law *)

Module conversion. (* List.Heterogeneous.Law.conversion *)

Module product. (* List.Heterogeneous.Law.conversion.product *)

(* List.Heterogeneous.Law.conversion.product.retraction *)
Theorem retraction
  : \forall {A : \Universe} {B : \Universe} (p : A \Product B),
      ((p \into \List.Heterogeneous[A, B]) \into (A \Product B)) = p.
Proof.
  intros A B p.
  match p with | a b end.
  quod idem est.
Qed.

(* List.Heterogeneous.Law.conversion.product.section *)
Theorem section
  : \forall {A : \Universe} {B : \Universe} (x : \List.Heterogeneous[A, B]),
      (x \into (A \Product B) \into \List.Heterogeneous[A, B]) = x.
Proof.
  intros A B x.
  match x with | e | a x' end.
  - match e with end.
  - match x' with | e | b x'' end.
    + match e with end.
    + match x'' with | e | c x''' end.
      * match e with | end.
        quod idem est.
      * match c with end.
Qed.

End product. (* List.Heterogeneous.Law.conversion.product *)

End conversion. (* List.Heterogeneous.Law.conversion *)

Module retrieval. (* List.Heterogeneous.Law.retrieval *)

(* List.Heterogeneous.Law.retrieval.first *)
Theorem first
  : \forall {A : \Universe} {types : \List[\Universe]} (a : A) (x : \List.Heterogeneous[types]),
      get (types := A :: types) Nat0.Zero (a :: x)%list_heterogeneous = Some a.
Proof.
  intros A types a x.
  quod idem est.
Qed.

Module case. (* List.Heterogeneous.Law.retrieval.case *)

Module recurrence. (* List.Heterogeneous.Law.retrieval.case.recurrence *)

(* List.Heterogeneous.Law.retrieval.case.recurrence.one *)
Theorem one
  : \forall {A : \Universe} {types : \List[\Universe]} (a : A) (x : \List.Heterogeneous[types]),
      get (types := A :: types) (Nat0.Positive Nat.One) (a :: x)%list_heterogeneous
      = get Nat0.Zero x.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* List.Heterogeneous.Law.retrieval.case.recurrence.successor *)
Theorem successor
  : \forall {A : \Universe} {types : \List[\Universe]} (i : \Nat) (a : A)
      (x : \List.Heterogeneous[types]),
      get (types := A :: types) (Nat0.Positive (Nat.Successor i)) (a :: x)%list_heterogeneous
      = get (i \into \Nat0) x.
Proof.
  intros A types i a x.
  quod idem est.
Qed.

End recurrence. (* List.Heterogeneous.Law.retrieval.case.recurrence *)

End case. (* List.Heterogeneous.Law.retrieval.case *)

(* List.Heterogeneous.Law.retrieval.boundary *)
Theorem boundary
  : \forall {types : \List[\Universe]} (x : \List.Heterogeneous[types]),
      get ((\cardinality types) \into \Nat0) x = None.
Proof.
  intro types.
  match types with | | A types' by IH end by List.induction.
  - intro x.
    quod idem est.
  - intro x.
    match x with | e | a x' end.
    { match e with end. }
    lemma cons
      : (\cardinality (A :: types')) \into \Nat0
        = \increment ((\cardinality types') \into \Nat0).
    {
      leibniz (List.Law.length.case.recurrence A types') in |- *.
      ipso (Nat0.Fast.Law.conversion.incrementation (\cardinality types')).
    }
    leibniz cons in |- *.
    match ((\cardinality types') \into \Nat0) with | | p end;
      simpl;
      ipso (IH x').
Qed.

End retrieval. (* List.Heterogeneous.Law.retrieval *)

Module concatenation. (* List.Heterogeneous.Law.concatenation *)

Module inversion. (* List.Heterogeneous.Law.concatenation.inversion *)

(* List.Heterogeneous.Law.concatenation.inversion.splitting *)
Theorem splitting
  : \forall {types1 : \List[\Universe]} {types2 : \List[\Universe]}
    (z : \List.Heterogeneous[types1 ++ types2]),
      concat (\pi_1 (split z)) (\pi_2 (split z)) = z.
Proof.
  intros types1 types2.
  match types1 with | | A types1' by IH end by List.induction.
  - intro z.
    quod idem est.
  - intro z.
    match z with | e | a z' end.
    { match e with end. }
    simpl.
    let proof h := IH z'.
    match (split (types1 := types1') (types2 := types2) z') with | x y end.
    simpl h |- *.
    leibniz h in |- *.
    quod idem est.
Qed.

End inversion. (* List.Heterogeneous.Law.concatenation.inversion *)

End concatenation. (* List.Heterogeneous.Law.concatenation *)

Module splitting. (* List.Heterogeneous.Law.splitting *)

Module inversion. (* List.Heterogeneous.Law.splitting.inversion *)

(* List.Heterogeneous.Law.splitting.inversion.concatenation *)
Theorem concatenation
  : \forall {types1 : \List[\Universe]} {types2 : \List[\Universe]}
      (x : \List.Heterogeneous[types1]) (y : \List.Heterogeneous[types2]),
      split (concat x y) = (x \product y).
Proof.
  intros types1 types2.
  match types1 with | | A types1' by IH end by List.induction.
  - intros x y.
    match x with | e | a x' end.
    + match e with | end.
      quod idem est.
    + match a with end.
  - intros x y.
    match x with | e | a x' end.
    { match e with end. }
    simpl.
    leibniz (IH x' y) in |- *.
    quod idem est.
Qed.

End inversion. (* List.Heterogeneous.Law.splitting.inversion *)

End splitting. (* List.Heterogeneous.Law.splitting *)

Module equality. (* List.Heterogeneous.Law.equality *)

(* List.Heterogeneous.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {types : \List[\Universe]} {CA : Comparable A}
      {CT : Comparable (\List.Heterogeneous[types])} (x : \List.Heterogeneous[A :: types])
      (y : \List.Heterogeneous[A :: types]),
      equal_to (==) (==) x y = true \Biconditional x = y.
Proof.
  intros A types CA CT x y.
  match x with | e | a x' end.
  { match e with end. }
  match y with | e | b y' end.
  { match e with end. }
  unfold equal_to in |- *.
  simpl a, b, x', y'.
  let proof ra := Setoid.Decidable.reflection a b.
  let proof rx
    : (x' == y') = true \Biconditional x' = y'
    := Setoid.Decidable.reflection x' y'.
  match (a == b) with | | end.
  - unfold (_ \and _) in |- *.
    let proof ea := modus aequans ra, (Identity.reflexivity true).
    divide et impera.
    + intro e.
      let proof ex := modus aequans rx, e.
      leibniz
        -> ea,
        -> ex
        in |- *.
      quod idem est.
    + intro e.
      exue e |- ea' ex.
      ipso (modus aequans rx, ex).
  - unfold (_ \and _) in |- *.
    divide et impera.
    + quod est absurdum.
    + intro e.
      exue e |- ea ex.
      let proof t := modus aequans ra, ea.
      ex t quodlibet.
Qed.

Module empty. (* List.Heterogeneous.Law.equality.empty *)

(* List.Heterogeneous.Law.equality.empty.reflection *)
Theorem reflection
  : \forall (x : \List.Heterogeneous[]) (y : \List.Heterogeneous[]),
      true = true \Biconditional x = y.
Proof.
  intros x y.
  match x with | e | a x' end.
  - match y with | e' | b y' end.
    + match e with | end.
      match e' with | end.
      divide et impera; intro t; quod idem est.
    + match b with end.
  - match a with end.
Qed.

End empty. (* List.Heterogeneous.Law.equality.empty *)

End equality. (* List.Heterogeneous.Law.equality *)

Module order. (* List.Heterogeneous.Law.order *)

Module strict. (* List.Heterogeneous.Law.order.strict *)

(* List.Heterogeneous.Law.order.strict.reflection *)
Theorem reflection
  : \forall {A : \Universe} {types : \List[\Universe]}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {ET : Comparable (\List.Heterogeneous[types])}
      {RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop} {OT : Ordered RT}
      (x : \List.Heterogeneous[A :: types]) (y : \List.Heterogeneous[A :: types]),
      precedes x y = true \Biconditional Proposition.Precedes RA RT x y.
Proof.
  intros A types EA RA OA ET RT OT x y.
  match x with | e | a x' end.
  { match e with end. }
  match y with | e | b y' end.
  { match e with end. }
  unfold precedes, Proposition.Precedes in |- *.
  simpl a, b, x', y' |- *.
  match (a \precedes b) with | true | false end |- c.
  - divide et impera.
    + intro t.
      disj (modus aequans (Ordered.reflection a b), c), _.
    + intro h.
      quod idem est.
  - match (a == b) with | true | false end |- d.
    + let proof e := modus aequans (Setoid.Decidable.reflection a b), d.
      divide et impera.
      * intro t.
        disj _, (e \conj (modus aequans (Ordered.reflection x' y'), t)).
      * intro h.
        match h : Disjunction with | introduction_left l | introduction_right r end.
        --
          let proof t := modus aequans (Ordered.reflection a b), l.
          leibniz c in t.
          ex t quodlibet.
        --
          match r : Conjunction with | introduction _ s end.
          ipso (modus aequans (Ordered.reflection x' y'), s).
    + divide et impera.
      * quod est absurdum.
      * intro h.
        match h : Disjunction with | introduction_left l | introduction_right r end.
        --
          let proof t := modus aequans (Ordered.reflection a b), l.
          leibniz c in t.
          ex t quodlibet.
        --
          match r : Conjunction with | introduction e _ end.
          let proof t := modus aequans (Setoid.Decidable.reflection a b), e.
          leibniz d in t.
          ex t quodlibet.
Qed.

(* List.Heterogeneous.Law.order.strict.irreflexivity *)
Theorem irreflexivity
  : \forall {A : \Universe} {types : \List[\Universe]}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {ET : Comparable (\List.Heterogeneous[types])}
      {RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop} {OT : Ordered RT}
      (x : \List.Heterogeneous[A :: types]),
      \neg (Proposition.Precedes RA RT x x).
Proof.
  intros A types EA RA OA ET RT OT x h.
  match x with | e | a x' end.
  { match e with end. }
  unfold Proposition.Precedes in h.
  simpl a, x'.
  match h : Disjunction with | introduction_left l | introduction_right r end.
  - ex (Ordered.irreflexivity a l) quodlibet.
  - match r : Conjunction with | introduction _ s end.
    ex (Ordered.irreflexivity x' s) quodlibet.
Qed.

(* List.Heterogeneous.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {A : \Universe} {types : \List[\Universe]}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {ET : Comparable (\List.Heterogeneous[types])}
      {RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop} {OT : Ordered RT}
      (x : \List.Heterogeneous[A :: types]) (y : \List.Heterogeneous[A :: types])
      (z : \List.Heterogeneous[A :: types]),
      Proposition.Precedes RA RT x y -> Proposition.Precedes RA RT y z -> Proposition.Precedes RA RT x z.
Proof.
  intros A types EA RA OA ET RT OT x y z h1 h2.
  match x with | e | a1 x1 end.
  { match e with end. }
  match y with | e | a2 x2 end.
  { match e with end. }
  match z with | e | a3 x3 end.
  { match e with end. }
  unfold Proposition.Precedes in h1, h2 |- *.
  simpl a1, a2, a3, x1, x2, x3.
  match h1 : Disjunction with | introduction_left l1 | introduction_right r1 end;
    match h2 : Disjunction with | introduction_left l2 | introduction_right r2 end.
  - disj (Ordered.transitivity a1 a2 a3 l1 l2), _.
  - match r2 : Conjunction with | introduction e23 _ end.
    leibniz e23 in l1.
    disj l1, _.
  - match r1 : Conjunction with | introduction e12 _ end.
    leibniz (symm e12) in l2.
    disj l2, _.
  - match r1 : Conjunction with | introduction e12 s12 end.
    match r2 : Conjunction with | introduction e23 s23 end.
    disj _, ((trans e12, e23) \conj (Ordered.transitivity x1 x2 x3 s12 s23)).
Qed.

(* List.Heterogeneous.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall {A : \Universe} {types : \List[\Universe]}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {ET : Comparable (\List.Heterogeneous[types])}
      {RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop} {OT : Ordered RT}
      (x : \List.Heterogeneous[A :: types]) (y : \List.Heterogeneous[A :: types]),
      Proposition.Precedes RA RT x y \Disjunction x = y \Disjunction Proposition.Precedes RA RT y x.
Proof.
  intros A types EA RA OA ET RT OT x y.
  match x with | e | a1 x1 end.
  { match e with end. }
  match y with | e | a2 x2 end.
  { match e with end. }
  unfold Proposition.Precedes in |- *.
  simpl a1, a2, x1, x2.
  match (Ordered.trichotomy a1 a2) : Disjunction with
  | introduction_left l | introduction_right rest
  end.
  - disj (l \disj _), _.
  - match &rest : Disjunction with | introduction_left e | introduction_right g end.
    + leibniz e in |- *.
      match (Ordered.trichotomy x1 x2) : Disjunction with
      | introduction_left l | introduction_right rest'
      end.
      * disj (_ \disj ((refl a2) \conj l)), _.
      * match rest' : Disjunction with | introduction_left e' | introduction_right g' end.
        --
          leibniz e' in |- *.
          ipso (_ \disj ((refl (Cons (types := A :: types) a2 x2)) \disj _)).
        -- ipso (_ \disj (_ \disj (_ \disj ((refl a2) \conj g')))).
    + ipso (_ \disj (_ \disj (g \disj _))).
Qed.

(* Two heterogeneous lists whose first elements differ are ordered by those alone. *)
(* List.Heterogeneous.Law.order.strict.precedence *)
Theorem precedence
  : \forall {A : \Universe} {types : \List[\Universe]}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {ET : Comparable (\List.Heterogeneous[types])}
      {RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop} {OT : Ordered RT}
      (a : A) (b : A) (x : \List.Heterogeneous[types]) (y : \List.Heterogeneous[types]),
      (a \precedes b) = true ->
      precedes (a :: x)%list_heterogeneous (b :: y)%list_heterogeneous = true.
Proof.
  intros A types EA RA OA ET RT OT a b x y h.
  unfold precedes in |- *.
  simpl.
  leibniz h in |- *.
  quod idem est.
Qed.

End strict. (* List.Heterogeneous.Law.order.strict *)

Module empty. (* List.Heterogeneous.Law.order.empty *)

Module strict. (* List.Heterogeneous.Law.order.empty.strict *)

(* List.Heterogeneous.Law.order.empty.strict.reflection *)
Theorem reflection
  : \forall (x : \List.Heterogeneous[]) (y : \List.Heterogeneous[]),
      false = true \Biconditional \Falsum.
Proof.
  intros x y.
  divide et impera; quod est absurdum.
Qed.

(* List.Heterogeneous.Law.order.empty.strict.irreflexivity *)
Theorem irreflexivity
  : \forall (x : \List.Heterogeneous[]), \neg \Falsum.
Proof.
  quod est absurdum.
Qed.

(* List.Heterogeneous.Law.order.empty.strict.transitivity *)
Theorem transitivity
  : \forall (x : \List.Heterogeneous[]) (y : \List.Heterogeneous[]) (z : \List.Heterogeneous[]),
      \Falsum -> \Falsum -> \Falsum.
Proof.
  quod est absurdum.
Qed.

(* List.Heterogeneous.Law.order.empty.strict.trichotomy *)
Theorem trichotomy
  : \forall (x : \List.Heterogeneous[]) (y : \List.Heterogeneous[]),
      \Falsum \Disjunction x = y \Disjunction \Falsum.
Proof.
  intros x y.
  match x with | e | a x' end.
  - match y with | e' | b y' end.
    + match e with | end.
      match e' with | end.
      ipso (_ \disj ((refl (Nil (types := []) \verum)) \disj _)).
    + match b with end.
  - match a with end.
Qed.

End strict. (* List.Heterogeneous.Law.order.empty.strict *)

End empty. (* List.Heterogeneous.Law.order.empty *)

End order. (* List.Heterogeneous.Law.order *)

Module projection. (* List.Heterogeneous.Law.projection *)

(* List.Heterogeneous.Law.projection.first *)
Theorem first
  : \forall {A : \Universe} {types : \List[\Universe]} (a : A) (x : \List.Heterogeneous[types]),
      List.Heterogeneous.first (types := types) (a :: x)%list_heterogeneous = a.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* List.Heterogeneous.Law.projection.rest *)
Theorem rest
  : \forall {A : \Universe} {types : \List[\Universe]} (a : A) (x : \List.Heterogeneous[types]),
      List.Heterogeneous.rest (A := A) (a :: x)%list_heterogeneous = x.
Proof.
  intros A types a x.
  quod idem est.
Qed.

(* A list of one place or more is its first element in front of the rest. *)
(* List.Heterogeneous.Law.projection.surjectivity *)
Theorem surjectivity
  : \forall {A : \Universe} {types : \List[\Universe]} (x : \List.Heterogeneous[A :: types]),
      Cons (types := (A :: types)%list) (List.Heterogeneous.first x) (List.Heterogeneous.rest x)
      = x.
Proof.
  intros A types x.
  match x with | e | a x' end.
  - match e with end.
  - unfold List.Heterogeneous.first, List.Heterogeneous.rest in |- *.
    quod idem est.
Qed.

End projection. (* List.Heterogeneous.Law.projection *)

Module setting. (* List.Heterogeneous.Law.setting *)

(* The place just set holds the new element; past the end nothing is there to read. *)
(* List.Heterogeneous.Law.setting.retrieval *)
Theorem retrieval
  : \forall {types : \List[\Universe]} (i : \Nat0) (b : Element i types)
      (x : \List.Heterogeneous[types]),
      get i (set i b x) = ((\left) b) \map (get i x).
Proof.
  intro types.
  match types with | | A types' by IH end by List.induction.
  - intros i b x.
    quod idem est.
  - intros i b x.
    match x with | e | a x' end.
    { match e with end. }
    match i with | | p end.
    + quod idem est.
    + match p with | | p' end.
      * ipso (IH Nat0.Zero b x').
      * ipso (IH (p' \into \Nat0) b x').
Qed.

End setting. (* List.Heterogeneous.Law.setting *)

End Law. (* List.Heterogeneous.Law *)

End Heterogeneous. (* List.Heterogeneous *)

#[export]
Abbreviation Heterogeneous := Heterogeneous.T.

End List. (* List *)

Export (notations) List.Heterogeneous.

#[export]
Existing Instance List.Heterogeneous.List_Heterogeneous_into_product.
#[export]
Existing Instance List.Heterogeneous.Product_into_list_heterogeneous.
#[export]
Existing Instance List.Heterogeneous.List_Heterogeneous_emptiable.

(* An empty heterogeneous list has one value. *)
#[export]
Instance List_Heterogeneous_empty_comparable
  : Comparable (\List.Heterogeneous[]) :=
  ({| Setoid.Decidable.equal_to :=
        \fun (_ : \List.Heterogeneous[]) (_ : \List.Heterogeneous[]) . true
    ; Setoid.Decidable.reflection := List.Heterogeneous.Law.equality.empty.reflection |}).

(* A heterogeneous list tells its values apart when its first type and the rest do. *)
#[export]
Instance List_Heterogeneous_comparable
  : \forall {A : \Universe} {types : \List[\Universe]} {CA : Comparable A}
      {CT : Comparable (\List.Heterogeneous[types])}, Comparable
        (\List.Heterogeneous[A :: types]) :=
  \fun (A : \Universe) (types : \List[\Universe]) (CA : Comparable A)
    (CT : Comparable (\List.Heterogeneous[types])) .
    ({| Setoid.Decidable.equal_to := List.Heterogeneous.equal_to (==) (==)
      ; Setoid.Decidable.reflection := List.Heterogeneous.Law.equality.reflection |}).

(* An empty heterogeneous list carries nothing, so no bit is read. *)
#[export]
Instance List_Heterogeneous_empty_hash
  : Hash (\List.Heterogeneous[]) :=
  ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code)
        (_ : \List.Heterogeneous[]) . (\identity) |}).

(* A heterogeneous list is read its first element first, then the rest. *)
#[export]
Instance List_Heterogeneous_hash
  : \forall {A : \Universe} {types : \List[\Universe]} {XA : Hash A}
      {XT : Hash (\List.Heterogeneous[types])}, Hash (\List.Heterogeneous[A :: types]) :=
  \fun (A : \Universe) (types : \List[\Universe]) (XA : Hash A)
    (XT : Hash (\List.Heterogeneous[types])) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
          List.Heterogeneous.hash.absorb Hash.absorb Hash.absorb |}).

(* An empty heterogeneous list has one value, so its strict order never holds. *)
#[export]
Instance List_Heterogeneous_empty_ordered
  : Ordered (\fun (_ : \List.Heterogeneous[]) (_ : \List.Heterogeneous[]) . \Falsum) :=
  ({| Ordered.precedes      :=
        \fun (_ : \List.Heterogeneous[]) (_ : \List.Heterogeneous[]) . false
    ; Ordered.reflection    := List.Heterogeneous.Law.order.empty.strict.reflection
    ; Ordered.irreflexivity := List.Heterogeneous.Law.order.empty.strict.irreflexivity
    ; Ordered.transitivity  := List.Heterogeneous.Law.order.empty.strict.transitivity
    ; Ordered.trichotomy    := List.Heterogeneous.Law.order.empty.strict.trichotomy |}).

(* A heterogeneous list is ordered lexicographically when its first type and the rest are. *)
#[export]
Instance List_Heterogeneous_ordered
  : \forall {A : \Universe} {types : \List[\Universe]}
      {EA : Comparable A} {RA : A -> A -> \Prop} {OA : Ordered RA}
      {ET : Comparable (\List.Heterogeneous[types])}
      {RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop} {OT : Ordered RT},
      Ordered (List.Heterogeneous.Proposition.Precedes RA RT) :=
  \fun (A : \Universe) (types : \List[\Universe])
    (EA : Comparable A) (RA : A -> A -> \Prop) (OA : Ordered RA)
    (ET : Comparable (\List.Heterogeneous[types]))
    (RT : \List.Heterogeneous[types] -> \List.Heterogeneous[types] -> \Prop) (OT : Ordered RT) .
    ({| Ordered.precedes      := List.Heterogeneous.precedes
      ; Ordered.reflection    := List.Heterogeneous.Law.order.strict.reflection
      ; Ordered.irreflexivity := List.Heterogeneous.Law.order.strict.irreflexivity
      ; Ordered.transitivity  := List.Heterogeneous.Law.order.strict.transitivity
      ; Ordered.trichotomy    := List.Heterogeneous.Law.order.strict.trichotomy |}).

(* The count is the number of types, which the type fixes. *)
#[export]
Instance List_Heterogeneous_sized
  : \forall {types : \List[\Universe]}, Sized (\List.Heterogeneous[types]) :=
  \fun (types : \List[\Universe]) .
    ({| Sized.cardinality := (\left) (\cardinality types) |}).
