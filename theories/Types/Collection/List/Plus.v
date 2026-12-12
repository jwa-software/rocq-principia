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
From Principia Require Import Tactic.UNFOLD.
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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module List. (* List *)

#[local]
Open Scope principia_list_scope.
#[local]
Open Scope principia_nat0_fast_scope.

Module Plus. (* List.Plus *)

(* A non-empty list: one element, or one element in front of a non-empty
 * list. It differs from [List] in one constructor: where a list ends with
 * [Nil], this ends with an element, so every value has a first element and
 * the operations that read one are total.
 *
 * The name is that of the Kleene plus. Over an alphabet [A], [A*] (the
 * Kleene star) is every word of zero letters or more, and [A+] every word
 * of one letter or more, the empty word left out. [\List[A]] is the first,
 * so the type of the second is [List.Plus A], written [List+ A].
 *)
(* List.Plus.T *)
Inductive T (A : \Universe) : \Universe :=
  | Singleton : A -> T A
  | Cons : A -> T A -> T A.

#[global]
Arguments Singleton {A} a.
#[global]
Arguments Cons {A} a x.

#[export]
Abbreviation Plus := T.

(* [List.Plus A] with its argument in brackets. *)
#[global]
Notation "\List.Plus[ A ]" := (T A) (only parsing, A at level 200)
  : principia_type_scope.

(* [List] gives the same token its own meaning in [principia_list_scope]; a scope
 * or a delimiter says which is meant.
 *)
#[global]
Notation "a :: x" := (Cons a x)
  : principia_list_plus_scope.

(* [ [a] ] is the list of that one element, so a literal ends where [List]'s
 * ends with [ [] ]: [ a :: b :: [c] ] against [ a :: b :: c :: [] ]. The
 * brackets are a closed token and take no level, as [ [] ] does not.
 *)
#[global]
Notation "[ a ]" := (Singleton a)
  : principia_list_plus_scope.

(* Both scopes are open; this type's own, opened later, wins where a token is
 * in both, so the [List] readings below carry [%list].
 *)
#[local]
Open Scope principia_list_scope.
#[local]
Open Scope principia_list_plus_scope.

(* The eliminator that [match ... per] takes, written out. *)
(* List.Plus.induction *)
Definition induction
  : \forall (A : \Universe) (P : \List.Plus[A] -> \Prop),
      (\forall (a : A), P (Singleton a)) ->
      (\forall (a : A) (x : \List.Plus[A]), P x -> P (Cons a x)) ->
      (\forall (x : \List.Plus[A]), P x)
  := \fun (A : \Universe) (P : \List.Plus[A] -> \Prop)
      (base : \forall (a : A), P (Singleton a))
      (step : \forall (a : A) (x : \List.Plus[A]), P x -> P (Cons a x)) .
      fix go (x : \List.Plus[A]) : P x :=
        match x with
        | Singleton a     => base a
        | Cons a x' => step a x' (go x')
        end.

(* List.Plus.head *)
(* [\forall {A : \Universe}, \List.Plus[A] -> A] *)
Definition head := \fun {A : \Universe} (x : \List.Plus[A]) .
  match x with
  | Singleton a   => a
  | Cons a _ => a
  end.

(* List.Plus.last *)
(* [\forall {A : \Universe}, \List.Plus[A] -> A] *)
Fixpoint last {A : \Universe} (x : \List.Plus[A]) : A :=
  match x with
  | Singleton a    => a
  | Cons _ x' => last x'
  end.

(* The count is a [Nat.Fast] rather than a [Nat0.Fast]: no value of this type
 * holds nothing, so the zero would name a case that cannot arise.
 *)
(* List.Plus.length *)
(* [\forall {A : \Universe}, \List.Plus[A] -> Nat.Fast] *)
Fixpoint length {A : \Universe} (x : \List.Plus[A]) : Nat.Fast :=
  match x with
  | Singleton _    => Nat.Fast.Unity
  | Cons _ x' => \increment (length x')
  end.

(* The count is a [Nat.Fast], which [Sized] takes as the positive case of a
 * [Nat0.Fast]: the class has to admit an empty container, this type
 * never is one.
 *)
#[export]
Instance List_Plus_sized
  : \forall {A : \Universe}, Sized \List.Plus[A] :=
  \fun (A : \Universe) .
    ({| Sized.cardinality :=
          \fun (x : \List.Plus[A]) .
            length x |}).

Module convert. (* List.Plus.convert *)

Module into. (* List.Plus.convert.into *)

(* The forgetful map into [List]: every operation of [List] is reachable
 * through it, and a law proved there transports along it.
 *)
(* List.Plus.convert.into.list *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List[A]] *)
Fixpoint list {A : \Universe} (x : \List.Plus[A]) : \List[A] :=
  match x with
  | Singleton a    => (a :: [])%list
  | Cons a x' => (a :: list x')%list
  end.

End into. (* List.Plus.convert.into *)

End convert. (* List.Plus.convert *)

(* Joining two non-empty lists needs no empty case: the left one runs out
 * at an element, which is put in front of the right one.
 *)
(* List.Plus.concat *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List.Plus[A] -> \List.Plus[A]] *)
Fixpoint concat {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A])
  : \List.Plus[A] :=
  match x with
  | Singleton a    => a :: y
  | Cons a x' => a :: concat x' y
  end.

#[global]
Notation "x ++ y" := (concat x y)
  : principia_list_plus_scope.

(* List.Plus.reverse *)
(* [\forall {A : \Universe}, \List.Plus[A] -> \List.Plus[A]] *)
Fixpoint reverse {A : \Universe} (x : \List.Plus[A]) : \List.Plus[A] :=
  match x with
  | Singleton a    => Singleton a
  | Cons a x' => reverse x' ++ Singleton a
  end.

(* Membership, defined by recursion into [\Prop]: at [Singleton b] there is one
 * element to be equal to, and at [Cons b x'] either that one or a member
 * of the rest.
 *)
(* List.Plus.Contains *)
(* [\forall {A : \Universe}, A -> \List.Plus[A] -> \Prop] *)
Fixpoint Contains {A : \Universe} (a : A) (x : \List.Plus[A]) : \Prop :=
  match x with
  | Singleton b    => a = b
  | Cons b x' => a = b \Disjunction Contains a x'
  end.

(* As for [List], the laws below read membership through [Container]. *)
#[export]
Instance List_Plus_container
  : \forall {A : \Universe}, Container \List.Plus[A] A :=
  \fun (A : \Universe) . ({| Container.Contains := @Contains A |}).

(* List.Plus.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> \List.Plus[A] -> \List.Plus[B]] *)
Fixpoint map {A : \Universe} {B : \Universe} (f : A -> B) (x : \List.Plus[A])
  : \List.Plus[B] :=
  match x with
  | Singleton a    => Singleton (f a)
  | Cons a x' => f a :: map f x'
  end.

Module maximum. (* List.Plus.maximum *)

(* The greatest element under [ordering], with no [Option] around it: every value
 * of this type carries one. [ordering a b] answers whether [a] may precede [b],
 * as it does for [List.insert.by'] and [List.sort.insertion.by'].
 *)
(* List.Plus.maximum.by' *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> \List.Plus[A] -> A] *)
Fixpoint by' {A : \Universe} (ordering : A -> A -> Bool) (x : \List.Plus[A]) : A :=
  match x with
  | Singleton a    => a
  | Cons a x' =>
      match ordering a (by' ordering x') with
      | true  => by' ordering x'
      | false => a
      end
  end.

End maximum. (* List.Plus.maximum *)

(* The greatest element of [x] by the order of the elements. *)
(* List.Plus.maximum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> A]
 *)
Definition maximum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : \List.Plus[A]) .
  maximum.by' (\precedes_or_equal_to) x.

Module minimum. (* List.Plus.minimum *)

(* List.Plus.minimum.by' *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> \List.Plus[A] -> A] *)
Fixpoint by' {A : \Universe} (ordering : A -> A -> Bool) (x : \List.Plus[A]) : A :=
  match x with
  | Singleton a    => a
  | Cons a x' =>
      match ordering a (by' ordering x') with
      | true  => a
      | false => by' ordering x'
      end
  end.

End minimum. (* List.Plus.minimum *)

(* The least element of [x] by the order of the elements. *)
(* List.Plus.minimum *)
(* [\forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop},
 *    Ordered R -> \List.Plus[A] -> A]
 *)
Definition minimum
  := \fun {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R} (x : \List.Plus[A]) .
  minimum.by' (\precedes_or_equal_to) x.

(* [x] and [y] are as long as each other, and [tester] passes each element of
 * [x] with the element of [y] at its place. [tester] is bound outside the
 * [fix], so the recursion carries the two lists only.
 *)
(* List.Plus.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> Bool) -> \List.Plus[A] -> \List.Plus[A] -> Bool] *)
Definition equal_to := \fun {A : \Universe} (tester : A -> A -> Bool) .
  fix go (x : \List.Plus[A]) (y : \List.Plus[A]) : Bool :=
    match x, y with
    | Singleton a,     Singleton b     => tester a b
    | Cons a x', Cons b y' => (tester a b \and go x' y')
    | _,         _         => false
    end.

Module hash. (* List.Plus.hash *)

(* [x] read into a hasher as [List.hash.absorb] reads its elements: each,
 * from the first, after a [1] by [absorber], then a [0].
 *)
(* List.Plus.hash.absorb *)
(* [\forall {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> \List.Plus[A] -> S -> S]
 *)
Definition absorb := \fun {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) .
  fix go (x : \List.Plus[A]) (s : S) : S :=
    match x with
    | Singleton a     => Hasher.absorb false (absorber a (Hasher.absorb true s))
    | Cons a x' => go x' (absorber a (Hasher.absorb true s))
    end.

End hash. (* List.Plus.hash *)

Module test. (* List.Plus.test *)

(* Whether [a] is an element of [x], each element tested by [Comparable]. *)
(* List.Plus.test.member *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> \List.Plus[A] -> Bool] *)
Fixpoint member {A : \Universe} {C : Comparable A} (a : A) (x : \List.Plus[A]) : Bool :=
  match x with
  | Singleton b    => (a == b)
  | Cons b x' => ((a == b) \or member a x')
  end.

End test. (* List.Plus.test *)

(* A non-empty list walks as the list it forgets into. *)
#[export]
Instance List_Plus_iterable
  : \forall {A : \Universe}, Iterable \List.Plus[A] A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (x : \List.Plus[A]) . convert.into.list x
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law1. (* List.Plus.Law *)

Module concatenation. (* List.Plus.Law.concatenation *)

(* List.Plus.Law.concatenation.associativity *)
Theorem associativity
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A])
      (z : \List.Plus[A]),
      (x ++ y) ++ z = x ++ (y ++ z).
Proof.
  intros A x y z.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz IH in |- *.
  quod idem est.
Qed.

End concatenation. (* List.Plus.Law.concatenation *)

Module length. (* List.Plus.Law.length *)

Module additivity. (* List.Plus.Law.length.additivity *)

Module over. (* List.Plus.Law.length.additivity.over *)

(* List.Plus.Law.length.additivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]),
      length (x ++ y) = (length x \add length y).
Proof.
  intros A x y.
  match x with | a | a x' by IH end per Plus.induction.
  - simpl.
    mutatis mutandis (Nat.Fast -> Nat) in |- *.
    quod idem est.
  - simpl.
    leibniz IH in |- *.
    mutatis mutandis (Nat.Fast -> Nat) in |- *.
    quod idem est.
Qed.

End over. (* List.Plus.Law.length.additivity.over *)

End additivity. (* List.Plus.Law.length.additivity *)

End length. (* List.Plus.Law.length *)

Module membership. (* List.Plus.Law.membership *)

Module distributivity. (* List.Plus.Law.membership.distributivity *)

Module over. (* List.Plus.Law.membership.distributivity.over *)

(* List.Plus.Law.membership.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]) (y : \List.Plus[A]),
      a \in (x ++ y) \Biconditional a \in x \Disjunction a \in y.
Proof.
  intros A a x y.
  match x with | b | b x' by IH end per Plus.induction.
  - simpl.
    divide et impera.
    + ut supra.
    + intro h.
      ipso h.
  - simpl.
    divide et impera.
    + intro h.
      match h with | e | h' end.
      * ipso ((e \disj _) \disj _).
      * modus aequans IH, h' |- d.
        match d with | m | m end.
        -- ipso ((_ \disj m) \disj _).
        -- ipso (_ \disj m).
    + intro h.
      match h with | c | m end.
      * match c with | e | m end.
        -- ipso (e \disj _).
        --
          modus aequans IH, (m \disj _) |- h'.
          ipso (_ \disj h').
      * modus aequans IH, (_ \disj m) |- h'.
        ipso (_ \disj h').
Qed.

End over. (* List.Plus.Law.membership.distributivity.over *)

End distributivity. (* List.Plus.Law.membership.distributivity *)

(* List.Plus.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (x : \List.Plus[A]),
      Assert (test.member a x) \Biconditional a \in x.
Proof.
  intros A C a x.
  lemma head : \forall (b : &A), Assert (&a == b) \Biconditional &a = b.
  {
    intro b.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.specification _) (Setoid.Decidable.reflection &a b).
    ipso facto.
  }
  unfold (_ \in _), List_Plus_container in |- *.
  match &x with | b | b x' by IH end per Plus.induction.
  - unfold test.member, Plus.Contains in |- *.
    ipso (&head &b).
  - unfold test.member, Plus.Contains in |- *.
    let proof facto
      := Biconditional.Law.transitivity (Assert.Law.disjunction _ _)
          (Disjunction.Law.congruence (&head &b) &IH).
    ipso facto.
Qed.

End membership. (* List.Plus.Law.membership *)

Module reversal. (* List.Plus.Law.reversal *)

Module antidistributivity. (* List.Plus.Law.reversal.antidistributivity *)

Module over. (* List.Plus.Law.reversal.antidistributivity.over *)

(* List.Plus.Law.reversal.antidistributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]),
      reverse (x ++ y) = reverse y ++ reverse x.
Proof.
  intros A x y.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz IH in |- *.
  ipso (concatenation.associativity (reverse y) (reverse x') [a]).
Qed.

End over. (* List.Plus.Law.reversal.antidistributivity.over *)

End antidistributivity. (* List.Plus.Law.reversal.antidistributivity *)

(* List.Plus.Law.reversal.involution *)
Theorem involution
  : \forall {A : \Universe} (x : \List.Plus[A]), reverse (reverse x) = x.
Proof.
  intros A x.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz (reversal.antidistributivity.over.concatenation (reverse x') [a]) in |- *.
  simpl.
  leibniz IH in |- *.
  quod idem est.
Qed.

End reversal. (* List.Plus.Law.reversal *)

Module mapping1. (* List.Plus.Law.mapping *)

(* List.Plus.Law.mapping.identity *)
Theorem identity
  : \forall (A : \Universe) (x : \List.Plus[A]), map (\fun (a : A) . a) x = x.
Proof.
  intros A x.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz IH in |- *.
  quod idem est.
Qed.

(* List.Plus.Law.mapping.composition *)
Theorem composition
  : \forall (A : \Universe) (B : \Universe) (C : \Universe) (f : A -> B) (g : B -> C)
      (x : \List.Plus[A]),
      map g (map f x) = map (\fun (a : A) . g (f a)) x.
Proof.
  intros A B C f g x.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz IH in |- *.
  quod idem est.
Qed.

(* List.Plus.Law.mapping.extensionality *)
Theorem extensionality
  : \forall (A : \Universe) (B : \Universe) (f : A -> B) (g : A -> B) (x : \List.Plus[A]),
      (\forall (a : A), f a = g a) -> map f x = map g x.
Proof.
  intros A B f g x h.
  match &x with | Singleton a | Cons a (x' by IH) end per Plus.induction.
  - simpl.
    leibniz (&h &a) in |- *.
    quod idem est.
  - simpl.
    leibniz
      -> (&h &a),
      -> &IH
      in |- *.
    quod idem est.
Qed.

End mapping1. (* List.Plus.Law.mapping *)

End Law1. (* List.Plus.Law *)
Import Law1.

#[export]
Instance List_Plus_functor
  : Functor Plus :=
  {| Functor.map            := \fun (A : \Universe) (B : \Universe) . map
   ; Functor.identity       := @mapping1.identity
   ; Functor.composition    := @mapping1.composition
   ; Functor.extensionality := @mapping1.extensionality |}.

Module Law2. (* List.Plus.Law *)

Module mapping2. (* List.Plus.Law.mapping *)

Module preservation. (* List.Plus.Law.mapping.preservation *)

(* List.Plus.Law.mapping.preservation.membership *)
Theorem membership
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A) (x : \List.Plus[A]),
      a \in x -> f a \in f \map x.
Proof.
  intros A B f a x.
  unfold (_ \map _), List_Plus_functor in |- *.
  match x with | b | b x' by IH end per Plus.induction.
  - simpl.
    intro e.
    leibniz e in |- *.
    quod idem est.
  - simpl.
    intro h.
    match h with | e | h' end.
    + lemma facto : &f &a = &f &b.
      {
        leibniz e in |- *.
        quod idem est.
      }
      disj facto, _.
    + ipso (_ \disj (IH h')).
Qed.

End preservation. (* List.Plus.Law.mapping.preservation *)

End mapping2. (* List.Plus.Law.mapping *)

Module mapping := mapping1 <+ mapping2. (* List.Plus.Law.mapping *)

Module maximum. (* List.Plus.Law.maximum *)

Module by'. (* List.Plus.Law.maximum.by' *)

(* Neither law below needs a premise that the list is non-empty, nor reads a
 * [Some]: what [List] states around an [Option] is stated here about the
 * element itself.
 *)
(* List.Plus.Law.maximum.by'.bound *)
Theorem bound
  : \forall {A : \Universe} {ordering : A -> A -> Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (x : \List.Plus[A]) (a : A),
        a \in x -> ordering a (maximum.by' ordering x) = true.
Proof.
  intros A ordering total transitive x.
  match x with | b | b x' by IH end per Plus.induction.
  - intros a h.
    simpl.
    simpl h.
    leibniz h in |- *.
    ipso (List.Law.comparison.reflexivity total b).
  - intros a h.
    simpl h.
    simpl.
    match (ordering b (maximum.by' ordering x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso s.
      * ipso (IH a m).
    + let proof ha := List.Law.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.Law.comparison.reflexivity total b).
      * ipso (transitive a (maximum.by' ordering x') b (IH a m) ha).
Qed.

(* List.Plus.Law.maximum.by'.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> Bool) (x : \List.Plus[A]),
      maximum.by' ordering x \in x.
Proof.
  intros A ordering x.
  match x with | b | b x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  match (ordering b (maximum.by' ordering x')) with end |- s.
  - ipso (_ \disj IH).
  - ipso ((refl b) \disj _).
Qed.

End by'. (* List.Plus.Law.maximum.by' *)

(* List.Plus.Law.maximum.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (a : A),
      a \in x -> (a \precedes_or_equal_to (maximum x)) = true.
Proof.
  intros A E R O x a.
  ipso (maximum.by'.bound Ordered.Law.order.totality Ordered.Law.order.transitivity x a).
Qed.

(* List.Plus.Law.maximum.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      maximum x \in x.
Proof.
  intros A E R O x.
  ipso (maximum.by'.membership (\precedes_or_equal_to) x).
Qed.

End maximum. (* List.Plus.Law.maximum *)

Module minimum. (* List.Plus.Law.minimum *)

Module by'. (* List.Plus.Law.minimum.by' *)

(* List.Plus.Law.minimum.by'.bound *)
Theorem bound
  : \forall {A : \Universe} {ordering : A -> A -> Bool},
      (\forall (a : A) (b : A), ordering a b = true \Disjunction ordering b a = true) ->
      (\forall (a : A) (b : A) (c : A),
        ordering a b = true -> ordering b c = true -> ordering a c = true) ->
      \forall (x : \List.Plus[A]) (a : A),
        a \in x -> ordering (minimum.by' ordering x) a = true.
Proof.
  intros A ordering total transitive x.
  match x with | b | b x' by IH end per Plus.induction.
  - intros a h.
    simpl.
    simpl h.
    leibniz h in |- *.
    ipso (List.Law.comparison.reflexivity total b).
  - intros a h.
    simpl h.
    simpl.
    match (ordering b (minimum.by' ordering x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.Law.comparison.reflexivity total b).
      * ipso (transitive b (minimum.by' ordering x') a s (IH a m)).
    + let proof ha := List.Law.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso ha.
      * ipso (IH a m).
Qed.

(* List.Plus.Law.minimum.by'.membership *)
Theorem membership
  : \forall {A : \Universe} (ordering : A -> A -> Bool) (x : \List.Plus[A]),
      minimum.by' ordering x \in x.
Proof.
  intros A ordering x.
  match x with | b | b x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  match (ordering b (minimum.by' ordering x')) with end |- s.
  - ipso ((refl b) \disj _).
  - ipso (_ \disj IH).
Qed.

End by'. (* List.Plus.Law.minimum.by' *)

(* List.Plus.Law.minimum.bound *)
Theorem bound
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]) (a : A),
      a \in x -> ((minimum x) \precedes_or_equal_to a) = true.
Proof.
  intros A E R O x a.
  ipso (minimum.by'.bound Ordered.Law.order.totality Ordered.Law.order.transitivity x a).
Qed.

(* List.Plus.Law.minimum.membership *)
Theorem membership
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      minimum x \in x.
Proof.
  intros A E R O x.
  ipso (minimum.by'.membership (\precedes_or_equal_to) x).
Qed.

End minimum. (* List.Plus.Law.minimum *)

Module conversion. (* List.Plus.Law.conversion *)

(* The three laws below say that [convert.into.list] keeps the join, the
 * count and membership, so a statement about a [List.Plus] can be moved to
 * its list and a [List] law brought back.
 *)
Module distributivity. (* List.Plus.Law.conversion.distributivity *)

Module over. (* List.Plus.Law.conversion.distributivity.over *)

(* List.Plus.Law.conversion.distributivity.over.concatenation *)
Theorem concatenation
  : \forall {A : \Universe} (x : \List.Plus[A]) (y : \List.Plus[A]),
      convert.into.list (x ++ y) = List.concat (convert.into.list x) (convert.into.list y).
Proof.
  intros A x y.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz IH in |- *.
  quod idem est.
Qed.

End over. (* List.Plus.Law.conversion.distributivity.over *)

End distributivity. (* List.Plus.Law.conversion.distributivity *)

(* List.Plus.Law.conversion.length *)
Theorem length
  : \forall {A : \Universe} (x : \List.Plus[A]),
      \cardinality (convert.into.list x) = \cardinality x.
Proof.
  intros A x.
  unfold (\cardinality _), List.List_sized, List_Plus_sized in |- *.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz IH in |- *.
  quod idem est.
Qed.

(* List.Plus.Law.conversion.membership *)
Theorem membership
  : \forall {A : \Universe} (a : A) (x : \List.Plus[A]),
      a \in x \Biconditional List.Contains a (convert.into.list x).
Proof.
  intros A a x.
  match x with | b | b x' by IH end per Plus.induction.
  - simpl.
    divide et impera.
    + intro e.
      ipso (e \disj _).
    + intro h.
      match h with | e | f end; try? [quod est absurdum].
      ipso e.
  - simpl.
    divide et impera.
    + intro h.
      match h with | e | m end.
      * ipso (e \disj _).
      * modus aequans IH, m |- m'.
        ipso (_ \disj m').
    + intro h.
      match h with | e | m end.
      * ipso (e \disj _).
      * modus aequans IH, m |- m'.
        ipso (_ \disj m').
Qed.

(* The [Option] that [List]'s extrema carry is about emptiness and nothing
 * else: on a list that came from here it is always a [Some], and what it
 * wraps is the answer this type gives outright.
 *)
Module maximum. (* List.Plus.Law.conversion.maximum *)

(* List.Plus.Law.conversion.maximum.by' *)
Theorem by'
  : \forall {A : \Universe} (ordering : A -> A -> Bool) (x : \List.Plus[A]),
      List.maximum.by' ordering (convert.into.list x) = Some (List.Plus.maximum.by' ordering x).
Proof.
  intros A ordering x.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz IH in |- *.
  simpl.
  match (ordering a (List.Plus.maximum.by' ordering x')) with end |- s; quod idem est.
Qed.

End maximum. (* List.Plus.Law.conversion.maximum *)

(* List.Plus.Law.conversion.maximum *)
Theorem maximum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      List.maximum (convert.into.list x) = Some (maximum x).
Proof.
  intros A E R O x.
  ipso (conversion.maximum.by' (\precedes_or_equal_to) x).
Qed.

Module minimum. (* List.Plus.Law.conversion.minimum *)

(* List.Plus.Law.conversion.minimum.by' *)
Theorem by'
  : \forall {A : \Universe} (ordering : A -> A -> Bool) (x : \List.Plus[A]),
      List.minimum.by' ordering (convert.into.list x) = Some (List.Plus.minimum.by' ordering x).
Proof.
  intros A ordering x.
  match x with | a | a x' by IH end per Plus.induction; try? [quod idem est].
  simpl.
  leibniz IH in |- *.
  simpl.
  match (ordering a (List.Plus.minimum.by' ordering x')) with end |- s; quod idem est.
Qed.

End minimum. (* List.Plus.Law.conversion.minimum *)

(* List.Plus.Law.conversion.minimum *)
Theorem minimum
  : \forall {A : \Universe} {E : Comparable A} {R : A -> A -> \Prop} {O : Ordered R}
      (x : \List.Plus[A]),
      List.minimum (convert.into.list x) = Some (minimum x).
Proof.
  intros A E R O x.
  ipso (conversion.minimum.by' (\precedes_or_equal_to) x).
Qed.

End conversion. (* List.Plus.Law.conversion *)

Module equality. (* List.Plus.Law.equality *)

(* List.Plus.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (x : \List.Plus[A]) (y : \List.Plus[A]),
      equal_to (==) x y = true \Biconditional x = y.
Proof.
  intros A C x y.
  divide et impera.
  - extro &y.
    match &x with | Singleton a | Cons a (x' by IH) end per Plus.induction.
    + intros y e.
      match &y with | b | b y' end; try? [quod est absurdum].
      simpl &e.
      let proof ra
        : (&a == &b) = true \Biconditional &a = &b
        := Setoid.Decidable.reflection &a &b.
      leibniz (modus aequans &ra, &e) in |- *.
      quod idem est.
    + intros y e.
      match &y with | b | b y' end; try? [quod est absurdum].
      simpl &e.
      modus aequans (Bool.Law.and.truth.specification _ _), &e |- s.
      match &s with | ea er end.
      let proof ra
        : (&a == &b) = true \Biconditional &a = &b
        := Setoid.Decidable.reflection &a &b.
      leibniz
        -> (modus aequans &ra, &ea),
        -> (&IH &y' &er)
        in |- *.
      quod idem est.
  - intro e.
    leibniz (symm &e) in |- *.
    rm &e.
    match &x with | Singleton a | Cons a (x' by IH) end per Plus.induction.
    + let proof ra
        : (&a == &a) = true \Biconditional &a = &a
        := Setoid.Decidable.reflection &a &a.
      ipso (modus aequans &ra, (Identity.reflexivity &a)).
    + let proof ra
        : (&a == &a) = true \Biconditional &a = &a
        := Setoid.Decidable.reflection &a &a.
      let proof ta := modus aequans &ra, (Identity.reflexivity &a).
      let proof parts := &ta \conj &IH.
      modus aequans
        (Bool.Law.and.truth.specification
          (&a == &a) (equal_to (==) &x' &x')),
        &parts |- whole.
      ipso &whole.
Qed.

End equality. (* List.Plus.Law.equality *)

Module iteration. (* List.Plus.Law.iteration *)

(* List.Plus.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (x : \List.Plus[A]),
      List.convert.from.iterator (Iterable.seed x) = convert.into.list x.
Proof.
  intros A x.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &x)).
Qed.

End iteration. (* List.Plus.Law.iteration *)

End Law2. (* List.Plus.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* List.Plus.Law *)

(* A list tells its values apart when its elements do. *)
#[export]
Instance List_Plus_comparable
  : \forall {A : \Universe} {C : Comparable A}, Comparable \List.Plus[A] :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to := equal_to (==)
      ; Setoid.Decidable.reflection := List.Plus.Law.equality.reflection |}).

#[export]
Instance List_Plus_hash
  : \forall {A : \Universe} {X : Hash A}, Hash \List.Plus[A] :=
  \fun (A : \Universe) (X : Hash A) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb Hash.absorb |}).

End Plus. (* List.Plus *)

#[export]
Abbreviation Plus := Plus.T.

(* [List+ A] is [List.Plus A], written as the Kleene plus of [List]. *)
#[global]
Notation "'List+'" := Plus (only parsing).

(* A goal shows [List.Plus A], which without this line it would print as [List.Plus.T A]. *)
#[global]
Notation "'List.Plus' A" := (Plus A) (only printing, at level 10, A at level 9).


End List. (* List *)

#[export]
Existing Instance List.Plus.List_Plus_comparable.

#[export]
Existing Instance List.Plus.List_Plus_hash.

#[export]
Existing Instance List.Plus.List_Plus_container.

#[export]
Existing Instance List.Plus.List_Plus_iterable.

#[export]
Existing Instance List.Plus.List_Plus_sized.

#[export]
Existing Instance List.Plus.List_Plus_functor.

Export (notations) List.
Export (notations) List.Plus.

(* Only a semigroup, where [List] is a monoid: the identity would be an empty
 * non-empty list.
 *)
#[export]
Instance List_Plus_concat_semigroup
  : \forall {A : \Universe}, Semi.Group (@List.Plus.concat A) :=
  \fun (A : \Universe) .
    ({| Semi.Group.associativity := {| Associative.associativity := @List.Plus.Law.concatenation.associativity A |} |}).
