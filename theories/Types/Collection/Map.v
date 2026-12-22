(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Associative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Relation.Order.
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Menge.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Inclusion.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Iterator.
From Principia Require Import Types.Typeclass.Membership.
From Principia Require Import Types.Typeclass.Monad.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Setoid.Decidable.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Map. (* Map *)

(* Two pairs are related when their keys are, whatever their values. *)
(* Map.keyed *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe},
 *    \Setoid.Decidable (fun p q . R (\pi_1 p) (\pi_1 q))]
 *)
Definition keyed
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe} .
  ({| Setoid.Decidable.setoid :=
        {| Setoid.reflexivity :=
             {| Reflexive.reflexivity :=
                  \fun (p : K \Product V) . @Reflexive.reflexivity K R _ (\pi_1 p) |}
         ; Setoid.symmetry :=
             {| Symmetric.symmetry :=
                  \fun (p : K \Product V) (q : K \Product V) (h : R (\pi_1 p) (\pi_1 q)) .
                    @Symmetric.symmetry K R _ (\pi_1 p) (\pi_1 q) h |}
         ; Setoid.transitivity :=
             {| Transitive.transitivity :=
                  \fun (p : K \Product V) (q : K \Product V) (s : K \Product V)
                    (h1 : R (\pi_1 p) (\pi_1 q)) (h2 : R (\pi_1 q) (\pi_1 s)) .
                    @Transitive.transitivity K R _ (\pi_1 p) (\pi_1 q) (\pi_1 s) h1 h2 |} |}
    ; Setoid.Decidable.equal_to :=
        \fun (p : K \Product V) (q : K \Product V) . (\pi_1 p) == (\pi_1 q)
    ; Setoid.Decidable.reflection :=
        \fun (p : K \Product V) (q : K \Product V) .
          Setoid.Decidable.reflection (\pi_1 p) (\pi_1 q) |}
   : \Setoid.Decidable (\fun (p : K \Product V) (q : K \Product V) . R (\pi_1 p) (\pi_1 q))).

(* A map with keys in no order, no two of them related by the equivalence that [==] decides.
 * The values need no class.
 *)
(* Map.T *)
Inductive T (K : \Universe) {R : K -> K -> \Prop} {D : \Setoid.Decidable R} (V : \Universe)
  : \Universe :=
  | introduction
      : \forall (l : \List[K \Product V]),
          Assert (@List.test.distinct _ _ (@keyed K R D V) l) -> T K V.

#[global]
Arguments introduction {K} {R} {D} {V} l p.

#[export]
Abbreviation Map := T.

#[global]
Bind Scope principia_map_scope with Map.T.

#[local]
Open Scope principia_list_scope.

(* A map read as its pairs, no two with related keys. *)
Module list. (* Map.list *)

(* The value of the first pair whose key is related to [k]. *)
(* Map.list.find *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, K -> \List[K \Product V] -> Option V]
 *)
Fixpoint find {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
  (k : K) (l : \List[K \Product V]) : Option V :=
  match l with
  | []      => None
  | q :: l' =>
      match (k == (\pi_1 q)) with
      | true  => Some (\pi_2 q)
      | false => find k l'
      end
  end.

(* [l] without the pairs whose key is related to [k]. *)
(* Map.list.remove *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, K -> \List[K \Product V] -> \List[K \Product
 *    V]]
 *)
Definition remove
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (l : \List[K \Product V]) .
  List.filter ((=/=) k \compose \pi_1) l.

End list. (* Map.list *)

Module Law1. (* Map.Law *)

Module list. (* Map.Law.list *)

Import Map.list.

(* An element of a list that passes [p] makes the list pass [test.any p]. *)
(* Map.Law.list.anywhere *)
#[local]
Lemma anywhere
  : \forall {A : \Universe} (p : A -> \Bool) (a : A) (l : \List[A]),
      List.Proposition.BelongsTo a l -> p a = true -> List.test.any p l = true.
Proof.
  intros A p a l.
  match l with | | x l' by IH end by List.induction.
  - intro c.
    ex c quodlibet.
  - intros c t.
    simpl.
    let proof o := Bool.Law.or.truth.specification (p x) (List.test.any p l').
    leibniz (List.Law.membership.case.recurrence a x l') in c.
    match c with | ax | inside end.
    + leibniz ax in t.
      ipso (modus aequans o, (t \disj _)).
    + ipso (modus aequans o, (_ \disj (IH inside t))).
Qed.

Module search. (* Map.Law.list.search *)

(* Keys related to each other find the same value. *)
(* Map.Law.list.search.respect *)
Theorem respect
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (l : \List[K \Product V]),
      R j k -> find j l = find k l.
Proof.
  intros K R D V j k l jk.
  match l with | | q l' by IH end by List.induction.
  - quod idem est.
  - simpl.
    leibniz (Setoid.Decidable.Law.equality.respect j k (\pi_1 q) jk) in |- *.
    match (k == (\pi_1 q)) with | | end; try? [quod idem est].
    ipso IH.
Qed.

(* A value found at [k] is the value of a pair whose key is related to [k]. *)
(* Map.Law.list.search.provenance *)
Theorem provenance
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (l : \List[K \Product V]),
      find k l = Some v -> \forsome (k' : K), R k k' \Conjunction (List.Proposition.BelongsTo (k' \product v) l).
Proof.
  intros K R D V k v l.
  match l with | | q l' by IH end by List.induction.
  - intro h.
    ex h quodlibet.
  - simpl.
    match (k == (\pi_1 q)) with | | end |- c.
    + intro h.
      let proof qv := Option.Law.some.injectivity h.
      modus aequans (Setoid.Decidable.reflection k (\pi_1 q)), c |- kq.
      exists (\pi_1 q).
      lemma here : ((\pi_1 q) \product v) = q.
      {
        leibniz (symm qv) in |- *.
        match q with | introduction a x end.
        quod idem est.
      }
      leibniz here in |- *.
      ipso (kq \conj ((Identity.reflexivity _) \disj _)).
    + intro h.
      match (IH h) with | introduction k' parts end.
      match parts with | r c' end.
      exists k'.
      ipso (r \conj (_ \disj c')).
Qed.

(* When no two keys are related, the key of a pair finds the value of that pair. *)
(* Map.Law.list.search.membership *)
Theorem membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (q : K \Product V) (l : \List[K \Product V]),
      @List.test.distinct _ _ (@keyed K R D V) l = true
      -> (List.Proposition.BelongsTo q l) -> find (\pi_1 q) l = Some (\pi_2 q).
Proof.
  intros K R D V q l.
  match l with | | x l' by IH end by List.induction.
  - intros d c.
    ex c quodlibet.
  - intros d c.
    simpl d.
    modus aequans (Bool.Law.and.truth.specification _ _), d |- parts.
    match parts with | n d' end.
    simpl.
    leibniz (List.Law.membership.case.recurrence q x l') in c.
    match c with | qx | inside end.
    + leibniz qx in |- *.
      leibniz (Setoid.Decidable.Law.equality.reflexivity (\pi_1 x)) in |- *.
      quod idem est.
    + match ((\pi_1 q) == (\pi_1 x)) with | | end |- e.
      * leibniz (Setoid.Decidable.Law.equality.symmetry (\pi_1 q) (\pi_1 x)) in e.
        let proof a
          : List.test.any
              (\fun (y : K \Product V) .
                @Setoid.Decidable.equal_to _ _ (@keyed K R D V) x y)
              l'
            = true
          := anywhere ((==) (\pi_1 x) \compose \pi_1) q l' inside e.
        leibniz a in n.
        ex n quodlibet.
      * ipso (IH d' inside).
Qed.

End search. (* Map.Law.list.search *)

Module removing. (* Map.Law.list.removing *)

(* Map.Law.list.removing.negation *)
#[local]
Lemma negation
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} (a : K) (b : K),
      (a =/= b) = \not (a == b).
Proof.
  intros K R D a b.
  quod idem est.
Qed.

(* Map.Law.list.removing.absence *)
Theorem absence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (l : \List[K \Product V]),
      find k (remove k l) = None.
Proof.
  intros K R D V k l.
  apply \delta-reduction remove to |- *.
  apply \beta-reduction to |- *.
  match l with | | q l' by IH end by List.induction.
  - quod idem est.
  - leibniz
      (List.Law.filtering.case.recurrence ((=/=) k \compose \pi_1) q l')
      in |- *.
    unfold (_ \compose _) at 1 in |- *.
    leibniz (negation k (\pi_1 q)) in |- *.
    match (k == (\pi_1 q)) with | | end |- c.
    + simpl.
      ipso IH.
    + simpl.
      leibniz c in |- *.
      ipso IH.
Qed.

(* Map.Law.list.removing.independence *)
Theorem independence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (l : \List[K \Product V]),
      \neg (R j k) -> find j (remove k l) = find j l.
Proof.
  intros K R D V j k l jk.
  apply \delta-reduction remove to |- *.
  apply \beta-reduction to |- *.
  match l with | | q l' by IH end by List.induction.
  - quod idem est.
  - leibniz
      (List.Law.filtering.case.recurrence ((=/=) k \compose \pi_1) q l')
      in |- *.
    unfold (_ \compose _) at 1 in |- *.
    leibniz (negation k (\pi_1 q)) in |- *.
    match (k == (\pi_1 q)) with | | end |- c.
    + modus aequans (Setoid.Decidable.reflection k (\pi_1 q)), c |- kq.
      simpl.
      match (j == (\pi_1 q)) with | | end |- d.
      * modus aequans (Setoid.Decidable.reflection j (\pi_1 q)), d |- jq.
        let proof qk := @Symmetric.symmetry K R _ k (\pi_1 q) kq.
        ex (jk (@Transitive.transitivity K R _ j (\pi_1 q) k jq qk)) quodlibet.
      * ipso IH.
    + simpl.
      match (j == (\pi_1 q)) with | | end; try? [quod idem est].
      ipso IH.
Qed.

(* Removing the pairs whose key is related to [k] keeps no two keys related. *)
(* Map.Law.list.removing.distinctness *)
Theorem distinctness
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (l : \List[K \Product V]),
      @List.test.distinct _ _ (@keyed K R D V) l = true
      -> @List.test.distinct _ _ (@keyed K R D V) (remove k l) = true.
Proof.
  intros K R D V k l d.
  ipso (@List.Law.distinct.filtering.distinctness _ _ (@keyed K R D V) _ l d).
Qed.

(* Putting [p] before the pairs without its key keeps no two keys related. *)
(* Map.Law.list.removing.insertion *)
Theorem insertion
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (p : K \Product V) (l : \List[K \Product V]),
      @List.test.distinct _ _ (@keyed K R D V) l = true
      -> @List.test.distinct _ _ (@keyed K R D V) (p :: remove (\pi_1 p) l) = true.
Proof.
  intros K R D V p l d.
  lemma none
    : List.test.any
        (\fun (x : K \Product V) . @Setoid.Decidable.equal_to _ _ (@keyed K R D V) p x)
        (remove (\pi_1 p) l)
      = false.
  {
    match (List.test.any
      (\fun (x : K \Product V) . @Setoid.Decidable.equal_to _ _ (@keyed K R D V) p x)
      (remove (\pi_1 p) l)) with | | end |- a.
    - lemma respects
        : \forall (x : K \Product V) (y : K \Product V),
            R (\pi_1 x) (\pi_1 y)
            -> ((\pi_1 p) =/= (\pi_1 x)) = ((\pi_1 p) =/= (\pi_1 y)).
      {
        intros x y r.
        unfold Setoid.Decidable.not_equal_to in |- *.
        euclid \not (\pi_1 p == \pi_1 x)
          = \not (\pi_1 x == \pi_1 p)
            per Setoid.Decidable.Law.equality.symmetry (\pi_1 p) (\pi_1 x)
          = \not (\pi_1 y == \pi_1 p)
            per Setoid.Decidable.Law.equality.respect (\pi_1 x) (\pi_1 y) (\pi_1 p) r
          = \not (\pi_1 p == \pi_1 y)
            per Setoid.Decidable.Law.equality.symmetry (\pi_1 p) (\pi_1 y).
      }
      let proof m
        := @List.Law.distinct.filtering.membership _ _ (@keyed K R D V)
            ((=/=) (\pi_1 p) \compose \pi_1) p l respects.
      match (modus aequans m, a) with | _ t end.
      unfold (_ \compose _), (_ =/= _) in t.
      leibniz (Setoid.Decidable.Law.equality.reflexivity (\pi_1 p)) in t.
      ex t quodlibet.
    - quod idem est.
  }
  simpl.
  leibniz none in |- *.
  ipso (distinctness (\pi_1 p) l d).
Qed.

End removing. (* Map.Law.list.removing *)

Module mapping. (* Map.Law.list.mapping *)

(* Map.Law.list.mapping.any *)
#[local]
Lemma any
  : \forall {A : \Universe} {B : \Universe} (p : B -> \Bool) (g : A -> B) (l : \List[A]),
      List.test.any p (g \map l) = List.test.any (p \compose g) l.
Proof.
  intros A B p g l.
  match l with | | a l' by IH end by List.induction.
  - quod idem est.
  - ipso
      (trans
        (congru (List.test.any p), (List.Law.mapping.case.recurrence g a l')),
        (congru (\fun (b : \Bool) . (p (g a)) \or b), IH)).
Qed.

(* A new value for each pair, its key kept, keeps no two keys related. *)
(* Map.Law.list.mapping.distinctness *)
Theorem distinctness
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (g : K \Product V -> W) (l : \List[K \Product V]),
      @List.test.distinct _ _ (@keyed K R D V) l = true
      -> @List.test.distinct _ _ (@keyed K R D W)
          ((\fun (x : K \Product V) . ((\pi_1 x) \product (g x))) \map l)
         = true.
Proof.
  intros K R D V W g l.
  match l with | | a l' by IH end by List.induction.
  - intro d.
    quod idem est.
  - intro d.
    leibniz
      (List.Law.mapping.case.recurrence (\fun (x : K \Product V) . ((\pi_1 x) \product (g x))) a l')
      in |- *.
    simpl d.
    modus aequans (Bool.Law.and.truth.specification _ _), d |- parts.
    match parts with | n d' end.
    let proof e
      := any
          (\fun (y : K \Product W) .
            @Setoid.Decidable.equal_to _ _ (@keyed K R D W)
              ((\pi_1 a) \product (g a)) y)
          (\fun (x : K \Product V) . ((\pi_1 x) \product (g x)))
          l'.
    lemma n'
      : \not
          (List.test.any
            (\fun (y : K \Product W) .
              @Setoid.Decidable.equal_to _ _ (@keyed K R D W)
                ((\pi_1 a) \product (g a)) y)
            ((\fun (x : K \Product V) . ((\pi_1 x) \product (g x))) \map l'))
        = true.
    {
      leibniz e in |- *.
      ipso n.
    }
    ipso (modus aequans (Bool.Law.and.truth.specification _ _), (n' \conj (IH d'))).
Qed.

End mapping. (* Map.Law.list.mapping *)

End list. (* Map.Law.list *)

End Law1. (* Map.Law *)

(* The map with no pair. *)
(* Map.empty *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop}, \Setoid.Decidable R -> \forall {V : \Universe},
 *   Map K V]
 *)
Definition empty
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe} .
  @Map.introduction K R D V [] \verum.

(* The empty map. *)
#[global]
Notation "{}" := (@Emptiable.empty (T _ _) _)
  : principia_map_scope.

#[export]
Instance Map_emptiable
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
      Emptiable (T K V) :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe) .
    ({| Emptiable.empty := @Map.empty K R D V |}).

(* The value at the key of [m] related to [k], or [None] for a key the map does not hold. *)
(* Map.find *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, K -> Map K V -> Option V]
 *)
Definition find
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V) .
  match m with
  | Map.introduction l _ => Map.list.find k l
  end.

(* [m] with the pair [p] in place of any pair whose key is related to that of [p]. *)
(* Map.insert *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, K \Product V -> Map K V -> Map K V]
 *)
Definition insert
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (p : K \Product V) (m : T K V) .
  match m with
  | Map.introduction l d =>
      Map.introduction (p :: Map.list.remove (\pi_1 p) l)
        (Biconditional.Law.backward.elimination
          (Assert.Law.specification _)
          (Law1.list.removing.insertion p l
            (Biconditional.Law.forward.elimination (Assert.Law.specification _) d)))
  end.

(* [m] without the pair at a key related to [k]. *)
(* Map.remove *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, K -> Map K V -> Map K V]
 *)
Definition remove
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V) .
  match m with
  | Map.introduction l d =>
      Map.introduction (Map.list.remove k l)
        (Biconditional.Law.backward.elimination
          (Assert.Law.specification _)
          (Law1.list.removing.distinctness k l
            (Biconditional.Law.forward.elimination (Assert.Law.specification _) d)))
  end.

(* [m] with the pair [p] when [m] holds no key related to that of [p], else [m] as it is. *)
(* Map.extend *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, K \Product V -> Map K V -> Map K V]
 *)
Definition extend
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (p : K \Product V) (m : T K V) .
  match find (\pi_1 p) m with
  | None   => insert p m
  | Some _ => m
  end.

(* The pairs of [m]. *)
#[export]
Instance Map_into_list
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
      T K V \Into \List[K \Product V] :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe) .
    ({| Into.into :=
        \fun (m : T K V) .
          match m with
          | Map.introduction l _ => l
          end |}).

(* The map of the pairs of [l]; of two pairs with related keys, the later one stands. *)
#[export]
Instance List_into_map
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
      \List[K \Product V] \Into T K V :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe) .
    ({| Into.into :=
        \fun (l : \List[K \Product V]) .
          List.fold.left (\swap insert) \empty l |}).

(* A key and its value, written as a pair of the map. *)
#[global]
Notation "k \mapsto v" := (k \product v)
  : principia_map_scope.
#[global]
Notation "( \mapsto )" := (\product) (only parsing)
  : principia_map_scope.

(* The map of the pairs written; of two pairs at one key the later stands. *)
#[global]
Notation "{ x , .. , y }" :=
  ((List.Cons x .. (List.Cons y List.Nil) ..) \into T _ _)
  : principia_map_scope.

(* The pairs whose key and value pass [p]. *)
(* Map.filter *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, (K -> V -> \Bool) -> Map K V -> Map K V]
 *)
Definition filter
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (p : K -> V -> \Bool) (m : T K V) .
  match m with
  | Map.introduction l d =>
      Map.introduction (List.filter (\fun (x : K \Product V) . p (\pi_1 x) (\pi_2 x)) l)
        (Biconditional.Law.backward.elimination
          (Assert.Law.specification _)
          (@List.Law.distinct.filtering.distinctness _ _ (@keyed K R D V) _ l
            (Biconditional.Law.forward.elimination (Assert.Law.specification _) d)))
  end.

(* [f] applied to every value, the keys left as they are. *)
(* Map.map *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe} {W : \Universe}, (V -> W) -> Map K V -> Map K
 *    W]
 *)
Definition map
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (f : V -> W) (m : T K V) .
  match m with
  | Map.introduction l d =>
      Map.introduction ((\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) \map l)
        (Biconditional.Law.backward.elimination
          (Assert.Law.specification _)
          (Law1.list.mapping.distinctness (f \compose \pi_2) l
            (Biconditional.Law.forward.elimination (Assert.Law.specification _) d)))
  end.

(* The keys of either map; at a key of both, [f] merges the value in [m1] with the value in
 * [m2], and a key of one map keeps its value.
 *)
(* Map.union *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, (V -> V -> V) -> Map K V -> Map K V -> Map K
 *    V]
 *)
Definition union
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V) .
  List.fold.left
    (\fun (acc : T K V) (q : K \Product V) .
      insert
        ((\pi_1 q)
          \product (match find (\pi_1 q) m1 with
                    | None    => \pi_2 q
                    | Some v1 => f v1 (\pi_2 q)
                    end))
        acc)
    m1 (m2 \into \List[K \Product V]).

(* The keys held by both maps, at each the merge by [f] of the value in [m1] with the value
 * in [m2].
 *)
(* Map.intersection *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, (V -> V -> V) -> Map K V -> Map K V -> Map K
 *    V]
 *)
Definition intersection
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V) .
  List.fold.left
    (\fun (acc : T K V) (q : K \Product V) .
      insert
        ((\pi_1 q)
          \product (match find (\pi_1 q) m2 with
                    | None    => \pi_2 q
                    | Some v2 => f (\pi_2 q) v2
                    end))
        acc)
    \empty
    (List.filter
      (\fun (q : K \Product V) .
        match find (\pi_1 q) m2 with
        | None   => false
        | Some _ => true
        end)
      (m1 \into \List[K \Product V])).

Module keys. (* Map.keys *)

(* The keys of [m], as a list. *)
(* Map.keys.list *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, Map K V -> \List[K]]
 *)
Definition list
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V) .
  \pi_1 \map (m \into \List[K \Product V]).

(* The keys of [m], as a set. *)
(* Map.keys.menge *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, Map K V -> Menge K]
 *)
Definition menge
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V) .
  (list m) \into Menge K.

End keys. (* Map.keys *)

(* The values of [m], in the same order as [keys m]. *)
(* Map.values *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, Map K V -> \List[V]]
 *)
Definition values
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V) .
  \pi_2 \map (m \into \List[K \Product V]).

(* [f] applied to the accumulator and each key with its value. *)
(* Map.fold *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe} {B : \Universe}, (B -> K -> V -> B) -> B -> Map
 *    K V -> B]
 *)
Definition fold
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {B : \Universe}
      (f : B -> K -> V -> B) (z : B) (m : T K V) .
  List.fold.left
    (\fun (acc : B) (p : K \Product V) . f acc (\pi_1 p) (\pi_2 p))
    z (m \into \List[K \Product V]).

(* The number of keys. *)
(* Map.size *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, Map K V -> \Nat0.Fast]
 *)
Definition size
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V) .
  \cardinality (m \into \List[K \Product V]).

#[export]
Instance Map_sized
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
      Sized (T K V) :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe) .
    ({| Sized.cardinality := @size K R D V |}).

(* Whether [m] holds a key related to [k]. *)
(* Map.belongs_to *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, K -> Map K V -> \Bool]
 *)
Definition belongs_to
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V) .
  match find k m with
  | None   => false
  | Some _ => true
  end.

#[export]
Instance Map_membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
      Membership (T K V) K :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe) .
    ({| Membership.belongs_to := @belongs_to K R D V |}).

(* Whether [m1] is a submap of [m2], its values compared by [==]. *)
(* Map.included_in *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, Comparable V -> Map K V -> Map K V -> \Bool]
 *)
Definition included_in
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      {DV : Comparable V} (m1 : T K V) (m2 : T K V) .
  List.test.all
    (\fun (p : K \Product V) .
      match find (\pi_1 p) m2 with
      | None   => false
      | Some w => (\pi_2 p) == w
      end)
    (m1 \into \List[K \Product V]).

#[export]
Instance Map_inclusion
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      {DV : Comparable V},
      Inclusion (T K V) :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe)
      (DV : Comparable V) .
    ({| Inclusion.included_in := @included_in K R D V DV |}).

Module Proposition. (* Map.Proposition *)

(* [k] is related to a key of [m], which [belongs_to] decides. *)
(* Map.Proposition.BelongsTo *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
 *    K -> T K V -> \Prop]
 *)
Definition BelongsTo :=
  \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V) .
    (k \belongs_to m) = true.

#[global]
Arguments BelongsTo : simpl never.

(* [m1] is a submap of [m2] when every value at a key in [m1] is the value there in [m2]. *)
(* Map.Proposition.IncludedIn *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
 *    T K V -> T K V -> \Prop]
 *)
Definition IncludedIn :=
  \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (m1 : T K V) (m2 : T K V) .
    \forall (k : K) (v : V), find k m1 = Some v -> find k m2 = Some v.

#[global]
Arguments IncludedIn : simpl never.

(* Two maps are equivalent when they have the same value, or none, at every key. *)
(* Map.Proposition.Equivalent *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, Map K V -> Map K V -> \Prop]
 *)
Definition Equivalent
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (m1 : T K V) (m2 : T K V) .
  \forall (k : K), find k m1 = find k m2.

End Proposition. (* Map.Proposition *)

(* Whether two maps are equivalent: each a submap of the other. *)
(* Map.equal_to *)
(* [\forall {K : \Universe} {R : K -> K -> \Prop},
 *    \Setoid.Decidable R -> \forall {V : \Universe}, Comparable V -> Map K V -> Map K V -> \Bool]
 *)
Definition equal_to
  := \fun {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      {DV : Comparable V} (m1 : T K V) (m2 : T K V) .
  (m1 \included_in m2) \and (m2 \included_in m1).

(* A map walks through its pairs. *)
#[export]
Instance Map_iterable
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
      Iterable (T K V) (K \Product V) :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe) .
    ({| Iterable.State := \List[K \Product V]
      ; Iterable.seed := \fun (m : T K V) . m \into \List[K \Product V]
      ; Iterable.iterator :=
          {| Iterator.curr := \fun (l : \List[K \Product V]) . List.head l
           ; Iterator.next := \fun (l : \List[K \Product V]) . List.pop l
           ; Iterator.wf   := List.wf |} |}).

Module Law2. (* Map.Law *)

(* When [k] finds nothing, removing [k] leaves the pairs as they are. *)
(* Map.Law.untouched *)
#[local]
Lemma untouched
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (l : \List[K \Product V]),
      Map.list.find k l = None -> Map.list.remove k l = l.
Proof.
  intros K R D V k l.
  apply \delta-reduction Map.list.remove to |- *.
  apply \beta-reduction to |- *.
  match l with | | q l' by IH end by List.induction.
  - intro h.
    quod idem est.
  - leibniz
      (List.Law.filtering.case.recurrence ((=/=) k \compose \pi_1) q l')
      in |- *.
    unfold (_ \compose _) at 1 in |- *.
    leibniz (Law1.list.removing.negation k (\pi_1 q)) in |- *.
    simpl.
    match (k == (\pi_1 q)) with | | end |- c.
    + intro h.
      ex h quodlibet.
    + intro h.
      simpl.
      ipso (congru ((::) q), (IH h)).
Qed.

(* When no two keys are related, removing a key that finds a value drops one pair. *)
(* Map.Law.dropped *)
#[local]
Lemma dropped
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (w : V) (l : \List[K \Product V]),
      @List.test.distinct _ _ (@keyed K R D V) l = true
      -> Map.list.find k l = Some w
      -> (\increment (\cardinality (Map.list.remove k l))) = \cardinality l.
Proof.
  intros K R D V k w l.
  match l with | | q l' by IH end by List.induction.
  - intros d h.
    ex h quodlibet.
  - intro d.
    simpl d.
    modus aequans (Bool.Law.and.truth.specification _ _), d |- parts.
    match parts with | n d' end.
    simpl.
    match (k == (\pi_1 q)) with | | end |- c.
    + intro h.
      modus aequans (Setoid.Decidable.reflection k (\pi_1 q)), c |- kq.
      lemma none : Map.list.find k l' = None.
      {
        match (Map.list.find k l') with | | u end |- f.
        - quod idem est.
        - match (Law1.list.search.provenance k u l' f) with | introduction k' parts' end.
          match parts' with | r inside end.
          let proof qk' := @Transitive.transitivity K R _ (\pi_1 q) k k'
            (@Symmetric.symmetry K R _ k (\pi_1 q) kq) r.
          let proof e
            : ((\pi_1 q) == k') = true
            := modus aequans (Setoid.Decidable.reflection (\pi_1 q) k'), qk'.
          let proof a
            : List.test.any
                (\fun (y : K \Product V) .
                  @Setoid.Decidable.equal_to _ _ (@keyed K R D V) q y)
                l'
              = true
            := Law1.list.anywhere ((==) (\pi_1 q) \compose \pi_1)
                (k' \product u) l' inside e.
          leibniz a in n.
          ex n quodlibet.
      }
      lemma kept : Map.list.remove k (q :: l') = l'.
      {
        apply \delta-reduction Map.list.remove to |- *.
        apply \beta-reduction to |- *.
        leibniz
          (List.Law.filtering.case.recurrence ((=/=) k \compose \pi_1) q l')
          in |- *.
        unfold (_ \compose _) at 1 in |- *.
        leibniz (Law1.list.removing.negation k (\pi_1 q)) in |- *.
        leibniz c in |- *.
        simpl.
        ipso (untouched k l' none).
      }
      leibniz kept in |- *.
      ipso (List.Law.length.case.recurrence q l').
    + intro h.
      lemma kept : Map.list.remove k (q :: l') = q :: Map.list.remove k l'.
      {
        apply \delta-reduction Map.list.remove to |- *.
        apply \beta-reduction to |- *.
        leibniz
          (List.Law.filtering.case.recurrence ((=/=) k \compose \pi_1) q l')
          in |- *.
        unfold (_ \compose _) at 1 in |- *.
        leibniz (Law1.list.removing.negation k (\pi_1 q)) in |- *.
        leibniz c in |- *.
        quod idem est.
      }
      leibniz
        -> kept,
        -> (List.Law.length.case.recurrence q (Map.list.remove k l')),
        -> (IH d' h),
        -> (List.Law.length.case.recurrence q l')
        in |- *.
      quod idem est.
Qed.

Module conversion1. (* Map.Law.conversion *)

(* Map.Law.conversion.distinctness *)
Theorem distinctness
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V),
      @List.test.distinct _ _ (@keyed K R D V) (m \into \List[K \Product V]) = true.
Proof.
  intros K R D V m.
  match m with | introduction l d end.
  ipso (Biconditional.Law.forward.elimination (Assert.Law.specification _) d).
Qed.

(* Map.Law.conversion.search *)
Theorem search
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      find k m = Map.list.find k (m \into \List[K \Product V]).
Proof.
  intros K R D V k m.
  match m with | introduction l d end.
  quod idem est.
Qed.

(* The value at [k] is [v] exactly when [m] pairs [v] with a key related to [k]. *)
(* Map.Law.conversion.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      find k m = Some v
      \Biconditional (\forsome (k' : K), R k k'
        \Conjunction (List.Proposition.BelongsTo (k' \product v) (m \into \List[K \Product V]))).
Proof.
  intros K R D V k v m.
  leibniz (search k m) in |- *.
  divide et impera.
  - intro h.
    ipso (Law1.list.search.provenance k v _ h).
  - intro w.
    match w with | introduction k' parts end.
    match parts with | r c end.
    let proof f
      : Map.list.find k' (m \into \List[K \Product V]) = Some v
      := Law1.list.search.membership (k' \product v) _ (distinctness m) c.
    ipso (trans (Law1.list.search.respect k k' (m \into \List[K \Product V]) r), f).
Qed.

(* Map.Law.conversion.size *)
Theorem size
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V),
      \cardinality (m \into \List[K \Product V]) = \cardinality m.
Proof.
  intros K R D V m.
  quod idem est.
Qed.

End conversion1. (* Map.Law.conversion *)

Module search. (* Map.Law.search *)

(* Related keys find the same value. *)
(* Map.Law.search.respect *)
Theorem respect
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (m : T K V),
      R j k -> find j m = find k m.
Proof.
  intros K R D V j k m r.
  leibniz
    -> (conversion1.search j m),
    -> (conversion1.search k m)
    in |- *.
  ipso (Law1.list.search.respect j k _ r).
Qed.

End search. (* Map.Law.search *)

Module empty1. (* Map.Law.empty *)

(* Map.Law.empty.search *)
Theorem search
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} (V : \Universe) (k : K),
      find k (\empty : T K V) = None.
Proof.
  intros K R D V k.
  quod idem est.
Qed.

End empty1. (* Map.Law.empty *)

Module membership. (* Map.Law.membership *)

(* Map.Law.membership.specification *)
Theorem specification
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      Proposition.BelongsTo k m \Biconditional (\forsome (v : V), find k m = Some v).
Proof.
  intros K R D V k m.
  lemma decided
    : (k \belongs_to m) = true \Biconditional (\forsome (v : V), find k m = Some v).
  {
    unfold (_ \belongs_to _) in |- *.
    simpl.
    unfold belongs_to in |- *.
    match (find k m) with | | w end.
    - divide et impera.
      + quod est absurdum.
      + intro x.
        match x with | introduction w e end.
        ex e quodlibet.
    - divide et impera.
      + intro e.
        exists w.
        quod idem est.
      + intro x.
        quod idem est.
  }
  ipso decided.
Qed.

(* Map.Law.membership.absence *)
Theorem absence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      \neg (Proposition.BelongsTo k m) \Biconditional find k m = None.
Proof.
  intros K R D V k m.
  divide et impera.
  - intro absent.
    match (find k m) with | | w end |- f.
    + quod idem est.
    + lemma present : \forsome (v : V), find k m = Some v.
      {
        exists w.
        ipso f.
      }
      ex (absent (modus aequans (membership.specification k m), present)) quodlibet.
  - intros none c.
    match (modus aequans (membership.specification k m), c) with | introduction v f end.
    leibniz none in f.
    ex f quodlibet.
Qed.

(* Map.Law.membership.reflection *)
Theorem reflection
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      (k \belongs_to m) = true \Biconditional Proposition.BelongsTo k m.
Proof.
  intros K R D V k m.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Map.Law.membership.respect *)
Theorem respect
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (m : T K V),
      R j k -> (j \belongs_to m) = (k \belongs_to m).
Proof.
  intros K R D V j k m r.
  unfold (_ \belongs_to _) in |- *.
  simpl.
  unfold belongs_to in |- *.
  leibniz (search.respect j k m r) in |- *.
  quod idem est.
Qed.

End membership. (* Map.Law.membership *)

Module insertion. (* Map.Law.insertion *)

(* Map.Law.insertion.conversion *)
Theorem conversion
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (p : K \Product V) (m : T K V),
      (insert p m) \into \List[K \Product V]
      = p :: Map.list.remove (\pi_1 p) (m \into \List[K \Product V]).
Proof.
  intros K R D V p m.
  match m with | introduction l d end.
  quod idem est.
Qed.

(* Map.Law.insertion.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      find k (insert (k \product v) m) = Some v.
Proof.
  intros K R D V k v m.
  leibniz (conversion1.search k (insert (k \product v) m)) in |- *.
  leibniz (conversion (k \product v) m) in |- *.
  simpl.
  leibniz (Setoid.Decidable.Law.equality.reflexivity k) in |- *.
  quod idem est.
Qed.

(* Map.Law.insertion.independence *)
Theorem independence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (v : V) (m : T K V),
      \neg (R j k) -> find j (insert (k \product v) m) = find j m.
Proof.
  intros K R D V j k v m jk.
  leibniz (conversion1.search j (insert (k \product v) m)) in |- *.
  leibniz (conversion1.search j m) in |- *.
  leibniz (conversion (k \product v) m) in |- *.
  let proof c := modus aequans (Setoid.Decidable.Law.equality.refutation j k), jk.
  simpl.
  leibniz c in |- *.
  ipso (Law1.list.removing.independence j k _ jk).
Qed.

(* Map.Law.insertion.membership *)
Theorem membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (v : V) (m : T K V),
      Proposition.BelongsTo j (insert (k \product v) m) \Biconditional R j k \Disjunction Proposition.BelongsTo j m.
Proof.
  intros K R D V j k v m.
  lemma decided
    : (j \belongs_to (insert (k \product v) m)) = true
      \Biconditional R j k \Disjunction (j \belongs_to m) = true.
  {
    match (j == k) with | | end |- c.
    - modus aequans (Setoid.Decidable.reflection j k), c |- jk.
      leibniz (Law2.membership.respect j k (insert (k \product v) m) jk) in |- *.
      unfold (_ \belongs_to _) in |- *.
      simpl.
      unfold belongs_to in |- *.
      leibniz (retrieval k v m) in |- *.
      divide et impera.
      + intro t.
        disj jk, _.
      + intro d.
        quod idem est.
    - modus aequans (Setoid.Decidable.Law.equality.refutation j k), c |- jk.
      unfold (_ \belongs_to _) in |- *.
      simpl.
      unfold belongs_to in |- *.
      leibniz (independence j k v m jk) in |- *.
      divide et impera.
      + intro t.
        disj _, t.
      + intro d.
        match d with | e | t end.
        * ex (jk e) quodlibet.
        * ipso t.
  }
  ipso decided.
Qed.

(* Inserting at two unrelated keys in either order gives equivalent maps. *)
(* Map.Law.insertion.commutation *)
Theorem commutation
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (v : V) (w : V) (m : T K V),
      \neg (R j k)
      -> Proposition.Equivalent
          (insert (j \product v) (insert (k \product w) m))
          (insert (k \product w) (insert (j \product v) m)).
Proof.
  intros K R D V j k v w m jk.
  unfold Proposition.Equivalent in |- *.
  intro i.
  match (i == j) with | | end |- c.
  - modus aequans (Setoid.Decidable.reflection i j), c |- ij.
    lemma ik : \neg (R i k).
    {
      intro r.
      ex (jk (@Transitive.transitivity K R _ j i k
                (@Symmetric.symmetry K R _ i j ij) r)) quodlibet.
    }
    leibniz (search.respect i j (insert (j \product v) (insert (k \product w) m)) ij)
      in |- *.
    euclid find j (insert (j \product v) (insert (k \product w) m))
      = Some v
        per retrieval j v (insert (k \product w) m)
      = find j (insert (j \product v) m)
        per symm (retrieval j v m)
      = find i (insert (j \product v) m)
        per search.respect i j (insert (j \product v) m) ij
      = find i (insert (k \product w) (insert (j \product v) m))
        per independence i k w (insert (j \product v) m) ik.
  - modus aequans (Setoid.Decidable.Law.equality.refutation i j), c |- ij.
    leibniz (independence i j v (insert (k \product w) m) ij) in |- *.
    match (i == k) with | | end |- d.
    + modus aequans (Setoid.Decidable.reflection i k), d |- ik.
      leibniz (search.respect i k (insert (k \product w) m) ik) in |- *.
      leibniz (retrieval k w m) in |- *.
      leibniz (search.respect i k (insert (k \product w) (insert (j \product v) m)) ik)
        in |- *.
      ipso (symm (retrieval k w (insert (j \product v) m))).
    + modus aequans (Setoid.Decidable.Law.equality.refutation i k), d |- ik.
      leibniz (independence i k w m ik) in |- *.
      leibniz (independence i k w (insert (j \product v) m) ik) in |- *.
      ipso (symm (independence i j v m ij)).
Qed.

Module size. (* Map.Law.insertion.size *)

(* Map.Law.insertion.size.growth *)
Theorem growth
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      \neg (Proposition.BelongsTo k m) -> \cardinality (insert (k \product v) m) = (\increment (\cardinality m)).
Proof.
  intros K R D V k v m t.
  modus aequans (membership.absence k m), t |- f.
  leibniz (conversion1.search k m) in f.
  leibniz
    <- (conversion1.size (insert (k \product v) m)),
    <- (conversion1.size m)
    in |- *.
  leibniz (conversion (k \product v) m) in |- *.
  let proof u := untouched k (m \into \List[K \Product V]) f.
  ipso
    (trans
      (congru ((\cardinality) \compose (::) (k \product v)), u),
      (List.Law.length.case.recurrence (k \product v) (m \into \List[K \Product V]))).
Qed.

(* Map.Law.insertion.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      Proposition.BelongsTo k m -> \cardinality (insert (k \product v) m) = \cardinality m.
Proof.
  intros K R D V k v m t.
  match (modus aequans (membership.specification k m), t) with | introduction w f end.
  leibniz (conversion1.search k m) in f.
  leibniz
    <- (conversion1.size (insert (k \product v) m)),
    <- (conversion1.size m)
    in |- *.
  leibniz (conversion (k \product v) m) in |- *.
  ipso
    (trans
      (List.Law.length.case.recurrence (k \product v)
        (Map.list.remove k (m \into \List[K \Product V]))),
      (dropped k w _ (conversion1.distinctness m) f)).
Qed.

End size. (* Map.Law.insertion.size *)

Module iteration. (* Map.Law.insertion.iteration *)

(* Inserting pairs whose keys are not related to [k] leaves the value at [k] as it was. *)
(* Map.Law.insertion.iteration.absence *)
Theorem absence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m0 : T K V) (l : \List[K \Product V]),
      (\forall (k' : K) (v : V), (List.Proposition.BelongsTo (k' \product v) l)%list -> \neg (R k k')) ->
      find k (List.fold.left (\swap insert) m0 l)
      = find k m0.
Proof.
  intros K R D V k m0 l.
  extro m0.
  match l with | | q l' by IH end by List.induction.
  - intros m0 h.
    quod idem est.
  - intros m0 h.
    match q with | introduction j w end.
    lemma ne : \neg (R k j).
    {
      ipso (h j w ((Identity.reflexivity _) \disj _)).
    }
    lemma h'
      : \forall (k' : K) (v : V), (List.Proposition.BelongsTo (k' \product v) l')%list -> \neg (R k k').
    {
      intros k' v c.
      ipso (h k' v (_ \disj c)).
    }
    let proof facto
      := Identity.transitivity
          (IH (insert (j \product w) m0) h')
          (independence k j w m0 ne).
    ipso facto.
Qed.

(* Inserting pairs, no two with related keys, puts at [k] the value of the pair whose key is
 * related to [k].
 *)
(* Map.Law.insertion.iteration.presence *)
Theorem presence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (k' : K) (v : V) (m0 : T K V) (l : \List[K \Product V]),
      @List.test.distinct _ _ (@keyed K R D V) l = true ->
      (List.Proposition.BelongsTo (k' \product v) l)%list ->
      R k k' ->
      find k (List.fold.left (\swap insert) m0 l)
      = Some v.
Proof.
  intros K R D V k k' v m0 l.
  extro m0.
  match l with | | q l' by IH end by List.induction.
  - intros m0 d c.
    ex c quodlibet.
  - intros m0 d c r.
    simpl d.
    modus aequans (Bool.Law.and.truth.specification _ _), d |- parts.
    match parts with | n d' end.
    leibniz (List.Law.membership.case.recurrence (k' \product v) q l') in c.
    match c with | e | c' end.
    + leibniz (symm e) in n |- *.
      lemma none
        : \forall (k'' : K) (u : V), (List.Proposition.BelongsTo (k'' \product u) l')%list -> \neg (R k k'').
      {
        intros k'' u cu rk.
        let proof kk := @Transitive.transitivity K R _ k' k k''
          (@Symmetric.symmetry K R _ k k' r) rk.
        let proof e'
          : (k' == k'') = true
          := modus aequans (Setoid.Decidable.reflection k' k''), kk.
        let proof a
          : List.test.any
              (\fun (y : K \Product V) .
                @Setoid.Decidable.equal_to _ _ (@keyed K R D V) (k' \product v) y)
              l'
            = true
          := Law1.list.anywhere ((==) k' \compose \pi_1)
              (k'' \product u) l' cu e'.
        leibniz a in n.
        ex n quodlibet.
      }
      let proof facto
        := Identity.transitivity
            (absence k (insert (k' \product v) m0) l' none)
            (Identity.transitivity
              (search.respect k k' (insert (k' \product v) m0) r)
              (retrieval k' v m0)).
      ipso facto.
    + ipso (IH (insert q m0) d' c' r).
Qed.

End iteration. (* Map.Law.insertion.iteration *)

End insertion. (* Map.Law.insertion *)

(* Map.Law.extended *)
#[local]
Lemma extended
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      extend (k \product v) m
      = match find k m with
        | None   => insert (k \product v) m
        | Some _ => m
        end.
Proof.
  intros K R D V k v m.
  quod idem est.
Qed.

Module extension. (* Map.Law.extension *)

(* Map.Law.extension.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      \neg (Proposition.BelongsTo k m) -> find k (extend (k \product v) m) = Some v.
Proof.
  intros K R D V k v m t.
  modus aequans (membership.absence k m), t |- none.
  leibniz (extended k v m) in |- *.
  leibniz none in |- *.
  ipso (insertion.retrieval k v m).
Qed.

(* Map.Law.extension.preservation *)
Theorem preservation
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      Proposition.BelongsTo k m -> extend (k \product v) m = m.
Proof.
  intros K R D V k v m t.
  match (modus aequans (membership.specification k m), t) with | introduction w found end.
  leibniz (extended k v m) in |- *.
  leibniz found in |- *.
  quod idem est.
Qed.

(* Map.Law.extension.independence *)
Theorem independence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (v : V) (m : T K V),
      \neg (R j k) -> find j (extend (k \product v) m) = find j m.
Proof.
  intros K R D V j k v m jk.
  leibniz (extended k v m) in |- *.
  match (find k m) with | | w end.
  - ipso (insertion.independence j k v m jk).
  - quod idem est.
Qed.

Module size. (* Map.Law.extension.size *)

(* Map.Law.extension.size.growth *)
Theorem growth
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      \neg (Proposition.BelongsTo k m) -> \cardinality (extend (k \product v) m) = (\increment (\cardinality m)).
Proof.
  intros K R D V k v m t.
  let proof g := insertion.size.growth k v m t.
  leibniz (extended k v m) in |- *.
  modus aequans (membership.absence k m), t |- none.
  leibniz none in |- *.
  ipso g.
Qed.

(* Map.Law.extension.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (v : V) (m : T K V),
      Proposition.BelongsTo k m -> \cardinality (extend (k \product v) m) = \cardinality m.
Proof.
  intros K R D V k v m t.
  leibniz (preservation k v m t) in |- *.
  quod idem est.
Qed.

End size. (* Map.Law.extension.size *)

End extension. (* Map.Law.extension *)

Module removing. (* Map.Law.removing *)

(* Map.Law.removing.conversion *)
Theorem conversion
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      (remove k m) \into \List[K \Product V] = Map.list.remove k (m \into \List[K \Product V]).
Proof.
  intros K R D V k m.
  match m with | introduction l d end.
  quod idem est.
Qed.

(* Map.Law.removing.absence *)
Theorem absence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      find k (remove k m) = None.
Proof.
  intros K R D V k m.
  leibniz (conversion1.search k (remove k m)) in |- *.
  leibniz (conversion k m) in |- *.
  ipso (Law1.list.removing.absence k _).
Qed.

(* Map.Law.removing.independence *)
Theorem independence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (m : T K V),
      \neg (R j k) -> find j (remove k m) = find j m.
Proof.
  intros K R D V j k m jk.
  euclid find j (remove k m)
    = Map.list.find j ((remove k m) \into \List[K \Product V])
      per conversion1.search j (remove k m)
    = Map.list.find j (Map.list.remove k (m \into \List[K \Product V]))
      per conversion k m
    = Map.list.find j (m \into \List[K \Product V])
      per Law1.list.removing.independence j k (m \into \List[K \Product V]) jk
    = find j m
      per conversion1.search j m.
Qed.

(* Map.Law.removing.membership *)
Theorem membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (j : K) (k : K) (m : T K V),
      Proposition.BelongsTo j (remove k m) \Biconditional Proposition.BelongsTo j m \Conjunction (\neg (R j k)).
Proof.
  intros K R D V j k m.
  lemma decided
    : (j \belongs_to (remove k m)) = true
      \Biconditional (j \belongs_to m) = true \Conjunction (\neg (R j k)).
  {
    match (j == k) with | | end |- c.
    - modus aequans (Setoid.Decidable.reflection j k), c |- jk.
      unfold (_ \belongs_to _) in |- *.
      simpl.
      unfold belongs_to in |- *.
      leibniz (search.respect j k (remove k m) jk) in |- *.
      leibniz (absence k m) in |- *.
      divide et impera.
      + quod est absurdum.
      + intro h.
        match h with | _ n end.
        ex (n jk) quodlibet.
    - modus aequans (Setoid.Decidable.Law.equality.refutation j k), c |- jk.
      unfold (_ \belongs_to _) in |- *.
      simpl.
      unfold belongs_to in |- *.
      leibniz (independence j k m jk) in |- *.
      divide et impera.
      + intro t.
        conj t, jk.
      + intro h.
        match h with | t _ end.
        ipso t.
  }
  ipso decided.
Qed.

Module size. (* Map.Law.removing.size *)

(* Map.Law.removing.size.shrinkage *)
Theorem shrinkage
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      Proposition.BelongsTo k m -> (\increment (\cardinality (remove k m))) = \cardinality m.
Proof.
  intros K R D V k m t.
  match (modus aequans (membership.specification k m), t) with | introduction w f end.
  leibniz (conversion1.search k m) in f.
  leibniz
    <- (conversion1.size (remove k m)),
    <- (conversion1.size m)
    in |- *.
  leibniz (conversion k m) in |- *.
  ipso (dropped k w _ (conversion1.distinctness m) f).
Qed.

(* Map.Law.removing.size.invariance *)
Theorem invariance
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      \neg (Proposition.BelongsTo k m) -> \cardinality (remove k m) = \cardinality m.
Proof.
  intros K R D V k m t.
  modus aequans (membership.absence k m), t |- f.
  leibniz (conversion1.search k m) in f.
  leibniz
    <- (conversion1.size (remove k m)),
    <- (conversion1.size m)
    in |- *.
  leibniz (conversion k m) in |- *.
  leibniz (untouched k (m \into \List[K \Product V]) f) in |- *.
  quod idem est.
Qed.

End size. (* Map.Law.removing.size *)

End removing. (* Map.Law.removing *)

(* When [k] finds nothing, no pair has a key related to [k]. *)
(* Map.Law.unrelated *)
#[local]
Lemma unrelated
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (l : \List[K \Product V]),
      @List.test.distinct _ _ (@keyed K R D V) l = true
      -> Map.list.find k l = None
      -> \forall (q : K \Product V), (List.Proposition.BelongsTo q l)%list -> \neg (R k (\pi_1 q)).
Proof.
  intros K R D V k l d n q c r.
  let proof f := Law1.list.search.membership q l d c.
  leibniz (symm (Law1.list.search.respect k (\pi_1 q) l r)) in f.
  leibniz n in f.
  ex f quodlibet.
Qed.

(* Inserting each pair with a new value is inserting the new pairs. *)
(* Map.Law.fused *)
#[local]
Lemma fused
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (g : K \Product V -> V) (m0 : T K V) (l : \List[K \Product V]),
      List.fold.left
        (\fun (m : T K V) (q : K \Product V) . insert ((\pi_1 q) \product (g q)) m) m0 l
      = List.fold.left (\swap insert) m0
          ((\fun (x : K \Product V) . ((\pi_1 x) \product (g x))) \map l).
Proof.
  intros K R D V g m0 l.
  extro m0.
  match l with | | q l' by IH end by List.induction.
  - intro m0.
    quod idem est.
  - intro m0.
    leibniz
      (List.Law.mapping.case.recurrence (\fun (x : K \Product V) . ((\pi_1 x) \product (g x))) q l')
      in |- *.
    ipso (IH (insert ((\pi_1 q) \product (g q)) m0)).
Qed.

(* Inserting pairs at keys not related to [k], each with a new value, leaves the value at [k]. *)
(* Map.Law.untraversed *)
#[local]
Lemma untraversed
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (g : K \Product V -> V) (k : K) (m0 : T K V) (l : \List[K \Product V]),
      (\forall (q : K \Product V), (List.Proposition.BelongsTo q l)%list -> \neg (R k (\pi_1 q)))
      -> find k
          (List.fold.left
            (\fun (m : T K V) (q : K \Product V) . insert ((\pi_1 q) \product (g q)) m) m0 l)
         = find k m0.
Proof.
  intros K R D V g k m0 l h.
  lemma none
    : \forall (k' : K) (v : V),
        (List.Proposition.BelongsTo (k' \product v) ((\fun (x : K \Product V) . ((\pi_1 x) \product (g x))) \map l))%list
        -> \neg (R k k').
  {
    intros k' v c.
    modus aequans (List.Law.mapping.membership.specification _ _ _), c |- w.
    match w with | introduction x parts end.
    match parts with | inside e end.
    let proof e'
      : k' = \pi_1 x
      := congru \pi_1, e.
    leibniz e' in |- *.
    ipso (h x inside).
  }
  let proof facto
    := Identity.transitivity
        (congru (find k), (fused g m0 l))
        (insertion.iteration.absence k m0 _ none).
  ipso facto.
Qed.

(* Inserting pairs with new values puts at [k] the new value of the pair at a key related to
 * [k], when no two keys are related.
 *)
(* Map.Law.traversed *)
#[local]
Lemma traversed
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (g : K \Product V -> V) (k : K) (k' : K) (w : V) (m0 : T K V) (l : \List[K \Product V]),
      @List.test.distinct _ _ (@keyed K R D V) l = true
      -> (List.Proposition.BelongsTo (k' \product w) l)%list
      -> R k k'
      -> find k
          (List.fold.left
            (\fun (m : T K V) (q : K \Product V) . insert ((\pi_1 q) \product (g q)) m) m0 l)
         = Some (g (k' \product w)).
Proof.
  intros K R D V g k k' w m0 l d c r.
  let proof c'
    : (List.Proposition.BelongsTo (k' \product (g (k' \product w))) ((\fun (x : K \Product V) . ((\pi_1 x) \product (g x))) \map l))%list
    := List.Law.mapping.preservation.membership
        (\fun (x : K \Product V) . ((\pi_1 x) \product (g x))) (k' \product w) l c.
  let proof facto
    := Identity.transitivity
        (congru (find k), (fused g m0 l))
        (insertion.iteration.presence k k' (g (k' \product w)) m0 _
          (Law1.list.mapping.distinctness g l d) c' r).
  ipso facto.
Qed.

Module union. (* Map.Law.union *)

(* Map.Law.union.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (k : K) (m1 : T K V) (m2 : T K V),
      find k (union f m1 m2) = Option.adjoin f (find k m1) (find k m2).
Proof.
  intros K R D V f k m1 m2.
  leibniz (conversion1.search k m2) in |- *.
  match (Map.list.find k (m2 \into \List[K \Product V])) with | | w end |- found.
  - let proof facto
      : find k (union f m1 m2) = find k m1
      := untraversed
          (\fun (x : K \Product V) .
            match find (\pi_1 x) m1 with
            | None    => \pi_2 x
            | Some v1 => f v1 (\pi_2 x)
            end)
          k m1 (m2 \into \List[K \Product V])
          (unrelated k _ (conversion1.distinctness m2) found).
    leibniz facto in |- *.
    match (find k m1) with | | a end; quod idem est.
  - match (Law1.list.search.provenance k w _ found) with | introduction k' parts end.
    match parts with | r c end.
    let proof facto
      : find k (union f m1 m2)
        = Some (match find k' m1 with
                | None    => w
                | Some v1 => f v1 w
                end)
      := traversed
          (\fun (x : K \Product V) .
            match find (\pi_1 x) m1 with
            | None    => \pi_2 x
            | Some v1 => f v1 (\pi_2 x)
            end)
          k k' w m1 (m2 \into \List[K \Product V]) (conversion1.distinctness m2) c r.
    leibniz facto in |- *.
    leibniz (search.respect k k' m1 r) in |- *.
    match (find k' m1) with | | a end; quod idem est.
Qed.

(* Map.Law.union.membership *)
Theorem membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (k : K) (m1 : T K V) (m2 : T K V),
      Proposition.BelongsTo k (union f m1 m2) \Biconditional Proposition.BelongsTo k m1 \Disjunction Proposition.BelongsTo k m2.
Proof.
  intros K R D V f k m1 m2.
  lemma decided
    : (k \belongs_to (union f m1 m2)) = true
      \Biconditional (k \belongs_to m1) = true \Disjunction (k \belongs_to m2) = true.
  {
    unfold (_ \belongs_to _) in |- *.
    simpl.
    unfold belongs_to in |- *.
    leibniz (retrieval f k m1 m2) in |- *.
    match (find k m1) with | | a end; match (find k m2) with | | b end; simpl.
    - divide et impera.
      + quod est absurdum.
      + intro d.
        match d with | e | e end; ex e quodlibet.
    - divide et impera.
      + intro t.
        disj _, t.
      + intro d.
        quod idem est.
    - divide et impera.
      + intro t.
        disj t, _.
      + intro d.
        quod idem est.
    - divide et impera.
      + intro t.
        disj t, _.
      + intro d.
        quod idem est.
  }
  ipso decided.
Qed.

(* Map.Law.union.associativity *)
Theorem associativity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) {S : Semi.Group f} (m1 : T K V) (m2 : T K V) (m3 : T K V),
      Proposition.Equivalent (union f (union f m1 m2) m3) (union f m1 (union f m2 m3)).
Proof.
  intros K R D V f S m1 m2 m3.
  unfold Proposition.Equivalent in |- *.
  intro k.
  euclid find k (union f (union f m1 m2) m3)
    = Option.adjoin f (find k (union f m1 m2)) (find k m3)
      per retrieval f k (union f m1 m2) m3
    = Option.adjoin f (Option.adjoin f (find k m1) (find k m2)) (find k m3)
      per retrieval f k m1 m2
    = Option.adjoin f (find k m1) (Option.adjoin f (find k m2) (find k m3))
      per Option.Law.adjoining.associativity (op := f) (find k m1) (find k m2) (find k m3)
    = Option.adjoin f (find k m1) (find k (union f m2 m3))
      per retrieval f k m2 m3
    = find k (union f m1 (union f m2 m3))
      per retrieval f k m1 (union f m2 m3).
Qed.

(* Map.Law.union.commutativity *)
Theorem commutativity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) {C : Commutative f} (m1 : T K V) (m2 : T K V),
      Proposition.Equivalent (union f m1 m2) (union f m2 m1).
Proof.
  intros K R D V f C m1 m2.
  unfold Proposition.Equivalent in |- *.
  intro k.
  leibniz (retrieval f k m1 m2) in |- *.
  leibniz (retrieval f k m2 m1) in |- *.
  ipso (Option.Law.adjoining.commutativity _ _).
Qed.

(* Map.Law.union.idempotence *)
Theorem idempotence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) {I : Idempotent f} (m : T K V),
      Proposition.Equivalent (union f m m) m.
Proof.
  intros K R D V f I m.
  unfold Proposition.Equivalent in |- *.
  intro k.
  leibniz (retrieval f k m m) in |- *.
  ipso (Option.Law.adjoining.idempotence _).
Qed.

Module left. (* Map.Law.union.left *)

(* Map.Law.union.left.identity *)
Theorem identity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (m : T K V),
      Proposition.Equivalent (union f \empty m) m.
Proof.
  intros K R D V f m.
  unfold Proposition.Equivalent in |- *.
  intro k.
  leibniz (retrieval f k \empty m) in |- *.
  leibniz (empty1.search V k) in |- *.
  ipso (Option.Law.adjoining.left.identity f _).
Qed.

End left. (* Map.Law.union.left *)

Module right. (* Map.Law.union.right *)

(* Map.Law.union.right.identity *)
Theorem identity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (m : T K V),
      Proposition.Equivalent (union f m \empty) m.
Proof.
  intros K R D V f m.
  unfold Proposition.Equivalent in |- *.
  intro k.
  leibniz (retrieval f k m \empty) in |- *.
  leibniz (empty1.search V k) in |- *.
  ipso (Option.Law.adjoining.right.identity f _).
Qed.

End right. (* Map.Law.union.right *)

End union. (* Map.Law.union *)

Module intersection. (* Map.Law.intersection *)

(* Map.Law.intersection.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (k : K) (m1 : T K V) (m2 : T K V),
      find k (intersection f m1 m2)
      = (find k m1) \bind (\fun (a : V) . (f a) \map (find k m2)).
Proof.
  intros K R D V f k m1 m2.
  leibniz (conversion1.search k m1) in |- *.
  match (Map.list.find k (m1 \into \List[K \Product V])) with | | a end |- found.
  - lemma h
      : \forall (q : K \Product V),
          (List.Proposition.BelongsTo q (List.filter
                  (\fun (x : K \Product V) .
                    match find (\pi_1 x) m2 with
                    | None   => false
                    | Some _ => true
                    end)
                  (m1 \into \List[K \Product V])))%list
          -> \neg (R k (\pi_1 q)).
    {
      intros q c.
      modus aequans (List.Law.filtering.specification _ _ _), c |- parts.
      match parts with | inside _ end.
      ipso (unrelated k _ (conversion1.distinctness m1) found q inside).
    }
    let proof facto
      : find k (intersection f m1 m2) = find k \empty
      := untraversed
          (\fun (x : K \Product V) .
            match find (\pi_1 x) m2 with
            | None    => \pi_2 x
            | Some v2 => f (\pi_2 x) v2
            end)
          k \empty _ h.
    ipso (trans facto, (empty1.search V k)).
  - match (Law1.list.search.provenance k a _ found) with | introduction k' parts end.
    match parts with | r c end.
    leibniz (search.respect k k' m2 r) in |- *.
    match (find k' m2) with | | b end |- e.
    + lemma h
        : \forall (q : K \Product V),
            (List.Proposition.BelongsTo q (List.filter
                    (\fun (x : K \Product V) .
                      match find (\pi_1 x) m2 with
                      | None   => false
                      | Some _ => true
                      end)
                    (m1 \into \List[K \Product V])))%list
            -> \neg (R k (\pi_1 q)).
      {
        intros q cq rq.
        modus aequans (List.Law.filtering.specification _ _ _), cq |- parts'.
        match parts' with | _ t end.
        let proof s := Identity.transitivity
          (symm (search.respect k (\pi_1 q) m2 rq))
          (search.respect k k' m2 r).
        leibniz
          -> s,
          -> e
          in t.
        ex t quodlibet.
      }
      let proof facto
        : find k (intersection f m1 m2) = find k \empty
        := untraversed
            (\fun (x : K \Product V) .
              match find (\pi_1 x) m2 with
              | None    => \pi_2 x
              | Some v2 => f (\pi_2 x) v2
              end)
            k \empty _ h.
      ipso (trans facto, (empty1.search V k)).
    + lemma t
        : (\fun (x : K \Product V) .
            match find (\pi_1 x) m2 with
            | None   => false
            | Some _ => true
            end)
            (k' \product a)
          = true.
      {
        simpl.
        leibniz e in |- *.
        quod idem est.
      }
      let proof c'
        := modus aequans
            (List.Law.filtering.specification _ (k' \product a) (m1 \into \List[K \Product V])),
            (c \conj t).
      let proof d
        := @List.Law.distinct.filtering.distinctness _ _ (@keyed K R D V)
            (\fun (x : K \Product V) .
              match find (\pi_1 x) m2 with
              | None   => false
              | Some _ => true
              end)
            (m1 \into \List[K \Product V]) (conversion1.distinctness m1).
      let proof facto
        : find k (intersection f m1 m2)
          = Some (match find k' m2 with
                  | None    => a
                  | Some v2 => f a v2
                  end)
        := traversed
            (\fun (x : K \Product V) .
              match find (\pi_1 x) m2 with
              | None    => \pi_2 x
              | Some v2 => f (\pi_2 x) v2
              end)
            k k' a \empty _ d c' r.
      leibniz facto in |- *.
      leibniz e in |- *.
      quod idem est.
Qed.

(* Map.Law.intersection.membership *)
Theorem membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (k : K) (m1 : T K V) (m2 : T K V),
      Proposition.BelongsTo k (intersection f m1 m2) \Biconditional Proposition.BelongsTo k m1 \Conjunction Proposition.BelongsTo k m2.
Proof.
  intros K R D V f k m1 m2.
  lemma decided
    : (k \belongs_to (intersection f m1 m2)) = true
      \Biconditional (k \belongs_to m1) = true \Conjunction (k \belongs_to m2) = true.
  {
    unfold (_ \belongs_to _) in |- *.
    simpl.
    unfold belongs_to in |- *.
    leibniz (retrieval f k m1 m2) in |- *.
    match (find k m1) with | | a end; match (find k m2) with | | b end; simpl.
    - divide et impera.
      + quod est absurdum.
      + intro c.
        match c with | e _ end.
        ex e quodlibet.
    - divide et impera.
      + quod est absurdum.
      + intro c.
        match c with | e _ end.
        ex e quodlibet.
    - divide et impera.
      + quod est absurdum.
      + intro c.
        match c with | _ e end.
        ex e quodlibet.
    - divide et impera.
      + intro t.
        ipso ((Identity.reflexivity true) \conj (Identity.reflexivity true)).
      + intro c.
        quod idem est.
  }
  ipso decided.
Qed.

(* Map.Law.intersection.associativity *)
Theorem associativity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) {S : Semi.Group f} (m1 : T K V) (m2 : T K V) (m3 : T K V),
      Proposition.Equivalent (intersection f (intersection f m1 m2) m3)
        (intersection f m1 (intersection f m2 m3)).
Proof.
  intros K R D V f S m1 m2 m3.
  unfold Proposition.Equivalent in |- *.
  intro k.
  leibniz (retrieval f k (intersection f m1 m2) m3) in |- *.
  leibniz (retrieval f k m1 m2) in |- *.
  leibniz (retrieval f k m1 (intersection f m2 m3)) in |- *.
  leibniz (retrieval f k m2 m3) in |- *.
  match (find k m1) with | | a end; try? [quod idem est].
  match (find k m2) with | | b end; try? [quod idem est].
  match (find k m3) with | | c end; try? [quod idem est].
  ipso (congru Some, (Associative.associativity a b c)).
Qed.

(* Map.Law.intersection.commutativity *)
Theorem commutativity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) {C : Commutative f} (m1 : T K V) (m2 : T K V),
      Proposition.Equivalent (intersection f m1 m2) (intersection f m2 m1).
Proof.
  intros K R D V f C m1 m2.
  unfold Proposition.Equivalent in |- *.
  intro k.
  leibniz (retrieval f k m1 m2) in |- *.
  leibniz (retrieval f k m2 m1) in |- *.
  match (find k m1) with | | a end; match (find k m2) with | | b end; try? [quod idem est].
  ipso (congru Some, (Commutative.commutativity a b)).
Qed.

(* Map.Law.intersection.idempotence *)
Theorem idempotence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) {I : Idempotent f} (m : T K V),
      Proposition.Equivalent (intersection f m m) m.
Proof.
  intros K R D V f I m.
  unfold Proposition.Equivalent in |- *.
  intro k.
  leibniz (retrieval f k m m) in |- *.
  match (find k m) with | | a end; try? [quod idem est].
  ipso (congru Some, (Idempotent.idempotence a)).
Qed.

(* The intersection with the empty map, on either side, is empty. *)
(* Map.Law.intersection.annihilativity *)
Theorem annihilativity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (m : T K V),
      Proposition.Equivalent (intersection f \empty m) \empty
      \Conjunction Proposition.Equivalent (intersection f m \empty) \empty.
Proof.
  intros K R D V f m.
  lemma left : Proposition.Equivalent (intersection f \empty m) \empty.
  {
    unfold Proposition.Equivalent in |- *.
    intro k.
    leibniz (retrieval f k \empty m) in |- *.
    leibniz (empty1.search V k) in |- *.
    quod idem est.
  }
  lemma right : Proposition.Equivalent (intersection f m \empty) \empty.
  {
    unfold Proposition.Equivalent in |- *.
    intro k.
    leibniz (retrieval f k m \empty) in |- *.
    leibniz (empty1.search V k) in |- *.
    match (find k m) with | | a end; quod idem est.
  }
  conj left, right.
Qed.

End intersection. (* Map.Law.intersection *)

Module filtering. (* Map.Law.filtering *)

(* Map.Law.filtering.conversion *)
Theorem conversion
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (p : K -> V -> \Bool) (m : T K V),
      (filter p m) \into \List[K \Product V]
      = List.filter (\fun (x : K \Product V) . p (\pi_1 x) (\pi_2 x)) (m \into \List[K \Product V]).
Proof.
  intros K R D V p m.
  match m with | introduction l d end.
  quod idem est.
Qed.

(* [filter p m] has [v] at [k] exactly when [m] does and [p k v] holds, for a [p] that gives
 * related keys one answer.
 *)
(* Map.Law.filtering.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (p : K -> V -> \Bool) (k : K) (v : V) (m : T K V),
      (\forall (k1 : K) (k2 : K) (w : V), R k1 k2 -> p k1 w = p k2 w)
      -> (find k (filter p m) = Some v \Biconditional find k m = Some v \Conjunction p k v = true).
Proof.
  intros K R D V p k v m h.
  divide et impera.
  - intro e.
    modus aequans (conversion1.retrieval k v (filter p m)), e |- w.
    match w with | introduction k' parts end.
    match parts with | r c end.
    leibniz (conversion p m) in c.
    modus aequans (List.Law.filtering.specification _ _ _), c |- parts'.
    match parts' with | c' t end.
    let proof t'
      : p k' v = true
      := t.
    leibniz (symm (h k k' v r)) in t'.
    let proof f
      : find k m = Some v
      := Identity.transitivity (conversion1.search k m)
          (Identity.transitivity (Law1.list.search.respect k k' _ r)
            (Law1.list.search.membership (k' \product v) _ (conversion1.distinctness m) c')).
    conj f, t'.
  - intro e.
    match e with | f t end.
    modus aequans (conversion1.retrieval k v m), f |- w.
    match w with | introduction k' parts end.
    match parts with | r c end.
    leibniz (h k k' v r) in t.
    let proof c'
      := modus aequans
          (List.Law.filtering.specification
            (\fun (x : K \Product V) . p (\pi_1 x) (\pi_2 x)) (k' \product v)
            (m \into \List[K \Product V])),
          (c \conj t).
    leibniz (symm (conversion p m)) in c'.
    let proof facto
      := Identity.transitivity (conversion1.search k (filter p m))
          (Identity.transitivity (Law1.list.search.respect k k' _ r)
            (Law1.list.search.membership (k' \product v) _
              (conversion1.distinctness (filter p m)) c')).
    ipso facto.
Qed.

End filtering. (* Map.Law.filtering *)

(* Map.Law.mapped *)
#[local]
Lemma mapped
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (f : V -> W) (k : K) (l : \List[K \Product V]),
      Map.list.find k ((\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) \map l)
      = f \map (Map.list.find k l).
Proof.
  intros K R D V W f k l.
  match l with | | q l' by IH end by List.induction.
  - quod idem est.
  - leibniz
      (List.Law.mapping.case.recurrence
        (\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) q l')
      in |- *.
    simpl.
    match (k == (\pi_1 q)) with | | end; try? [quod idem est].
    ipso IH.
Qed.

Module mapping. (* Map.Law.mapping *)

(* Map.Law.mapping.conversion *)
Theorem conversion
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (f : V -> W) (m : T K V),
      (map f m) \into \List[K \Product W]
      = (\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) \map (m \into \List[K \Product V]).
Proof.
  intros K R D V W f m.
  match m with | introduction l d end.
  quod idem est.
Qed.

(* Map.Law.mapping.search *)
Theorem search
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (f : V -> W) (k : K) (m : T K V),
      find k (map f m) = f \map (find k m).
Proof.
  intros K R D V W f k m.
  leibniz (conversion1.search k (map f m)) in |- *.
  leibniz (conversion1.search k m) in |- *.
  leibniz (conversion f m) in |- *.
  ipso (mapped f k _).
Qed.

(* Map.Law.mapping.membership *)
Theorem membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (f : V -> W) (k : K) (m : T K V),
      (k \belongs_to (map f m)) = (k \belongs_to m).
Proof.
  intros K R D V W f k m.
  unfold (_ \belongs_to _) in |- *.
  simpl.
  unfold belongs_to in |- *.
  leibniz (search f k m) in |- *.
  match (find k m) with | | v end; quod idem est.
Qed.

(* Map.Law.mapping.keys *)
Theorem keys
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (f : V -> W) (m : T K V),
      keys.list (map f m) = keys.list m.
Proof.
  intros K R D V W f m.
  unfold keys.list in |- *.
  leibniz (conversion f m) in |- *.
  ipso (List.Law.mapping.composition
          (\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) \pi_1 _).
Qed.

(* Map.Law.mapping.values *)
Theorem values
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (f : V -> W) (m : T K V),
      values (map f m) = f \map (values m).
Proof.
  intros K R D V W f m.
  unfold values in |- *.
  leibniz (conversion f m) in |- *.
  let proof l := List.Law.mapping.composition
    (\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) \pi_2 (m \into \List[K \Product V]).
  let proof r := List.Law.mapping.composition \pi_2 f (m \into \List[K \Product V]).
  ipso (trans l, (symm r)).
Qed.

(* Map.Law.mapping.size *)
Theorem size
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    {W : \Universe}
      (f : V -> W) (m : T K V),
      \cardinality (map f m) = \cardinality m.
Proof.
  intros K R D V W f m.
  leibniz
    <- (conversion1.size (map f m)),
    <- (conversion1.size m)
    in |- *.
  leibniz (conversion f m) in |- *.
  ipso (List.Law.mapping.preservation.length
          (\fun (x : K \Product V) . ((\pi_1 x) \product (f (\pi_2 x)))) (m \into \List[K \Product V])).
Qed.

End mapping. (* Map.Law.mapping *)

Module keys. (* Map.Law.keys *)

Module list. (* Map.Law.keys.list *)

(* A map holds [k] exactly when [k] is related to one of its keys. *)
(* Map.Law.keys.list.membership *)
Theorem membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (k : K) (m : T K V),
      Proposition.BelongsTo k m \Biconditional (\forsome (k' : K), R k k' \Conjunction List.Proposition.BelongsTo k' (keys.list m)).
Proof.
  intros K R D V k m.
  let proof s := membership.specification k m.
  divide et impera.
  - intro t.
    modus aequans s, t |- w.
    match w with | introduction v f end.
    modus aequans (conversion1.retrieval k v m), f |- x.
    match x with | introduction k' parts end.
    match parts with | r c end.
    exists k'.
    ipso (r \conj (List.Law.mapping.preservation.membership \pi_1 (k' \product v) _ c)).
  - intro x.
    match x with | introduction k' parts end.
    match parts with | r c end.
    modus aequans
      (List.Law.mapping.membership.specification \pi_1 k' (m \into \List[K \Product V])), c |- y.
    match y with | introduction q parts' end.
    match parts' with | inside e end.
    let proof f := Law1.list.search.membership q _ (conversion1.distinctness m) inside.
    leibniz (symm e) in f.
    lemma w : \forsome (v : V), find k m = Some v.
    {
      exists (\pi_2 q).
      ipso (Identity.transitivity (conversion1.search k m)
              (Identity.transitivity (Law1.list.search.respect k k' _ r) f)).
    }
    ipso (modus aequans s, w).
Qed.

(* Map.Law.keys.list.length *)
Theorem length
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V),
      \cardinality (keys.list m) = \cardinality m.
Proof.
  intros K R D V m.
  ipso (List.Law.mapping.preservation.length \pi_1 (m \into \List[K \Product V])).
Qed.

End list. (* Map.Law.keys.list *)

Module menge. (* Map.Law.keys.menge *)

(* Map.Law.keys.menge.membership *)
Theorem membership
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe} (k : K)
    (m : T K V),
      (k \belongs_to (keys.menge m)) = (k \belongs_to m).
Proof.
  intros K R D V k m.
  let proof i := Menge.Law.insertion.iteration.membership k \empty (keys.list m).
  let proof s := keys.list.membership k m.
  let proof a := List.Law.quantification.any.reflection (\fun (x : K) . k == x) (keys.list m).
  let proof b
    := List.Law.quantification.any.specification (\fun (x : K) . (k == x) = true) (keys.list m).
  lemma x : Menge.Proposition.BelongsTo k (keys.menge m) \Biconditional Proposition.BelongsTo k m.
  {
    divide et impera.
    - intro t.
      match (modus aequans i, t) with | e | y end.
      + ex (Menge.Law.empty.membership k e) quodlibet.
      + match (modus aequans b, (modus aequans a, y)) with | introduction k' parts end.
        match parts with | c r end.
        lemma w : \forsome (z : K), R k z \Conjunction (List.Proposition.BelongsTo z (keys.list m)).
        {
          exists k'.
          ipso ((modus aequans (Setoid.Decidable.reflection k k'), r) \conj c).
        }
        ipso (modus aequans s, w).
    - intro t.
      match (modus aequans s, t) with | introduction k' parts end.
      match parts with | r c end.
      lemma w : \forsome (z : K), (List.Proposition.BelongsTo z (keys.list m)) \Conjunction (k == z) = true.
      {
        exists k'.
        ipso (c \conj (modus aequans (Setoid.Decidable.reflection k k'), r)).
      }
      ipso (modus aequans i, (_ \disj (modus aequans a, (modus aequans b, w)))).
  }
  ipso (Bool.Law.truth.extensionality _ _ x).
Qed.

(* The keys of a union are the keys of either map, whatever [f] merges. *)
(* Map.Law.keys.menge.union *)
Theorem union
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V),
      Menge.Proposition.Equivalent (keys.menge (union f m1 m2))
        (Menge.union (keys.menge m1) (keys.menge m2)).
Proof.
  intros K R D V f m1 m2.
  unfold Menge.Proposition.Equivalent in |- *.
  intro a.
  leibniz (membership a (Map.union f m1 m2)) in |- *.
  let proof r
    : (a \belongs_to (Menge.union (keys.menge m1) (keys.menge m2))) = true
      \Biconditional (a \belongs_to (keys.menge m1)) = true
        \Disjunction (a \belongs_to (keys.menge m2)) = true
    := Menge.Law.union.membership a (keys.menge m1) (keys.menge m2).
  leibniz
    -> (membership a m1),
    -> (membership a m2)
    in r.
  ipso (Bool.Law.truth.extensionality _ _
          (Biconditional.Law.transitivity
            (Law2.union.membership f a m1 m2) (Biconditional.Law.symmetry r))).
Qed.

(* The keys of an intersection are the keys of both maps. *)
(* Map.Law.keys.menge.intersection *)
Theorem intersection
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (f : V -> V -> V) (m1 : T K V) (m2 : T K V),
      Menge.Proposition.Equivalent (keys.menge (intersection f m1 m2))
        (Menge.intersection (keys.menge m1) (keys.menge m2)).
Proof.
  intros K R D V f m1 m2.
  unfold Menge.Proposition.Equivalent in |- *.
  intro a.
  leibniz (membership a (Map.intersection f m1 m2)) in |- *.
  let proof r
    : (a \belongs_to (Menge.intersection (keys.menge m1) (keys.menge m2))) = true
      \Biconditional (a \belongs_to (keys.menge m1)) = true
        \Conjunction (a \belongs_to (keys.menge m2)) = true
    := Menge.Law.intersection.membership a (keys.menge m1) (keys.menge m2).
  leibniz
    -> (membership a m1),
    -> (membership a m2)
    in r.
  ipso (Bool.Law.truth.extensionality _ _
          (Biconditional.Law.transitivity
            (Law2.intersection.membership f a m1 m2) (Biconditional.Law.symmetry r))).
Qed.

End menge. (* Map.Law.keys.menge *)

End keys. (* Map.Law.keys *)

Module empty2. (* Map.Law.empty *)

Module keys. (* Map.Law.empty.keys *)

(* The empty map has no keys. *)
(* Map.Law.empty.keys.menge *)
Theorem menge
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} (V : \Universe),
      Menge.Proposition.Equivalent (keys.menge (\empty : T K V)) \empty.
Proof.
  intros K R D V.
  unfold Menge.Proposition.Equivalent in |- *.
  intro a.
  leibniz (keys.menge.membership a (\empty : T K V)) in |- *.
  quod idem est.
Qed.

End keys. (* Map.Law.empty.keys *)

End empty2. (* Map.Law.empty *)

Module empty := empty1 <+ empty2. (* Map.Law.empty *)

Module values. (* Map.Law.values *)

(* Map.Law.values.length *)
Theorem length
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V),
      \cardinality (values m) = \cardinality m.
Proof.
  intros K R D V m.
  ipso (List.Law.mapping.preservation.length \pi_2 (m \into \List[K \Product V])).
Qed.

End values. (* Map.Law.values *)

Module conversion2. (* Map.Law.conversion *)

Module list. (* Map.Law.conversion.list *)

Module case. (* Map.Law.conversion.list.case *)

(* Map.Law.conversion.list.case.base *)
Theorem base
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} (V : \Universe),
      ([]%list \into T K V) = \empty.
Proof.
  intros K R D V.
  quod idem est.
Qed.

End case. (* Map.Law.conversion.list.case *)

(* Map.Law.conversion.list.appending *)
Theorem appending
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (l : \List[K \Product V]) (p : K \Product V),
      (List.append p l) \into T K V = insert p (l \into T K V).
Proof.
  intros K R D V l p.
  euclid (List.append p l) \into T K V
    = List.fold.left (\swap insert) \empty
        (List.append p l)
      per definitionem
    = List.fold.left (\swap insert)
        (List.fold.left (\swap insert) \empty l)
        (p :: [])%list
      per (List.Law.appending.specification p l),
        (List.Law.folding.left.composition.over.concatenation
          (\swap insert)
          (\empty) l (p :: [])%list)
    = insert p (l \into T K V)
      per definitionem.
Qed.

(* Map.Law.conversion.list.retrieval *)
Theorem retrieval
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (l : \List[K \Product V]) (k : K) (v : V),
      find k ((List.append (k \product v) l) \into T K V) = Some v.
Proof.
  intros K R D V l k v.
  leibniz (appending l (k \product v)) in |- *.
  ipso (insertion.retrieval k v (l \into T K V)).
Qed.

(* Map.Law.conversion.list.independence *)
Theorem independence
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (l : \List[K \Product V]) (p : K \Product V) (j : K),
      \neg (R j (\pi_1 p)) ->
      find j ((List.append p l) \into T K V) = find j (l \into T K V).
Proof.
  intros K R D V l p j ne.
  leibniz (appending l p) in |- *.
  match p with | introduction k v end.
  ipso (insertion.independence j k v (l \into T K V) ne).
Qed.

End list. (* Map.Law.conversion.list *)

End conversion2. (* Map.Law.conversion *)

Module conversion := conversion1 <+ conversion2. (* Map.Law.conversion *)

Module equivalence. (* Map.Law.equivalence *)

(* Map.Law.equivalence.reflexivity *)
Theorem reflexivity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V),
      Proposition.Equivalent m m.
Proof.
  intros K R D V m.
  unfold Proposition.Equivalent in |- *.
  intro k.
  quod idem est.
Qed.

(* Map.Law.equivalence.symmetry *)
Theorem symmetry
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (m1 : T K V) (m2 : T K V),
      Proposition.Equivalent m1 m2 -> Proposition.Equivalent m2 m1.
Proof.
  intros K R D V m1 m2 h.
  unfold Proposition.Equivalent in h |- *.
  intro k.
  ipso (symm (h k)).
Qed.

(* Map.Law.equivalence.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (m1 : T K V) (m2 : T K V) (m3 : T K V),
      Proposition.Equivalent m1 m2 -> Proposition.Equivalent m2 m3 -> Proposition.Equivalent m1 m3.
Proof.
  intros K R D V m1 m2 m3 h12 h23.
  unfold Proposition.Equivalent in h12, h23 |- *.
  intro k.
  ipso (trans (h12 k), (h23 k)).
Qed.

End equivalence. (* Map.Law.equivalence *)

Module inclusion. (* Map.Law.inclusion *)

(* Map.Law.inclusion.specification *)
Theorem specification
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (m1 : T K V) (m2 : T K V),
      Proposition.IncludedIn m1 m2
      \Biconditional (\forall (k : K) (v : V), find k m1 = Some v -> find k m2 = Some v).
Proof.
  intros K R D V m1 m2.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Map.Law.inclusion.reflexivity *)
Theorem reflexivity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V),
      Proposition.IncludedIn m m.
Proof.
  intros K R D V m.
  intros k v h.
  ipso h.
Qed.

(* Map.Law.inclusion.transitivity *)
Theorem transitivity
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (m1 : T K V) (m2 : T K V) (m3 : T K V),
      Proposition.IncludedIn m1 m2 -> Proposition.IncludedIn m2 m3 -> Proposition.IncludedIn m1 m3.
Proof.
  intros K R D V m1 m2 m3 h12 h23.
  intros k v h.
  ipso (h23 k v (h12 k v h)).
Qed.

(* Map.Law.inclusion.antisymmetry *)
Theorem antisymmetry
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      (m1 : T K V) (m2 : T K V),
      Proposition.IncludedIn m1 m2 -> Proposition.IncludedIn m2 m1 -> Proposition.Equivalent m1 m2.
Proof.
  intros K R D V m1 m2 h12 h21.
  unfold Proposition.Equivalent in |- *.
  intro k.
  match (find k m1) with | | v end |- f1.
  - match (find k m2) with | | w end |- f2.
    + quod idem est.
    + let proof g := h21 k w f2.
      leibniz f1 in g.
      ex g quodlibet.
  - ipso (symm (h12 k v f1)).
Qed.

(* Map.Law.inclusion.reflection *)
Theorem reflection
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      {DV : Comparable V} (m1 : T K V) (m2 : T K V),
      (m1 \included_in m2) = true \Biconditional Proposition.IncludedIn m1 m2.
Proof.
  intros K R D V DV m1 m2.
  unfold (_ \included_in _) in |- *.
  simpl.
  unfold included_in in |- *.
  lemma passes
    : \forall (p : K \Product V),
        (match find (\pi_1 p) m2 with
         | None   => false
         | Some w => (\pi_2 p) == w
         end) = true
        \Biconditional find (\pi_1 p) m2 = Some (\pi_2 p).
  {
    intro p.
    match (find (\pi_1 p) m2) with | | w end.
    - divide et impera.
      + quod est absurdum.
      + intro h.
        ex h quodlibet.
    - divide et impera.
      + intro h.
        modus aequans (Comparable.Law.equality.reflection _ _), h |- e.
        leibniz e in |- *.
        quod idem est.
      + intro h.
        let proof e := Option.Law.some.injectivity h.
        leibniz e in |- *.
        ipso (modus aequans (Comparable.Law.equality.reflection _ _), (refl (\pi_2 p))).
  }
  let proof all
    := List.Law.quantification.all.reflection
        (\fun (p : K \Product V) .
          match find (\pi_1 p) m2 with
          | None   => false
          | Some w => (\pi_2 p) == w
          end)
        (m1 \into \List[K \Product V]).
  divide et impera.
  - intros t k v f.
    modus aequans all, t |- a.
    modus aequans (conversion1.retrieval k v m1), f |- x.
    match x with | introduction k' parts end.
    match parts with | r c end.
    let proof passed := List.Law.quantification.all.forward.specification a _ c.
    let proof g
      : find k' m2 = Some v
      := modus aequans (passes (k' \product v)), passed.
    ipso (trans (search.respect k k' m2 r), g).
  - intro h.
    lemma each
      : \forall (p : K \Product V),
          (List.Proposition.BelongsTo p (m1 \into \List[K \Product V]))
          -> (match find (\pi_1 p) m2 with
              | None   => false
              | Some w => (\pi_2 p) == w
              end) = true.
    {
      intros p c.
      let proof f
        : find (\pi_1 p) m1 = Some (\pi_2 p)
        := Identity.transitivity (conversion1.search (\pi_1 p) m1)
            (Law1.list.search.membership p _ (conversion1.distinctness m1) c).
      ipso (modus aequans (passes p), (h (\pi_1 p) (\pi_2 p) f)).
    }
    ipso (modus aequans all, (List.Law.quantification.all.backward.specification each)).
Qed.

End inclusion. (* Map.Law.inclusion *)

Module equality. (* Map.Law.equality *)

(* Map.Law.equality.reflection *)
Theorem reflection
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      {DV : Comparable V} (m1 : T K V) (m2 : T K V),
      equal_to m1 m2 = true \Biconditional Proposition.Equivalent m1 m2.
Proof.
  intros K R D V DV m1 m2.
  unfold equal_to in |- *.
  let proof a := Bool.Law.and.truth.specification (m1 \included_in m2) (m2 \included_in m1).
  let proof i12 := inclusion.reflection m1 m2.
  let proof i21 := inclusion.reflection m2 m1.
  divide et impera.
  - intro t.
    modus aequans a, t |- parts.
    match parts with | t12 t21 end.
    ipso (inclusion.antisymmetry m1 m2 (modus aequans i12, t12) (modus aequans i21, t21)).
  - intro h.
    unfold Proposition.Equivalent in h.
    lemma s12 : Proposition.IncludedIn m1 m2.
    {
      intros k v f.
      leibniz (symm (h k)) in |- *.
      ipso f.
    }
    lemma s21 : Proposition.IncludedIn m2 m1.
    {
      intros k v f.
      leibniz (h k) in |- *.
      ipso f.
    }
    ipso (modus aequans a, ((modus aequans i12, s12) \conj (modus aequans i21, s21))).
Qed.

End equality. (* Map.Law.equality *)

Module iteration. (* Map.Law.iteration *)

(* Map.Law.iteration.specification *)
Theorem specification
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
    (m : T K V),
      List.collect (Iterable.seed m) = m \into \List[K \Product V].
Proof.
  intros K R D V m.
  ipso (List.Law.collecting.identity (m \into \List[K \Product V])).
Qed.

End iteration. (* Map.Law.iteration *)

End Law2. (* Map.Law *)

Module Law := Law1 <+ Law2. (* Map.Law *)

End Map. (* Map *)

Export (notations) Map.

#[export]
Abbreviation Map := Map.T.

#[export]
Existing Instance Map.Map_iterable.

#[export]
Existing Instance Map.Map_sized.

#[export]
Existing Instance Map.Map_inclusion.

#[export]
Existing Instance Map.Map_emptiable.

#[export]
Existing Instance Map.Map_into_list.

#[export]
Existing Instance Map.List_into_map.

(* A map contains its keys. *)
#[export]
Existing Instance Map.Map_membership.

#[export]
Instance Map_Equivalent_setoid
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
      Setoid (@Map.Proposition.Equivalent K R D V) :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe) .
    ({| Setoid.reflexivity :=
          {| Reflexive.reflexivity := Map.Law.equivalence.reflexivity |}
      ; Setoid.symmetry :=
          {| Symmetric.symmetry := Map.Law.equivalence.symmetry |}
      ; Setoid.transitivity :=
          {| Transitive.transitivity := Map.Law.equivalence.transitivity |} |}).

(* [==] decides whether two maps are equivalent. *)
#[export]
Instance Map_Equivalent_setoid_decidable
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe}
      {DV : Comparable V},
      \Setoid.Decidable (@Map.Proposition.Equivalent K R D V) :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe)
    (DV : Comparable V) .
    ({| Setoid.Decidable.equal_to := @Map.equal_to K R D V DV
      ; Setoid.Decidable.reflection := @Map.Law.equality.reflection K R D V DV |}).

(* The submaps form a preorder: two maps that are submaps of each other are equivalent, yet
 * need not be equal.
 *)
#[export]
Instance Map_included_pre_order
  : \forall {K : \Universe} {R : K -> K -> \Prop} {D : \Setoid.Decidable R} {V : \Universe},
      Order.Pre (Map.Proposition.IncludedIn : Map K V -> Map K V -> \Prop) :=
  \fun (K : \Universe) (R : K -> K -> \Prop) (D : \Setoid.Decidable R) (V : \Universe) .
    ({| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := Map.Law.inclusion.reflexivity |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity := Map.Law.inclusion.transitivity |} |}).
