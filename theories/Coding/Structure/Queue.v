(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Tree.Heap.
From Principia Require Import Types.Former.Assert.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Container.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Iterable.
From Principia Require Import Types.Typeclass.Sized.

#[local]
Unset Elimination Schemes.

Module Queue. (* Queue *)

(* A queue is a front list, read from its head, and a rear list, held
 * reversed, so that both ends are reached at a head.
 *)
(* Queue.T *)
Inductive T (A : \Universe) : \Universe :=
  | introduction : \List[A] -> \List[A] -> T A.

#[global]
Arguments introduction {A} front rear.

#[export]
Abbreviation Queue := T.

#[local]
Open Scope principia_list_scope.

(* The eliminator that [match ... by] takes, written out. *)
(* Queue.induction *)
Definition induction
  : \forall (A : \Universe) (P : Queue A -> \Prop),
      (\forall (front : \List[A]) (rear : \List[A]), P (Queue.introduction front rear)) ->
      (\forall (q : Queue A), P q)
  := \fun (A : \Universe) (P : Queue A -> \Prop)
      (step : \forall (front : \List[A]) (rear : \List[A]), P (Queue.introduction front rear))
      (q : Queue A) .
      match q with
      | Queue.introduction front rear => step front rear
      end.

(* Queue.empty *)
(* [\forall {A : \Universe}, Queue A] *)
Definition empty := \fun {A : \Universe} . Queue.introduction (A := A) [] [].

(* A front list left empty takes the rear list, reversed, so that the front
 * is empty only when the whole queue is.
 *)
(* Queue.balance *)
(* [\forall {A : \Universe}, Queue A -> Queue A] *)
Definition balance := \fun {A : \Universe} (q : Queue A) .
  match q with
  | Queue.introduction [] rear => Queue.introduction (List.reverse rear) []
  | Queue.introduction _ _     => q
  end.

(* [a] goes onto the rear list, at its head. *)
(* Queue.push *)
(* [\forall {A : \Universe}, A -> Queue A -> Queue A] *)
Definition push := \fun {A : \Universe} (a : A) (q : Queue A) .
  match q with
  | Queue.introduction front rear => balance (Queue.introduction front (a :: rear))
  end.

(* The head of the front list and the queue left; a front list that is empty
 * while the rear is not, which [balance] never leaves, is read reversed.
 *)
(* Queue.pop *)
(* [\forall {A : \Universe}, Queue A -> Option (A \Product Queue A)] *)
Definition pop := \fun {A : \Universe} (q : Queue A) .
  match q return Option (A \Product Queue A) with
  | Queue.introduction (a :: front) rear =>
      Some (a \product (balance (Queue.introduction front rear)))
  | Queue.introduction [] rear           =>
      match List.reverse rear with
      | []         => None
      | a :: front => Some (a \product (Queue.introduction front) [])
      end
  end.

(* The element [pop] would take, read in place. *)
(* Queue.top *)
(* [\forall {A : \Universe}, Queue A -> Option A] *)
Definition top := \fun {A : \Universe} (q : Queue A) .
  match q with
  | Queue.introduction (a :: _) _ => Some a
  | Queue.introduction [] rear    => List.head (List.reverse rear)
  end.

(* The elements in the order [pop] takes them. *)
#[export]
Instance Queue_into_list
  : \forall {A : \Universe}, Queue A \Into \List[A] :=
  \fun (A : \Universe) .
    ({| Into.into :=
        \fun (q : Queue A) .
          match q with
          | Queue.introduction front rear => front ++ List.reverse rear
          end |}).

(* [a] is an element of [q], read on the list of its elements. *)
#[export]
Instance Queue_container
  : \forall {A : \Universe}, Container (Queue A) A :=
  \fun (A : \Universe) .
    ({| Container.Contains :=
          \fun (a : A) (q : Queue A) .
            a \in (q \into \List[A]) |}).

Module test. (* Queue.test *)

(* Whether [a] is an element of [q], read on the list of its elements. *)
(* Queue.test.member *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> Queue A -> \Bool] *)
Definition member := \fun {A : \Universe} {C : Comparable A} (a : A) (q : Queue A) .
  List.test.member a (q \into \List[A]).

End test. (* Queue.test *)

(* A queue walks as the list of its elements in the order [pop] takes them. *)
#[export]
Instance Queue_iterable
  : \forall {A : \Universe}, Iterable (Queue A) A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (q : Queue A) . q \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

(* [DE] is the double-ended queue, the deque: a front list and a rear list,
 * held reversed, so that both ends are reached at a head.
 *)
Module DE. (* Queue.DE *)

(* Queue.DE.T *)
Inductive T (A : \Universe) : \Universe :=
  | introduction : \List[A] -> \List[A] -> T A.

#[global]
Arguments introduction {A} front rear.

#[export]
Abbreviation DE := T.

(* The eliminator that [match ... by] takes, written out. *)
(* Queue.DE.induction *)
Definition induction
  : \forall (A : \Universe) (P : DE A -> \Prop),
      (\forall (front : \List[A]) (rear : \List[A]), P (DE.introduction front rear)) ->
      (\forall (d : DE A), P d)
  := \fun (A : \Universe) (P : DE A -> \Prop)
      (step : \forall (front : \List[A]) (rear : \List[A]), P (DE.introduction front rear))
      (d : DE A) .
      match d with
      | DE.introduction front rear => step front rear
      end.

(* Queue.DE.empty *)
(* [\forall {A : \Universe}, DE A] *)
Definition empty := \fun {A : \Universe} . DE.introduction (A := A) [] [].

(* A side left empty while the other holds two or more elements takes half
 * of the other, so that each end is again at a head of a list.
 *)
(* Queue.DE.balance *)
(* [\forall {A : \Universe}, DE A -> DE A] *)
Definition balance := \fun {A : \Universe} (d : DE A) .
  match d with
  | DE.introduction front rear =>
      match front, rear with
      | [], _ :: _ :: _ =>
          let k := Nat0.Fast.halve (\cardinality rear) in
          DE.introduction (List.reverse (List.drop k rear)) (List.take k rear)
      | _ :: _ :: _, [] =>
          let k := Nat0.Fast.halve (\cardinality front) in
          DE.introduction (List.take k front) (List.reverse (List.drop k front))
      | _, _ => d
      end
  end.

Module push. (* Queue.DE.push *)

(* Queue.DE.push.front *)
(* [\forall {A : \Universe}, A -> DE A -> DE A] *)
Definition front := \fun {A : \Universe} (a : A) (d : DE A) .
  match d with
  | DE.introduction f r => balance (DE.introduction (a :: f) r)
  end.

(* Queue.DE.push.rear *)
(* [\forall {A : \Universe}, A -> DE A -> DE A] *)
Definition rear := \fun {A : \Universe} (a : A) (d : DE A) .
  match d with
  | DE.introduction f r => balance (DE.introduction f (a :: r))
  end.

End push. (* Queue.DE.push *)

Module pop. (* Queue.DE.pop *)

(* A side that is empty while the other is not, which [balance] leaves only
 * with one element, is read from the other side reversed.
 *)
(* Queue.DE.pop.front *)
(* [\forall {A : \Universe}, DE A -> Option (A \Product DE A)] *)
Definition front := \fun {A : \Universe} (d : DE A) .
  match d return Option (A \Product DE A) with
  | DE.introduction (a :: f) r => Some (a \product (balance (DE.introduction f r)))
  | DE.introduction [] r       =>
      match List.reverse r with
      | []     => None
      | a :: f => Some (a \product (balance (DE.introduction f [])))
      end
  end.

(* Queue.DE.pop.rear *)
(* [\forall {A : \Universe}, DE A -> Option (A \Product DE A)] *)
Definition rear := \fun {A : \Universe} (d : DE A) .
  match d return Option (A \Product DE A) with
  | DE.introduction f (a :: r) => Some (a \product (balance (DE.introduction f r)))
  | DE.introduction f []       =>
      match List.reverse f with
      | []     => None
      | a :: r => Some (a \product (balance (DE.introduction [] r)))
      end
  end.

End pop. (* Queue.DE.pop *)

Module top. (* Queue.DE.top *)

(* Queue.DE.top.front *)
(* [\forall {A : \Universe}, DE A -> Option A] *)
Definition front := \fun {A : \Universe} (d : DE A) .
  match d with
  | DE.introduction (a :: _) _ => Some a
  | DE.introduction [] r       => List.head (List.reverse r)
  end.

(* Queue.DE.top.rear *)
(* [\forall {A : \Universe}, DE A -> Option A] *)
Definition rear := \fun {A : \Universe} (d : DE A) .
  match d with
  | DE.introduction _ (a :: _) => Some a
  | DE.introduction f []       => List.head (List.reverse f)
  end.

End top. (* Queue.DE.top *)

(* The elements from the front end to the rear end. *)
#[export]
Instance Queue_DE_into_list
  : \forall {A : \Universe}, DE A \Into \List[A] :=
  \fun (A : \Universe) .
    ({| Into.into :=
        \fun (d : DE A) .
          match d with
          | DE.introduction f r => f ++ List.reverse r
          end |}).

(* [a] is an element of [d], read on the list of its elements. *)
#[export]
Instance Queue_DE_container
  : \forall {A : \Universe}, Container (DE A) A :=
  \fun (A : \Universe) .
    ({| Container.Contains :=
          \fun (a : A) (d : DE A) .
            a \in (d \into \List[A]) |}).

Module test. (* Queue.DE.test *)

(* Whether [a] is an element of [d], read on the list of its elements. *)
(* Queue.DE.test.member *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> DE A -> \Bool] *)
Definition member := \fun {A : \Universe} {C : Comparable A} (a : A) (d : DE A) .
  List.test.member a (d \into \List[A]).

End test. (* Queue.DE.test *)

(* A deque walks as the list of its elements from the front end to the rear end. *)
#[export]
Instance Queue_DE_iterable
  : \forall {A : \Universe}, Iterable (DE A) A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (d : DE A) . d \into \List[A]
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Queue.DE.Law *)

Module conversion. (* Queue.DE.Law.conversion *)

Module into. (* Queue.DE.Law.conversion.into *)

Module list. (* Queue.DE.Law.conversion.into.list *)

(* Queue.DE.Law.conversion.into.list.computation *)
Theorem computation
  : \forall {A : \Universe} (f : \List[A]) (r : \List[A]),
      (DE.introduction f r) \into \List[A] = f ++ List.reverse r.
Proof.
  intros A f r.
  quod idem est.
Qed.

End list. (* Queue.DE.Law.conversion.into.list *)

End into. (* Queue.DE.Law.conversion.into *)

End conversion. (* Queue.DE.Law.conversion *)

Module empty. (* Queue.DE.Law.empty *)

(* Queue.DE.Law.empty.conversion *)
Theorem conversion : \forall {A : \Universe}, (@empty A) \into \List[A] = [].
Proof.
  intros A.
  quod idem est.
Qed.

End empty. (* Queue.DE.Law.empty *)

Module balancing. (* Queue.DE.Law.balancing *)

Module rear. (* Queue.DE.Law.balancing.rear *)

(* Queue.DE.Law.balancing.rear.conversion *)
Lemma conversion
  : \forall {A : \Universe} (k : \Nat0.Fast) (l : \List[A]),
      (DE.introduction (List.reverse (List.drop k l)) (List.take k l)) \into \List[A]
      = (DE.introduction [] l) \into \List[A].
Proof.
  intros A k l.
  leibniz
    -> (conversion.into.list.computation (List.reverse (List.drop &k &l)) (List.take &k &l)),
    -> (conversion.into.list.computation [] &l)
    in |- *.
  let proof r
    := List.Law.reversal.antidistributivity.over.concatenation (List.take &k &l) (List.drop &k &l).
  leibniz (List.Law.splitting.decomposition &l &k) in &r.
  ipso &r.
Qed.

End rear. (* Queue.DE.Law.balancing.rear *)

Module front. (* Queue.DE.Law.balancing.front *)

(* Queue.DE.Law.balancing.front.conversion *)
Lemma conversion
  : \forall {A : \Universe} (k : \Nat0.Fast) (l : \List[A]),
      (DE.introduction (List.take k l) (List.reverse (List.drop k l))) \into \List[A]
      = (DE.introduction l []) \into \List[A].
Proof.
  intros A k l.
  leibniz
    -> (conversion.into.list.computation (List.take &k &l) (List.reverse (List.drop &k &l))),
    -> (conversion.into.list.computation &l [])
    in |- *.
  let proof z
    : List.reverse (@List.Nil &A) = []
    := Identity.reflexivity _.
  leibniz
    -> &z,
    -> (List.Law.concatenation.right.identity &l)
    in |- *.
  euclid List.take &k &l ++ List.reverse (List.reverse (List.drop &k &l))
    = List.take &k &l ++ List.drop &k &l per List.Law.reversal.involution (List.drop &k &l)
    = &l                                 per List.Law.splitting.decomposition &l &k.
Qed.

End front. (* Queue.DE.Law.balancing.front *)

(* Queue.DE.Law.balancing.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A), (balance d) \into \List[A] = d \into \List[A].
Proof.
  intros A d.
  match &d with | f r end.
  match &f with | | a f1 end.
  - match &r with | | b r1 end.
    + quod idem est.
    + match &r1 with | | c r2 end.
      * quod idem est.
      * ipso (balancing.rear.conversion _ (&b :: &c :: &r2)).
  - match &f1 with | | a' f2 end.
    + quod idem est.
    + match &r with | | b r1 end.
      * ipso (balancing.front.conversion _ (&a :: &a' :: &f2)).
      * quod idem est.
Qed.

End balancing. (* Queue.DE.Law.balancing *)

Module pushing. (* Queue.DE.Law.pushing *)

Module front. (* Queue.DE.Law.pushing.front *)

(* Queue.DE.Law.pushing.front.conversion *)
Theorem conversion
  : \forall {A : \Universe} (a : A) (d : DE A),
      (push.front a d) \into \List[A] = a :: (d \into \List[A]).
Proof.
  intros A a d.
  match &d with | f r end.
  let proof e
    : push.front &a (DE.introduction &f &r) = balance (DE.introduction (&a :: &f) &r)
    := Identity.reflexivity _.
  leibniz &e in |- *.
  leibniz (balancing.conversion (DE.introduction (&a :: &f) &r)) in |- *.
  leibniz
    -> (conversion.into.list.computation (&a :: &f) &r),
    -> (conversion.into.list.computation &f &r)
    in |- *.
  ipso (List.Law.concatenation.case.recurrence &a &f (List.reverse &r)).
Qed.

End front. (* Queue.DE.Law.pushing.front *)

Module rear. (* Queue.DE.Law.pushing.rear *)

(* Queue.DE.Law.pushing.rear.conversion *)
Theorem conversion
  : \forall {A : \Universe} (a : A) (d : DE A),
      (push.rear a d) \into \List[A] = List.append a (d \into \List[A]).
Proof.
  intros A a d.
  match &d with | f r end.
  let proof e
    : push.rear &a (DE.introduction &f &r) = balance (DE.introduction &f (&a :: &r))
    := Identity.reflexivity _.
  leibniz &e in |- *.
  leibniz (balancing.conversion (DE.introduction &f (&a :: &r))) in |- *.
  leibniz
    -> (conversion.into.list.computation &f (&a :: &r)),
    -> (conversion.into.list.computation &f &r)
    in |- *.
  unfold List.append in |- *.
  leibniz
    -> (List.Law.reversal.case.recurrence &a &r),
    -> (List.Law.concatenation.associativity &f (List.reverse &r) (&a :: []))
    in |- *.
  quod idem est.
Qed.

End rear. (* Queue.DE.Law.pushing.rear *)

End pushing. (* Queue.DE.Law.pushing *)

Module popping. (* Queue.DE.Law.popping *)

Module front. (* Queue.DE.Law.popping.front *)

(* Queue.DE.Law.popping.front.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A),
      (Product.map.second (\into \List[A])) \map (pop.front d)
      = List.pop (d \into \List[A]).
Proof.
  intros A d.
  match &d with | f r end.
  match &f with | | a f' end.
  - let proof e
      : pop.front (DE.introduction [] &r)
        = match List.reverse &r with
          | []     => None
          | a :: f => Some (a \product (balance (DE.introduction f [])))
          end
      := Identity.reflexivity _.
    leibniz
      -> &e,
      -> (conversion.into.list.computation [] &r)
      in |- *.
    match (List.reverse &r) with | | a f end.
    + quod idem est.
    + let proof g
        : (Product.map.second (\into \List[&A]))
            \map (Some (&a \product (balance (DE.introduction &f []))))
          = Some (&a \product ((balance (DE.introduction &f [])) \into \List[&A]))
        := Identity.reflexivity _.
      leibniz &g in |- *.
      leibniz (balancing.conversion (DE.introduction &f [])) in |- *.
      leibniz (conversion.into.list.computation &f []) in |- *.
      simpl.
      let proof z
        : List.reverse (@List.Nil &A) = []
        := Identity.reflexivity _.
      leibniz
        -> &z,
        -> (List.Law.concatenation.right.identity &f)
        in |- *.
      quod idem est.
  - let proof g
      : (Product.map.second (\into \List[&A]))
          \map (pop.front (DE.introduction (&a :: &f') &r))
        = Some (&a \product ((balance (DE.introduction &f' &r)) \into \List[&A]))
      := Identity.reflexivity _.
    leibniz &g in |- *.
    leibniz (balancing.conversion (DE.introduction &f' &r)) in |- *.
    leibniz
      -> (conversion.into.list.computation &f' &r),
      -> (conversion.into.list.computation (&a :: &f') &r)
      in |- *.
    ipso (congru List.pop, (List.Law.concatenation.case.recurrence &a &f' (List.reverse &r))).
Qed.

End front. (* Queue.DE.Law.popping.front *)

Module rear. (* Queue.DE.Law.popping.rear *)

(* The rear end is the front end of the reversed list. *)
(* Queue.DE.Law.popping.rear.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A),
      (Product.map.second (\fun (d' : DE A) . List.reverse (d' \into \List[A])))
        \map (pop.rear d)
      = List.pop (List.reverse (d \into \List[A])).
Proof.
  intros A d.
  match &d with | f r end.
  match &r with | | a r' end.
  - let proof e
      : pop.rear (DE.introduction &f [])
        = match List.reverse &f with
          | []     => None
          | a :: r => Some (a \product (balance (DE.introduction [] r)))
          end
      := Identity.reflexivity _.
    let proof z
      : List.reverse (@List.Nil &A) = []
      := Identity.reflexivity _.
    leibniz
      -> &e,
      -> (conversion.into.list.computation &f []),
      -> &z,
      -> (List.Law.concatenation.right.identity &f)
      in |- *.
    match (List.reverse &f) with | | a r end.
    + quod idem est.
    + let proof g
        : (Product.map.second (\fun (d' : DE &A) . List.reverse (d' \into \List[&A])))
            \map (Some (&a \product (balance (DE.introduction [] &r))))
          = Some (&a \product (List.reverse ((balance (DE.introduction [] &r)) \into \List[&A])))
        := Identity.reflexivity _.
      leibniz &g in |- *.
      leibniz (balancing.conversion (DE.introduction [] &r)) in |- *.
      euclid Some (&a \product List.reverse ((DE.introduction [] &r) \into \List[&A]))
        = Some (&a \product List.reverse (List.reverse &r)) per definitionem
        = Some (&a \product &r)                             per List.Law.reversal.involution &r
        = List.pop (&a :: &r)                               per definitionem.
  - let proof g
      : (Product.map.second (\fun (d' : DE &A) . List.reverse (d' \into \List[&A])))
          \map (pop.rear (DE.introduction &f (&a :: &r')))
        = Some (&a \product (List.reverse ((balance (DE.introduction &f &r')) \into \List[&A])))
      := Identity.reflexivity _.
    leibniz &g in |- *.
    leibniz (balancing.conversion (DE.introduction &f &r')) in |- *.
    leibniz
      -> (conversion.into.list.computation &f &r'),
      -> (conversion.into.list.computation &f (&a :: &r'))
      in |- *.
    leibniz (List.Law.reversal.antidistributivity.over.concatenation &f (List.reverse &r')) in |- *.
    let proof s
      : List.reverse (&a :: &r') = List.append &a (List.reverse &r')
      := List.Law.reversal.case.recurrence &a &r'.
    leibniz &s in |- *.
    leibniz
      (List.Law.reversal.antidistributivity.over.concatenation
        &f (List.append &a (List.reverse &r')))
      in |- *.
    leibniz (List.Law.appending.reversal &a (List.reverse &r')) in |- *.
    leibniz (List.Law.reversal.involution &r') in |- *.
    ipso (congru List.pop, (List.Law.concatenation.case.recurrence &a &r' (List.reverse &f))).
Qed.

End rear. (* Queue.DE.Law.popping.rear *)

End popping. (* Queue.DE.Law.popping *)

(* The laws of [top.front] and [top.rear], under a noun of their own since
 * [top] names the module of those two operations.
 *)
Module retrieval. (* Queue.DE.Law.retrieval *)

Module front. (* Queue.DE.Law.retrieval.front *)

(* Queue.DE.Law.retrieval.front.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A), top.front d = List.head (d \into \List[A]).
Proof.
  intros A d.
  match &d with | f r end.
  match &f with | | a f' end.
  - quod idem est.
  - ipso (congru List.head, (List.Law.concatenation.case.recurrence &a &f' (List.reverse &r))).
Qed.

End front. (* Queue.DE.Law.retrieval.front *)

Module rear. (* Queue.DE.Law.retrieval.rear *)

(* Queue.DE.Law.retrieval.rear.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A), top.rear d = List.last (d \into \List[A]).
Proof.
  intros A d.
  match &d with | f r end.
  apply \delta-reduction List.last to |- *.
  apply \beta-reduction to |- *.
  match &r with | | a r' end.
  - let proof e
      : top.rear (DE.introduction &f []) = List.head (List.reverse &f)
      := Identity.reflexivity _.
    let proof z
      : List.reverse (@List.Nil &A) = []
      := Identity.reflexivity _.
    leibniz
      -> &e,
      -> (conversion.into.list.computation &f []),
      -> &z,
      -> (List.Law.concatenation.right.identity &f)
      in |- *.
    quod idem est.
  - let proof e
      : top.rear (DE.introduction &f (&a :: &r')) = Some &a
      := Identity.reflexivity _.
    let proof s
      : List.reverse (&a :: &r') = List.append &a (List.reverse &r')
      := List.Law.reversal.case.recurrence &a &r'.
    leibniz
      -> &e,
      -> (conversion.into.list.computation &f (&a :: &r')),
      -> &s
      in |- *.
    leibniz
      (List.Law.reversal.antidistributivity.over.concatenation
        &f (List.append &a (List.reverse &r')))
      in |- *.
    leibniz (List.Law.appending.reversal &a (List.reverse &r')) in |- *.
    ipso
      (congru List.head,
        (List.Law.concatenation.case.recurrence &a (List.reverse (List.reverse &r')) (List.reverse &f))).
Qed.

End rear. (* Queue.DE.Law.retrieval.rear *)

End retrieval. (* Queue.DE.Law.retrieval *)

Module membership. (* Queue.DE.Law.membership *)

(* Queue.DE.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} (a : A) (d : DE A),
      a \in d \Biconditional a \in (d \into \List[A]).
Proof.
  intros A a d.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Queue.DE.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (d : DE A),
      Assert (test.member a d) \Biconditional a \in d.
Proof.
  intros A C a d.
  unfold test.member in |- *.
  ipso (List.Law.membership.reflection &a (&d \into \List[&A])).
Qed.

End membership. (* Queue.DE.Law.membership *)

Module iteration. (* Queue.DE.Law.iteration *)

(* Queue.DE.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (d : DE A),
      List.collect (Iterable.seed d) = d \into \List[A].
Proof.
  intros A d.
  ipso (List.Law.collection.identity (&d \into \List[&A])).
Qed.

End iteration. (* Queue.DE.Law.iteration *)

End Law. (* Queue.DE.Law *)

End DE. (* Queue.DE *)

#[export]
Abbreviation DE := DE.T.

(* [Priority] is the name programs give [Tree.Heap]: [Min] takes the least
 * element first, [Max] the greatest. Each name below is that type's own
 * given again, so a law of the one is a law of the other.
 *)
Module Priority. (* Queue.Priority *)

#[export]
Abbreviation T := Tree.Heap.T.

#[export]
Abbreviation Priority := T.

#[export]
Abbreviation Leaf := Tree.Heap.Leaf.

#[export]
Abbreviation Node := Tree.Heap.Node.

#[export]
Abbreviation empty := Tree.Heap.Leaf.

#[export]
Abbreviation induction := Tree.Heap.induction.

#[export]
Abbreviation rank := Tree.Heap.rank.

#[export]
Abbreviation node := Tree.Heap.node.

#[export]
Abbreviation top := Tree.Heap.top.

#[export]
Abbreviation All := Tree.Heap.All.

#[export]
Abbreviation Ranked := Tree.Heap.Ranked.

Module test := Tree.Heap.test. (* Queue.Priority.test *)

Module Min := Tree.Heap.Min. (* Queue.Priority.Min *)

Module Max := Tree.Heap.Max. (* Queue.Priority.Max *)

Module Law. (* Queue.Priority.Law *)

Module quantification := Tree.Heap.Law.quantification. (* Queue.Priority.Law.quantification *)

Module conversion := Tree.Heap.Law.conversion. (* Queue.Priority.Law.conversion *)

Module membership := Tree.Heap.Law.membership. (* Queue.Priority.Law.membership *)

Module construction := Tree.Heap.Law.construction. (* Queue.Priority.Law.construction *)

End Law. (* Queue.Priority.Law *)

End Priority. (* Queue.Priority *)

#[export]
Abbreviation Priority := Priority.T.

Module Law. (* Queue.Law *)

Module conversion. (* Queue.Law.conversion *)

Module into. (* Queue.Law.conversion.into *)

Module list. (* Queue.Law.conversion.into.list *)

(* Queue.Law.conversion.into.list.computation *)
Theorem computation
  : \forall {A : \Universe} (front : \List[A]) (rear : \List[A]),
      (Queue.introduction front rear) \into \List[A] = front ++ List.reverse rear.
Proof.
  intros A front rear.
  quod idem est.
Qed.

End list. (* Queue.Law.conversion.into.list *)

End into. (* Queue.Law.conversion.into *)

End conversion. (* Queue.Law.conversion *)

Module empty. (* Queue.Law.empty *)

(* Queue.Law.empty.conversion *)
Theorem conversion : \forall {A : \Universe}, (@empty A) \into \List[A] = [].
Proof.
  intros A.
  quod idem est.
Qed.

End empty. (* Queue.Law.empty *)

Module balancing. (* Queue.Law.balancing *)

(* Queue.Law.balancing.conversion *)
Theorem conversion
  : \forall {A : \Universe} (q : Queue A), (balance q) \into \List[A] = q \into \List[A].
Proof.
  intros A q.
  match &q with | front rear end.
  match &front with | | a front' end.
  - simpl.
    leibniz
      -> (conversion.into.list.computation (List.reverse &rear) []),
      -> (conversion.into.list.computation [] &rear)
      in |- *.
    unfold List.reverse at 2 in |- *.
    simpl.
    leibniz (List.Law.concatenation.right.identity (List.reverse &rear)) in |- *.
    quod idem est.
  - quod idem est.
Qed.

End balancing. (* Queue.Law.balancing *)

Module pushing. (* Queue.Law.pushing *)

(* Queue.Law.pushing.conversion *)
Theorem conversion
  : \forall {A : \Universe} (a : A) (q : Queue A),
      (push a q) \into \List[A] = List.append a (q \into \List[A]).
Proof.
  intros A a q.
  match &q with | front rear end.
  let proof e
    : push &a (Queue.introduction &front &rear)
                  = balance (Queue.introduction &front (&a :: &rear))
    := Identity.reflexivity _.
  leibniz &e in |- *.
  leibniz (balancing.conversion (Queue.introduction &front (&a :: &rear))) in |- *.
  leibniz
    -> (conversion.into.list.computation &front (&a :: &rear)),
    -> (conversion.into.list.computation &front &rear)
    in |- *.
  unfold List.append in |- *.
  leibniz
    -> (List.Law.reversal.case.recurrence &a &rear),
    -> (List.Law.concatenation.associativity &front (List.reverse &rear) (&a :: []))
    in |- *.
  quod idem est.
Qed.

End pushing. (* Queue.Law.pushing *)

Module popping. (* Queue.Law.popping *)

(* Queue.Law.popping.conversion *)
Theorem conversion
  : \forall {A : \Universe} (q : Queue A),
      (Product.map.second (\into \List[A])) \map (pop q)
      = List.pop (q \into \List[A]).
Proof.
  intros A q.
  match &q with | front rear end.
  match &front with | | a front' end.
  -
    apply \delta-reduction (_ \map _) to |- *.
    apply \beta-reduction to |- *.
    simpl.
    leibniz (conversion.into.list.computation [] &rear) in |- *.
    match (List.reverse &rear) with | | a front end.
    + quod idem est.
    + simpl.
      leibniz (conversion.into.list.computation &front []) in |- *.
      apply \delta-reduction List.reverse to |- *.
      apply \beta-reduction to |- *.
      simpl.
      leibniz (List.Law.concatenation.right.identity &front) in |- *.
      quod idem est.
  - (* [simpl] would open [balance] too, so the two steps before it are stated. *)
    let proof e
      : (Product.map.second (\into \List[&A]))
          \map (pop (Queue.introduction (&a :: &front') &rear))
        = Some (&a \product ((balance (Queue.introduction &front' &rear)) \into \List[&A]))
      := Identity.reflexivity _.
    leibniz &e in |- *.
    leibniz (balancing.conversion (Queue.introduction &front' &rear)) in |- *.
    leibniz
      -> (conversion.into.list.computation &front' &rear),
      -> (conversion.into.list.computation (&a :: &front') &rear)
      in |- *.
    ipso (congru List.pop, (List.Law.concatenation.case.recurrence &a &front' (List.reverse &rear))).
Qed.

End popping. (* Queue.Law.popping *)

(* The laws of [top]. *)
Module retrieval. (* Queue.Law.retrieval *)

(* Queue.Law.retrieval.conversion *)
Theorem conversion
  : \forall {A : \Universe} (q : Queue A), top q = List.head (q \into \List[A]).
Proof.
  intros A q.
  match &q with | front rear end.
  match &front with | | a front' end.
  - quod idem est.
  - ipso (congru List.head, (List.Law.concatenation.case.recurrence &a &front' (List.reverse &rear))).
Qed.

End retrieval. (* Queue.Law.retrieval *)

Module membership. (* Queue.Law.membership *)

(* Queue.Law.membership.specification *)
Theorem specification
  : \forall {A : \Universe} (a : A) (q : Queue A),
      a \in q \Biconditional a \in (q \into \List[A]).
Proof.
  intros A a q.
  ipso (Biconditional.Law.reflexivity _).
Qed.

(* Queue.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (q : Queue A),
      Assert (test.member a q) \Biconditional a \in q.
Proof.
  intros A C a q.
  unfold test.member in |- *.
  ipso (List.Law.membership.reflection &a (&q \into \List[&A])).
Qed.

End membership. (* Queue.Law.membership *)

Module iteration. (* Queue.Law.iteration *)

(* Queue.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (q : Queue A),
      List.collect (Iterable.seed q) = q \into \List[A].
Proof.
  intros A q.
  ipso (List.Law.collection.identity (&q \into \List[&A])).
Qed.

End iteration. (* Queue.Law.iteration *)

End Law. (* Queue.Law *)

End Queue. (* Queue *)

#[export]
Abbreviation Queue := Queue.T.

#[export]
Existing Instance Queue.Queue_into_list.

#[export]
Existing Instance Queue.Queue_iterable.

#[export]
Existing Instance Queue.DE.Queue_DE_into_list.

#[export]
Existing Instance Queue.DE.Queue_DE_iterable.

#[export]
Instance Queue_sized
  : \forall {A : \Universe}, Sized (Queue A) :=
  \fun (A : \Universe) .
    ({| Sized.cardinality := \fun (q : Queue A) . \cardinality (q \into \List[A]) |}).

#[export]
Existing Instance Queue.Queue_container.

#[export]
Instance Queue_DE_sized
  : \forall {A : \Universe}, Sized (Queue.DE A) :=
  \fun (A : \Universe) .
    ({| Sized.cardinality := \fun (d : Queue.DE A) . \cardinality (d \into \List[A]) |}).

#[export]
Existing Instance Queue.DE.Queue_DE_container.
