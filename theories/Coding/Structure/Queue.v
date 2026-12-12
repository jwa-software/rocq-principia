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

(* The eliminator that [match ... per] takes, written out. *)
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
  | Queue.introduction [] rear => Queue.introduction (List.reverse.fast rear) []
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
      match List.reverse.fast rear with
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
  | Queue.introduction [] rear    => List.head (List.reverse.fast rear)
  end.

Module convert. (* Queue.convert *)

Module into. (* Queue.convert.into *)

(* The elements in the order [pop] takes them. *)
(* Queue.convert.into.list *)
(* [\forall {A : \Universe}, Queue A -> \List[A]] *)
Definition list := \fun {A : \Universe} (q : Queue A) .
  match q with
  | Queue.introduction front rear => front ++ List.reverse.fast rear
  end.

End into. (* Queue.convert.into *)

End convert. (* Queue.convert *)

(* [a] is an element of [q], read on the list of its elements. *)
(* Queue.Contains *)
(* [\forall {A : \Universe}, A -> Queue A -> \Prop] *)
Definition Contains := \fun {A : \Universe} (a : A) (q : Queue A) .
  List.Contains a (convert.into.list q).

Module test. (* Queue.test *)

(* Whether [a] is an element of [q], read on the list of its elements. *)
(* Queue.test.member *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> Queue A -> \Bool] *)
Definition member := \fun {A : \Universe} {C : Comparable A} (a : A) (q : Queue A) .
  List.test.member a (convert.into.list q).

End test. (* Queue.test *)

(* A queue walks as the list of its elements in the order [pop] takes them. *)
#[export]
Instance Queue_iterable
  : \forall {A : \Universe}, Iterable (Queue A) A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (q : Queue A) . convert.into.list q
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

(* The eliminator that [match ... per] takes, written out. *)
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
          DE.introduction (List.reverse.fast (List.drop k rear)) (List.take k rear)
      | _ :: _ :: _, [] =>
          let k := Nat0.Fast.halve (\cardinality front) in
          DE.introduction (List.take k front) (List.reverse.fast (List.drop k front))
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
      match List.reverse.fast r with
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
      match List.reverse.fast f with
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
  | DE.introduction [] r       => List.head (List.reverse.fast r)
  end.

(* Queue.DE.top.rear *)
(* [\forall {A : \Universe}, DE A -> Option A] *)
Definition rear := \fun {A : \Universe} (d : DE A) .
  match d with
  | DE.introduction _ (a :: _) => Some a
  | DE.introduction f []       => List.head (List.reverse.fast f)
  end.

End top. (* Queue.DE.top *)

Module convert. (* Queue.DE.convert *)

Module into. (* Queue.DE.convert.into *)

(* The elements from the front end to the rear end. *)
(* Queue.DE.convert.into.list *)
(* [\forall {A : \Universe}, DE A -> \List[A]] *)
Definition list := \fun {A : \Universe} (d : DE A) .
  match d with
  | DE.introduction f r => f ++ List.reverse.fast r
  end.

End into. (* Queue.DE.convert.into *)

End convert. (* Queue.DE.convert *)

(* [a] is an element of [d], read on the list of its elements. *)
(* Queue.DE.Contains *)
(* [\forall {A : \Universe}, A -> DE A -> \Prop] *)
Definition Contains := \fun {A : \Universe} (a : A) (d : DE A) .
  List.Contains a (convert.into.list d).

Module test. (* Queue.DE.test *)

(* Whether [a] is an element of [d], read on the list of its elements. *)
(* Queue.DE.test.member *)
(* [\forall {A : \Universe} {C : Comparable A}, A -> DE A -> \Bool] *)
Definition member := \fun {A : \Universe} {C : Comparable A} (a : A) (d : DE A) .
  List.test.member a (convert.into.list d).

End test. (* Queue.DE.test *)

(* A deque walks as the list of its elements from the front end to the rear end. *)
#[export]
Instance Queue_DE_iterable
  : \forall {A : \Universe}, Iterable (DE A) A :=
  \fun (A : \Universe) .
    ({| Iterable.State := \List[A]
      ; Iterable.seed := \fun (d : DE A) . convert.into.list d
      ; Iterable.iterator :=
          {| Iterator.next := \fun (l : \List[A]) . List.pop l ; Iterator.wf := List.wf |} |}).

Module Law. (* Queue.DE.Law *)

Module empty. (* Queue.DE.Law.empty *)

(* Queue.DE.Law.empty.conversion *)
Theorem conversion : \forall {A : \Universe}, convert.into.list (@empty A) = [].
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
      convert.into.list (DE.introduction (List.reverse.fast (List.drop k l)) (List.take k l))
      = convert.into.list (DE.introduction [] l).
Proof.
  intros A k l.
  simpl.
  leibniz
    -> (List.Law.reversal.fast.specification (List.drop &k &l)),
    -> (List.Law.reversal.fast.specification (List.take &k &l)),
    -> (List.Law.reversal.fast.specification &l)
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
      convert.into.list (DE.introduction (List.take k l) (List.reverse.fast (List.drop k l)))
      = convert.into.list (DE.introduction l []).
Proof.
  intros A k l.
  simpl.
  let proof z
    : List.reverse.fast (@List.Nil &A) = []
    := Identity.reflexivity _.
  leibniz
    -> &z,
    -> (List.Law.concatenation.right.identity &l)
    in |- *.
  euclid List.take &k &l ++ List.reverse.fast (List.reverse.fast (List.drop &k &l))
    = List.take &k &l ++ List.reverse.fast (List.reverse (List.drop &k &l))
      per List.Law.reversal.fast.specification (List.drop &k &l)
    = List.take &k &l ++ List.reverse (List.reverse (List.drop &k &l))
      per List.Law.reversal.fast.specification (List.reverse (List.drop &k &l))
    = List.take &k &l ++ List.drop &k &l per List.Law.reversal.involution (List.drop &k &l)
    = &l                                 per List.Law.splitting.decomposition &l &k.
Qed.

End front. (* Queue.DE.Law.balancing.front *)

(* Queue.DE.Law.balancing.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A), convert.into.list (balance d) = convert.into.list d.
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
      convert.into.list (push.front a d) = a :: convert.into.list d.
Proof.
  intros A a d.
  match &d with | f r end.
  let proof e
    : push.front &a (DE.introduction &f &r) = balance (DE.introduction (&a :: &f) &r)
    := Identity.reflexivity _.
  leibniz &e in |- *.
  leibniz (balancing.conversion (DE.introduction (&a :: &f) &r)) in |- *.
  quod idem est.
Qed.

End front. (* Queue.DE.Law.pushing.front *)

Module rear. (* Queue.DE.Law.pushing.rear *)

(* Queue.DE.Law.pushing.rear.conversion *)
Theorem conversion
  : \forall {A : \Universe} (a : A) (d : DE A),
      convert.into.list (push.rear a d) = List.append (convert.into.list d) a.
Proof.
  intros A a d.
  match &d with | f r end.
  let proof e
    : push.rear &a (DE.introduction &f &r) = balance (DE.introduction &f (&a :: &r))
    := Identity.reflexivity _.
  leibniz &e in |- *.
  leibniz (balancing.conversion (DE.introduction &f (&a :: &r))) in |- *.
  simpl.
  leibniz
    -> (List.Law.reversal.fast.specification (&a :: &r)),
    -> (List.Law.reversal.fast.specification &r)
    in |- *.
  simpl.
  unfold List.append in |- *.
  leibniz (List.Law.concatenation.associativity &f (List.reverse &r) (&a :: [])) in |- *.
  quod idem est.
Qed.

End rear. (* Queue.DE.Law.pushing.rear *)

End pushing. (* Queue.DE.Law.pushing *)

Module popping. (* Queue.DE.Law.popping *)

Module front. (* Queue.DE.Law.popping.front *)

(* Queue.DE.Law.popping.front.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A),
      (Product.map.second convert.into.list) \map (pop.front d)
      = List.pop (convert.into.list d).
Proof.
  intros A d.
  match &d with | f r end.
  match &f with | | a f' end.
  - let proof e
      : pop.front (DE.introduction [] &r)
        = match List.reverse.fast &r with
          | []     => None
          | a :: f => Some (a \product (balance (DE.introduction f [])))
          end
      := Identity.reflexivity _.
    let proof e'
      : convert.into.list (DE.introduction [] &r) = List.reverse.fast &r
      := Identity.reflexivity _.
    leibniz
      -> &e,
      -> &e'
      in |- *.
    match (List.reverse.fast &r) with | | a f end.
    + quod idem est.
    + let proof g
        : (Product.map.second convert.into.list)
            \map (Some (&a \product (balance (DE.introduction &f []))))
          = Some (&a \product (convert.into.list (balance (DE.introduction &f []))))
        := Identity.reflexivity _.
      leibniz &g in |- *.
      leibniz (balancing.conversion (DE.introduction &f [])) in |- *.
      simpl.
      let proof z
        : List.reverse.fast (@List.Nil &A) = []
        := Identity.reflexivity _.
      leibniz
        -> &z,
        -> (List.Law.concatenation.right.identity &f)
        in |- *.
      quod idem est.
  - let proof g
      : (Product.map.second convert.into.list)
          \map (pop.front (DE.introduction (&a :: &f') &r))
        = Some (&a \product (convert.into.list (balance (DE.introduction &f' &r))))
      := Identity.reflexivity _.
    leibniz &g in |- *.
    leibniz (balancing.conversion (DE.introduction &f' &r)) in |- *.
    quod idem est.
Qed.

End front. (* Queue.DE.Law.popping.front *)

Module rear. (* Queue.DE.Law.popping.rear *)

(* The rear end is the front end of the reversed list. *)
(* Queue.DE.Law.popping.rear.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A),
      (Product.map.second (\fun (d' : DE A) . List.reverse (convert.into.list d')))
        \map (pop.rear d)
      = List.pop (List.reverse (convert.into.list d)).
Proof.
  intros A d.
  match &d with | f r end.
  match &r with | | a r' end.
  - let proof e
      : pop.rear (DE.introduction &f [])
        = match List.reverse.fast &f with
          | []     => None
          | a :: r => Some (a \product (balance (DE.introduction [] r)))
          end
      := Identity.reflexivity _.
    let proof e'
      : convert.into.list (DE.introduction &f []) = &f ++ List.reverse.fast []
      := Identity.reflexivity _.
    let proof z
      : List.reverse.fast (@List.Nil &A) = []
      := Identity.reflexivity _.
    leibniz
      -> &e,
      -> &e',
      -> &z,
      -> (List.Law.concatenation.right.identity &f)
      in |- *.
    leibniz (List.Law.reversal.fast.specification &f) in |- *.
    match (List.reverse &f) with | | a r end.
    + quod idem est.
    + let proof g
        : (Product.map.second (\fun (d' : DE &A) . List.reverse (convert.into.list d')))
            \map (Some (&a \product (balance (DE.introduction [] &r))))
          = Some (&a \product (List.reverse (convert.into.list (balance (DE.introduction [] &r)))))
        := Identity.reflexivity _.
      leibniz &g in |- *.
      leibniz (balancing.conversion (DE.introduction [] &r)) in |- *.
      simpl.
      leibniz
        -> (List.Law.reversal.fast.specification &r),
        -> (List.Law.reversal.involution &r)
        in |- *.
      quod idem est.
  - let proof g
      : (Product.map.second (\fun (d' : DE &A) . List.reverse (convert.into.list d')))
          \map (pop.rear (DE.introduction &f (&a :: &r')))
        = Some (&a \product (List.reverse (convert.into.list (balance (DE.introduction &f &r')))))
      := Identity.reflexivity _.
    leibniz &g in |- *.
    leibniz (balancing.conversion (DE.introduction &f &r')) in |- *.
    let proof h
      : convert.into.list (DE.introduction &f &r') = &f ++ List.reverse.fast &r'
      := Identity.reflexivity _.
    let proof h'
      : convert.into.list (DE.introduction &f (&a :: &r')) = &f ++ List.reverse.fast (&a :: &r')
      := Identity.reflexivity _.
    leibniz
      -> &h,
      -> &h'
      in |- *.
    leibniz
      -> (List.Law.reversal.fast.specification &r'),
      -> (List.Law.reversal.fast.specification (&a :: &r'))
      in |- *.
    leibniz (List.Law.reversal.antidistributivity.over.concatenation &f (List.reverse &r')) in |- *.
    let proof s
      : List.reverse (&a :: &r') = List.append (List.reverse &r') &a
      := Identity.reflexivity _.
    leibniz &s in |- *.
    leibniz
      (List.Law.reversal.antidistributivity.over.concatenation
        &f (List.append (List.reverse &r') &a))
      in |- *.
    leibniz (List.Law.appending.reversal (List.reverse &r') &a) in |- *.
    leibniz (List.Law.reversal.involution &r') in |- *.
    quod idem est.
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
  : \forall {A : \Universe} (d : DE A), top.front d = List.head (convert.into.list d).
Proof.
  intros A d.
  match &d with | f r end.
  match &f with | | a f' end; quod idem est.
Qed.

End front. (* Queue.DE.Law.retrieval.front *)

Module rear. (* Queue.DE.Law.retrieval.rear *)

(* Queue.DE.Law.retrieval.rear.conversion *)
Theorem conversion
  : \forall {A : \Universe} (d : DE A), top.rear d = List.last (convert.into.list d).
Proof.
  intros A d.
  match &d with | f r end.
  unfold List.last in |- *.
  match &r with | | a r' end.
  - let proof e
      : top.rear (DE.introduction &f []) = List.head (List.reverse.fast &f)
      := Identity.reflexivity _.
    let proof e'
      : convert.into.list (DE.introduction &f []) = &f ++ List.reverse.fast []
      := Identity.reflexivity _.
    let proof z
      : List.reverse.fast (@List.Nil &A) = []
      := Identity.reflexivity _.
    leibniz
      -> &e,
      -> &e',
      -> &z,
      -> (List.Law.concatenation.right.identity &f)
      in |- *.
    leibniz (List.Law.reversal.fast.specification &f) in |- *.
    quod idem est.
  - let proof e
      : top.rear (DE.introduction &f (&a :: &r')) = Some &a
      := Identity.reflexivity _.
    let proof e'
      : convert.into.list (DE.introduction &f (&a :: &r')) = &f ++ List.reverse.fast (&a :: &r')
      := Identity.reflexivity _.
    let proof s
      : List.reverse (&a :: &r') = List.append (List.reverse &r') &a
      := Identity.reflexivity _.
    leibniz
      -> &e,
      -> &e',
      -> (List.Law.reversal.fast.specification (&a :: &r')),
      -> &s
      in |- *.
    leibniz (List.Law.reversal.fast.specification
      (&f ++ List.append (List.reverse &r') &a)) in |- *.
    leibniz
      (List.Law.reversal.antidistributivity.over.concatenation
        &f (List.append (List.reverse &r') &a))
      in |- *.
    leibniz (List.Law.appending.reversal (List.reverse &r') &a) in |- *.
    quod idem est.
Qed.

End rear. (* Queue.DE.Law.retrieval.rear *)

End retrieval. (* Queue.DE.Law.retrieval *)

Module membership. (* Queue.DE.Law.membership *)

(* Queue.DE.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (d : DE A),
      Assert (test.member a d) \Biconditional Contains a d.
Proof.
  intros A C a d.
  unfold test.member, Contains in |- *.
  ipso (List.Law.membership.reflection &a (convert.into.list &d)).
Qed.

End membership. (* Queue.DE.Law.membership *)

Module iteration. (* Queue.DE.Law.iteration *)

(* Queue.DE.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (d : DE A),
      List.convert.from.iterator (Iterable.seed d) = convert.into.list d.
Proof.
  intros A d.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &d)).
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

#[export]
Abbreviation Contains := Tree.Heap.Contains.

Module convert := Tree.Heap.convert. (* Queue.Priority.convert *)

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

Module empty. (* Queue.Law.empty *)

(* Queue.Law.empty.conversion *)
Theorem conversion : \forall {A : \Universe}, convert.into.list (@empty A) = [].
Proof.
  intros A.
  quod idem est.
Qed.

End empty. (* Queue.Law.empty *)

Module balancing. (* Queue.Law.balancing *)

(* Queue.Law.balancing.conversion *)
Theorem conversion
  : \forall {A : \Universe} (q : Queue A), convert.into.list (balance q) = convert.into.list q.
Proof.
  intros A q.
  match &q with | front rear end.
  match &front with | | a front' end.
  - simpl.
    unfold List.reverse.fast at 2 in |- *.
    simpl.
    leibniz (List.Law.concatenation.right.identity (List.reverse.fast &rear)) in |- *.
    quod idem est.
  - quod idem est.
Qed.

End balancing. (* Queue.Law.balancing *)

Module pushing. (* Queue.Law.pushing *)

(* Queue.Law.pushing.conversion *)
Theorem conversion
  : \forall {A : \Universe} (a : A) (q : Queue A),
      convert.into.list (push a q) = List.append (convert.into.list q) a.
Proof.
  intros A a q.
  match &q with | front rear end.
  let proof e
    : push &a (Queue.introduction &front &rear)
                  = balance (Queue.introduction &front (&a :: &rear))
    := Identity.reflexivity _.
  leibniz &e in |- *.
  leibniz (balancing.conversion (Queue.introduction &front (&a :: &rear))) in |- *.
  simpl.
  leibniz
    -> (List.Law.reversal.fast.specification (&a :: &rear)),
    -> (List.Law.reversal.fast.specification &rear)
    in |- *.
  simpl.
  unfold List.append in |- *.
  leibniz (List.Law.concatenation.associativity &front (List.reverse &rear) (&a :: [])) in |- *.
  quod idem est.
Qed.

End pushing. (* Queue.Law.pushing *)

Module popping. (* Queue.Law.popping *)

(* Queue.Law.popping.conversion *)
Theorem conversion
  : \forall {A : \Universe} (q : Queue A),
      (Product.map.second convert.into.list) \map (pop q)
      = List.pop (convert.into.list q).
Proof.
  intros A q.
  match &q with | front rear end.
  match &front with | | a front' end.
  -
    unfold (_ \map _) in |- *.
    simpl.
    match (List.reverse.fast &rear) with | | a front end.
    + quod idem est.
    + simpl.
      unfold List.reverse.fast in |- *.
      simpl.
      leibniz (List.Law.concatenation.right.identity &front) in |- *.
      quod idem est.
  - (* [simpl] would open [balance] too, so the two steps before it are stated. *)
    let proof e
      : (Product.map.second convert.into.list)
          \map (pop (Queue.introduction (&a :: &front') &rear))
        = Some (&a \product (convert.into.list (balance (Queue.introduction &front' &rear))))
      := Identity.reflexivity _.
    leibniz &e in |- *.
    leibniz (balancing.conversion (Queue.introduction &front' &rear)) in |- *.
    quod idem est.
Qed.

End popping. (* Queue.Law.popping *)

(* The laws of [top]. *)
Module retrieval. (* Queue.Law.retrieval *)

(* Queue.Law.retrieval.conversion *)
Theorem conversion
  : \forall {A : \Universe} (q : Queue A), top q = List.head (convert.into.list q).
Proof.
  intros A q.
  match &q with | front rear end.
  match &front with | | a front' end; quod idem est.
Qed.

End retrieval. (* Queue.Law.retrieval *)

Module membership. (* Queue.Law.membership *)

(* Queue.Law.membership.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (a : A) (q : Queue A),
      Assert (test.member a q) \Biconditional Contains a q.
Proof.
  intros A C a q.
  unfold test.member, Contains in |- *.
  ipso (List.Law.membership.reflection &a (convert.into.list &q)).
Qed.

End membership. (* Queue.Law.membership *)

Module iteration. (* Queue.Law.iteration *)

(* Queue.Law.iteration.specification *)
Theorem specification
  : \forall {A : \Universe} (q : Queue A),
      List.convert.from.iterator (Iterable.seed q) = convert.into.list q.
Proof.
  intros A q.
  ipso (List.Law.conversion.iterator.identity (convert.into.list &q)).
Qed.

End iteration. (* Queue.Law.iteration *)

End Law. (* Queue.Law *)

End Queue. (* Queue *)

#[export]
Abbreviation Queue := Queue.T.

#[export]
Existing Instance Queue.Queue_iterable.

#[export]
Existing Instance Queue.DE.Queue_DE_iterable.

#[export]
Instance Queue_sized
  : \forall {A : \Universe}, Sized (Queue A) :=
  \fun (A : \Universe) .
    ({| Sized.cardinality := \fun (q : Queue A) . \cardinality (Queue.convert.into.list q) |}).

#[export]
Instance Queue_container
  : \forall {A : \Universe}, Container (Queue A) A :=
  \fun (A : \Universe) . ({| Container.Contains := @Queue.Contains A |}).

#[export]
Instance Queue_DE_sized
  : \forall {A : \Universe}, Sized (Queue.DE A) :=
  \fun (A : \Universe) .
    ({| Sized.cardinality := \fun (d : Queue.DE A) . \cardinality
      (Queue.DE.convert.into.list d) |}).

#[export]
Instance Queue_DE_container
  : \forall {A : \Universe}, Container (Queue.DE A) A :=
  \fun (A : \Universe) . ({| Container.Contains := @Queue.DE.Contains A |}).
