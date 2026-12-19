(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.Applicative.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Monad.

#[local]
Unset Elimination Schemes.

Module Option. (* Option *)

(* Option.T *)
Inductive T (A : \Universe) : \Universe :=
  | None : T A
  | Some : A -> T A.

#[global]
Arguments None {A}.
#[global]
Arguments Some {A} a.

#[export]
Abbreviation Option := T.

(* Option.map *)
(* [\forall {A : \Universe} {B : \Universe}, (A -> B) -> Option A -> Option B] *)
Definition map := \fun {A : \Universe} {B : \Universe} (f : A -> B) (o : Option A) .
  match o return Option B with
  | None   => None
  | Some a => Some (f a)
  end.

(* The value handed on to [f], which may fail in turn; [None] stays [None]. *)
(* Option.bind *)
(* [\forall {A : \Universe} {B : \Universe}, Option A -> (A -> Option B) -> Option B] *)
Definition bind := \fun {A : \Universe} {B : \Universe} (o : Option A) (f : A -> Option B) .
  match o with
  | None   => None
  | Some a => f a
  end.

(* The function [fs] holds applied to the value [o] holds; [None] on either side gives
 * [None].
 *)
(* Option.ap *)
(* [\forall {A : \Universe} {B : \Universe}, Option (A -> B) -> Option A -> Option B] *)
Definition ap := \fun {A : \Universe} {B : \Universe} (fs : Option (A -> B)) (o : Option A) .
  match fs with
  | None   => None
  | Some f => map f o
  end.

Module unwrap. (* Option.unwrap *)

(* The value held, or [d] when there is none. *)
(* Option.unwrap.or *)
(* [\forall {A : \Universe}, A -> Option A -> A] *)
Definition or := \fun {A : \Universe} (d : A) (o : Option A) .
  match o with
  | None   => d
  | Some a => a
  end.

End unwrap. (* Option.unwrap *)

(* The value held, given a proof that there is one: at [None] the proof
 * refutes [None = None], so no call reaches that branch and it answers by
 * eliminating [\Falsum].
 *)
(* Option.unwrap *)
(* [\forall {A : \Universe} (o : Option A), \neg (o = None) -> A] *)
Definition unwrap := \fun {A : \Universe} (o : Option A) .
  match o as p return \neg (p = None) -> A with
  | None   => \fun (h : \neg (None = None)) .
                match h (refl None) return A with end
  | Some a => \fun (_ : \neg (Some a = None)) . a
  end.

Module test. (* Option.test *)

(* Option.test.some *)
(* [\forall {A : \Universe}, Option A -> \Bool] *)
Definition some := \fun {A : \Universe} (o : Option A) .
  match o with
  | None   => false
  | Some _ => true
  end.

(* Option.test.none *)
(* [\forall {A : \Universe}, Option A -> \Bool] *)
Definition none := \fun {A : \Universe} (o : Option A) .
  match o with
  | None   => true
  | Some _ => false
  end.

End test. (* Option.test *)

(* Both hold nothing, or both hold values that [tester] passes. *)
(* Option.equal_to *)
(* [\forall {A : \Universe}, (A -> A -> \Bool) -> Option A -> Option A -> \Bool] *)
Definition equal_to :=
  \fun {A : \Universe} (tester : A -> A -> \Bool) (o1 : Option A) (o2 : Option A) .
  match o1, o2 with
  | None,   None   => true
  | Some a, Some b => tester a b
  | _,      _      => false
  end.

Module hash. (* Option.hash *)

(* A bit for the constructor, then the value by [absorber]. *)
(* Option.hash.absorb *)
(* [\forall {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) -> Option A -> S -> S]
 *)
Definition absorb := \fun {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : A -> S -> S) (o : Option A) (s : S) .
  match o with
  | None   => Hasher.absorb false s
  | Some a => absorber a (Hasher.absorb true s)
  end.

End hash. (* Option.hash *)

(* [op] with [None] adjoined as its identity: two values combine by [op], and
 * [None] leaves the other side as it is.
 *)
(* Option.adjoin *)
(* [\forall {A : \Universe}, (A -> A -> A) -> Option A -> Option A -> Option A] *)
Definition adjoin := \fun {A : \Universe} (op : A -> A -> A) (o1 : Option A) (o2 : Option A) .
  match o1 with
  | None   => o2
  | Some a =>
      match o2 with
      | None   => o1
      | Some b => Some (op a b)
      end
  end.

Module Law1. (* Option.Law *)

Module some. (* Option.Law.some *)

(* Option.Law.some.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {a : A} {b : A}, Some a = Some b -> a = b.
Proof.
  intros A a b e.
  exue &e |- facto.
  ipso facto.
Qed.

End some. (* Option.Law.some *)

Module mapping1. (* Option.Law.mapping *)

(* Option.Law.mapping.identity *)
Theorem identity
  : \forall {A : \Universe} (o : Option A), map (\identity) o = o.
Proof.
  intros A o.
  match o with | | a end; quod idem est.
Qed.

(* Option.Law.mapping.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B) (g : B -> C)
      (o : Option A),
      map g (map f o) = map (g \compose f) o.
Proof.
  intros A B C f g o.
  match o with | | a end; quod idem est.
Qed.

(* Option.Law.mapping.extensionality *)
Theorem extensionality
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (g : A -> B) (o : Option A),
      (\forall (a : A), f a = g a) -> map f o = map g o.
Proof.
  intros A B f g o h.
  match &o with | None | Some a end; try? [quod idem est].
  simpl.
  leibniz (&h &a) in |- *.
  quod idem est.
Qed.

End mapping1. (* Option.Law.mapping *)

Module binding1. (* Option.Law.binding *)

Module left. (* Option.Law.binding.left *)

(* Option.Law.binding.left.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (a : A) (f : A -> Option B), bind (Some a) f = f a.
Proof.
  intros A B a f.
  quod idem est.
Qed.

End left. (* Option.Law.binding.left *)

Module right. (* Option.Law.binding.right *)

(* Option.Law.binding.right.identity *)
Theorem identity
  : \forall {A : \Universe} (o : Option A), bind o (\fun (a : A) . Some a) = o.
Proof.
  intros A o.
  match o with | | a end; quod idem est.
Qed.

End right. (* Option.Law.binding.right *)

(* Option.Law.binding.associativity *)
Theorem associativity
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (o : Option A) (f : A -> Option B)
      (g : B -> Option C),
      bind (bind o f) g = bind o (\fun (a : A) . bind (f a) g).
Proof.
  intros A B C o f g.
  match o with | | a end; quod idem est.
Qed.

(* Option.Law.binding.application *)
Theorem application
  : \forall {A : \Universe} {B : \Universe} (fs : Option (A -> B)) (o : Option A),
      ap fs o = bind fs (\fun (f : A -> B) . bind o (Some \compose f)).
Proof.
  intros A B fs o.
  match fs with | None | Some f end; match o with | None | Some a end; quod idem est.
Qed.

End binding1. (* Option.Law.binding *)

Module application. (* Option.Law.application *)

(* Option.Law.application.mapping *)
Theorem mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (o : Option A), map f o = ap (Some f) o.
Proof.
  intros A B f o.
  quod idem est.
Qed.

(* Option.Law.application.identity *)
Theorem identity
  : \forall {A : \Universe} (o : Option A), ap (Some (\identity)) o = o.
Proof.
  intros A o.
  match o with | None | Some a end; quod idem est.
Qed.

(* Option.Law.application.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} (u : Option (B -> C))
      (v : Option (A -> B)) (w : Option A),
      ap (ap (ap (Some (\compose)) u) v) w = ap u (ap v w).
Proof.
  intros A B C u v w.
  match u with | None | Some g end; match v with | None | Some f end;
    match w with | None | Some a end; quod idem est.
Qed.

(* Option.Law.application.homomorphism *)
Theorem homomorphism
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A), ap (Some f) (Some a) = Some (f a).
Proof.
  intros A B f a.
  quod idem est.
Qed.

(* Option.Law.application.interchange *)
Theorem interchange
  : \forall {A : \Universe} {B : \Universe} (u : Option (A -> B)) (a : A),
      ap u (Some a) = ap (Some (\fun (f : A -> B) . f a)) u.
Proof.
  intros A B u a.
  match u with | None | Some f end; quod idem est.
Qed.

End application. (* Option.Law.application *)

Module unwrapping. (* Option.Law.unwrapping *)

Module or. (* Option.Law.unwrapping.or *)

(* Option.Law.unwrapping.or.retraction *)
Theorem retraction
  : \forall {A : \Universe} (d : A) (a : A), unwrap.or d (Some a) = a.
Proof.
  intros A d a.
  quod idem est.
Qed.

(* Option.Law.unwrapping.or.fallback *)
Theorem fallback
  : \forall {A : \Universe} (d : A), unwrap.or d None = d.
Proof.
  intros A d.
  quod idem est.
Qed.

End or. (* Option.Law.unwrapping.or *)

(* Option.Law.unwrapping.retraction *)
Theorem retraction
  : \forall {A : \Universe} (a : A) (h : \neg (Some a = None)), unwrap (Some a) h = a.
Proof.
  intros A a h.
  quod idem est.
Qed.

(* Option.Law.unwrapping.restoration *)
Theorem restoration
  : \forall {A : \Universe} (o : Option A) (h : \neg (o = None)), Some (unwrap o h) = o.
Proof.
  intros A o h.
  match o with | None | Some a end.
  - ex (h (refl None)) quodlibet.
  - quod idem est.
Qed.

(* The value does not depend on which proof of [\neg (o = None)] is given. *)
(* Option.Law.unwrapping.irrelevance *)
Theorem irrelevance
  : \forall {A : \Universe} (o : Option A) (h1 : \neg (o = None)) (h2 : \neg (o = None)),
      unwrap o h1 = unwrap o h2.
Proof.
  intros A o h1 h2.
  match o with | None | Some a end.
  - ex (h1 (refl None)) quodlibet.
  - quod idem est.
Qed.

End unwrapping. (* Option.Law.unwrapping *)

Module classification. (* Option.Law.classification *)

Module some. (* Option.Law.classification.some *)

(* Option.Law.classification.some.specification *)
Theorem specification
  : \forall {A : \Universe} (o : Option A), test.some o = true \Biconditional \forsome (a : A),
      o = Some a.
Proof.
  intros A o.
  divide et impera.
  - intro h.
    match &o with | | a end.
    + ex &h quodlibet.
    + exists &a.
      quod idem est.
  - intro h.
    match &h with | introduction a e end.
    leibniz &e in |- *.
    quod idem est.
Qed.

End some. (* Option.Law.classification.some *)

Module none. (* Option.Law.classification.none *)

(* Option.Law.classification.none.specification *)
Theorem specification
  : \forall {A : \Universe} (o : Option A), test.none o = true \Biconditional o = None.
Proof.
  intros A o.
  divide et impera.
  - intro h.
    match &o with | | a end.
    + quod idem est.
    + ex &h quodlibet.
  - intro h.
    leibniz &h in |- *.
    quod idem est.
Qed.

End none. (* Option.Law.classification.none *)

End classification. (* Option.Law.classification *)

Module equality. (* Option.Law.equality *)

(* Option.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {C : Comparable A} (o1 : Option A) (o2 : Option A),
      equal_to (==) o1 o2 = true \Biconditional o1 = o2.
Proof.
  intros A C o1 o2.
  match &o1 with | | a end; match &o2 with | | b end; simpl.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - let proof r
      : (&a == &b) = true \Biconditional &a = &b
      := Setoid.Decidable.reflection &a &b.
    divide et impera.
    + intro e.
      leibniz (modus aequans &r, &e) in |- *.
      quod idem est.
    + intro e.
      ipso (modus aequans &r, (some.injectivity &e)).
Qed.

End equality. (* Option.Law.equality *)

Module adjoining. (* Option.Law.adjoining *)

Module left. (* Option.Law.adjoining.left *)

(* Option.Law.adjoining.left.identity *)
Theorem identity
  : \forall {A : \Universe} (op : A -> A -> A) (o : Option A), adjoin op None o = o.
Proof.
  intros A op o.
  quod idem est.
Qed.

End left. (* Option.Law.adjoining.left *)

Module right. (* Option.Law.adjoining.right *)

(* Option.Law.adjoining.right.identity *)
Theorem identity
  : \forall {A : \Universe} (op : A -> A -> A) (o : Option A), adjoin op o None = o.
Proof.
  intros A op o.
  match &o with | | a end; quod idem est.
Qed.

End right. (* Option.Law.adjoining.right *)

(* Option.Law.adjoining.associativity *)
Theorem associativity
  : \forall {A : \Universe} {op : A -> A -> A} {S : Semi.Group op}
      (o1 : Option A) (o2 : Option A) (o3 : Option A),
      adjoin op (adjoin op o1 o2) o3 = adjoin op o1 (adjoin op o2 o3).
Proof.
  intros A op S o1 o2 o3.
  match &o1 with | | a end.
  - quod idem est.
  - match &o2 with | | b end.
    + quod idem est.
    + match &o3 with | | c end.
      * quod idem est.
      * unfold adjoin in |- *.
        leibniz (Associative.associativity &a &b &c) in |- *.
        quod idem est.
Qed.

(* Option.Law.adjoining.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {op : A -> A -> A} {C : Commutative op} (o1 : Option A) (o2 : Option A),
      adjoin op o1 o2 = adjoin op o2 o1.
Proof.
  intros A op C o1 o2.
  match &o1 with | | a end.
  - match &o2 with | | b end.
    + quod idem est.
    + quod idem est.
  - match &o2 with | | b end.
    + quod idem est.
    + unfold adjoin in |- *.
      leibniz (Commutative.commutativity &a &b) in |- *.
      quod idem est.
Qed.

(* Option.Law.adjoining.idempotence *)
Theorem idempotence
  : \forall {A : \Universe} {op : A -> A -> A} {D : Idempotent op} (o : Option A),
      adjoin op o o = o.
Proof.
  intros A op D o.
  match &o with | | a end.
  - quod idem est.
  - unfold adjoin in |- *.
    leibniz (Idempotent.idempotence &a) in |- *.
    quod idem est.
Qed.

End adjoining. (* Option.Law.adjoining *)

End Law1. (* Option.Law *)

Import Law1.

#[export]
Instance Option_functor
  : Functor T :=
  {| Functor.map            := \fun (A : \Universe) (B : \Universe) . map
   ; Functor.identity       := @Law1.mapping1.identity
   ; Functor.composition    := @Law1.mapping1.composition
   ; Functor.extensionality := @Law1.mapping1.extensionality |}.

#[export]
Instance Option_applicative
  : Applicative T :=
  {| Applicative.functor      := Option_functor
   ; Applicative.pure         := \fun (A : \Universe) (a : A) . Some a
   ; Applicative.ap           := \fun (A : \Universe) (B : \Universe) . ap
   ; Applicative.identity     := @Law1.application.identity
   ; Applicative.composition  := @Law1.application.composition
   ; Applicative.homomorphism := @Law1.application.homomorphism
   ; Applicative.interchange  := @Law1.application.interchange
   ; Applicative.mapping      := @Law1.application.mapping |}.

#[export]
Instance Option_monad
  : Monad T :=
  {| Monad.applicative   := Option_applicative
   ; Monad.bind          := \fun (A : \Universe) (B : \Universe) . bind
   ; Monad.identity      :=
      \fun (A : \Universe) (B : \Universe) (a : A) (f : A -> T B) (o : T A) .
        (Law1.binding1.left.identity a f) \conj (Law1.binding1.right.identity o)
   ; Monad.associativity := @Law1.binding1.associativity
   ; Monad.application   := @Law1.binding1.application |}.

Module Law2. (* Option.Law *)

Module mapping2. (* Option.Law.mapping *)

(* Option.Law.mapping.none *)
Theorem none
  : \forall {A : \Universe} {B : \Universe} (f : A -> B), f \map None = None.
Proof.
  intros A B f.
  quod idem est.
Qed.

(* Option.Law.mapping.some *)
Theorem some
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (a : A), f \map (Some a) = Some (f a).
Proof.
  intros A B f a.
  quod idem est.
Qed.

End mapping2. (* Option.Law.mapping *)

Module mapping := mapping1 <+ mapping2. (* Option.Law.mapping *)

Module binding2. (* Option.Law.binding *)

(* Option.Law.binding.none *)
Theorem none
  : \forall {A : \Universe} {B : \Universe} (f : A -> T B), None \bind f = None.
Proof.
  intros A B f.
  quod idem est.
Qed.

(* Option.Law.binding.some *)
Theorem some
  : \forall {A : \Universe} {B : \Universe} (a : A) (f : A -> T B), (Some a) \bind f = f a.
Proof.
  intros A B a f.
  quod idem est.
Qed.

End binding2. (* Option.Law.binding *)

Module binding := binding1 <+ binding2. (* Option.Law.binding *)

End Law2. (* Option.Law *)

Module Law := Law1 <+ Law2. (* Option.Law *)

(* An option tells its values apart when the values it holds do. *)
#[export]
Instance Option_comparable
  : \forall {A : \Universe} {C : Comparable A}, Comparable (Option A) :=
  \fun (A : \Universe) (C : Comparable A) .
    ({| Setoid.Decidable.equal_to := equal_to (==)
      ; Setoid.Decidable.reflection := Option.Law.equality.reflection |}).

#[export]
Instance Option_hash
  : \forall {A : \Universe} {X : Hash A}, Hash (Option A) :=
  \fun (A : \Universe) (X : Hash A) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
      hash.absorb Hash.absorb |}).

End Option. (* Option *)

#[export]
Abbreviation Option := Option.T.

#[export]
Existing Instance Option.Option_comparable.
#[export]
Existing Instance Option.Option_hash.
#[export]
Existing Instance Option.Option_functor.
#[export]
Existing Instance Option.Option_applicative.
#[export]
Existing Instance Option.Option_monad.

(* [Some] and [None] stay reachable unprefixed, as patterns too. A later
 * file declaring its own [Some] rebinds this one with no warning.
 *)
#[export]
Abbreviation None := Option.None.
#[export]
Abbreviation Some := Option.Some.

(* A parsing function of [Number Notation] or [String Notation] answers [None]
 * to refuse a literal. The plugin finds [Option] by this name and tells [Some]
 * from [None] by their arguments, not their order.
 *)
#[global]
Register Option as core.option.type.

(* An associative operation with [None] adjoined is a monoid. *)
#[export]
Instance Option_adjoin_monoid
  : \forall {A : \Universe} {op : A -> A -> A} {S : Semi.Group op},
      Monoid (Option.adjoin op) None :=
  \fun (A : \Universe) (op : A -> A -> A) (S : Semi.Group op) .
    ({| Monoid.semi_group :=
          {| Semi.Group.associativity :=
            {| Associative.associativity := @Option.Law.adjoining.associativity A op S |} |}
      ; Monoid.identity :=
          \fun (o : Option A) .
            (Option.Law.adjoining.left.identity op o) \conj
              (Option.Law.adjoining.right.identity op o) |}).

#[export]
Instance Option_adjoin_commutative
  : \forall {A : \Universe} {op : A -> A -> A} {C : Commutative op},
      Commutative (Option.adjoin op) :=
  \fun (A : \Universe) (op : A -> A -> A) (C : Commutative op) .
    ({| Commutative.commutativity := @Option.Law.adjoining.commutativity A op C |}).

#[export]
Instance Option_adjoin_abelian_monoid
  : \forall {A : \Universe} {op : A -> A -> A} {S : Semi.Group op} {C : Commutative op},
      Monoid.Abelian (Option.adjoin op) None :=
  \fun (A : \Universe) (op : A -> A -> A) (S : Semi.Group op) (C : Commutative op) .
    ({| Monoid.Abelian.monoid := Option_adjoin_monoid
      ; Monoid.Abelian.commutativity := Option_adjoin_commutative |}).

#[export]
Instance Option_adjoin_idempotent
  : \forall {A : \Universe} {op : A -> A -> A} {D : Idempotent op}, Idempotent (Option.adjoin op) :=
  \fun (A : \Universe) (op : A -> A -> A) (D : Idempotent op) .
    ({| Idempotent.idempotence := @Option.Law.adjoining.idempotence A op D |}).
