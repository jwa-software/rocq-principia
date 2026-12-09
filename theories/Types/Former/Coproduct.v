(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.

Local Unset Elimination Schemes.

Module Coproduct. (* Coproduct *)

(* A coproduct holds one [A] or one [B], tagged by which. Both are
 * parameters: the type behind each tag is fixed for the whole coproduct.
 *)
(* Coproduct.T *)
Inductive T (A : Type) (B : Type) : Type :=
  | introduction_left  : A -> T A B
  | introduction_right : B -> T A B.

Arguments Coproduct.introduction_left  {A} {B} a.
Arguments Coproduct.introduction_right {A} {B} b.

Abbreviation Coproduct := T.

(* The two constructors, [_] standing for the side that holds nothing: [a \coproduct _] holds
 * [a] on the left, [_ \coproduct b] holds [b] on the right; each also serves as a pattern.
 * [_ \coproduct _] reads as the right one.
 *)
#[warnings="-postfix-notation-not-level-1"]
Notation "a \coproduct '_'" := (Coproduct.introduction_left a).
Notation "'_' \coproduct b" := (Coproduct.introduction_right b).

(* The eliminator that [match ... per] takes, written out. *)
(* Coproduct.induction *)
Definition induction
  : forall (A : Type) (B : Type) (P : Coproduct A B -> Prop),
      (forall (a : A), P (a \coproduct _)) ->
      (forall (b : B), P (_ \coproduct b)) ->
      forall (cp : Coproduct A B), P cp
  := fun (A : Type) (B : Type) (P : Coproduct A B -> Prop)
      (left  : forall (a : A), P (a \coproduct _))
      (right : forall (b : B), P (_ \coproduct b))
      (cp : Coproduct A B) .
      match cp with
      | a \coproduct _ => left  a
      | _ \coproduct b => right b
      end.

(* Coproduct.copair *)
(* [forall {A : Type} {B : Type} {C : Type}, (A -> C) -> (B -> C) -> Coproduct A B -> C] *)
Definition copair := fun {A : Type} {B : Type} {C : Type}
                      (f : A -> C) (g : B -> C) (cp : Coproduct A B) .
  match cp return C with
  | a \coproduct _ => f a
  | _ \coproduct b => g b
  end.

(* Coproduct.swap *)
(* [forall {A : Type} {B : Type}, Coproduct A B -> Coproduct B A] *)
Definition swap := fun {A : Type} {B : Type} (cp : Coproduct A B) .
  match cp return Coproduct B A with
  | a \coproduct _ => (_ \coproduct a)
  | _ \coproduct b => (b \coproduct _)
  end.

Module map. (* Coproduct.map *)

(* Coproduct.map.left *)
(* [forall {A : Type} {B : Type} {C : Type}, (A -> C) -> Coproduct A B -> Coproduct C B] *)
Definition left := fun {A : Type} {B : Type} {C : Type}
                    (f : A -> C) (cp : Coproduct A B) .
  match cp return Coproduct C B with
  | a \coproduct _ => ((f a) \coproduct _)
  | _ \coproduct b => (_ \coproduct b)
  end.

(* Coproduct.map.right *)
(* [forall {A : Type} {B : Type} {C : Type}, (B -> C) -> Coproduct A B -> Coproduct A C] *)
Definition right := fun {A : Type} {B : Type} {C : Type}
                      (f : B -> C) (cp : Coproduct A B) .
  match cp return Coproduct A C with
  | a \coproduct _ => (a \coproduct _)
  | _ \coproduct b => (_ \coproduct (f b))
  end.

(* Coproduct.map.both *)
(* [forall {A : Type} {B : Type} {C : Type} {D : Type},
 *    (A -> C) -> (B -> D) -> Coproduct A B -> Coproduct C D]
 *)
Definition both := fun {A : Type} {B : Type} {C : Type} {D : Type}
                    (f : A -> C) (g : B -> D) (cp : Coproduct A B) .
  match cp return Coproduct C D with
  | a \coproduct _ => ((f a) \coproduct _)
  | _ \coproduct b => (_ \coproduct (g b))
  end.

End map. (* Coproduct.map *)

(* Both are on one side, and the two values pass that side's tester, the first
 * of [tester] on the left and the second on the right.
 *)
(* Coproduct.equal_to *)
(* [forall {A : Type} {B : Type},
 *    (A -> A -> Bool) \Product (B -> B -> Bool) -> Coproduct A B -> Coproduct A B -> Bool]
 *)
Definition equal_to := fun {A : Type} {B : Type}
                    (tester : (A -> A -> Bool) \Product (B -> B -> Bool))
                    (c1 : Coproduct A B) (c2 : Coproduct A B) .
  match c1, c2 with
  | (a1 \coproduct _), (a2 \coproduct _) =>
      Product.first tester a1 a2
  | (_ \coproduct b1), (_ \coproduct b2) =>
      Product.second tester b1 b2
  | _,                 _                 => false
  end.

Module hash. (* Coproduct.hash *)

(* A bit for the side, then the value by the absorber of that side. *)
(* Coproduct.hash.absorb *)
(* [forall {A : Type} {B : Type} {S : Type} {Code : Type},
 *    Hasher S Code -> (A -> S -> S) \Product (B -> S -> S) -> Coproduct A B -> S -> S]
 *)
Definition absorb := fun {A : Type} {B : Type} {S : Type} {Code : Type} {H : Hasher S Code}
                    (absorber : (A -> S -> S) \Product (B -> S -> S))
                    (c : Coproduct A B) (s : S) .
  match c with
  | a \coproduct _ => Product.first absorber a (Hasher.absorb false s)
  | _ \coproduct b => Product.second absorber b (Hasher.absorb true s)
  end.

End hash. (* Coproduct.hash *)

Module Law. (* Coproduct.Law *)

(* A law of the type itself rather than of any operation, so it belongs to
 * no topic below.
 *)
(* Coproduct.Law.distinctness *)
Theorem distinctness
  : forall {A : Type} {B : Type} (a : A) (b : B),
      ~ ((a \coproduct _) = (_ \coproduct b)).
Proof.
  quod est absurdum.
Qed.

Module left. (* Coproduct.Law.left *)

(* Coproduct.Law.left.injectivity *)
Theorem injectivity
  : forall {A : Type} {B : Type} {a1 : A} {a2 : A},
      (@Coproduct.introduction_left A B a1 = @Coproduct.introduction_left A B a2) -> (a1 = a2).
Proof.
  intros A B a1 a2 e.
  let f := fun (cp : Coproduct A B) .
              match cp with | x \coproduct _ => x | _ => a1 end.
  congru f, e |- e'.
  simpl in e'.
  ipso e'.
Qed.

End left. (* Coproduct.Law.left *)

Module right. (* Coproduct.Law.right *)

(* Coproduct.Law.right.injectivity *)
Theorem injectivity
  : forall {A : Type} {B : Type} {b1 : B} {b2 : B},
      @Coproduct.introduction_right A B b1 = @Coproduct.introduction_right A B b2 -> b1 = b2.
Proof.
  intros A B b1 b2 e.
  let f := fun (cp : Coproduct A B) .
            match cp with | _ \coproduct y => y | _ => b1 end.
  congru f, e |- e'.
  simpl in e'.
  ipso e'.
Qed.

End right. (* Coproduct.Law.right *)

Module swapping. (* Coproduct.Law.swapping *)

(* Coproduct.Law.swapping.involution *)
Theorem involution
  : forall {A : Type} {B : Type} (cp : Coproduct A B), swap (swap cp) = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

End swapping. (* Coproduct.Law.swapping *)

Module mapping. (* Coproduct.Law.mapping *)

Module left. (* Coproduct.Law.mapping.left *)

(* Coproduct.Law.mapping.left.identity *)
Theorem identity
  : forall {A : Type} {B : Type} (cp : Coproduct A B), map.left (fun (a : A) . a) cp = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.left.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} {D : Type}
      (f : A -> C) (g : C -> D) (cp : Coproduct A B),
      map.left g (map.left f cp) = map.left (fun (a : A) . g (f a)) cp.
Proof.
  intros A B C D f g cp.
  match cp with | a | b end; quod idem est.
Qed.

End left. (* Coproduct.Law.mapping.left *)

Module right. (* Coproduct.Law.mapping.right *)

(* Coproduct.Law.mapping.right.identity *)
Theorem identity
  : forall {A : Type} {B : Type} (cp : Coproduct A B), map.right (fun (b : B) . b) cp = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.right.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} {D : Type}
      (f : B -> C) (g : C -> D) (cp : Coproduct A B),
      map.right g (map.right f cp) = map.right (fun (b : B) . g (f b)) cp.
Proof.
  intros A B C D f g cp.
  match cp with | a | b end; quod idem est.
Qed.

End right. (* Coproduct.Law.mapping.right *)

(* Coproduct.Law.mapping.commutativity *)
Theorem commutativity
  : forall {A : Type} {B : Type} {C : Type} {D : Type}
      (f : A -> C) (g : B -> D) (cp : Coproduct A B),
      map.left f (map.right g cp) = map.right g (map.left f cp).
Proof.
  intros A B C D f g cp.
  match cp with | a | b end; quod idem est.
Qed.

Module both. (* Coproduct.Law.mapping.both *)

(* Coproduct.Law.mapping.both.identity *)
Theorem identity
  : forall {A : Type} {B : Type} (cp : Coproduct A B),
      map.both (fun (a : A) . a) (fun (b : B) . b) cp = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.both.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} {D : Type} {E : Type} {F : Type}
      (f1 : A -> C) (f2 : B -> D) (g1 : C -> E) (g2 : D -> F) (cp : Coproduct A B),
      map.both g1 g2 (map.both f1 f2 cp)
      = map.both (fun (a : A) . g1 (f1 a)) (fun (b : B) . g2 (f2 b)) cp.
Proof.
  intros A B C D E F f1 f2 g1 g2 cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.both.decomposition *)
Theorem decomposition
  : forall {A : Type} {B : Type} {C : Type} {D : Type}
      (f : A -> C) (g : B -> D) (cp : Coproduct A B),
      map.both f g cp = map.left f (map.right g cp).
Proof.
  intros A B C D f g cp.
  match cp with | a | b end; quod idem est.
Qed.

End both. (* Coproduct.Law.mapping.both *)

End mapping. (* Coproduct.Law.mapping *)

Module copairing. (* Coproduct.Law.copairing *)

(* Coproduct.Law.copairing.identity *)
Theorem identity
  : forall {A : Type} {B : Type} (cp : Coproduct A B),
      copair Coproduct.introduction_left Coproduct.introduction_right cp = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.copairing.naturality *)
Theorem naturality
  : forall {A : Type} {B : Type} {C : Type} {D : Type}
      (f : A -> C) (g : B -> C) (h : C -> D) (cp : Coproduct A B),
      h (copair f g cp) = copair (fun (a : A) . h (f a)) (fun (b : B) . h (g b)) cp.
Proof.
  intros A B C D f g h cp.
  match cp with | a | b end; quod idem est.
Qed.

End copairing. (* Coproduct.Law.copairing *)

Module equality. (* Coproduct.Law.equality *)

(* Coproduct.Law.equality.reflection *)
Theorem reflection
  : forall {A : Type} {B : Type} {CA : Comparable A} {CB : Comparable B}
      (c1 : Coproduct A B) (c2 : Coproduct A B),
      equal_to (Comparable.equal_to \product Comparable.equal_to) c1 c2 = true <-> c1 = c2.
Proof.
  intros A B CA CB c1 c2.
  match &c1 with | a1 | b1 end; match &c2 with | a2 | b2 end; simpl in |- *.
  - let proof r : Comparable.equal_to &a1 &a2 = true <-> &a1 = &a2
      := Comparable.reflection &a1 &a2.
    divide et impera.
    + intro e.
      leibniz (modus aequans &r, &e) in |- *.
      quod idem est.
    + intro e.
      ipso (modus aequans &r, (left.injectivity &e)).
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - let proof r : Comparable.equal_to &b1 &b2 = true <-> &b1 = &b2
      := Comparable.reflection &b1 &b2.
    divide et impera.
    + intro e.
      leibniz (modus aequans &r, &e) in |- *.
      quod idem est.
    + intro e.
      ipso (modus aequans &r, (right.injectivity &e)).
Qed.

End equality. (* Coproduct.Law.equality *)

End Law. (* Coproduct.Law *)

(* A coproduct tells its values apart when both sides do. *)
Instance Coproduct_comparable
  : forall {A : Type} {B : Type} {CA : Comparable A} {CB : Comparable B},
      Comparable (Coproduct A B) :=
  fun (A : Type) (B : Type) (CA : Comparable A) (CB : Comparable B) .
    ({| Comparable.equal_to := equal_to (Comparable.equal_to \product Comparable.equal_to)
      ; Comparable.reflection := Coproduct.Law.equality.reflection |}).

Instance Coproduct_hash
  : forall {A : Type} {B : Type} {XA : Hash A} {XB : Hash B}, Hash (Coproduct A B) :=
  fun (A : Type) (B : Type) (XA : Hash A) (XB : Hash B) .
    ({| Hash.absorb := fun (S : Type) (Code : Type) (H : Hasher S Code) .
          hash.absorb (Hash.absorb \product Hash.absorb) |}).

End Coproduct. (* Coproduct *)

Export (notations) Coproduct.

Abbreviation Coproduct := Coproduct.T.

Existing Instance Coproduct.Coproduct_comparable.
Existing Instance Coproduct.Coproduct_hash.

Notation "A \Coproduct B" := (Coproduct A B).

Instance Coproduct_functor
  : forall (A : Type), Functor (Coproduct A) :=
  fun (A : Type) .
    ({| Functor.map         := @Coproduct.map.right A
      ; Functor.identity    := @Coproduct.Law.mapping.right.identity A
      ; Functor.composition := @Coproduct.Law.mapping.right.composition A |}).
