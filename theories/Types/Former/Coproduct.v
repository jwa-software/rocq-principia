(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Typeclass.Bifunctor.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.

#[local]
Unset Elimination Schemes.

Module Coproduct. (* Coproduct *)

(* A coproduct holds one [A] or one [B], tagged by which. Both are
 * parameters: the type behind each tag is fixed for the whole coproduct.
 *)
(* Coproduct.T *)
Inductive T (A : \Universe) (B : \Universe) : \Universe :=
  | introduction_left  : A -> T A B
  | introduction_right : B -> T A B.

#[global]
Arguments Coproduct.introduction_left  {A} {B} a.
#[global]
Arguments Coproduct.introduction_right {A} {B} b.

#[export]
Abbreviation Coproduct := T.

(* The two constructors, [_] standing for the side that holds nothing: [a \coproduct _] holds
 * [a] on the left, [_ \coproduct b] holds [b] on the right; each also serves as a pattern.
 * [_ \coproduct _] reads as the right one.
 *)
#[warnings="-postfix-notation-not-level-1"]
#[global]
Notation "a \coproduct '_'" := (Coproduct.introduction_left a).
#[global]
Notation "'_' \coproduct b" := (Coproduct.introduction_right b).

(* The eliminator that [match ... per] takes, written out. *)
(* Coproduct.induction *)
Definition induction
  : \forall (A : \Universe) (B : \Universe) (P : Coproduct A B -> \Prop),
      (\forall (a : A), P (a \coproduct _)) ->
      (\forall (b : B), P (_ \coproduct b)) ->
      \forall (cp : Coproduct A B), P cp
  := \fun (A : \Universe) (B : \Universe) (P : Coproduct A B -> \Prop)
      (left  : \forall (a : A), P (a \coproduct _))
      (right : \forall (b : B), P (_ \coproduct b))
      (cp : Coproduct A B) .
      match cp with
      | a \coproduct _ => left  a
      | _ \coproduct b => right b
      end.

(* Coproduct.copair *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (A -> C) -> (B -> C) -> Coproduct A B -> C]
 *)
Definition copair := \fun {A : \Universe} {B : \Universe} {C : \Universe}
                      (f : A -> C) (g : B -> C) (cp : Coproduct A B) .
  match cp return C with
  | a \coproduct _ => f a
  | _ \coproduct b => g b
  end.

(* Coproduct.swap *)
(* [\forall {A : \Universe} {B : \Universe}, Coproduct A B -> Coproduct B A] *)
Definition swap := \fun {A : \Universe} {B : \Universe} (cp : Coproduct A B) .
  match cp return Coproduct B A with
  | a \coproduct _ => (_ \coproduct a)
  | _ \coproduct b => (b \coproduct _)
  end.

(* Coproduct.map *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe},
 *    (A -> C) -> (B -> D) -> Coproduct A B -> Coproduct C D]
 *)
Definition map := \fun {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
                    (f : A -> C) (g : B -> D) (cp : Coproduct A B) .
  match cp return Coproduct C D with
  | a \coproduct _ => ((f a) \coproduct _)
  | _ \coproduct b => (_ \coproduct (g b))
  end.

Module map. (* Coproduct.map *)

(* Coproduct.map.left *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (A -> C) -> Coproduct A B -> Coproduct C B]
 *)
Definition left := \fun {A : \Universe} {B : \Universe} {C : \Universe}
                    (f : A -> C) (cp : Coproduct A B) .
  match cp return Coproduct C B with
  | a \coproduct _ => ((f a) \coproduct _)
  | _ \coproduct b => (_ \coproduct b)
  end.

(* Coproduct.map.right *)
(* [\forall {A : \Universe} {B : \Universe} {C : \Universe},
 *    (B -> C) -> Coproduct A B -> Coproduct A C]
 *)
Definition right := \fun {A : \Universe} {B : \Universe} {C : \Universe}
                      (f : B -> C) (cp : Coproduct A B) .
  match cp return Coproduct A C with
  | a \coproduct _ => (a \coproduct _)
  | _ \coproduct b => (_ \coproduct (f b))
  end.

End map. (* Coproduct.map *)

(* Both are on one side, and the two values pass that side's tester, the first
 * of [tester] on the left and the second on the right.
 *)
(* Coproduct.equal_to *)
(* [\forall {A : \Universe} {B : \Universe},
 *    (A -> A -> \Bool) \Product (B -> B -> \Bool) -> Coproduct A B -> Coproduct A B -> \Bool]
 *)
Definition equal_to := \fun {A : \Universe} {B : \Universe}
                    (tester : (A -> A -> \Bool) \Product (B -> B -> \Bool))
                    (c1 : Coproduct A B) (c2 : Coproduct A B) .
  match c1, c2 with
  | (a1 \coproduct _), (a2 \coproduct _) =>
      \pi_1 tester a1 a2
  | (_ \coproduct b1), (_ \coproduct b2) =>
      \pi_2 tester b1 b2
  | _,                 _                 => false
  end.

Module hash. (* Coproduct.hash *)

(* A bit for the side, then the value by the absorber of that side. *)
(* Coproduct.hash.absorb *)
(* [\forall {A : \Universe} {B : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) \Product (B -> S -> S) -> Coproduct A B -> S -> S]
 *)
Definition absorb :=
  \fun {A : \Universe} {B : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : (A -> S -> S) \Product (B -> S -> S))
                    (c : Coproduct A B) (s : S) .
  match c with
  | a \coproduct _ => \pi_1 absorber a (Hasher.absorb false s)
  | _ \coproduct b => \pi_2 absorber b (Hasher.absorb true s)
  end.

End hash. (* Coproduct.hash *)

Module Law. (* Coproduct.Law *)

(* A law of the type itself rather than of any operation, so it belongs to
 * no topic below.
 *)
(* Coproduct.Law.distinctness *)
Theorem distinctness
  : \forall {A : \Universe} {B : \Universe} (a : A) (b : B),
      \neg ((a \coproduct _) = (_ \coproduct b)).
Proof.
  quod est absurdum.
Qed.

Module left. (* Coproduct.Law.left *)

(* Coproduct.Law.left.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {B : \Universe} {a1 : A} {a2 : A},
      (@Coproduct.introduction_left A B a1 = @Coproduct.introduction_left A B a2) -> (a1 = a2).
Proof.
  intros A B a1 a2 e.
  let f := \fun (cp : Coproduct A B) .
              match cp with | x \coproduct _ => x | _ => a1 end.
  congru f, e |- e'.
  simpl e'.
  ipso e'.
Qed.

End left. (* Coproduct.Law.left *)

Module right. (* Coproduct.Law.right *)

(* Coproduct.Law.right.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {B : \Universe} {b1 : B} {b2 : B},
      @Coproduct.introduction_right A B b1 = @Coproduct.introduction_right A B b2 -> b1 = b2.
Proof.
  intros A B b1 b2 e.
  let f := \fun (cp : Coproduct A B) .
            match cp with | _ \coproduct y => y | _ => b1 end.
  congru f, e |- e'.
  simpl e'.
  ipso e'.
Qed.

End right. (* Coproduct.Law.right *)

Module swapping. (* Coproduct.Law.swapping *)

(* Coproduct.Law.swapping.involution *)
Theorem involution
  : \forall {A : \Universe} {B : \Universe} (cp : Coproduct A B), swap (swap cp) = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

End swapping. (* Coproduct.Law.swapping *)

Module mapping. (* Coproduct.Law.mapping *)

Module left. (* Coproduct.Law.mapping.left *)

(* Coproduct.Law.mapping.left.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (cp : Coproduct A B),
      map.left (\fun (a : A) . a) cp = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.left.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
      (f : A -> C) (g : C -> D) (cp : Coproduct A B),
      map.left g (map.left f cp) = map.left (\fun (a : A) . g (f a)) cp.
Proof.
  intros A B C D f g cp.
  match cp with | a | b end; quod idem est.
Qed.

End left. (* Coproduct.Law.mapping.left *)

Module right. (* Coproduct.Law.mapping.right *)

(* Coproduct.Law.mapping.right.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (cp : Coproduct A B),
      map.right (\fun (b : B) . b) cp = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.right.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
      (f : B -> C) (g : C -> D) (cp : Coproduct A B),
      map.right g (map.right f cp) = map.right (\fun (b : B) . g (f b)) cp.
Proof.
  intros A B C D f g cp.
  match cp with | a | b end; quod idem est.
Qed.

End right. (* Coproduct.Law.mapping.right *)

(* Coproduct.Law.mapping.commutativity *)
Theorem commutativity
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
      (f : A -> C) (g : B -> D) (cp : Coproduct A B),
      map.left f (map.right g cp) = map.right g (map.left f cp).
Proof.
  intros A B C D f g cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (cp : Coproduct A B),
      map (\fun (a : A) . a) (\fun (b : B) . b) cp = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe} {E : \Universe}
      {F : \Universe}
      (f1 : A -> C) (f2 : B -> D) (g1 : C -> E) (g2 : D -> F) (cp : Coproduct A B),
      map g1 g2 (map f1 f2 cp)
      = map (\fun (a : A) . g1 (f1 a)) (\fun (b : B) . g2 (f2 b)) cp.
Proof.
  intros A B C D E F f1 f2 g1 g2 cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.mapping.decomposition *)
Theorem decomposition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
      (f : A -> C) (g : B -> D) (cp : Coproduct A B),
      map f g cp = map.left f (map.right g cp).
Proof.
  intros A B C D f g cp.
  match cp with | a | b end; quod idem est.
Qed.

End mapping. (* Coproduct.Law.mapping *)

Module copairing. (* Coproduct.Law.copairing *)

(* Coproduct.Law.copairing.identity *)
Theorem identity
  : \forall {A : \Universe} {B : \Universe} (cp : Coproduct A B),
      copair Coproduct.introduction_left Coproduct.introduction_right cp = cp.
Proof.
  intros A B cp.
  match cp with | a | b end; quod idem est.
Qed.

(* Coproduct.Law.copairing.naturality *)
Theorem naturality
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {D : \Universe}
      (f : A -> C) (g : B -> C) (h : C -> D) (cp : Coproduct A B),
      h (copair f g cp) = copair (\fun (a : A) . h (f a)) (\fun (b : B) . h (g b)) cp.
Proof.
  intros A B C D f g h cp.
  match cp with | a | b end; quod idem est.
Qed.

End copairing. (* Coproduct.Law.copairing *)

Module equality. (* Coproduct.Law.equality *)

(* Coproduct.Law.equality.reflection *)
Theorem reflection
  : \forall {A : \Universe} {B : \Universe} {CA : Comparable A} {CB : Comparable B}
      (c1 : Coproduct A B) (c2 : Coproduct A B),
      equal_to ((==) \product (==)) c1 c2 = true \Biconditional c1 = c2.
Proof.
  intros A B CA CB c1 c2.
  match &c1 with | a1 | b1 end; match &c2 with | a2 | b2 end; simpl.
  - let proof r
      : (&a1 == &a2) = true \Biconditional &a1 = &a2
      := Setoid.Decidable.reflection &a1 &a2.
    divide et impera.
    + intro e.
      leibniz (modus aequans &r, &e) in |- *.
      quod idem est.
    + intro e.
      ipso (modus aequans &r, (left.injectivity &e)).
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - let proof r
      : (&b1 == &b2) = true \Biconditional &b1 = &b2
      := Setoid.Decidable.reflection &b1 &b2.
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
#[export]
Instance Coproduct_comparable
  : \forall {A : \Universe} {B : \Universe} {CA : Comparable A} {CB : Comparable B},
      Comparable (Coproduct A B) :=
  \fun (A : \Universe) (B : \Universe) (CA : Comparable A) (CB : Comparable B) .
    ({| Setoid.Decidable.equal_to := equal_to ((==) \product (==))
      ; Setoid.Decidable.reflection := Coproduct.Law.equality.reflection |}).

#[export]
Instance Coproduct_hash
  : \forall {A : \Universe} {B : \Universe} {XA : Hash A} {XB : Hash B}, Hash (Coproduct A B) :=
  \fun (A : \Universe) (B : \Universe) (XA : Hash A) (XB : Hash B) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
          hash.absorb (Hash.absorb \product Hash.absorb) |}).

End Coproduct. (* Coproduct *)

Export (notations) Coproduct.

#[export]
Abbreviation Coproduct := Coproduct.T.

#[export]
Existing Instance Coproduct.Coproduct_comparable.
#[export]
Existing Instance Coproduct.Coproduct_hash.

#[global]
Notation "A \Coproduct B" := (Coproduct A B).

#[export]
Instance Coproduct_bifunctor
  : Bifunctor Coproduct :=
  {| Bifunctor.map         := @Coproduct.map
   ; Bifunctor.identity    := @Coproduct.Law.mapping.identity
   ; Bifunctor.composition := @Coproduct.Law.mapping.composition |}.
