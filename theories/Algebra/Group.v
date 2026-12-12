(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.

Module Group. (* Group *)

(* Group.T *)
Class T {A : \Universe} (op : A -> A -> A) (identity : A) (inverse : A -> A) : \Prop :=
  { monoid
    :: Monoid op identity
  ; inverse
    : \forall (x : A), op (inverse x) x = identity \Conjunction op x (inverse x) = identity }.

#[global]
Hint Mode T ! - - - : typeclass_instances.

#[export]
Abbreviation Group := T.

Module Law. (* Group.Law *)

Module inversion. (* Group.Law.inversion *)

(* An operand and its inverse, side by side, leave the other operand alone;
 * [outer] and [inner] say where the inverse stands.
 *)
Module left. (* Group.Law.inversion.left *)

(* Group.Law.inversion.left.outer *)
Theorem outer
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op (inv x) (op x y) = y.
Proof.
  intros A op e inv G x y.
  match (inverse &x) with | l _ end.
  match (Monoid.identity &y) with | i _ end.
  euclid &op (&inv &x) (&op &x &y)
    = &op (&op (&inv &x) &x) &y   per Associative.associativity (&inv &x) &x &y
    = &op &e &y                   per &l
    = &y                          per &i.
Qed.

(* Group.Law.inversion.left.inner *)
Theorem inner
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op x (op (inv x) y) = y.
Proof.
  intros A op e inv G x y.
  match (inverse &x) with | _ r end.
  match (Monoid.identity &y) with | i _ end.
  euclid &op &x (&op (&inv &x) &y)
    = &op (&op &x (&inv &x)) &y   per Associative.associativity &x (&inv &x) &y
    = &op &e &y                   per &r
    = &y                          per &i.
Qed.

End left. (* Group.Law.inversion.left *)

Module right. (* Group.Law.inversion.right *)

(* Group.Law.inversion.right.outer *)
Theorem outer
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op (op y x) (inv x) = y.
Proof.
  intros A op e inv G x y.
  match (inverse &x) with | _ r end.
  match (Monoid.identity &y) with | _ i end.
  euclid &op (&op &y &x) (&inv &x)
    = &op &y (&op &x (&inv &x))   per Associative.associativity &y &x (&inv &x)
    = &op &y &e                   per &r
    = &y                          per &i.
Qed.

(* Group.Law.inversion.right.inner *)
Theorem inner
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op (op y (inv x)) x = y.
Proof.
  intros A op e inv G x y.
  match (inverse &x) with | l _ end.
  match (Monoid.identity &y) with | _ i end.
  euclid &op (&op &y (&inv &x)) &x
    = &op &y (&op (&inv &x) &x)   per Associative.associativity &y (&inv &x) &x
    = &op &y &e                   per &l
    = &y                          per &i.
Qed.

End right. (* Group.Law.inversion.right *)

Module uniqueness. (* Group.Law.inversion.uniqueness *)

(* [x] is [op (op x y) (inv y)], which is [op e (inv y)]. *)
(* Group.Law.inversion.uniqueness.left *)
Theorem left
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      {x : A} {y : A},
      op x y = e -> x = inv y.
Proof.
  intros A op e inv G x y h.
  leibniz?
    (inversion.right.outer &y &x),
    &h
    in |- *.
  match (Monoid.identity (&inv &y)) with | i _ end.
  ipso &i.
Qed.

(* [y] is [op (inv x) (op x y)], which is [op (inv x) e]. *)
(* Group.Law.inversion.uniqueness.right *)
Theorem right
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      {x : A} {y : A},
      op x y = e -> y = inv x.
Proof.
  intros A op e inv G x y h.
  leibniz?
    (inversion.left.outer &x &y),
    &h
    in |- *.
  match (Monoid.identity (&inv &x)) with | _ i end.
  ipso &i.
Qed.

End uniqueness. (* Group.Law.inversion.uniqueness *)

(* A one-sided inverse is an inverse from both sides. *)
(* Group.Law.inversion.symmetry *)
Theorem symmetry
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op x y = e \Biconditional op y x = e.
Proof.
  intros A op e inv G x y.
  divide et impera.
  - intro h.
    leibniz (inversion.uniqueness.left &h) in |- *.
    match (inverse &y) with | _ r end.
    ipso &r.
  - intro h.
    leibniz (inversion.uniqueness.left &h) in |- *.
    match (inverse &x) with | _ r end.
    ipso &r.
Qed.

(* Group.Law.inversion.involution *)
Theorem involution
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A),
      inv (inv x) = x.
Proof.
  intros A op e inv G x.
  match (inverse &x) with | l _ end.
  ipso (inversion.uniqueness.right &l).
Qed.

(* Group.Law.inversion.identity *)
Theorem identity
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv},
      inv e = e.
Proof.
  intros A op e inv G.
  match (Monoid.identity &e) with | l _ end.
  ipso (inversion.uniqueness.right &l).
Qed.

(* Group.Law.inversion.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      {x : A} {y : A},
      inv x = inv y -> x = y.
Proof.
  intros A op e inv G x y h.
  euclid &x
    = &inv (&inv &x)   per inversion.involution &x
    = &inv (&inv &y)   per &h
    = &y               per inversion.involution &y.
Qed.

(* Group.Law.inversion.triviality *)
Theorem triviality
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A),
      inv x = e \Biconditional x = e.
Proof.
  intros A op e inv G x.
  divide et impera.
  - intro h.
    leibniz?
      (inversion.involution &x),
      &h
      in |- *.
    ipso inversion.identity.
  - intro h.
    leibniz &h in |- *.
    ipso inversion.identity.
Qed.

(* [op (op x y) (op (inv y) (inv x))] is [e], so the second factor is the
 * inverse of the first.
 *)
(* Group.Law.inversion.reversal *)
Theorem reversal
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      inv (op x y) = op (inv y) (inv x).
Proof.
  intros A op e inv G x y.
  lemma product : &op (&op &x &y) (&op (&inv &y) (&inv &x)) = &e.
  {
    match (inverse &y) with | _ r end.
    match (Monoid.identity (&inv &x)) with | i _ end.
    match (inverse &x) with | _ s end.
    euclid &op (&op &x &y) (&op (&inv &y) (&inv &x))
      = &op &x (&op (&op &y (&inv &y)) (&inv &x))
          per Semi.Group.Law.reassociation &x &y (&inv &y) (&inv &x)
      = &op &x (&op &e (&inv &x))   per &r
      = &op &x (&inv &x)            per &i
      = &e                          per &s.
  }
  ipso (inversion.uniqueness.right &product).
Qed.

End inversion. (* Group.Law.inversion *)

(* The field of [Cancellative], so that every group is an instance of it. *)
(* Group.Law.cancellativity *)
Theorem cancellativity
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A) (z : A),
      (op x y = op x z -> y = z) \Conjunction (op x y = op z y -> x = z).
Proof.
  intros A op e inv G x y z.
  divide et impera.
  - intro h.
    euclid &y
      = &op (&inv &x) (&op &x &y)   per inversion.left.outer &x &y
      = &op (&inv &x) (&op &x &z)   per &h
      = &z                          per inversion.left.outer &x &z.
  - intro h.
    euclid &x
      = &op (&op &x &y) (&inv &y)   per inversion.right.outer &y &x
      = &op (&op &z &y) (&inv &y)   per &h
      = &z                          per inversion.right.outer &y &z.
Qed.

Module solution. (* Group.Law.solution *)

(* Group.Law.solution.left *)
Theorem left
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (a : A) (x : A) (b : A),
      op a x = b \Biconditional x = op (inv a) b.
Proof.
  intros A op e inv G a x b.
  divide et impera.
  - intro h.
    leibniz?
      &h,
      (inversion.left.outer &a &x)
      in |- *.
    quod idem est.
  - intro h.
    leibniz &h in |- *.
    ipso (inversion.left.inner &a &b).
Qed.

(* Group.Law.solution.right *)
Theorem right
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (a : A) (x : A) (b : A),
      op x a = b \Biconditional x = op b (inv a).
Proof.
  intros A op e inv G a x b.
  divide et impera.
  - intro h.
    leibniz?
      &h,
      (inversion.right.outer &a &x)
      in |- *.
    quod idem est.
  - intro h.
    leibniz &h in |- *.
    ipso (inversion.right.inner &a &b).
Qed.

End solution. (* Group.Law.solution *)

End Law. (* Group.Law *)

Module Abelian. (* Group.Abelian *)

(* Group.Abelian.T *)
Class T {A : \Universe} (op : A -> A -> A) (identity : A) (inverse : A -> A) : \Prop :=
  { group
    :: Group op identity inverse
  ; commutativity
    :: Commutative op }.

#[global]
Hint Mode T ! - - - : typeclass_instances.

#[export]
Abbreviation Abelian := T.

Module Law. (* Group.Abelian.Law *)

Module inversion. (* Group.Abelian.Law.inversion *)

(* Group.Abelian.Law.inversion.homomorphism *)
Theorem homomorphism
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Abelian op e inv}
      (x : A) (y : A),
      inv (op x y) = op (inv x) (inv y).
Proof.
  intros A op e inv G x y.
  leibniz
    -> (Group.Law.inversion.reversal &x &y),
    -> (Commutative.commutativity (&inv &y) (&inv &x))
    in |- *.
  quod idem est.
Qed.

End inversion. (* Group.Abelian.Law.inversion *)

End Law. (* Group.Abelian.Law *)

End Abelian. (* Group.Abelian *)

#[export]
Abbreviation Abelian := Abelian.T.

Module Homomorphism. (* Group.Homomorphism *)

(* [f] carries the operation and the identity of one group to those of
 * another; the inverses follow, by [Group.Homomorphism.Law.inversion].
 *)
(* Group.Homomorphism.T *)
Class T {A : \Universe} {B : \Universe}
        (op : A -> A -> A) (identity : A) (inverse : A -> A)
        (op' : B -> B -> B) (identity' : B) (inverse' : B -> B) (f : A -> B)
        : \Prop :=
  { monoid_homomorphism
    :: Monoid.Homomorphism op identity op' identity' f }.

#[global]
Hint Mode T ! - - - - - - - - : typeclass_instances.

#[export]
Abbreviation Homomorphism := T.

Module Law. (* Group.Homomorphism.Law *)

(* Group.Homomorphism.Law.identity *)
Theorem identity
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A},
      Homomorphism op e inv op e inv (\fun (x : A) . x).
Proof.
  intros A op e inv.
  ipso {| monoid_homomorphism :=Monoid.Homomorphism.Law.identity |}.
Qed.

(* Group.Homomorphism.Law.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe}
      {op : A -> A -> A} {e : A} {inv : A -> A}
      {op' : B -> B -> B} {e' : B} {inv' : B -> B}
      {op'' : C -> C -> C} {e'' : C} {inv'' : C -> C}
      {f : A -> B} {g : B -> C},
      Homomorphism op e inv op' e' inv' f
      -> Homomorphism op' e' inv' op'' e'' inv'' g
      -> Homomorphism op e inv op'' e'' inv'' (\fun (x : A) . g (f x)).
Proof.
  intros A B C op e inv op' e' inv' op'' e'' inv'' f g F G.
  match &F with | fh end.
  match &G with | gh end.
  ipso {| monoid_homomorphism :=Monoid.Homomorphism.Law.composition &fh &gh |}.
Qed.

(* [f (inv x)] composed with [f x] is [f e], which is [e'], so it is the
 * inverse of [f x].
 *)
(* Group.Homomorphism.Law.inversion *)
Theorem inversion
  : \forall {A : \Universe} {B : \Universe}
      {op : A -> A -> A} {e : A} {inv : A -> A} {op' : B -> B -> B} {e' : B} {inv' : B -> B}
      {G : Group op e inv} {G' : Group op' e' inv'} {f : A -> B}
      {H : Homomorphism op e inv op' e' inv' f} (x : A),
      f (inv x) = inv' (f x).
Proof.
  intros A B op e inv op' e' inv' G G' f H x.
  match &H with | h end.
  match &h with | s u end.
  match &s with | p end.
  lemma product : &op' (&f (&inv &x)) (&f &x) = &e'.
  {
    leibniz (symm (&p (&inv &x) &x)) in |- *.
    match (Group.inverse (op := &op) &x) with | l _ end.
    leibniz
      -> &l,
      -> &u
      in |- *.
    quod idem est.
  }
  ipso (Group.Law.inversion.uniqueness.left &product).
Qed.

End Law. (* Group.Homomorphism.Law *)

End Homomorphism. (* Group.Homomorphism *)

#[export]
Abbreviation Homomorphism := Homomorphism.T.

End Group. (* Group *)

#[export]
Abbreviation Group := Group.T.

#[export]
Existing Instance Group.monoid.
#[export]
Existing Instance Group.Abelian.group.
#[export]
Existing Instance Group.Abelian.commutativity.
#[export]
Existing Instance Group.Homomorphism.monoid_homomorphism.

#[export]
Instance Group_cancellative
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A},
      Group op e inv -> Cancellative op :=
  \fun {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} (G : Group op e inv) .
    ({| Cancellative.cancellativity := Group.Law.cancellativity |}).

#[export]
Instance Group_Abelian_abelian_monoid
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A},
      Group.Abelian op e inv -> Monoid.Abelian op e :=
  \fun {A : \Universe} {op : A -> A -> A} {e : A} {inv : A -> A} (G : Group.Abelian op e inv) .
    ({| Monoid.Abelian.monoid      := Group.monoid
      ; Monoid.Abelian.commutativity := Group.Abelian.commutativity |}).
