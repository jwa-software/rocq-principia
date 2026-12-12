(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Unit.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.List.Fixed.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Increment.

Module Array. (* Array *)

(* [Array] is the name programs give [List.Fixed]. Each name below is that
 * type's own given again, an abbreviation of its operation or an alias of its
 * module, so a law or an instance of the one is a law or an instance of the
 * other.
 *)
#[export]
Abbreviation T := List.Fixed.T.

#[export]
Abbreviation Array := T.

#[export]
Abbreviation map := List.Fixed.map.

#[export]
Abbreviation get := List.Fixed.get.

#[export]
Abbreviation equal_to := List.Fixed.equal_to.
Module convert := List.Fixed.convert. (* Array.convert *)

Module make. (* Array.make *)

(* Array.make.nat *)
(* [\forall {A : \Universe} (k : Nat), A -> Array (Nat0.Positive k) A] *)
Fixpoint nat {A : \Universe} (k : Nat) (a : A) : Array (Nat0.Positive k) A :=
  match k return Array (Nat0.Positive k) A with
  | Nat.One          => List.Fixed.Cons I a (List.Fixed.Nil I)
  | Nat.Successor k' => List.Fixed.Cons I a (nat k' a)
  end.

End make. (* Array.make *)

(* [n] copies of [a]. *)
(* Array.make *)
(* [\forall (n : Nat0) {A : \Universe}, A -> Array n A] *)
Definition make
  : \forall (n : Nat0) {A : \Universe}, A -> Array n A
  := \fun (n : Nat0) {A : \Universe} (a : A) .
      match n return Array n A with
      | Nat0.Zero       => List.Fixed.Nil I
      | Nat0.Positive k => make.nat k a
      end.

(* [x] with the element at place [i] made [b]; past the end, [x] itself. The
 * place [i] is counted down by one at each element passed.
 *)
(* Array.set *)
(* [\forall {n : Nat0} {A : \Universe}, Array n A -> Nat0.Fast -> A -> Array n A] *)
Fixpoint set {n : Nat0} {A : \Universe} (x : Array n A) (i : Nat0.Fast) (b : A) {struct x}
  : Array n A :=
  match x with
  | List.Fixed.Nil e       => List.Fixed.Nil e
  | List.Fixed.Cons c a x' =>
      match i with
      | Nat0.Fast.Zero       => List.Fixed.Cons c b x'
      | Nat0.Fast.Positive _ =>
          List.Fixed.Cons c a (set x' (Nat0.Fast.sub.saturating i 1%nat0_fast) b)
      end
  end.

Module Law. (* Array.Law *)

Module conversion := List.Fixed.Law.conversion. (* Array.Law.conversion *)

Module mapping := List.Fixed.Law.mapping. (* Array.Law.mapping *)

Module equality := List.Fixed.Law.equality. (* Array.Law.equality *)

Module making. (* Array.Law.making *)

Module nat. (* Array.Law.making.nat *)

(* Array.Law.making.nat.conversion *)
Lemma conversion
  : \forall {A : \Universe} (k : Nat) (a : A),
      List.Fixed.convert.into.list (make.nat k a) = List.replicate.nat k a.
Proof.
  intros A k a.
  match k with | | k' by IH end per Nat.induction.
  - quod idem est.
  - simpl.
    leibniz &IH in |- *.
    quod idem est.
Qed.

End nat. (* Array.Law.making.nat *)

(* [List.Law.replication.specification] turns [List.replicate] into
 * [List.replicate.nat], which [making.nat.conversion] is stated with.
 *)
(* Array.Law.making.conversion *)
Theorem conversion
  : \forall (n : Nat0) {A : \Universe} (a : A),
      List.Fixed.convert.into.list (make n a)
      = List.replicate (Nat0.Fast.convert.from.nat0 n) a.
Proof.
  intros n A a.
  match &n with | | k end.
  - quod idem est.
  - lemma made
      : List.Fixed.convert.into.list (make (Nat0.Positive &k) &a)
        = List.Fixed.convert.into.list (make.nat &k &a).
    {
      quod idem est.
    }
    lemma count
      : Nat0.Fast.convert.from.nat0 (Nat0.Positive &k)
        = Nat0.Fast.Positive (Nat.Fast.convert.from.nat &k).
    {
      quod idem est.
    }
    leibniz
      -> &made,
      -> &count,
      -> (List.Law.replication.specification (Nat.Fast.convert.from.nat &k) &a),
      -> (Nat.Fast.Law.conversion.retraction &k)
      in |- *.
    ipso (making.nat.conversion &k &a).
Qed.

End making. (* Array.Law.making *)

Module setting. (* Array.Law.setting *)

(* Array.Law.setting.retrieval *)
Theorem retrieval
  : \forall {n : Nat0} {A : \Universe} (x : Array n A) (i : Nat0.Fast) (b : A),
      get (set x i b) i = (\fun (_ : A) . b) \map (get x i).
Proof.
  intros n A x.
  unfold get in |- *.
  match &x with | m B e | m B c a (x' by IH) end per List.Fixed.induction.
  - intros i b.
    quod idem est.
  - intros i b.
    match &i with | | p end.
    + quod idem est.
    + simpl.
      ipso (&IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast) &b).
Qed.

(* A positive place is one more than what is left of it after one step, so
 * two distinct places stay distinct after the step.
 *)
(* Array.Law.setting.independence *)
Theorem independence
  : \forall {n : Nat0} {A : \Universe} (x : Array n A) (i : Nat0.Fast) (j : Nat0.Fast) (b : A),
      \neg (i = j) -> get (set x i b) j = get x j.
Proof.
  intros n A x.
  unfold get in |- *.
  lemma step
    : \forall (q : Nat.Fast),
        Nat0.Fast.Positive q
        = \increment (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1%nat0_fast).
  {
    intros q.
    mutatis mutandis (Nat0.Fast -> Nat0), (Nat.Fast -> Nat) in |- *.
    match (Nat.Fast.convert.into.nat &q) with | | r end.
    - quod idem est.
    - quod idem est.
  }
  match &x with | m B e | m B c a (x' by IH) end per List.Fixed.induction.
  - intros i j b ne.
    quod idem est.
  - intros i j b ne.
    match &i with | | p end; match &j with | | q end.
    + ex (&ne (Identity.reflexivity _)) quodlibet.
    + quod idem est.
    + quod idem est.
    + simpl.
      lemma d
        : \neg (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast
            = Nat0.Fast.sub.saturating (Nat0.Fast.Positive &q) 1%nat0_fast).
      {
        intro e.
        lemma same : Nat0.Fast.Positive &p = Nat0.Fast.Positive &q.
        {
          leibniz
            -> (&step &p),
            -> (&step &q)
            in |- *.
          ipso (congru (\increment), &e).
        }
        ipso (&ne &same).
      }
      ipso
        (&IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast)
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &q) 1%nat0_fast) &b &d).
Qed.

End setting. (* Array.Law.setting *)

End Law. (* Array.Law *)

End Array. (* Array *)

#[export]
Abbreviation Array := Array.T.
