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

Module Plus := List.Fixed.Plus. (* Array.Plus *)

Module convert := List.Fixed.convert. (* Array.convert *)

Module make. (* Array.make *)

(* Array.make.nat *)
(* [\forall {A : \Universe} (k : Nat), A -> List.Fixed.Plus k A] *)
Fixpoint nat {A : \Universe} (k : Nat) (a : A) : List.Fixed.Plus k A :=
  match k return List.Fixed.Plus k A with
  | Nat.One          => (a \product Unit.introduction)
  | Nat.Successor k' => (a \product (nat k' a))
  end.

End make. (* Array.make *)

(* [n] copies of [a]. *)
(* Array.make *)
(* [\forall (n : Nat0) {A : \Universe}, A -> Array n A] *)
Definition make
  : \forall (n : Nat0) {A : \Universe}, A -> Array n A
  := \fun (n : Nat0) {A : \Universe} (a : A) .
      match n return Array n A with
      | Nat0.Zero       => Unit.introduction
      | Nat0.Positive k => make.nat k a
      end.

Module set. (* Array.set *)

(* The place [i] is counted down by one at each element passed. *)
(* Array.set.plus *)
(* [\forall {A : \Universe} {k : Nat}, List.Fixed.Plus k A -> Nat0.Fast -> A -> List.Fixed.Plus k A] *)
Fixpoint plus {A : \Universe} {k : Nat}
  : List.Fixed.Plus k A -> Nat0.Fast -> A -> List.Fixed.Plus k A :=
  match k return List.Fixed.Plus k A -> Nat0.Fast -> A -> List.Fixed.Plus k A with
  | Nat.One          =>
      \fun (x : Product A Unit) (i : Nat0.Fast) (b : A) .
        match x with
        | a \product u =>
            match i with
            | Nat0.Fast.Zero       => (b \product u)
            | Nat0.Fast.Positive _ => (a \product u)
            end
        end
  | Nat.Successor k' =>
      \fun (x : Product A (List.Fixed.Plus k' A)) (i : Nat0.Fast) (b : A) .
        match x with
        | a \product x' =>
            match i with
            | Nat0.Fast.Zero       => (b \product x')
            | Nat0.Fast.Positive _ =>
                (a \product (plus (k := k') x' (Nat0.Fast.sub.saturating i 1%nat0_fast) b))
            end
        end
  end.

End set. (* Array.set *)

(* [x] with the element at place [i] made [b]; past the end, [x] itself. *)
(* Array.set *)
(* [\forall {n : Nat0} {A : \Universe}, Array n A -> Nat0.Fast -> A -> Array n A] *)
Definition set
  : \forall {n : Nat0} {A : \Universe}, Array n A -> Nat0.Fast -> A -> Array n A
  := \fun {n : Nat0} {A : \Universe} .
      match n return Array n A -> Nat0.Fast -> A -> Array n A with
      | Nat0.Zero       => \fun (x : Unit) (_ : Nat0.Fast) (_ : A) . x
      | Nat0.Positive k => set.plus (k := k)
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
      List.Fixed.Plus.convert.into.list (make.nat k a) = List.replicate.nat k a.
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
        = List.Fixed.Plus.convert.into.list (make.nat &k &a).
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

Module plus. (* Array.Law.setting.plus *)

(* Array.Law.setting.plus.retrieval *)
Lemma retrieval
  : \forall {A : \Universe} (k : Nat) (x : List.Fixed.Plus k A) (i : Nat0.Fast) (b : A),
      List.nth (List.Fixed.Plus.convert.into.list (set.plus x i b)) i
      = (\fun (_ : A) . b) \map (List.nth (List.Fixed.Plus.convert.into.list x) i).
Proof.
  intros A k.
  match k with | | k' by IH end per Nat.induction.
  - intros x i b.
    match &x with | a u end.
    match &i with | | p end; quod idem est.
  - intros x i b.
    match &x with | a x' end.
    match &i with | | p end.
    + quod idem est.
    + simpl.
      ipso (&IH &x' (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast) &b).
Qed.

(* A positive place is one more than what is left of it after one step, so
 * two distinct places stay distinct after the step.
 *)
(* Array.Law.setting.plus.independence *)
Lemma independence
  : \forall {A : \Universe} (k : Nat) (x : List.Fixed.Plus k A) (i : Nat0.Fast) (j : Nat0.Fast)
      (b : A),
      \neg (i = j) ->
      List.nth (List.Fixed.Plus.convert.into.list (set.plus x i b)) j
      = List.nth (List.Fixed.Plus.convert.into.list x) j.
Proof.
  intros A k.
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
  match k with | | k' by IH end per Nat.induction.
  - intros x i j b ne.
    match &x with | a u end.
    match &i with | | p end; match &j with | | q end.
    + ex (&ne (Identity.reflexivity _)) quodlibet.
    + quod idem est.
    + quod idem est.
    + quod idem est.
  - intros x i j b ne.
    match &x with | a x' end.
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
        (&IH &x' (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast)
          (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &q) 1%nat0_fast) &b &d).
Qed.

End plus. (* Array.Law.setting.plus *)

(* Array.Law.setting.retrieval *)
Theorem retrieval
  : \forall {n : Nat0} {A : \Universe} (x : Array n A) (i : Nat0.Fast) (b : A),
      get (set x i b) i = (\fun (_ : A) . b) \map (get x i).
Proof.
  intros n A x i b.
  match &n with | | k end.
  - quod idem est.
  - unfold get, set, List.Fixed.convert.into.list in |- *.
    ipso (setting.plus.retrieval &k &x &i &b).
Qed.

(* Array.Law.setting.independence *)
Theorem independence
  : \forall {n : Nat0} {A : \Universe} (x : Array n A) (i : Nat0.Fast) (j : Nat0.Fast) (b : A),
      \neg (i = j) -> get (set x i b) j = get x j.
Proof.
  intros n A x i j b ne.
  match &n with | | k end.
  - quod idem est.
  - unfold get, set, List.Fixed.convert.into.list in |- *.
    ipso (setting.plus.independence &k &x &i &j &b &ne).
Qed.

End setting. (* Array.Law.setting *)

End Law. (* Array.Law *)

End Array. (* Array *)

#[export]
Abbreviation Array := Array.T.
