(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Unit.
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
Abbreviation make := List.Fixed.replicate.

#[export]
Abbreviation get := List.Fixed.get.

#[export]
Abbreviation equal_to := List.Fixed.equal_to.
Module convert := List.Fixed.convert. (* Array.convert *)

(* [x] with the element at place [i] made [b]; past the end, [x] itself. The
 * place [i] is counted down by one at each element passed.
 *)
(* Array.set *)
(* [\forall {n : \Nat0} {A : \Universe}, \Nat0.Fast -> A -> Array n A -> Array n A] *)
Definition set := \fun {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (b : A) (x : Array n A) .
  (fix go {m : \Nat0} (i : \Nat0.Fast) (x : Array m A) (k : Array m A -> Array n A) {struct x}
    : Array n A :=
    match x with
    | List.Fixed.Nil e       => k (List.Fixed.Nil e)
    | List.Fixed.Cons c a x' =>
        match i with
        | Nat0.Fast.Zero       => k (List.Fixed.Cons c b x')
        | Nat0.Fast.Positive _ =>
            go (Nat0.Fast.sub.saturating i 1%nat0_fast) x'
              (\fun (y : Array (Nat0.decrement.saturating m) A) . k (List.Fixed.Cons c a y))
        end
    end)
    n i x (\fun (y : Array n A) . y).

#[global]
Arguments set : simpl never.

Module Law. (* Array.Law *)

Module conversion := List.Fixed.Law.conversion. (* Array.Law.conversion *)

Module mapping := List.Fixed.Law.mapping. (* Array.Law.mapping *)

Module equality := List.Fixed.Law.equality. (* Array.Law.equality *)

Module making := List.Fixed.Law.replication. (* Array.Law.making *)

Module setting. (* Array.Law.setting *)

(* The loop of [set] hands the array it gives to its continuation. *)
#[local]
Lemma loop
  : \forall {m : \Nat0} {A : \Universe} (b : A) (x : Array m A) (i : \Nat0.Fast) (n : \Nat0)
      (k : Array m A -> Array n A),
      (fix go {m : \Nat0} (i : \Nat0.Fast) (x : Array m A) (k : Array m A -> Array n A) {struct x}
        : Array n A :=
        match x with
        | List.Fixed.Nil e       => k (List.Fixed.Nil e)
        | List.Fixed.Cons c a x' =>
            match i with
            | Nat0.Fast.Zero       => k (List.Fixed.Cons c b x')
            | Nat0.Fast.Positive _ =>
                go (Nat0.Fast.sub.saturating i 1%nat0_fast) x'
                  (\fun (y : Array (Nat0.decrement.saturating m) A) . k (List.Fixed.Cons c a y))
            end
        end)
        m i x k
      = k (set i b x).
Proof.
  intros m A b x.
  match &x with | m' E e | m' E c a (x' by IH) end per List.Fixed.induction;
    intros i n k; try? [quod idem est].
  match &i with | | p end; try? [quod idem est].
  ipso (trans (&IH _ _ _ _), (symm (congru &k, (&IH _ _ _ _)))).
Qed.

Module case. (* Array.Law.setting.case *)

Module base. (* Array.Law.setting.case.base *)

(* Array.Law.setting.case.base.nil *)
Theorem nil
  : \forall {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (b : A) (e : List.Fixed.Ended n),
      set i b (List.Fixed.Nil e) = List.Fixed.Nil e.
Proof.
  intros n A i b e.
  quod idem est.
Qed.

(* Array.Law.setting.case.base.zero *)
Theorem zero
  : \forall {n : \Nat0} {A : \Universe} (b : A) (c : List.Fixed.Continued n) (a : A)
      (x : Array (Nat0.decrement.saturating n) A),
      set Nat0.Fast.Zero b (List.Fixed.Cons c a x) = List.Fixed.Cons c b x.
Proof.
  intros n A b c a x.
  quod idem est.
Qed.

End base. (* Array.Law.setting.case.base *)

(* Array.Law.setting.case.recurrence *)
Theorem recurrence
  : \forall {n : \Nat0} {A : \Universe} (p : \Nat.Fast) (b : A) (c : List.Fixed.Continued n) (a : A)
      (x : Array (Nat0.decrement.saturating n) A),
      set (Nat0.Fast.Positive p) b (List.Fixed.Cons c a x)
      = List.Fixed.Cons c a (set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive p) 1%nat0_fast) b x).
Proof.
  intros n A p b c a x.
  ipso (setting.loop &b &x _ _ _).
Qed.

End case. (* Array.Law.setting.case *)

(* Array.Law.setting.retrieval *)
Theorem retrieval
  : \forall {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (b : A) (x : Array n A),
      get i (set i b x) = (\fun (_ : A) . b) \map (get i x).
Proof.
  intros n A i b x.
  extro &b.
  extro &i.
  apply \delta-reduction get to |- *.
  apply \beta-reduction to |- *.
  match &x with | m B e | m B c a (x' by IH) end per List.Fixed.induction.
  - intros i b.
    quod idem est.
  - intros i b.
    match &i with | | p end.
    + leibniz
        -> (setting.case.base.zero &b &c &a &x'),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &b &x'),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &a &x')
        in |- *.
      quod idem est.
    + leibniz
        -> (setting.case.recurrence &p &b &c &a &x'),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &a (set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast) &b &x')),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &a &x')
        in |- *.
      simpl.
      ipso (&IH (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast) &b).
Qed.

(* A positive place is one more than what is left of it after one step, so
 * two distinct places stay distinct after the step.
 *)
(* Array.Law.setting.independence *)
Theorem independence
  : \forall {n : \Nat0} {A : \Universe} (i : \Nat0.Fast) (j : \Nat0.Fast) (b : A) (x : Array n A),
      \neg (i = j) -> get j (set i b x) = get j x.
Proof.
  intros n A i j b x.
  extro &b.
  extro &j.
  extro &i.
  apply \delta-reduction get to |- *.
  apply \beta-reduction to |- *.
  lemma step
    : \forall (q : \Nat.Fast),
        Nat0.Fast.Positive q
        = \increment (Nat0.Fast.sub.saturating (Nat0.Fast.Positive q) 1%nat0_fast).
  {
    intros q.
    mutatis mutandis (\Nat0.Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    match (Nat.Fast.convert.into.nat &q) with | | r end; quod idem est.
  }
  match &x with | m B e | m B c a (x' by IH) end per List.Fixed.induction.
  - intros i j b ne.
    quod idem est.
  - intros i j b ne.
    match &i with | | p end; match &j with | | q end.
    + ex (&ne (Identity.reflexivity _)) quodlibet.
    + leibniz
        -> (setting.case.base.zero &b &c &a &x'),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &b &x'),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &a &x')
        in |- *.
      quod idem est.
    + leibniz
        -> (setting.case.recurrence &p &b &c &a &x'),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &a (set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast) &b &x')),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &a &x')
        in |- *.
      quod idem est.
    + leibniz
        -> (setting.case.recurrence &p &b &c &a &x'),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &a (set (Nat0.Fast.sub.saturating (Nat0.Fast.Positive &p) 1%nat0_fast) &b &x')),
        -> (List.Fixed.Law.conversion.list.into.case.recurrence &c &a &x')
        in |- *.
      simpl.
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
