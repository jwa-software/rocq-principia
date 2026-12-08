(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Empty. (* Empty *)

(* The type with no element, the unit of [Coproduct]: [Empty] is to types
 * what [Falsum] is to propositions.
 *)
(* Empty.T *)
Inductive T : Type := .

Abbreviation Empty := T.

(* The eliminator that [match ... per] takes, written out: with no
 * constructor the [match] has no branch.
 *)
(* Empty.induction *)
(* [forall (P : Empty -> Prop) (e : Empty), P e] *)
Definition induction
  : forall (P : Empty -> Prop) (e : Empty), P e
  := fun (P : Empty -> Prop) (e : Empty) .
      match e with | end.

(* From nothing, anything: [Falsum.Law.elimination] for [Type]. *)
(* Empty.elimination *)
(* [forall (A : Type), Empty -> A] *)
Definition elimination := fun (A : Type) (e : Empty) .
  match e return A with | end.

(* There is no element to compare, so no answer is ever given. *)
(* Empty.equal_to *)
(* [Empty -> Empty -> Bool] *)
Definition equal_to := fun (e1 : Empty) (e2 : Empty) . elimination Bool e1.

Module Law. (* Empty.Law *)

Module equality. (* Empty.Law.equality *)

(* Empty.Law.equality.reflection *)
Theorem reflection
  : forall (e1 : Empty) (e2 : Empty), equal_to e1 e2 = true <-> e1 = e2.
Proof.
  intros e1 e2.
  ex &e1 quodlibet.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Empty.Law.equality.reflection) :: known ().

End equality. (* Empty.Law.equality *)

End Law. (* Empty.Law *)

Instance Empty_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := Empty.Law.equality.reflection |}.

End Empty. (* Empty *)

Abbreviation Empty := Empty.T.

Existing Instance Empty.Empty_comparable.
