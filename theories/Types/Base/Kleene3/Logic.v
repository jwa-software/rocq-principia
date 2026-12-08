(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Kleene3.
From Principia Require Import Types.Collection.List.

Module Kleene3. (* Kleene3 *)

Local Open Scope principia_kleene3_scope.
Local Open Scope principia_list_scope.

(* A logic on these values: its connectives, the conjunction and the
 * disjunction of a list, and the laws every such logic has. They are stated by
 * name, since each logic writes them in a scope of its own.
 *)
Module Type Logic. (* Kleene3.Logic *)

(* Kleene3.Logic.and *)
Parameter and : Kleene3 -> Kleene3 -> Kleene3.
(* Kleene3.Logic.or *)
Parameter or : Kleene3 -> Kleene3 -> Kleene3.
(* Kleene3.Logic.implies *)
Parameter implies : Kleene3 -> Kleene3 -> Kleene3.
(* Kleene3.Logic.all *)
Parameter all : List Kleene3 -> Kleene3.
(* Kleene3.Logic.any *)
Parameter any : List Kleene3 -> Kleene3.

Module Law. (* Kleene3.Logic.Law *)

Module negation. (* Kleene3.Logic.Law.negation *)

Module De. (* Kleene3.Logic.Law.negation.De *)

Module Morgan. (* Kleene3.Logic.Law.negation.De.Morgan *)

(* Kleene3.Logic.Law.negation.De.Morgan.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (and v1 v2) = or (! v1) (! v2).
(* Kleene3.Logic.Law.negation.De.Morgan.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (or v1 v2) = and (! v1) (! v2).

End Morgan. (* Kleene3.Logic.Law.negation.De.Morgan *)

End De. (* Kleene3.Logic.Law.negation.De *)

(* Kleene3.Logic.Law.negation.normality *)
Parameter normality : forall (v1 : Kleene3) (v2 : Kleene3), and v1 (! v1) <= or v2 (! v2).

End negation. (* Kleene3.Logic.Law.negation *)

Module conjunction. (* Kleene3.Logic.Law.conjunction *)

(* Kleene3.Logic.Law.conjunction.associativity *)
Parameter associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and (and v1 v2) v3 = and v1 (and v2 v3).
(* Kleene3.Logic.Law.conjunction.commutativity *)
Parameter commutativity : forall (v1 : Kleene3) (v2 : Kleene3), and v1 v2 = and v2 v1.
(* Kleene3.Logic.Law.conjunction.identity *)
Parameter identity
  : forall (v : Kleene3), (and Kleene3.true v = v) /\ (and v Kleene3.true = v).
(* Kleene3.Logic.Law.conjunction.idempotence *)
Parameter idempotence : forall (v : Kleene3), and v v = v.

Module left. (* Kleene3.Logic.Law.conjunction.left *)

Module distributivity. (* Kleene3.Logic.Law.conjunction.left.distributivity *)

Module over. (* Kleene3.Logic.Law.conjunction.left.distributivity.over *)

(* Kleene3.Logic.Law.conjunction.left.distributivity.over.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and v1 (or v2 v3) = or (and v1 v2) (and v1 v3).

End over. (* Kleene3.Logic.Law.conjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.conjunction.left.distributivity *)

End left. (* Kleene3.Logic.Law.conjunction.left *)

Module right. (* Kleene3.Logic.Law.conjunction.right *)

Module distributivity. (* Kleene3.Logic.Law.conjunction.right.distributivity *)

Module over. (* Kleene3.Logic.Law.conjunction.right.distributivity.over *)

(* Kleene3.Logic.Law.conjunction.right.distributivity.over.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and (or v2 v3) v1 = or (and v2 v1) (and v3 v1).

End over. (* Kleene3.Logic.Law.conjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.conjunction.right.distributivity *)

End right. (* Kleene3.Logic.Law.conjunction.right *)

Module distributivity. (* Kleene3.Logic.Law.conjunction.distributivity *)

Module over. (* Kleene3.Logic.Law.conjunction.distributivity.over *)

(* Kleene3.Logic.Law.conjunction.distributivity.over.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (and v1 (or v2 v3) = or (and v1 v2) (and v1 v3))
    /\ (and (or v2 v3) v1 = or (and v2 v1) (and v3 v1)).

End over. (* Kleene3.Logic.Law.conjunction.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.conjunction.distributivity *)

Module truth. (* Kleene3.Logic.Law.conjunction.truth *)

(* Kleene3.Logic.Law.conjunction.truth.specification *)
Parameter specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      and v1 v2 = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true.

End truth. (* Kleene3.Logic.Law.conjunction.truth *)

End conjunction. (* Kleene3.Logic.Law.conjunction *)

Module disjunction. (* Kleene3.Logic.Law.disjunction *)

(* Kleene3.Logic.Law.disjunction.associativity *)
Parameter associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3), or (or v1 v2) v3 = or v1 (or v2 v3).
(* Kleene3.Logic.Law.disjunction.commutativity *)
Parameter commutativity : forall (v1 : Kleene3) (v2 : Kleene3), or v1 v2 = or v2 v1.
(* Kleene3.Logic.Law.disjunction.identity *)
Parameter identity
  : forall (v : Kleene3), (or Kleene3.false v = v) /\ (or v Kleene3.false = v).
(* Kleene3.Logic.Law.disjunction.idempotence *)
Parameter idempotence : forall (v : Kleene3), or v v = v.

Module left. (* Kleene3.Logic.Law.disjunction.left *)

Module distributivity. (* Kleene3.Logic.Law.disjunction.left.distributivity *)

Module over. (* Kleene3.Logic.Law.disjunction.left.distributivity.over *)

(* Kleene3.Logic.Law.disjunction.left.distributivity.over.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      or v1 (and v2 v3) = and (or v1 v2) (or v1 v3).

End over. (* Kleene3.Logic.Law.disjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.disjunction.left.distributivity *)

End left. (* Kleene3.Logic.Law.disjunction.left *)

Module right. (* Kleene3.Logic.Law.disjunction.right *)

Module distributivity. (* Kleene3.Logic.Law.disjunction.right.distributivity *)

Module over. (* Kleene3.Logic.Law.disjunction.right.distributivity.over *)

(* Kleene3.Logic.Law.disjunction.right.distributivity.over.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      or (and v2 v3) v1 = and (or v2 v1) (or v3 v1).

End over. (* Kleene3.Logic.Law.disjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.disjunction.right.distributivity *)

End right. (* Kleene3.Logic.Law.disjunction.right *)

Module distributivity. (* Kleene3.Logic.Law.disjunction.distributivity *)

Module over. (* Kleene3.Logic.Law.disjunction.distributivity.over *)

(* Kleene3.Logic.Law.disjunction.distributivity.over.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (or v1 (and v2 v3) = and (or v1 v2) (or v1 v3))
    /\ (or (and v2 v3) v1 = and (or v2 v1) (or v3 v1)).

End over. (* Kleene3.Logic.Law.disjunction.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.disjunction.distributivity *)

Module falsity. (* Kleene3.Logic.Law.disjunction.falsity *)

(* Kleene3.Logic.Law.disjunction.falsity.specification *)
Parameter specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      or v1 v2 = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false.

End falsity. (* Kleene3.Logic.Law.disjunction.falsity *)

End disjunction. (* Kleene3.Logic.Law.disjunction *)

Module implication. (* Kleene3.Logic.Law.implication *)

(* Kleene3.Logic.Law.implication.contraposition *)
Parameter contraposition
  : forall (v1 : Kleene3) (v2 : Kleene3), implies v1 v2 = implies (! v2) (! v1).

End implication. (* Kleene3.Logic.Law.implication *)

Module conversion. (* Kleene3.Logic.Law.conversion *)

(* Kleene3.Logic.Law.conversion.conjunction *)
Parameter conjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.and b1 b2)
      = and (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
(* Kleene3.Logic.Law.conversion.disjunction *)
Parameter disjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or b1 b2)
      = or (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
(* Kleene3.Logic.Law.conversion.implication *)
Parameter implication
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or (Bool.negate b1) b2)
      = implies (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).

End conversion. (* Kleene3.Logic.Law.conversion *)

Module testing. (* Kleene3.Logic.Law.testing *)

Module truth. (* Kleene3.Logic.Law.testing.truth *)

(* Kleene3.Logic.Law.testing.truth.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (and v1 v2) = Bool.and (Kleene3.test.true v1) (Kleene3.test.true v2).

End truth. (* Kleene3.Logic.Law.testing.truth *)

Module falsity. (* Kleene3.Logic.Law.testing.falsity *)

(* Kleene3.Logic.Law.testing.falsity.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (or v1 v2)
      = Bool.or (Kleene3.test.not.false v1) (Kleene3.test.not.false v2).

End falsity. (* Kleene3.Logic.Law.testing.falsity *)

End testing. (* Kleene3.Logic.Law.testing *)

Module information. (* Kleene3.Logic.Law.information *)

Module monotonicity. (* Kleene3.Logic.Law.information.monotonicity *)

(* Kleene3.Logic.Law.information.monotonicity.conjunction *)
Parameter conjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> and v1 v2 [= and v1' v2'.
(* Kleene3.Logic.Law.information.monotonicity.disjunction *)
Parameter disjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> or v1 v2 [= or v1' v2'.
(* Kleene3.Logic.Law.information.monotonicity.implication *)
Parameter implication
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> implies v1 v2 [= implies v1' v2'.

End monotonicity. (* Kleene3.Logic.Law.information.monotonicity *)

End information. (* Kleene3.Logic.Law.information *)

Module all. (* Kleene3.Logic.Law.all *)

Module truth. (* Kleene3.Logic.Law.all.truth *)

(* Kleene3.Logic.Law.all.truth.specification *)
Parameter specification
  : forall (l : List Kleene3),
      all l = Kleene3.true <-> List.All (fun (v : Kleene3) . v = Kleene3.true) l.

End truth. (* Kleene3.Logic.Law.all.truth *)

Module distributivity. (* Kleene3.Logic.Law.all.distributivity *)

Module over. (* Kleene3.Logic.Law.all.distributivity.over *)

(* Kleene3.Logic.Law.all.distributivity.over.concatenation *)
Parameter concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3), all (l1 ++ l2) = and (all l1) (all l2).

End over. (* Kleene3.Logic.Law.all.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.all.distributivity *)

Module De. (* Kleene3.Logic.Law.all.De *)

(* Kleene3.Logic.Law.all.De.Morgan *)
Parameter Morgan
  : forall (l : List Kleene3), ! (all l) = any (List.map Kleene3.negate l).

End De. (* Kleene3.Logic.Law.all.De *)

(* Kleene3.Logic.Law.all.conversion *)
Parameter conversion
  : forall (l : List Bool),
      Kleene3.convert.from.bool (List.summation Bool.and Bool.true (fun (b : Bool) . b) l)
      = all (List.map Kleene3.convert.from.bool l).

Module information. (* Kleene3.Logic.Law.all.information *)

(* Kleene3.Logic.Law.all.information.monotonicity *)
Parameter monotonicity
  : forall {X : Type} (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.All (fun (x : X) . f x [= g x) l -> all (List.map f l) [= all (List.map g l).

End information. (* Kleene3.Logic.Law.all.information *)

End all. (* Kleene3.Logic.Law.all *)

Module any. (* Kleene3.Logic.Law.any *)

Module falsity. (* Kleene3.Logic.Law.any.falsity *)

(* Kleene3.Logic.Law.any.falsity.specification *)
Parameter specification
  : forall (l : List Kleene3),
      any l = Kleene3.false <-> List.All (fun (v : Kleene3) . v = Kleene3.false) l.

End falsity. (* Kleene3.Logic.Law.any.falsity *)

Module distributivity. (* Kleene3.Logic.Law.any.distributivity *)

Module over. (* Kleene3.Logic.Law.any.distributivity.over *)

(* Kleene3.Logic.Law.any.distributivity.over.concatenation *)
Parameter concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3), any (l1 ++ l2) = or (any l1) (any l2).

End over. (* Kleene3.Logic.Law.any.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.any.distributivity *)

Module De. (* Kleene3.Logic.Law.any.De *)

(* Kleene3.Logic.Law.any.De.Morgan *)
Parameter Morgan
  : forall (l : List Kleene3), ! (any l) = all (List.map Kleene3.negate l).

End De. (* Kleene3.Logic.Law.any.De *)

(* Kleene3.Logic.Law.any.conversion *)
Parameter conversion
  : forall (l : List Bool),
      Kleene3.convert.from.bool (List.summation Bool.or Bool.false (fun (b : Bool) . b) l)
      = any (List.map Kleene3.convert.from.bool l).

Module information. (* Kleene3.Logic.Law.any.information *)

(* Kleene3.Logic.Law.any.information.monotonicity *)
Parameter monotonicity
  : forall {X : Type} (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.All (fun (x : X) . f x [= g x) l -> any (List.map f l) [= any (List.map g l).

End information. (* Kleene3.Logic.Law.any.information *)

End any. (* Kleene3.Logic.Law.any *)

End Law. (* Kleene3.Logic.Law *)

End Logic. (* Kleene3.Logic *)

End Kleene3. (* Kleene3 *)
