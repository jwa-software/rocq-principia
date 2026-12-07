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

Module negation. (* Kleene3.Logic.negation *)

Module De. (* Kleene3.Logic.negation.De *)

Module Morgan. (* Kleene3.Logic.negation.De.Morgan *)

(* Kleene3.Logic.negation.De.Morgan.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (and v1 v2) = or (! v1) (! v2).
(* Kleene3.Logic.negation.De.Morgan.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3), ! (or v1 v2) = and (! v1) (! v2).

End Morgan. (* Kleene3.Logic.negation.De.Morgan *)

End De. (* Kleene3.Logic.negation.De *)

(* Kleene3.Logic.negation.Kleene *)
Parameter Kleene : forall (v1 : Kleene3) (v2 : Kleene3), and v1 (! v1) <= or v2 (! v2).

End negation. (* Kleene3.Logic.negation *)

Module conjunction. (* Kleene3.Logic.conjunction *)

(* Kleene3.Logic.conjunction.associativity *)
Parameter associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and (and v1 v2) v3 = and v1 (and v2 v3).
(* Kleene3.Logic.conjunction.commutativity *)
Parameter commutativity : forall (v1 : Kleene3) (v2 : Kleene3), and v1 v2 = and v2 v1.
(* Kleene3.Logic.conjunction.identity *)
Parameter identity
  : forall (v : Kleene3), (and Kleene3.true v = v) /\ (and v Kleene3.true = v).
(* Kleene3.Logic.conjunction.idempotence *)
Parameter idempotence : forall (v : Kleene3), and v v = v.

Module left. (* Kleene3.Logic.conjunction.left *)

Module distributivity. (* Kleene3.Logic.conjunction.left.distributivity *)

Module over. (* Kleene3.Logic.conjunction.left.distributivity.over *)

(* Kleene3.Logic.conjunction.left.distributivity.over.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and v1 (or v2 v3) = or (and v1 v2) (and v1 v3).

End over. (* Kleene3.Logic.conjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Logic.conjunction.left.distributivity *)

End left. (* Kleene3.Logic.conjunction.left *)

Module right. (* Kleene3.Logic.conjunction.right *)

Module distributivity. (* Kleene3.Logic.conjunction.right.distributivity *)

Module over. (* Kleene3.Logic.conjunction.right.distributivity.over *)

(* Kleene3.Logic.conjunction.right.distributivity.over.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and (or v2 v3) v1 = or (and v2 v1) (and v3 v1).

End over. (* Kleene3.Logic.conjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Logic.conjunction.right.distributivity *)

End right. (* Kleene3.Logic.conjunction.right *)

Module distributivity. (* Kleene3.Logic.conjunction.distributivity *)

Module over. (* Kleene3.Logic.conjunction.distributivity.over *)

(* Kleene3.Logic.conjunction.distributivity.over.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (and v1 (or v2 v3) = or (and v1 v2) (and v1 v3))
    /\ (and (or v2 v3) v1 = or (and v2 v1) (and v3 v1)).

End over. (* Kleene3.Logic.conjunction.distributivity.over *)

End distributivity. (* Kleene3.Logic.conjunction.distributivity *)

Module truth. (* Kleene3.Logic.conjunction.truth *)

(* Kleene3.Logic.conjunction.truth.specification *)
Parameter specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      and v1 v2 = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true.

End truth. (* Kleene3.Logic.conjunction.truth *)

End conjunction. (* Kleene3.Logic.conjunction *)

Module disjunction. (* Kleene3.Logic.disjunction *)

(* Kleene3.Logic.disjunction.associativity *)
Parameter associativity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3), or (or v1 v2) v3 = or v1 (or v2 v3).
(* Kleene3.Logic.disjunction.commutativity *)
Parameter commutativity : forall (v1 : Kleene3) (v2 : Kleene3), or v1 v2 = or v2 v1.
(* Kleene3.Logic.disjunction.identity *)
Parameter identity
  : forall (v : Kleene3), (or Kleene3.false v = v) /\ (or v Kleene3.false = v).
(* Kleene3.Logic.disjunction.idempotence *)
Parameter idempotence : forall (v : Kleene3), or v v = v.

Module left. (* Kleene3.Logic.disjunction.left *)

Module distributivity. (* Kleene3.Logic.disjunction.left.distributivity *)

Module over. (* Kleene3.Logic.disjunction.left.distributivity.over *)

(* Kleene3.Logic.disjunction.left.distributivity.over.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      or v1 (and v2 v3) = and (or v1 v2) (or v1 v3).

End over. (* Kleene3.Logic.disjunction.left.distributivity.over *)

End distributivity. (* Kleene3.Logic.disjunction.left.distributivity *)

End left. (* Kleene3.Logic.disjunction.left *)

Module right. (* Kleene3.Logic.disjunction.right *)

Module distributivity. (* Kleene3.Logic.disjunction.right.distributivity *)

Module over. (* Kleene3.Logic.disjunction.right.distributivity.over *)

(* Kleene3.Logic.disjunction.right.distributivity.over.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      or (and v2 v3) v1 = and (or v2 v1) (or v3 v1).

End over. (* Kleene3.Logic.disjunction.right.distributivity.over *)

End distributivity. (* Kleene3.Logic.disjunction.right.distributivity *)

End right. (* Kleene3.Logic.disjunction.right *)

Module distributivity. (* Kleene3.Logic.disjunction.distributivity *)

Module over. (* Kleene3.Logic.disjunction.distributivity.over *)

(* Kleene3.Logic.disjunction.distributivity.over.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (or v1 (and v2 v3) = and (or v1 v2) (or v1 v3))
    /\ (or (and v2 v3) v1 = and (or v2 v1) (or v3 v1)).

End over. (* Kleene3.Logic.disjunction.distributivity.over *)

End distributivity. (* Kleene3.Logic.disjunction.distributivity *)

Module falsity. (* Kleene3.Logic.disjunction.falsity *)

(* Kleene3.Logic.disjunction.falsity.specification *)
Parameter specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      or v1 v2 = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false.

End falsity. (* Kleene3.Logic.disjunction.falsity *)

End disjunction. (* Kleene3.Logic.disjunction *)

Module implication. (* Kleene3.Logic.implication *)

(* Kleene3.Logic.implication.contraposition *)
Parameter contraposition
  : forall (v1 : Kleene3) (v2 : Kleene3), implies v1 v2 = implies (! v2) (! v1).

End implication. (* Kleene3.Logic.implication *)

Module conversion. (* Kleene3.Logic.conversion *)

(* Kleene3.Logic.conversion.conjunction *)
Parameter conjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.and b1 b2)
      = and (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
(* Kleene3.Logic.conversion.disjunction *)
Parameter disjunction
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or b1 b2)
      = or (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
(* Kleene3.Logic.conversion.implication *)
Parameter implication
  : forall (b1 : Bool) (b2 : Bool),
      Kleene3.convert.from.bool (Bool.or (Bool.negate b1) b2)
      = implies (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).

End conversion. (* Kleene3.Logic.conversion *)

Module testing. (* Kleene3.Logic.testing *)

Module truth. (* Kleene3.Logic.testing.truth *)

(* Kleene3.Logic.testing.truth.conjunction *)
Parameter conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (and v1 v2) = Bool.and (Kleene3.test.true v1) (Kleene3.test.true v2).

End truth. (* Kleene3.Logic.testing.truth *)

Module falsity. (* Kleene3.Logic.testing.falsity *)

(* Kleene3.Logic.testing.falsity.disjunction *)
Parameter disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (or v1 v2)
      = Bool.or (Kleene3.test.not.false v1) (Kleene3.test.not.false v2).

End falsity. (* Kleene3.Logic.testing.falsity *)

End testing. (* Kleene3.Logic.testing *)

Module information. (* Kleene3.Logic.information *)

Module monotonicity. (* Kleene3.Logic.information.monotonicity *)

(* Kleene3.Logic.information.monotonicity.conjunction *)
Parameter conjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> and v1 v2 [= and v1' v2'.
(* Kleene3.Logic.information.monotonicity.disjunction *)
Parameter disjunction
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> or v1 v2 [= or v1' v2'.
(* Kleene3.Logic.information.monotonicity.implication *)
Parameter implication
  : forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> implies v1 v2 [= implies v1' v2'.

End monotonicity. (* Kleene3.Logic.information.monotonicity *)

End information. (* Kleene3.Logic.information *)

Module all. (* Kleene3.Logic.all *)

Module truth. (* Kleene3.Logic.all.truth *)

(* Kleene3.Logic.all.truth.specification *)
Parameter specification
  : forall (l : List Kleene3),
      all l = Kleene3.true <-> List.All (fun (v : Kleene3) . v = Kleene3.true) l.

End truth. (* Kleene3.Logic.all.truth *)

Module distributivity. (* Kleene3.Logic.all.distributivity *)

Module over. (* Kleene3.Logic.all.distributivity.over *)

(* Kleene3.Logic.all.distributivity.over.concatenation *)
Parameter concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3), all (l1 ++ l2) = and (all l1) (all l2).

End over. (* Kleene3.Logic.all.distributivity.over *)

End distributivity. (* Kleene3.Logic.all.distributivity *)

Module De. (* Kleene3.Logic.all.De *)

(* Kleene3.Logic.all.De.Morgan *)
Parameter Morgan
  : forall (l : List Kleene3), ! (all l) = any (List.map Kleene3.negate l).

End De. (* Kleene3.Logic.all.De *)

(* Kleene3.Logic.all.conversion *)
Parameter conversion
  : forall (l : List Bool),
      Kleene3.convert.from.bool (List.summation Bool.and Bool.true (fun (b : Bool) . b) l)
      = all (List.map Kleene3.convert.from.bool l).

Module information. (* Kleene3.Logic.all.information *)

(* Kleene3.Logic.all.information.monotonicity *)
Parameter monotonicity
  : forall {X : Type} (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.All (fun (x : X) . f x [= g x) l -> all (List.map f l) [= all (List.map g l).

End information. (* Kleene3.Logic.all.information *)

End all. (* Kleene3.Logic.all *)

Module any. (* Kleene3.Logic.any *)

Module falsity. (* Kleene3.Logic.any.falsity *)

(* Kleene3.Logic.any.falsity.specification *)
Parameter specification
  : forall (l : List Kleene3),
      any l = Kleene3.false <-> List.All (fun (v : Kleene3) . v = Kleene3.false) l.

End falsity. (* Kleene3.Logic.any.falsity *)

Module distributivity. (* Kleene3.Logic.any.distributivity *)

Module over. (* Kleene3.Logic.any.distributivity.over *)

(* Kleene3.Logic.any.distributivity.over.concatenation *)
Parameter concatenation
  : forall (l1 : List Kleene3) (l2 : List Kleene3), any (l1 ++ l2) = or (any l1) (any l2).

End over. (* Kleene3.Logic.any.distributivity.over *)

End distributivity. (* Kleene3.Logic.any.distributivity *)

Module De. (* Kleene3.Logic.any.De *)

(* Kleene3.Logic.any.De.Morgan *)
Parameter Morgan
  : forall (l : List Kleene3), ! (any l) = all (List.map Kleene3.negate l).

End De. (* Kleene3.Logic.any.De *)

(* Kleene3.Logic.any.conversion *)
Parameter conversion
  : forall (l : List Bool),
      Kleene3.convert.from.bool (List.summation Bool.or Bool.false (fun (b : Bool) . b) l)
      = any (List.map Kleene3.convert.from.bool l).

Module information. (* Kleene3.Logic.any.information *)

(* Kleene3.Logic.any.information.monotonicity *)
Parameter monotonicity
  : forall {X : Type} (f : X -> Kleene3) (g : X -> Kleene3) (l : List X),
      List.All (fun (x : X) . f x [= g x) l -> any (List.map f l) [= any (List.map g l).

End information. (* Kleene3.Logic.any.information *)

End any. (* Kleene3.Logic.any *)

End Logic. (* Kleene3.Logic *)

End Kleene3. (* Kleene3 *)
