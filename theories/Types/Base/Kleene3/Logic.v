(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Kleene3.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.

Module Kleene3. (* Kleene3 *)

#[local]
Open Scope principia_kleene3_scope.
#[local]
Open Scope principia_list_scope.

(* A logic on these values: its connectives, the [and] and the
 * [or] of a list, and the laws every such logic has. They are stated by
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
Parameter all : \List[Kleene3] -> Kleene3.
(* Kleene3.Logic.any *)
Parameter any : \List[Kleene3] -> Kleene3.

Module Law. (* Kleene3.Logic.Law *)

Module not. (* Kleene3.Logic.Law.not *)

Module De. (* Kleene3.Logic.Law.not.De *)

Module Morgan. (* Kleene3.Logic.Law.not.De.Morgan *)

(* Kleene3.Logic.Law.not.De.Morgan.and *)
Parameter and
  : \forall (v1 : Kleene3) (v2 : Kleene3), \not (and v1 v2) = or (\not v1) (\not v2).
(* Kleene3.Logic.Law.not.De.Morgan.or *)
Parameter or
  : \forall (v1 : Kleene3) (v2 : Kleene3), \not (or v1 v2) = Kleene3.Logic.and (\not v1) (\not v2).

End Morgan. (* Kleene3.Logic.Law.not.De.Morgan *)

End De. (* Kleene3.Logic.Law.not.De *)

(* Kleene3.Logic.Law.not.normality *)
Parameter normality : \forall (v1 : Kleene3) (v2 : Kleene3), and v1 (\not v1) <= or v2 (\not v2).

End not. (* Kleene3.Logic.Law.not *)

Module and. (* Kleene3.Logic.Law.and *)

(* Kleene3.Logic.Law.and.associativity *)
Parameter associativity
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and (and v1 v2) v3 = and v1 (and v2 v3).
(* Kleene3.Logic.Law.and.commutativity *)
Parameter commutativity : \forall (v1 : Kleene3) (v2 : Kleene3), and v1 v2 = and v2 v1.
(* Kleene3.Logic.Law.and.identity *)
Parameter identity
  : \forall (v : Kleene3), (and Kleene3.true v = v) \Conjunction (and v Kleene3.true = v).
(* Kleene3.Logic.Law.and.idempotence *)
Parameter idempotence : \forall (v : Kleene3), and v v = v.

Module left. (* Kleene3.Logic.Law.and.left *)

Module distributivity. (* Kleene3.Logic.Law.and.left.distributivity *)

Module over. (* Kleene3.Logic.Law.and.left.distributivity.over *)

(* Kleene3.Logic.Law.and.left.distributivity.over.or *)
Parameter or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and v1 (or v2 v3) = or (and v1 v2) (and v1 v3).

End over. (* Kleene3.Logic.Law.and.left.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.and.left.distributivity *)

End left. (* Kleene3.Logic.Law.and.left *)

Module right. (* Kleene3.Logic.Law.and.right *)

Module distributivity. (* Kleene3.Logic.Law.and.right.distributivity *)

Module over. (* Kleene3.Logic.Law.and.right.distributivity.over *)

(* Kleene3.Logic.Law.and.right.distributivity.over.or *)
Parameter or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      and (or v2 v3) v1 = or (and v2 v1) (and v3 v1).

End over. (* Kleene3.Logic.Law.and.right.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.and.right.distributivity *)

End right. (* Kleene3.Logic.Law.and.right *)

Module distributivity. (* Kleene3.Logic.Law.and.distributivity *)

Module over. (* Kleene3.Logic.Law.and.distributivity.over *)

(* Kleene3.Logic.Law.and.distributivity.over.or *)
Parameter or
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (and v1 (or v2 v3) = or (and v1 v2) (and v1 v3))
    \Conjunction (and (or v2 v3) v1 = or (and v2 v1) (and v3 v1)).

End over. (* Kleene3.Logic.Law.and.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.and.distributivity *)

Module truth. (* Kleene3.Logic.Law.and.truth *)

(* Kleene3.Logic.Law.and.truth.specification *)
Parameter specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      and v1 v2 = Kleene3.true \Biconditional v1 = Kleene3.true \Conjunction v2 = Kleene3.true.

End truth. (* Kleene3.Logic.Law.and.truth *)

End and. (* Kleene3.Logic.Law.and *)

Module or. (* Kleene3.Logic.Law.or *)

(* Kleene3.Logic.Law.or.associativity *)
Parameter associativity
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3), or (or v1 v2) v3 = or v1 (or v2 v3).
(* Kleene3.Logic.Law.or.commutativity *)
Parameter commutativity : \forall (v1 : Kleene3) (v2 : Kleene3), or v1 v2 = or v2 v1.
(* Kleene3.Logic.Law.or.identity *)
Parameter identity
  : \forall (v : Kleene3), (or Kleene3.false v = v) \Conjunction (or v Kleene3.false = v).
(* Kleene3.Logic.Law.or.idempotence *)
Parameter idempotence : \forall (v : Kleene3), or v v = v.

Module left. (* Kleene3.Logic.Law.or.left *)

Module distributivity. (* Kleene3.Logic.Law.or.left.distributivity *)

Module over. (* Kleene3.Logic.Law.or.left.distributivity.over *)

(* Kleene3.Logic.Law.or.left.distributivity.over.and *)
Parameter and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      or v1 (and v2 v3) = and (or v1 v2) (or v1 v3).

End over. (* Kleene3.Logic.Law.or.left.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.or.left.distributivity *)

End left. (* Kleene3.Logic.Law.or.left *)

Module right. (* Kleene3.Logic.Law.or.right *)

Module distributivity. (* Kleene3.Logic.Law.or.right.distributivity *)

Module over. (* Kleene3.Logic.Law.or.right.distributivity.over *)

(* Kleene3.Logic.Law.or.right.distributivity.over.and *)
Parameter and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      or (and v2 v3) v1 = and (or v2 v1) (or v3 v1).

End over. (* Kleene3.Logic.Law.or.right.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.or.right.distributivity *)

End right. (* Kleene3.Logic.Law.or.right *)

Module distributivity. (* Kleene3.Logic.Law.or.distributivity *)

Module over. (* Kleene3.Logic.Law.or.distributivity.over *)

(* Kleene3.Logic.Law.or.distributivity.over.and *)
Parameter and
  : \forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (or v1 (and v2 v3) = and (or v1 v2) (or v1 v3))
    \Conjunction (or (and v2 v3) v1 = and (or v2 v1) (or v3 v1)).

End over. (* Kleene3.Logic.Law.or.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.or.distributivity *)

Module falsity. (* Kleene3.Logic.Law.or.falsity *)

(* Kleene3.Logic.Law.or.falsity.specification *)
Parameter specification
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      or v1 v2 = Kleene3.false \Biconditional v1 = Kleene3.false \Conjunction v2 = Kleene3.false.

End falsity. (* Kleene3.Logic.Law.or.falsity *)

End or. (* Kleene3.Logic.Law.or *)

Module implication. (* Kleene3.Logic.Law.implication *)

(* Kleene3.Logic.Law.implication.contraposition *)
Parameter contraposition
  : \forall (v1 : Kleene3) (v2 : Kleene3), implies v1 v2 = implies (\not v2) (\not v1).

End implication. (* Kleene3.Logic.Law.implication *)

Module conversion. (* Kleene3.Logic.Law.conversion *)

(* Kleene3.Logic.Law.conversion.and *)
Parameter and
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool (b1 \and b2)
      = and (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
(* Kleene3.Logic.Law.conversion.or *)
Parameter or
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool (b1 \or b2)
      = or (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).
(* Kleene3.Logic.Law.conversion.implication *)
Parameter implication
  : \forall (b1 : \Bool) (b2 : \Bool),
      Kleene3.convert.from.bool ((\not b1) \or b2)
      = implies (Kleene3.convert.from.bool b1) (Kleene3.convert.from.bool b2).

End conversion. (* Kleene3.Logic.Law.conversion *)

Module testing. (* Kleene3.Logic.Law.testing *)

Module truth. (* Kleene3.Logic.Law.testing.truth *)

(* Kleene3.Logic.Law.testing.truth.and *)
Parameter and
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (and v1 v2) = (Kleene3.test.true v1) \and (Kleene3.test.true v2).

End truth. (* Kleene3.Logic.Law.testing.truth *)

Module falsity. (* Kleene3.Logic.Law.testing.falsity *)

(* Kleene3.Logic.Law.testing.falsity.or *)
Parameter or
  : \forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (or v1 v2)
      = (Kleene3.test.not.false v1) \or (Kleene3.test.not.false v2).

End falsity. (* Kleene3.Logic.Law.testing.falsity *)

End testing. (* Kleene3.Logic.Law.testing *)

Module information. (* Kleene3.Logic.Law.information *)

Module monotonicity. (* Kleene3.Logic.Law.information.monotonicity *)

(* Kleene3.Logic.Law.information.monotonicity.and *)
Parameter and
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> and v1 v2 [= and v1' v2'.
(* Kleene3.Logic.Law.information.monotonicity.or *)
Parameter or
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> or v1 v2 [= or v1' v2'.
(* Kleene3.Logic.Law.information.monotonicity.implication *)
Parameter implication
  : \forall {v1 : Kleene3} {v1' : Kleene3} {v2 : Kleene3} {v2' : Kleene3},
      v1 [= v1' -> v2 [= v2' -> implies v1 v2 [= implies v1' v2'.

End monotonicity. (* Kleene3.Logic.Law.information.monotonicity *)

End information. (* Kleene3.Logic.Law.information *)

Module all. (* Kleene3.Logic.Law.all *)

Module truth. (* Kleene3.Logic.Law.all.truth *)

(* Kleene3.Logic.Law.all.truth.specification *)
Parameter specification
  : \forall (l : \List[Kleene3]),
      all l = Kleene3.true \Biconditional List.All (\fun (v : Kleene3) . v = Kleene3.true) l.

End truth. (* Kleene3.Logic.Law.all.truth *)

Module distributivity. (* Kleene3.Logic.Law.all.distributivity *)

Module over. (* Kleene3.Logic.Law.all.distributivity.over *)

(* Kleene3.Logic.Law.all.distributivity.over.concatenation *)
Parameter concatenation
  : \forall (l1 : \List[Kleene3]) (l2 : \List[Kleene3]), all (l1 ++ l2) = and (all l1) (all l2).

End over. (* Kleene3.Logic.Law.all.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.all.distributivity *)

Module De. (* Kleene3.Logic.Law.all.De *)

(* Kleene3.Logic.Law.all.De.Morgan *)
Parameter Morgan
  : \forall (l : \List[Kleene3]), \not (all l) = any ((\not) \map l).

End De. (* Kleene3.Logic.Law.all.De *)

(* Kleene3.Logic.Law.all.conversion *)
Parameter conversion
  : \forall (l : \List[\Bool]),
      Kleene3.convert.from.bool (List.summation (\and) Bool.true (\fun (b : \Bool) . b) l)
      = all (Kleene3.convert.from.bool \map l).

Module information. (* Kleene3.Logic.Law.all.information *)

(* Kleene3.Logic.Law.all.information.monotonicity *)
Parameter monotonicity
  : \forall {X : \Universe} (f : X -> Kleene3) (g : X -> Kleene3) (l : \List[X]),
      List.All (\fun (x : X) . f x [= g x) l -> all (f \map l) [= all (g \map l).

End information. (* Kleene3.Logic.Law.all.information *)

End all. (* Kleene3.Logic.Law.all *)

Module any. (* Kleene3.Logic.Law.any *)

Module falsity. (* Kleene3.Logic.Law.any.falsity *)

(* Kleene3.Logic.Law.any.falsity.specification *)
Parameter specification
  : \forall (l : \List[Kleene3]),
      any l = Kleene3.false \Biconditional List.All (\fun (v : Kleene3) . v = Kleene3.false) l.

End falsity. (* Kleene3.Logic.Law.any.falsity *)

Module distributivity. (* Kleene3.Logic.Law.any.distributivity *)

Module over. (* Kleene3.Logic.Law.any.distributivity.over *)

(* Kleene3.Logic.Law.any.distributivity.over.concatenation *)
Parameter concatenation
  : \forall (l1 : \List[Kleene3]) (l2 : \List[Kleene3]), any (l1 ++ l2) = or (any l1) (any l2).

End over. (* Kleene3.Logic.Law.any.distributivity.over *)

End distributivity. (* Kleene3.Logic.Law.any.distributivity *)

Module De. (* Kleene3.Logic.Law.any.De *)

(* Kleene3.Logic.Law.any.De.Morgan *)
Parameter Morgan
  : \forall (l : \List[Kleene3]), \not (any l) = all ((\not) \map l).

End De. (* Kleene3.Logic.Law.any.De *)

(* Kleene3.Logic.Law.any.conversion *)
Parameter conversion
  : \forall (l : \List[\Bool]),
      Kleene3.convert.from.bool (List.summation (\or) Bool.false (\fun (b : \Bool) . b) l)
      = any (Kleene3.convert.from.bool \map l).

Module information. (* Kleene3.Logic.Law.any.information *)

(* Kleene3.Logic.Law.any.information.monotonicity *)
Parameter monotonicity
  : \forall {X : \Universe} (f : X -> Kleene3) (g : X -> Kleene3) (l : \List[X]),
      List.All (\fun (x : X) . f x [= g x) l -> any (f \map l) [= any (g \map l).

End information. (* Kleene3.Logic.Law.any.information *)

End any. (* Kleene3.Logic.Law.any *)

End Law. (* Kleene3.Logic.Law *)

End Logic. (* Kleene3.Logic *)

End Kleene3. (* Kleene3 *)
