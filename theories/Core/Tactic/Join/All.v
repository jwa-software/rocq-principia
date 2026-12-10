(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The introduction of each junction, written between its two proofs:
 *
 *   <a> \conj <b>          <a> : A, <b> : B         |- A \Conjunction B
 *   <a> \disj _            <a> : A                  |- A \Disjunction B
 *   _ \disj <b>            <b> : B                  |- A \Disjunction B
 *   <a> \sej <nb>          <a> : A, <nb> : \neg B      |- A \Sejunction B
 *   <na> \sej <b>          <na> : \neg A, <b> : B      |- A \Sejunction B
 *   <a> \abj <nb>          <a> : A, <nb> : \neg B      |- A \Abjunction B
 *
 * Each is a term, defined beside its connective in [Core.Deduction]. The side
 * written [_] is known only from an expected type, so a disjunction is
 * written inside [ipso (...)] or [let proof <p> : A \Disjunction B := ...].
 *
 * The tactics that close a goal of each junction, each proof checked against
 * its side as [ipso] checks a goal:
 *
 *   conj <a>, <b>          <a> : A, <b> : B         closes |- A \Conjunction B
 *   disj <c>               <c> : A or <c> : B       closes |- A \Disjunction B
 *   disj <a>, _            <a> : A                  closes |- A \Disjunction B
 *   disj _, <b>            <b> : B                  closes |- A \Disjunction B
 *   sej <a>, <nb>          <a> : A, <nb> : \neg B      closes |- A \Sejunction B
 *   sej <na>, <b>          <na> : \neg A, <b> : B      closes |- A \Sejunction B
 *   abj <a>, <nb>          <a> : A, <nb> : \neg B      closes |- A \Abjunction B
 *
 * Each takes a [?] after its name ([conj? <a>, <b>]), which leaves the goal
 * as it was when it is not closed.
 *)
From Principia Require Export Core.Tactic.Join.ABJ.
From Principia Require Export Core.Tactic.Join.CONJ.
From Principia Require Export Core.Tactic.Join.DISJ.
From Principia Require Export Core.Tactic.Join.SEJ.
