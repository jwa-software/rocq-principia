(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Constr Control List Message RedFlags Std.

(* [simpl] reduces what is already applied, as Rocq's own [simpl] does.
 * Below, <hypotheses> is a comma-separated list of hypothesis names, one or
 * more.
 *
 *   simpl                                        simpl
 *   simpl <hypotheses>                           simpl in <hypotheses>
 *   simpl <hypotheses> |- *                      simpl in <hypotheses> |- *
 *   simpl *                                      simpl in *
 *
 * Reducing the type of a proof, as a term, the way [symm <H>] turns an
 * equation round: [let proof e := simpl &h], [leibniz (simpl &e) in |- *].
 *
 *   simpl <H>
 *
 * [simpl] alone acts on the goal, [|- *] is the goal, and [*] every
 * hypothesis together with the goal.
 *
 * A reduction that would change nothing fails and says where: each
 * hypothesis named must change, the goal when [simpl] stands alone or
 * [|- *] is named, and something when [*] is; [simpl <H>] fails when the
 * type of <H> has nothing to reduce.
 *)

Ltac2 says (s : string) : message := Message.of_string s.

(* Each of <hypotheses>, and the goal when <goal> is [true], is compared
 * before and after, and one [simpl] leaves unchanged is refused.
 *)
Ltac2 reduce (hypotheses : ident list) (goal : bool) :=
  Control.enter (fun () =>
    let before :=
      List.map
        (fun h =>
          match Auxiliary.entry h with
          | Some e => (h, e)
          | None =>
              Local.refuse [says "simpl: "; Message.of_ident h;
                            says " is not in the context"]
          end)
        hypotheses in
    let goal_before := Control.goal () in
    let place :=
      if goal
      then
        (match hypotheses with
         | [] => Auxiliary.goal
         | _ => Auxiliary.hypotheses_and_goal hypotheses
         end)
      else Auxiliary.hypotheses hypotheses in
    Std.simpl RedFlags.all None place;
    List.iter
      (fun p =>
        match p with
        | (h, e) =>
            match Auxiliary.entry h with
            | Some after =>
                if Auxiliary.same_entry e after
                then Local.refuse [says "simpl: "; Message.of_ident h;
                                  says " has nothing to reduce"]
                else ()
            | None => ()
            end
        end)
      before;
    if goal
    then
      (if Constr.equal goal_before (Control.goal ())
        then Local.refuse [says "simpl: the goal has nothing to reduce"]
        else ())
    else ()).

Ltac2 reduce_everywhere () :=
  Control.enter (fun () =>
    let hypotheses_before := Control.hyps () in
    let goal_before := Control.goal () in
    Std.simpl RedFlags.all None Auxiliary.everywhere;
    if Auxiliary.same_context hypotheses_before (Control.hyps ())
    then
      if Constr.equal goal_before (Control.goal ())
      then
        Local.refuse [says "simpl: nothing to reduce, neither in the context nor in the goal"]
      else ()
    else ()).

#[global]
Ltac2 Notation "simpl" :=
  reduce [] true.

#[global]
Ltac2 Notation "simpl" hypotheses(list1(context_name, ",")) :=
  reduce (Local.context_idents "simpl" hypotheses) false.

#[global]
Ltac2 Notation "simpl" hypotheses(list1(context_name, ",")) "|-" "*" :=
  reduce (Local.context_idents "simpl" hypotheses) true.

#[global]
Ltac2 Notation "simpl" "*" :=
  reduce_everywhere ().

(* <H> bound at its type as the tactic [simpl] reduces it, so that whatever
 * reads the type of the term, [let proof] or [leibniz], meets the reduced
 * one. It is bound by a [let ... in] rather than cast, since [let] refuses a
 * cast value.
 *)
Ltac2 simplified (h : constr) : constr :=
  let t := Constr.type h in
  let reduced := Std.eval_simpl RedFlags.all None t in
  if Constr.equal t reduced
  then Local.refuse [says "simpl: "; Message.of_constr h; says " has nothing to reduce"]
  else constr:(let x : $reduced := $h in x).

#[global]
Notation "'simpl' H" :=
  (ltac2:(Control.refine (fun () => simplified constr:($preterm:H))))
  (at level 10, H at next level, only parsing).
