(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Constr Control Env List Message Std.

(* [unfold] puts the body of each definition named for every occurrence of
 * it in the places named. Below, <definitions> and <hypotheses> are
 * comma-separated lists of names, one or more of each; in <definitions>, a
 * local definition of the context is written [&P].
 *
 * Unfolding, in the four places a step can act:
 *
 *   unfold <definitions> in <hypotheses>
 *   unfold <definitions> in <hypotheses> |- *
 *   unfold <definitions> in |- *
 *   unfold <definitions> in *
 *
 * Unfolding only the <n>th occurrence of one definition, counting from one,
 * in one hypothesis or in the goal:
 *
 *   unfold <d> at <n> in <H>
 *   unfold <d> at <n> in |- *
 *
 * [|- *] is the goal, and [*] every hypothesis together with the goal.
 * There is no [unfold <d>] without [in]: the place is always written.
 *
 * An unfolding that would change nothing fails and says where: each
 * definition must occur in each hypothesis named, in the goal when [|- *]
 * is named, and somewhere when [*] is; each hypothesis named must be in the
 * context.
 *)

(* A global definition is named as in a term, [Negation] or [Nat.add], and a
 * local definition of the context by [&P]; a local one never hides a global
 * one of the same name. The name is read as a term, which may add holes for
 * implicit arguments: the head is taken, and the answer leaves by an
 * exception, which undoes the holes.
 *)
Ltac2 rec head (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f _ => head f
  | _ => c
  end.

Ltac2 Type exn ::= [ Unfold_definition (Std.reference * message) ].

Ltac2 says (s : string) : message := Message.of_string s.

Ltac2 ampersand (x : ident) : message :=
  Message.concat (says "&") (Message.of_ident x).

Ltac2 hypothesis (shown : message) :=
  Local.refuse [says "unfold: "; shown;
                says " is a hypothesis, not a definition; it has nothing to unfold"].

Ltac2 not_a_definition (c : constr) :=
  Local.refuse [says "unfold: "; Message.of_constr c;
                says " is not a definition; it has nothing to unfold"].

(* [&x]: the local definition [x] of the context. *)
Ltac2 local (x : ident) (global_name : message) : Std.reference * message :=
  match Auxiliary.entry x with
  | Some (Some _, _) => (Std.VarRef x, ampersand x)
  | Some (None, _) => hypothesis (ampersand x)
  | None =>
      Local.refuse [says "unfold: "; global_name;
                    says " is a global definition; write it without &"]
  end.

(* A bare name: a global definition only. *)
Ltac2 global (c : constr) : Std.reference * message :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k _ => (Std.ConstRef k, Message.of_constr c)
  | Constr.Unsafe.Var x =>
      match Auxiliary.entry x with
      | Some (Some _, _) =>
          Local.refuse [says "unfold: "; Message.of_ident x;
                        says " is a local definition; write "; ampersand x;
                        says " to unfold it"]
      | _ => hypothesis (Message.of_ident x)
      end
  | _ => not_a_definition c
  end.

(* After [&] the name is read without it, so a global of the same name is
 * what the term finds; the local one is then looked up by that name.
 *)
Ltac2 definition (d : unit option * (unit -> constr)) : Std.reference * message :=
  match d with
  | (ampersand_written, read) =>
      Control.once_plus
        (fun () =>
          let c := head (read ()) in
          let found :=
            match ampersand_written with
            | Some _ =>
                match Constr.Unsafe.kind c with
                | Constr.Unsafe.Var x => local x (Message.of_ident x)
                | Constr.Unsafe.Constant k _ =>
                    local (List.last (Env.path (Std.ConstRef k))) (Message.of_constr c)
                | _ => not_a_definition c
                end
            | None => global c
            end in
          Control.zero (Unfold_definition found))
        (fun e =>
          match e with
          | Unfold_definition found => found
          | _ => Control.zero e
          end)
  end.

(* The places a step names, taken one at a time. *)
Ltac2 Type target := [ In_hypothesis (ident) | In_goal | Everywhere ].

Ltac2 does_not_occur (shown : message) (place_name : message) :=
  Local.refuse [says "unfold: "; shown; says " does not occur in "; place_name].

(* Rocq's own complaint about an <n> past the last occurrence names no
 * definition and no place, so it is replaced.
 *)
Ltac2 unfold_one
  (r : Std.reference) (occurrences : Std.occurrences) (place : Std.clause)
  (shown : message) (place_name : message) :=
  match occurrences with
  | Std.OnlyOccurrences [n] =>
      Control.once_plus
        (fun () => Std.unfold [(r, occurrences)] place)
        (fun _ =>
          Local.refuse [says "unfold: "; shown; says " has no occurrence ";
                        Message.of_int n; says " in "; place_name])
  | _ => Std.unfold [(r, occurrences)] place
  end.

(* One definition in one place, all its occurrences or only the <n>th; the
 * place is compared before and after, and an unchanged one is refused.
 *)
Ltac2 unfold_in (d : Std.reference * message) (occurrences : Std.occurrences) (t : target) :=
  match d with
  | (r, shown) =>
      match t with
      | In_hypothesis h =>
          match Auxiliary.entry h with
          | None =>
              Local.refuse [says "unfold: "; Message.of_ident h;
                            says " is not in the context"]
          | Some before =>
              (unfold_one r occurrences (Auxiliary.hypotheses [h]) shown (Message.of_ident h);
                match Auxiliary.entry h with
                | Some after =>
                  if Auxiliary.same_entry before after
                  then does_not_occur shown (Message.of_ident h)
                  else ()
                | None => ()
                end)
          end
      | In_goal =>
          let before := Control.goal () in
          (unfold_one r occurrences Auxiliary.goal shown (says "the goal");
            if Constr.equal before (Control.goal ())
            then does_not_occur shown (says "the goal")
            else ())
      | Everywhere =>
          let hypotheses_before := Control.hyps () in
          let goal_before := Control.goal () in
          (Std.unfold [(r, occurrences)] Auxiliary.everywhere;
            if Auxiliary.same_context hypotheses_before (Control.hyps ())
            then
              if Constr.equal goal_before (Control.goal ())
              then
                Local.refuse [says "unfold: "; shown;
                            says " occurs nowhere, neither in the context nor in the goal"]
              else ()
            else ())
      end
  end.

Ltac2 unfold_all
  (ds : (unit option * (unit -> constr)) list) (occurrences : Std.occurrences)
  (targets : target list) :=
  Control.enter (fun () =>
    List.iter
      (fun d =>
        let d := definition d in
        List.iter (fun t => unfold_in d occurrences t) targets)
      ds).

Ltac2 no_place () :=
  Local.refuse [says "unfold: a place must follow in, such as in |- * for the goal"].

Ltac2 targets
  (hypotheses : ident list option) (goal : unit option) (everywhere : unit option)
  : target list :=
  match everywhere with
  | Some _ =>
      match hypotheses with
      | None =>
          match goal with
          | None => [Everywhere]
          | Some _ =>
              Local.refuse [says "unfold: in * stands alone, with no hypothesis and no |- *"]
          end
      | Some _ =>
          Local.refuse [says "unfold: in * stands alone, with no hypothesis and no |- *"]
      end
  | None =>
      let named :=
        match hypotheses with
        | Some hs => List.map (fun h => In_hypothesis h) hs
        | None => []
        end in
      match goal with
      | Some _ => List.append named [In_goal]
      | None => match named with [] => no_place () | _ => named end
      end
  end.

(* Every form is one notation, whose place arrives in pieces: notations
 * opening with the same list of definitions cannot be told apart by the
 * parser. [unfold_definitions] rebuilds the place and refuses a combination
 * that is none of the forms above.
 *)
Ltac2 unfold_definitions
  (ds : (unit option * (unit -> constr)) list) (n : int option)
  (hypotheses : (bool * ident) list option) (goal : unit option) (everywhere : unit option) :=
  let hypotheses :=
    match hypotheses with
    | Some hs => Some (Local.context_idents "unfold" hs)
    | None => None
    end in
  let places := targets hypotheses goal everywhere in
  match n with
  | None => unfold_all ds Std.AllOccurrences places
  | Some n =>
      match ds with
      | [_] =>
          match places with
          | [In_hypothesis _] => unfold_all ds (Std.OnlyOccurrences [n]) places
          | [In_goal] => unfold_all ds (Std.OnlyOccurrences [n]) places
          | _ => Local.refuse [says "unfold: at <n> acts in one hypothesis or in |- *"]
          end
      | _ => Local.refuse [says "unfold: at <n> takes one definition"]
      end
  end.

#[global]
Ltac2 Notation "unfold" ds(list1(seq(opt("&"), thunk(open_constr)), ","))
  n(opt(seq("at", tactic(0)))) "in"
  hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  unfold_definitions ds n hypotheses goal everywhere.
