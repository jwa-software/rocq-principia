(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Array Bool Constr Control Ident Int List Message Std.

(* Leibniz's law, x = y, P x |- P y: what is equal may be put for what it
 * equals. Below, <e> is a proof of an equation and <hypotheses> a
 * comma-separated list of hypothesis names, one or more.
 *
 *   leibniz <e> in <hypotheses>                  rewrite <e> in <hypotheses>
 *   leibniz <e> in <hypotheses> |- *             rewrite <e> in <hypotheses> |- *
 *   leibniz <e> in |- *                          rewrite <e> in |- *
 *   leibniz <e> in *                             rewrite <e> in *
 *
 * There is no bare [leibniz <e>]: the place is always written, the goal as
 * [in |- *]. With <e> : <a> = <b>, it puts <b> for every <a>; the converse,
 * <a> for every <b>, is [leibniz (symm <e>) in <places>]. [at] and [by] are
 * not taken.
 *
 *   leibniz -> <e1>, -> <e2>, ... in <places>    every equation in turn
 *   leibniz <- <e1>, <- <e2>, ... in <places>    every equation in turn, converse
 *
 * Several equations each take an arrow, the same for all: [->] puts the
 * right side for the left, [<-] the left for the right, one equation after
 * the other, each checked as if written alone. A single equation with an
 * arrow, and several whose arrows differ or are missing, are refused.
 *
 * <e> is an equation given whole, never a law still waiting for arguments:
 * [leibniz (addition.commutativity m n) in |- *], so the step shows which
 * equation it uses. The side replaced is found as written, nothing reduced.
 * Refused: a place it does not occur in, one that is not a proposition, and
 * a hypothesis that is a local definition; [in *] passes over those and
 * fails only when nothing changes anywhere.
 *
 *   leibniz? <e1>, <e2>, ... in <places>         each in its own direction
 *
 * [leibniz?] takes several equations whose directions differ and finds each
 * direction itself, over the same four places and with no arrow written.
 * With <e> : <a> = <b> it puts <b> for every <a> when <a> occurs in every
 * place named, or else <a> for every <b> when <b> does; under [in *], when
 * the side occurs in some place. So <b> for <a> is taken where both sides
 * occur. Refused: a single equation, and an equation neither side of which
 * occurs so.
 *
 * The proof is built from Leibniz's law itself, proved where [=] is defined
 * and handed over with [Ltac2 Set]; Rocq's [rewrite] is not used.
 *)

(* [forall {A : Type} {x : A} {y : A} (P : A -> Prop), x = y -> P x -> P y],
 * set by the file that proves it; until then every step is refused.
 *)
Ltac2 mutable law : unit -> constr option := fun () => None.

Ltac2 says (s : string) : message := Message.of_string s.

Ltac2 the_law () : constr :=
  match law () with
  | Some l => l
  | None => Local.refuse [says "leibniz: no equality is defined here yet"]
  end.

(* The type and the two sides of the equation <e> proves. *)
Ltac2 sides (e : constr) : constr * constr * constr :=
  let t := Constr.type e in
  let refuse_with rest :=
    Local.refuse [says "leibniz: "; Message.of_constr e; says " proves ";
                  Message.of_constr t; rest] in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App head args =>
      if Auxiliary.is_equality head
      then
        if Int.equal (Array.length args) 3
        then (Array.get args 0, Array.get args 1, Array.get args 2)
        else refuse_with (says ", which is not an equation")
      else refuse_with (says ", which is not an equation")
  | Constr.Unsafe.Prod _ _ =>
      refuse_with
        (Message.concat (says ", a law still waiting for arguments; write (")
          (Message.concat (Message.of_constr e) (says " <arguments>)")))
  | _ => refuse_with (says ", which is not an equation")
  end.

(* <c>, <depth> binders below the top of a motive, with every <replaced> put
 * for the motive's own bound variable. <replaced> is closed, so no occurrence
 * of it mentions a variable bound inside <c>.
 *)
Ltac2 rec bind_occurrences (replaced : constr) (depth : int) (c : constr) : constr :=
  if Constr.equal c replaced
  then Constr.Unsafe.make (Constr.Unsafe.Rel (Int.add depth 1))
  else
    Constr.Unsafe.map_with_binders
      (fun d _ => Int.add d 1) (fun d c => bind_occurrences replaced d c) depth c.

Ltac2 is_proposition (t : constr) : bool :=
  Constr.equal (Constr.type t) 'Prop.

(* One rewriting, of the statement <t>: the motive [fun z : <ty> . ...],
 * with [z] for every <replaced>, and <t> with <replacement> put there instead; [None]
 * when <replaced> does not occur in <t>. [Std.eval_pattern] raises an error no
 * handler catches when the motive is not well typed, so the motive is
 * built by hand and checked by [well_typed].
 *)
Ltac2 rewritten (ty : constr) (replaced : constr) (replacement : constr) (t : constr)
  : (constr * constr) option :=
  let body := bind_occurrences replaced 0 t in
  if Constr.Unsafe.noccurn 1 body
  then None
  else
    Some (Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @z) ty) body),
          Constr.Unsafe.substnl [replacement] 0 body).

(* A statement where some <replaced> cannot be told apart from the rest, such
 * as one a type depends on, gives a motive that is not well typed.
 *)
Ltac2 ill_typed (replaced : constr) (replacement : constr) (place : message) :=
  Local.refuse [says "leibniz: putting "; Message.of_constr replacement; says " for ";
                Message.of_constr replaced; says " in "; place;
                says " does not give a well-typed statement"].

Ltac2 well_typed (motive : constr) : bool :=
  match Constr.Unsafe.check motive with
  | Val _ => true
  | Err _ => false
  end.

(* A proof of <after> from a proof <p> of the statement <motive> <replaced>.
 * [->] applies the law directly; [<-] applies it to the motive
 * [fun z . motive z -> after], whose instance at <a> is the identity.
 *)
Ltac2 carry
  (forward : bool) (ty : constr) (a : constr) (b : constr) (e : constr)
  (motive : constr) (after : constr) (p : constr) : constr :=
  let l := the_law () in
  if forward
  then open_constr:($l $ty $a $b $motive $e $p : $after)
  else
    open_constr:($l $ty $a $b (fun z : $ty => forall (_ : $motive z), $after) $e
                    (fun w : $after => w) $p
                  : $after).

(* The step as it applies to one hypothesis; [false] when <replaced> does not
 * occur in it.
 *)
Ltac2 in_hypothesis
  (forward : bool) (ty : constr) (a : constr) (b : constr) (e : constr) (h : ident) : bool :=
  let replaced := if forward then a else b in
  let replacement := if forward then b else a in
  let p := Control.hyp h in
  let t := Constr.type p in
  match rewritten ty replaced replacement t with
  | Some (motive, after) =>
      if well_typed motive
      then (Auxiliary.replace_hypothesis h (carry forward ty a b e motive after p); true)
      else ill_typed replaced replacement (Message.of_ident h)
  | None => false
  end.

(* The step as it applies to the goal: the goal becomes <after>, and the
 * old goal is proved from it by the law read the other way.
 *)
Ltac2 in_goal (forward : bool) (ty : constr) (a : constr) (b : constr) (e : constr) : bool :=
  let replaced := if forward then a else b in
  let replacement := if forward then b else a in
  let goal := Control.goal () in
  match rewritten ty replaced replacement goal with
  | Some (motive, after) =>
      if well_typed motive
      then
        (Control.refine (fun () =>
          let hole := open_constr:(_ : $after) in
          carry (Bool.neg forward) ty a b e motive goal hole);
          true)
      else ill_typed replaced replacement (says "the goal")
  | None => false
  end.

Ltac2 does_not_occur (replaced : constr) (place : message) :=
  Local.refuse [says "leibniz: "; Message.of_constr replaced; says " does not occur in "; place].

Ltac2 check_hypothesis (h : ident) :=
  match List.find_opt (fun x => match x with (y, _, _) => Ident.equal h y end)
          (Control.hyps ()) with
  | None => Local.refuse [says "leibniz: "; Message.of_ident h; says " is not in the context"]
  | Some (_, Some _, _) =>
      Local.refuse [says "leibniz: "; Message.of_ident h;
                    says " is a local definition, which leibniz does not rewrite"]
  | Some (_, None, t) =>
      if is_proposition t
      then ()
      else Local.refuse [says "leibniz: "; Message.of_ident h; says " is not a proposition"]
  end.

(* <hypotheses> named, then the goal when <goal> is [true]. *)
Ltac2 leibniz_named
  (orientation : Std.orientation option) (e : preterm) (hypotheses : ident list) (goal : bool) :=
  Control.enter (fun () =>
    Local.check_preterm "leibniz" e;
    let e := constr:($preterm:e) in
    let forward := match orientation with Some Std.RTL => false | _ => true end in
    match sides e with
    | (ty, a, b) =>
        let replaced := if forward then a else b in
        (List.iter
          (fun h =>
            check_hypothesis h;
            if in_hypothesis forward ty a b e h
            then ()
            else does_not_occur replaced (Message.of_ident h))
          hypotheses;
          if goal
          then
            if is_proposition (Control.goal ())
            then
              if in_goal forward ty a b e
              then ()
              else does_not_occur replaced (says "the goal")
            else Local.refuse [says "leibniz: the goal is not a proposition"]
          else ())
    end).

(* Every hypothesis that is a proposition, other than <e> itself, and the
 * goal; at least one must change.
 *)
Ltac2 leibniz_everywhere (orientation : Std.orientation option) (e : preterm) :=
  Control.enter (fun () =>
    Local.check_preterm "leibniz" e;
    let e := constr:($preterm:e) in
    let forward := match orientation with Some Std.RTL => false | _ => true end in
    match sides e with
    | (ty, a, b) =>
        let replaced := if forward then a else b in
        let is_e h := match Constr.Unsafe.kind e with
                      | Constr.Unsafe.Var x => Ident.equal x h
                      | _ => false
                      end in
        let changed :=
          List.fold_left
            (fun acc x =>
              match x with
              | (h, None, t) =>
                  if is_e h then acc
                  else if is_proposition t
                  then (if in_hypothesis forward ty a b e h then true else acc)
                  else acc
              | (_, Some _, _) => acc
              end)
            false (Control.hyps ()) in
        let goal_changed :=
          if is_proposition (Control.goal ()) then in_goal forward ty a b e else false in
        if changed then () else if goal_changed then ()
        else
          Local.refuse [says "leibniz: "; Message.of_constr replaced;
                        says " occurs nowhere, neither in the context nor in the goal"]
    end).

(* The place of a step, rebuilt from the pieces the notation reads: the
 * hypotheses and whether the goal is named, or [None] for [in *].
 *)
Ltac2 leibniz_place
  (hypotheses : (bool * ident) list option) (goal : unit option) (everywhere : unit option)
  : (ident list * bool) option :=
  let alone () :=
    Local.refuse [says "leibniz: in * stands alone, with no hypothesis and no |- *"] in
  match everywhere with
  | Some _ =>
      match hypotheses with
      | Some _ => alone ()
      | None => match goal with Some _ => alone () | None => None end
      end
  | None =>
      let hs :=
        match hypotheses with
        | Some hs => Local.context_idents "leibniz" hs
        | None => []
        end in
      let goal := match goal with Some _ => true | None => false end in
      match hs with
      | [] =>
          if goal
          then Some ([], true)
          else Local.refuse [says "leibniz: a place must follow in, such as in |- * for the goal"]
      | _ => Some (hs, goal)
      end
  end.

(* [Some true] for [->], [Some false] for [<-], [None] for no arrow. *)
Ltac2 arrow (step : Std.orientation option * preterm) : bool option :=
  match step with
  | (orientation, _) =>
      match orientation with
      | Some Std.LTR => Some true
      | Some Std.RTL => Some false
      | None => None
      end
  end.

(* A single equation takes no arrow; several take an arrow each, the same
 * for all.
 *)
Ltac2 leibniz_shape (steps : (Std.orientation option * preterm) list) :=
  match steps with
  | step :: [] =>
      match arrow step with
      | Some _ =>
          Local.refuse
            [says "leibniz: a single equation takes no arrow; its converse is written (symm <e>)"]
      | None => ()
      end
  | _ =>
      let all_are (a : bool) :=
        List.for_all
          (fun step => match arrow step with Some b => Bool.equal a b | None => false end) steps in
      if Bool.or (all_are true) (all_are false)
      then ()
      else
        Local.refuse
          [says "leibniz: several equations take an arrow each, the same for all; ";
           says "leibniz? takes several whose directions differ"]
  end.

Ltac2 leibniz_steps
  (steps : (Std.orientation option * preterm) list) (place : (ident list * bool) option) :=
  leibniz_shape steps;
  List.iter
    (fun step =>
      match step with
      | (orientation, e) =>
          match place with
          | Some (hypotheses, goal) => leibniz_named orientation e hypotheses goal
          | None => leibniz_everywhere orientation e
          end
      end)
    steps.

(* One notation, whose place arrives in pieces: notations opening with the
 * same list of equations cannot be told apart by the parser.
 *)
#[global]
Ltac2 Notation "leibniz" steps(list1(seq(orient, preterm), ","))
  "in" hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  leibniz_steps steps (leibniz_place hypotheses goal everywhere).

(* [true] when <side> occurs in the statement <t>. *)
Ltac2 occurs (side : constr) (t : constr) : bool :=
  Bool.neg (Constr.Unsafe.noccurn 1 (bind_occurrences side 0 t)).

(* The first place named that <side> does not occur in: a hypothesis, or
 * the goal as [Some None]; [None] when it occurs in each.
 *)
Ltac2 first_without (side : constr) (hypotheses : ident list) (goal : bool)
  : ident option option :=
  match List.find_opt
          (fun h => Bool.neg (occurs side (Constr.type (Control.hyp h)))) hypotheses with
  | Some h => Some (Some h)
  | None =>
      if goal
      then (if occurs side (Control.goal ()) then None else Some None)
      else None
  end.

Ltac2 place_message (place : ident option) : message :=
  match place with
  | Some h => Message.of_ident h
  | None => says "the goal"
  end.

Ltac2 same_place (p : ident option) (q : ident option) : bool :=
  match p with
  | Some x => match q with Some y => Ident.equal x y | None => false end
  | None => match q with Some _ => false | None => true end
  end.

(* [leibniz?] over the places named: every check that does not turn on the
 * direction comes first, then the direction is chosen and the step is the
 * one [leibniz] takes.
 *)
Ltac2 leibniz_either_named (e : preterm) (hypotheses : ident list) (goal : bool) :=
  Control.enter (fun () =>
    Local.check_preterm "leibniz?" e;
    let c := constr:($preterm:e) in
    match sides c with
    | (_, a, b) =>
        List.iter check_hypothesis hypotheses;
        (if goal
        then
          if is_proposition (Control.goal ())
          then ()
          else Local.refuse [says "leibniz?: the goal is not a proposition"]
        else ());
        match first_without a hypotheses goal with
        | None => leibniz_named (Some Std.LTR) e hypotheses goal
        | Some without_a =>
            match first_without b hypotheses goal with
            | None => leibniz_named (Some Std.RTL) e hypotheses goal
            | Some without_b =>
                if same_place without_a without_b
                then
                  Local.refuse [says "leibniz?: neither "; Message.of_constr a; says " nor ";
                                Message.of_constr b; says " occurs in ";
                                place_message without_a]
                else
                  Local.refuse [says "leibniz?: "; Message.of_constr a;
                                says " does not occur in "; place_message without_a;
                                says ", and "; Message.of_constr b;
                                says " does not occur in "; place_message without_b]
            end
        end
    end).

(* [true] when <side> occurs in the goal or in a hypothesis that [leibniz]
 * rewrites under [in *]: a proposition other than <e> itself.
 *)
Ltac2 occurs_somewhere (e : constr) (side : constr) : bool :=
  let is_e h := match Constr.Unsafe.kind e with
                | Constr.Unsafe.Var x => Ident.equal x h
                | _ => false
                end in
  let in_context :=
    List.exist
      (fun x =>
        match x with
        | (h, None, t) =>
            if is_e h then false
            else if is_proposition t then occurs side t
            else false
        | (_, Some _, _) => false
        end)
      (Control.hyps ()) in
  if in_context
  then true
  else if is_proposition (Control.goal ()) then occurs side (Control.goal ()) else false.

Ltac2 leibniz_either_everywhere (e : preterm) :=
  Control.enter (fun () =>
    Local.check_preterm "leibniz?" e;
    let c := constr:($preterm:e) in
    match sides c with
    | (_, a, b) =>
        if occurs_somewhere c a
        then leibniz_everywhere (Some Std.LTR) e
        else if occurs_somewhere c b
        then leibniz_everywhere (Some Std.RTL) e
        else
          Local.refuse [says "leibniz?: neither "; Message.of_constr a; says " nor ";
                        Message.of_constr b;
                        says " occurs anywhere, neither in the context nor in the goal"]
    end).

Ltac2 leibniz_either_steps (steps : preterm list) (place : (ident list * bool) option) :=
  match steps with
  | _ :: [] =>
      Local.refuse [says "leibniz?: a single equation is written with leibniz, its direction shown"]
  | _ => ()
  end;
  List.iter
    (fun e =>
      match place with
      | Some (hypotheses, goal) => leibniz_either_named e hypotheses goal
      | None => leibniz_either_everywhere e
      end)
    steps.

#[global]
Ltac2 Notation "leibniz?" steps(list1(preterm, ","))
  "in" hypotheses(opt(list1(context_name, ","))) goal(opt(seq("|-", "*"))) everywhere(opt("*")) :=
  leibniz_either_steps steps (leibniz_place hypotheses goal everywhere).
