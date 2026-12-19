(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.LEIBNIZ.
From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Conditional.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Array Bool Constr Control Int List Message Std.

#[local]
Unset Elimination Schemes.

(* Things equal to the same thing are equal to one another: a chain of
 * relations, each step written with the formula it reaches and its reason.
 *
 *   euclid <a>
 *     = <b>   per <reasons>
 *     < <c>   per <reasons>          closes the goal <a> < <c>
 *
 *   euclid <a>
 *     = <b>   per <reasons>
 *     < <c>   per <reasons>
 *     |- <p>                         adds <a> < <c> to the context as <p>
 *
 * Inside a term it is a term, the proof of what the chain states:
 * [let proof h : a = c := euclid a = b per j = c per k], [ipso (euclid ...)].
 *
 * A step opens with a relation:
 *
 *   =                the equality, which stands with every other relation
 *   <  <=            an order and the order with equality: the relation the
 *                    step's reason proves, which has to be a strict order
 *                    by an instance, and its reflexive closure
 *   >  >=            the same two, the chain going down
 *   ->  \Biconditional          between propositions
 *   a relation that declares its steps where it is defined, as the order of
 *   a lattice does for [ [= ] and [ [[ ]
 *
 * A chain goes one way: [>] and [>=] stand together and with [=] alone. It
 * states [=] when every step does; over an order, the strict order when one
 * step does, and the order with equality otherwise; over propositions,
 * [<->] when every step does, and [->] otherwise. A chain that states
 * [a < c] also closes the goal [a <= c], and one that states [a \Biconditional c] the
 * goal [a -> c].
 *
 * <reasons> of a step with [=] is one reason, or several separated by commas
 * and used in turn:
 *
 *   <j>             the equation <j> proves, one of its sides replaced by
 *                   the other in the formula before
 *   definitionem    the two formulas are the same by computation; it stands
 *                   alone
 *
 * Such a step holds when the formula before it, rewritten by its reasons, is
 * the formula written: the two are compared as written, nothing reduced. A
 * single <j> that proves the step itself, up to computation, holds as well.
 * An equation is read as written, its left side replaced by its right, and
 * the other way round where that reading does not give the step: the
 * formula a step reaches is written, so the direction is no choice left to
 * the tactic.
 * A step with any other relation takes that one form only: its reason is
 * the proof of the step.
 *
 * Two steps of one relation join by its transitivity, found as an instance
 * of [Transitive]; [<] and [<=] join into [<], [->] and [<->] into [->],
 * and two relations of their own by a law their file adds to
 * [EUCLID.joins], as [ [= ] and [ [[ ] join into [ [[ ].
 *
 * No parentheses are needed: a formula ends at [per], a reason at the next
 * relation, [,] or [|-]. A formula that holds one of the relations above
 * takes them, the first formula of a chain excepted.
 *
 * Refused: a reason that does not give its step; a formula that is the one
 * before it; a step that turns the chain around; two steps that no law
 * joins; a <p> already in the context; a chain that does not state the
 * goal.
 *
 * Nothing anywhere may be named [euclid], [per] or [definitionem].
 *)

Module EUCLID. (* EUCLID *)

(* The relation a step opens with: one of the symbols whose relation is read
 * off the step's reason, [->], [<->], or a relation given as it is.
 *)
(* EUCLID.Relation *)
Inductive Relation (A : \Universe) : \Universe :=
  | Equal         : Relation A
  | Less          : Relation A
  | LessEqual     : Relation A
  | Greater       : Relation A
  | GreaterEqual  : Relation A
  | Conditional   : Relation A
  | Biconditional : Relation A
  | Related       : \forall (_ : \forall (_ : A) (_ : A), \Prop), Relation A.

#[global]
Arguments Equal {A}.
#[global]
Arguments Less {A}.
#[global]
Arguments LessEqual {A}.
#[global]
Arguments Greater {A}.
#[global]
Arguments GreaterEqual {A}.
#[global]
Arguments Conditional {A}.
#[global]
Arguments Biconditional {A}.
#[global]
Arguments Related {A} _.

(* One reason of a step, as it was written. *)
(* EUCLID.Reason *)
Inductive Reason : \Universe :=
  | Proof       : \forall {P : \Prop} (_ : P), Reason
  | Computation : Reason.

(* What follows a [per]: the reasons of the step it closes, then the steps
 * after it, each with its relation and its formula.
 *)
(* EUCLID.Tail *)
Inductive Tail (A : \Universe) : \Universe :=
  | Last : \forall (_ : Reason), Tail A
  | More : \forall (_ : Reason) (_ : Tail A), Tail A
  | Step : \forall (_ : Reason) (_ : Relation A) (_ : A) (_ : Tail A), Tail A.

#[global]
Arguments Last {A} _.
#[global]
Arguments More {A} _ _.
#[global]
Arguments Step {A} _ _ _ _.

(* A chain as it was written, before any proof: the first formula, the
 * first step, and the rest. Every formula has the one type [A].
 *)
(* EUCLID.Chain *)
Inductive Chain : \Universe :=
  | Start : \forall {A : \Universe} (_ : A) (_ : Relation A) (_ : A) (_ : Tail A), Chain.

End EUCLID. (* EUCLID *)

#[global]
Notation "j" := (EUCLID.Proof j)
  (in custom euclid_reason at level 69, j constr at level 69, only parsing).
(* At the level of the one above, so that the word is read before a term is
 * tried.
 *)
#[warnings="-closed-notation-not-level-0"]
#[global]
Notation "'definitionem'" := EUCLID.Computation
  (in custom euclid_reason at level 69, only parsing).

#[global]
Notation "r" := (EUCLID.Last r)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69, only parsing).
#[global]
Notation "r , t" := (EUCLID.More r t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  t custom euclid_tail at level 100, only parsing).
#[global]
Notation "r = b 'per' t" := (EUCLID.Step r EUCLID.Equal b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 69, t custom euclid_tail at level 100, only parsing).
#[global]
Notation "r < b 'per' t" := (EUCLID.Step r EUCLID.Less b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 69, t custom euclid_tail at level 100, only parsing).
#[global]
Notation "r <= b 'per' t" := (EUCLID.Step r EUCLID.LessEqual b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 69, t custom euclid_tail at level 100, only parsing).
#[global]
Notation "r > b 'per' t" := (EUCLID.Step r EUCLID.Greater b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 69, t custom euclid_tail at level 100, only parsing).
#[global]
Notation "r >= b 'per' t" := (EUCLID.Step r EUCLID.GreaterEqual b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 69, t custom euclid_tail at level 100, only parsing).
(* A formula of these two is a proposition and may hold a relation or a
 * connective below the step's own, as the levels of [->] and [<->] allow.
 *)
#[global]
Notation "r -> b 'per' t" := (EUCLID.Step r EUCLID.Conditional b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 98, t custom euclid_tail at level 100, only parsing).
#[global]
Notation "r <-> b 'per' t" := (EUCLID.Step r EUCLID.Biconditional b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
  b constr at level 94, t custom euclid_tail at level 100, only parsing).

#[global]
Notation "x = y 'per' t" := (EUCLID.Start x EUCLID.Equal y t)
  (only parsing).
#[global]
Notation "x < y 'per' t" := (EUCLID.Start x EUCLID.Less y t)
  (only parsing).
#[global]
Notation "x <= y 'per' t" := (EUCLID.Start x EUCLID.LessEqual y t)
  (only parsing).
#[global]
Notation "x > y 'per' t" := (EUCLID.Start x EUCLID.Greater y t)
  (only parsing).
#[global]
Notation "x >= y 'per' t" := (EUCLID.Start x EUCLID.GreaterEqual y t)
  (only parsing).
#[global]
Notation "x -> y 'per' t" := (EUCLID.Start x EUCLID.Conditional y t)
  (only parsing).
#[global]
Notation "x <-> y 'per' t" := (EUCLID.Start x EUCLID.Biconditional y t)
  (only parsing).

(* The law that joins two steps of one relation,
 * [\forall {A : \Universe} {R : A -> A -> \Prop} {T : Transitive R} (x : A) (y : A)
 * (z : A), R x y -> R y z -> R x z], set by the file that states the class;
 * until then no two such steps join.
 *)
Ltac2 mutable transitivity : unit -> constr option := fun () => None.

(* What a step with an order is read by, and the laws that join two such
 * steps: the class of strict orders, the reflexive closure, the
 * transitivity of the closure, the two laws by which a strict step absorbs
 * one with equality, and the law that weakens a strict statement.
 *)
Ltac2 Type order_laws := {
  strict_order : constr;
  closure : constr;
  closed_transitivity : constr;
  left_absorption : constr;
  right_absorption : constr;
  inclusion : constr }.

(* Set by the file that proves them; until then a step with an order is
 * refused.
 *)
Ltac2 mutable orders : unit -> order_laws option := fun () => None.

(* The laws that join a step of one relation with a step of another, each
 * as the function from the proofs of the two steps to the proof of the step
 * they give; a file adds its own with
 * [#[global] Ltac2 Set EUCLID.joins as known].
 *)
Ltac2 mutable joins : unit -> (constr -> constr -> constr) list := fun () => [].

Ltac2 says (s : string) : message := Message.of_string s.

Ltac2 Type relation :=
  [ Equal | Less | LessEqual | Greater | GreaterEqual | Conditional | Biconditional
  | Related (constr) ].

Ltac2 Type reason := [ Proved (constr) | Computation ].

Ltac2 malformed (c : constr) :=
  Local.refuse [says "euclid: "; Message.of_constr c; says " is not a chain as euclid reads one"].

(* The constructor at the head of <c> and what it is applied to. *)
Ltac2 taken_apart (c : constr) : constr * constr array :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App head arguments => (head, arguments)
  | _ => (c, Array.make 0 c)
  end.

Ltac2 read_relation (c : constr) : relation :=
  let (head, arguments) := taken_apart c in
  if Constr.equal head constr:(@EUCLID.Equal) then Equal
  else if Constr.equal head constr:(@EUCLID.Less) then Less
  else if Constr.equal head constr:(@EUCLID.LessEqual) then LessEqual
  else if Constr.equal head constr:(@EUCLID.Greater) then Greater
  else if Constr.equal head constr:(@EUCLID.GreaterEqual) then GreaterEqual
  else if Constr.equal head constr:(@EUCLID.Conditional) then Conditional
  else if Constr.equal head constr:(@EUCLID.Biconditional) then Biconditional
  else if Constr.equal head constr:(@EUCLID.Related) then Related (Array.get arguments 1)
  else malformed c.

Ltac2 read_reason (c : constr) : reason :=
  let (head, arguments) := taken_apart c in
  if Constr.equal head constr:(@EUCLID.Proof) then Proved (Array.get arguments 1)
  else if Constr.equal head constr:(EUCLID.Computation) then Computation
  else malformed c.

(* The reasons of the step being read, then the steps after it, each with
 * its relation, its formula and its reasons.
 *)
Ltac2 rec read_tail (t : constr) : reason list * (relation * constr * reason list) list :=
  let (head, arguments) := taken_apart t in
  if Constr.equal head constr:(@EUCLID.Last)
  then ([read_reason (Array.get arguments 1)], [])
  else if Constr.equal head constr:(@EUCLID.More)
  then
    let (reasons, steps) := read_tail (Array.get arguments 2) in
    (read_reason (Array.get arguments 1) :: reasons, steps)
  else if Constr.equal head constr:(@EUCLID.Step)
  then
    let (reasons, steps) := read_tail (Array.get arguments 4) in
    ([read_reason (Array.get arguments 1)],
      (read_relation (Array.get arguments 2), Array.get arguments 3, reasons) :: steps)
  else malformed t.

(* The type of the formulas, the first formula, and the steps. *)
Ltac2 read_chain (c : constr) : constr * constr * (relation * constr * reason list) list :=
  let (head, arguments) := taken_apart c in
  if Constr.equal head constr:(@EUCLID.Start)
  then
    let (reasons, steps) := read_tail (Array.get arguments 4) in
    (Array.get arguments 0, Array.get arguments 1,
      (read_relation (Array.get arguments 2), Array.get arguments 3, reasons) :: steps)
  else malformed c.

Ltac2 at_step (index : int) : message :=
  Message.concat (says "euclid, step ") (Message.concat (Message.of_int index) (says ": ")).

Ltac2 reason_message (r : reason) : message :=
  match r with
  | Proved j => Message.of_constr j
  | Computation => says "definitionem"
  end.

Ltac2 rec reasons_message (reasons : reason list) : message :=
  match reasons with
  | [] => says ""
  | [r] => reason_message r
  | r :: rest =>
      Message.concat (reason_message r) (Message.concat (says ", ") (reasons_message rest))
  end.

(* The type and the two sides of the equation <j> proves. *)
Ltac2 equation_of (index : int) (j : constr) : constr * constr * constr :=
  let t := Constr.type j in
  let refuse (rest : message) :=
    Local.refuse [at_step index; Message.of_constr j; says " proves "; Message.of_constr t; rest] in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App head arguments =>
      if Bool.and (Auxiliary.is_equality head) (Int.equal (Array.length arguments) 3)
      then (Array.get arguments 0, Array.get arguments 1, Array.get arguments 2)
      else refuse (says ", which is not an equation")
  | Constr.Unsafe.Prod _ _ =>
      refuse
        (Message.concat (says ", a law still waiting for arguments; write ")
          (Message.concat (Message.of_constr j) (says " <arguments>")))
  | _ => refuse (says ", which is not an equation")
  end.

Ltac2 Type outcome := [ Rewritten (constr, constr) | Absent (message) ].

(* <current> with one side of the equation <j> put for the other, and the
 * proof that <current> equals it. The equation is read as written where its
 * left side occurs, and the other way round where only its right side does;
 * where the formula to reach is known, in <wanted>, the reading that reaches
 * it is taken. [Absent] when neither side occurs.
 *)
Ltac2 rewrite_once
  (index : int) (ty : constr) (current : constr) (wanted : constr option) (j : constr) : outcome :=
  let (t, l, r) := equation_of index j in
  let read (forward : bool) : (constr * constr) option :=
    let from := if forward then l else r in
    let to := if forward then r else l in
    match LEIBNIZ.rewritten t from to current with
    | Some (motive, after) =>
        if LEIBNIZ.well_typed motive
        then
          let e := if forward then j else constr:(@Identity.symmetry $t $l $r $j) in
          Some (after, constr:(@Identity.congruence $t $ty $from $to $motive $e))
        else
          Local.refuse [at_step index; says "putting "; Message.of_constr to; says " for ";
                        Message.of_constr from; says " in "; Message.of_constr current;
                        says " does not give a well-typed formula"]
    | None => None
    end in
  let reaches (found : (constr * constr) option) : bool :=
    match found with
    | Some (after, _) =>
        match wanted with
        | Some w => Constr.equal after w
        | None => false
        end
    | None => false
    end in
  let as_written := read true in
  let chosen :=
    match as_written with
    | Some _ =>
        if reaches as_written
        then as_written
        else
          let flipped := read false in
          if reaches flipped then flipped else as_written
    | None => read false
    end in
  match chosen with
  | Some (after, p) => Rewritten after p
  | None =>
      Absent (Message.concat (says "neither side of ")
              (Message.concat (Message.of_constr (Constr.type j))
                (Message.concat (says " occurs in ") (Message.of_constr current))))
  end.

(* <current> rewritten by each reason in turn, with the proof that <left>
 * equals the result. The last reason has to reach <right>.
 *)
Ltac2 rec rewrite_all
  (index : int) (ty : constr) (left : constr) (right : constr) (current : constr)
  (proof : constr option) (reasons : reason list) : outcome :=
  match reasons with
  | [] =>
      match proof with
      | Some p => Rewritten current p
      | None => Absent (says "no reason is given")
      end
  | r :: rest =>
      let wanted :=
        match rest with
        | [] => Some right
        | _ => None
        end in
      let once :=
        match r with
        | Proved j => rewrite_once index ty current wanted j
        | Computation =>
            Local.refuse [at_step index; says "definitionem stands alone, with no other reason"]
        end in
      match once with
      | Rewritten after p =>
          let joined :=
            match proof with
            | Some q => constr:(@Identity.transitivity $ty $left $current $after $q $p)
            | None => p
            end in
          rewrite_all index ty left right after (Some joined) rest
      | Absent m => Absent m
      end
  end.

(* [true] when <j> proves <statement>, up to computation. [once_plus], so
 * that a refusal further on is not taken for this reading having failed.
 *)
Ltac2 proves (j : constr) (statement : constr) : bool :=
  Control.once_plus
    (fun () => let _ := constr:($j : $statement) in true)
    (fun _ => false).

(* <j> as a proof of <statement>, up to computation, as written or the other
 * way round.
 *)
Ltac2 proof_of_step (j : constr) (statement : constr) : constr option :=
  if proves j statement
  then Some j
  else
    Control.once_plus
      (fun () =>
        let flipped := constr:(Identity.symmetry $j) in
        if proves flipped statement then Some flipped else None)
      (fun _ => None).

(* The proof of [<left> = <right>] the reasons give: the rewriting first,
 * which compares as written, and then the one reason taken as the proof of
 * the step itself.
 *)
Ltac2 equal_step
  (index : int) (ty : constr) (left : constr) (right : constr) (reasons : reason list) : constr :=
  let statement := constr:(@Identity $ty $left $right) in
  match reasons with
  | [Computation] =>
      let p := constr:(@Identity.reflexivity $ty $left) in
      if proves p statement
      then p
      else
        Local.refuse [at_step index; Message.of_constr left; says " does not compute to ";
                      Message.of_constr right]
  | _ =>
      let as_written (m : message) :=
        match reasons with
        | [Proved j] =>
            match proof_of_step j statement with
            | Some p => p
            | None =>
                Local.refuse [at_step index; Message.of_constr j; says " does not prove ";
                              Message.of_constr statement; says ": "; m]
            end
        | _ =>
            Local.refuse [at_step index; says "the reasons "; reasons_message reasons;
                          says " do not prove "; Message.of_constr statement; says ": "; m]
        end in
      match rewrite_all index ty left right left None reasons with
      | Rewritten after p =>
          if Constr.equal after right
          then p
          else
            as_written
              (Message.concat (says "they turn the left side into ") (Message.of_constr after))
      | Absent m => as_written m
      end
  end.

(* What is known of two formulas [x] and [y], [x] the lower in an order: an
 * equation; a proof of [S x y] for a strict order [S]; a proof of [R x y]
 * where [R] is the reflexive closure of [S]; a proof of [R x y] for a
 * relation [R] a step named; a proof of [x -> y]; or a proof of [x \Biconditional y].
 *)
Ltac2 Type link :=
  [ Same (constr) | Strict (constr, constr) | Weak (constr, constr, constr)
  | Named (constr, constr) | Implied (constr) | Equated (constr) ].

(* The relation of a link as a function of two formulas, and its proof. *)
Ltac2 relation_of (l : link) : constr :=
  match l with
  | Same _ => constr:(@Identity)
  | Strict s _ => s
  | Weak _ r _ => r
  | Named r _ => r
  | Implied _ => constr:(\fun (a : \Prop) (b : \Prop) . \forall (_ : a), b)
  | Equated _ => constr:(@Biconditional)
  end.

Ltac2 proof_of (l : link) : constr :=
  match l with
  | Same p => p
  | Strict _ p => p
  | Weak _ _ p => p
  | Named _ p => p
  | Implied p => p
  | Equated p => p
  end.

(* <l> with <p> for its proof. *)
Ltac2 with_proof (l : link) (p : constr) : link :=
  match l with
  | Same _ => Same p
  | Strict s _ => Strict s p
  | Weak s r _ => Weak s r p
  | Named r _ => Named r p
  | Implied _ => Implied p
  | Equated _ => Equated p
  end.

Ltac2 the_orders () : order_laws :=
  match orders () with
  | Some laws => laws
  | None => Local.refuse [says "euclid: no order is defined here yet"]
  end.

(* The strict order of which <r> is the reflexive closure, if it is one. The
 * unknown order is made inside the attempt, so that a failed attempt leaves
 * no hole behind.
 *)
Ltac2 closure_base (ty : constr) (r : constr) : constr option :=
  let closure := (the_orders ()).(closure) in
  Control.once_plus
    (fun () =>
      let s := open_constr:(_ : \forall (_ : $ty) (_ : $ty), \Prop) in
      Std.unify r open_constr:($closure $ty $s);
      Some s)
    (fun _ => None).

(* [true] when <s> has an instance of the class of strict orders. *)
Ltac2 is_strict_order (ty : constr) (s : constr) : bool :=
  let class := (the_orders ()).(strict_order) in
  Control.once_plus
    (fun () => let _ := constr:(_ : $class $ty $s) in true)
    (fun _ => false).

(* The step from <low> up to <high> that the one reason proves. The order is
 * read off the reason: what its type applies to two formulas. It has to be
 * a strict order, or the reflexive closure of one, so that [<] is not
 * written for a relation that has a symbol of its own.
 *)
Ltac2 order_step
  (index : int) (ty : constr) (low : constr) (high : constr) (strict : bool)
  (reasons : reason list) : link :=
  let symbol := if strict then "<" else "<=" in
  let j :=
    match reasons with
    | [Proved j] => j
    | _ =>
        Local.refuse [at_step index; says "a step with an order takes one reason, the proof of ";
                      says "the step, and "; reasons_message reasons; says " is not one"]
    end in
  let t := Constr.type j in
  let refuse (rest : message) :=
    Local.refuse [at_step index; Message.of_constr j; says " proves "; Message.of_constr t; rest] in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App head arguments =>
      let n := Array.length arguments in
      if Int.lt n 2
      then refuse (says ", which is no order between two formulas")
      else if Auxiliary.is_equality head
      then refuse (says ", an equation; write the step with =")
      else
        let r :=
          if Int.equal n 2
          then head
          else Constr.Unsafe.make (Constr.Unsafe.App head (Array.sub arguments 0 (Int.sub n 2))) in
        let statement := constr:($r $low $high) in
        if proves j statement
        then
          let no_order (s : constr) :=
            refuse
              (Message.concat (says ", and ")
                (Message.concat (Message.of_constr s)
                  (Message.concat (says " has no instance of ")
                    (Message.concat (Message.of_constr ((the_orders ()).(strict_order)))
                      (says "; write the step with the relation's own symbol"))))) in
          match closure_base ty r with
          | Some s =>
              if strict
              then refuse (says ", an order with equality; write the step with <= or >=")
              else if is_strict_order ty s
              then Weak s r j
              else no_order s
          | None =>
              if is_strict_order ty r
              then
                if strict
                then Strict r j
                else refuse (says ", a strict order; write the step with < or >")
              else no_order r
          end
        else
          refuse
            (Message.concat (says ", which is not ")
              (Message.concat (Message.of_constr low)
                (Message.concat (says (String.concat "" [" "; symbol; " "]))
                  (Message.of_constr high))))
  | _ => refuse (says ", which is no order between two formulas")
  end.

(* The one reason of a step that is neither an equation nor an order, which
 * has to prove <statement>.
 *)
Ltac2 proved_step (index : int) (statement : constr) (reasons : reason list) : constr :=
  match reasons with
  | [Proved j] =>
      if proves j statement
      then j
      else
        Local.refuse [at_step index; Message.of_constr j; says " proves ";
                      Message.of_constr (Constr.type j); says ", which is not ";
                      Message.of_constr statement]
  | _ =>
      Local.refuse [at_step index; says "this step takes one reason, the proof of the step, ";
                    says "and "; reasons_message reasons; says " is not one"]
  end.

(* The relation of the statement <p> proves: its type less the two formulas
 * it ends with.
 *)
Ltac2 relation_proved (p : constr) : constr option :=
  match Constr.Unsafe.kind (Constr.type p) with
  | Constr.Unsafe.App head arguments =>
      let n := Array.length arguments in
      if Int.lt n 2
      then None
      else if Int.equal n 2
      then Some head
      else Some (Constr.Unsafe.make (Constr.Unsafe.App head (Array.sub arguments 0 (Int.sub n 2))))
  | _ => None
  end.

(* The first law of <laws> that takes the two proofs. *)
Ltac2 rec first_join (laws : (constr -> constr -> constr) list) (p : constr) (q : constr)
  : constr option :=
  match laws with
  | [] => None
  | law :: rest =>
      match Control.once_plus (fun () => Some (law p q)) (fun _ => None) with
      | Some t => Some t
      | None => first_join rest p q
      end
  end.

(* What is known of [x] and [z], from what is known of [x] and [y] and of
 * [y] and [z].
 *)
Ltac2 join
  (index : int) (ty : constr) (x : constr) (y : constr) (z : constr) (l1 : link) (l2 : link)
  : link :=
  let carried_down (r : constr) (e : constr) (p : constr) : constr :=
    constr:(@Identity.Leibniz $ty $y $x (\fun (w : $ty) . $r w $z)
              (@Identity.symmetry $ty $x $y $e) $p) in
  let carried_up (r : constr) (p : constr) (e : constr) : constr :=
    constr:(@Identity.Leibniz $ty $y $z (\fun (w : $ty) . $r $x w) $e $p) in
  let unjoined () :=
    Local.refuse [at_step index; says "the step does not join the ones before it: the ";
                  says "two relations are not one, or it has no Transitive instance"] in
  let by_law (build : order_laws -> constr) : constr :=
    let laws := the_orders () in
    Control.once_plus (fun () => build laws) (fun _ => unjoined ()) in
  let transitive (r : constr) (p : constr) (q : constr) : constr option :=
    match transitivity () with
    | Some law =>
        Control.once_plus
          (fun () => Some constr:($law $ty $r _ $x $y $z $p $q))
          (fun _ => None)
    | None => None
    end in
  let apart () :=
    Local.refuse [at_step index; says "the step does not join the ones before it: no law ";
                  says "takes a step of "; Message.of_constr (relation_of l1);
                  says " and one of "; Message.of_constr (relation_of l2)] in
  match l1 with
  | Same e1 =>
      match l2 with
      | Same e2 => Same constr:(@Identity.transitivity $ty $x $y $z $e1 $e2)
      | _ => with_proof l2 (carried_down (relation_of l2) e1 (proof_of l2))
      end
  | Strict s p =>
      match l2 with
      | Same e => Strict s (carried_up s p e)
      | Strict _ q =>
          match transitive s p q with
          | Some t => Strict s t
          | None => unjoined ()
          end
      | Weak _ _ q =>
          Strict s (by_law (fun laws =>
            let law := laws.(right_absorption) in constr:($law $ty $s _ $x $y $z $p $q)))
      | _ => apart ()
      end
  | Weak s r p =>
      match l2 with
      | Same e => Weak s r (carried_up r p e)
      | Strict _ q =>
          Strict s (by_law (fun laws =>
            let law := laws.(left_absorption) in constr:($law $ty $s _ $x $y $z $p $q)))
      | Weak _ _ q =>
          Weak s r (by_law (fun laws =>
            let law := laws.(closed_transitivity) in constr:($law $ty $s _ $x $y $z $p $q)))
      | _ => apart ()
      end
  | Named r p =>
      match l2 with
      | Same e => Named r (carried_up r p e)
      | Named _ q =>
          match transitive r p q with
          | Some t => Named r t
          | None =>
              match first_join (joins ()) p q with
              | Some t =>
                  match relation_proved t with
                  | Some joined => Named joined t
                  | None => apart ()
                  end
              | None => apart ()
              end
          end
      | _ => apart ()
      end
  | Implied p =>
      match l2 with
      | Same e => Implied (carried_up (relation_of l1) p e)
      | Implied q => Implied constr:(@Conditional.Law.transitivity $x $y $z $p $q)
      | Equated q =>
          Implied constr:(@Conditional.Law.transitivity $x $y $z $p
                            (@Biconditional.Law.forward.elimination $y $z $q))
      | _ => apart ()
      end
  | Equated p =>
      match l2 with
      | Same e => Equated (carried_up (relation_of l1) p e)
      | Implied q =>
          Implied constr:(@Conditional.Law.transitivity $x $y $z
                            (@Biconditional.Law.forward.elimination $x $y $p) $q)
      | Equated q => Equated constr:(@Biconditional.Law.transitivity $x $y $z $p $q)
      | _ => apart ()
      end
  end.

Ltac2 Type direction := [ Undetermined | Ascending | Descending ].

(* The statement the chain proves and its proof; with them, where the
 * statement is a strict order or a biconditional, the weaker statement, the
 * order with equality or the conditional, and its proof.
 *)
Ltac2 derive (c : constr) : constr * constr * (constr * constr) option :=
  let (ty, first, steps) := read_chain c in
  let turned (index : int) :=
    Local.refuse [at_step index; says "the step turns the chain around; > and >= stand ";
                  says "together, and with no other relation but ="] in
  let propositions (index : int) (symbol : string) :=
    if Constr.equal ty constr:(\Prop)
    then ()
    else
      Local.refuse [at_step index; says symbol; says " stands between propositions, and the ";
                    says "formulas here are of the type "; Message.of_constr ty] in
  let rec go (index : int) (current : constr) (way : direction) (known : link option)
            (steps : (relation * constr * reason list) list)
    : constr * direction * link option :=
    match steps with
    | [] => (current, way, known)
    | (symbol, next, reasons) :: rest =>
        if Constr.equal current next
        then
          Local.refuse [at_step index; says "the formula "; Message.of_constr next;
                        says " is the one before it"]
        else
          let upward (made : unit -> link) : direction * link option :=
            match way with
            | Descending => turned index
            | _ =>
                let l := made () in
                (Ascending,
                  Some (match known with
                        | Some k => join index ty first current next k l
                        | None => l
                        end))
            end in
          let downward (strict : bool) : direction * link option :=
            match way with
            | Ascending => turned index
            | _ =>
                let l := order_step index ty next current strict reasons in
                let below :=
                  match known with
                  | Some (Same e) =>
                      match way with
                      | Undetermined =>
                          Some (Same constr:(@Identity.symmetry $ty $first $current $e))
                      | _ => known
                      end
                  | _ => known
                  end in
                (Descending,
                  Some (match below with
                        | Some k => join index ty next current first l k
                        | None => l
                        end))
            end in
          let (way', known') :=
            match symbol with
            | Equal =>
                let e := equal_step index ty current next reasons in
                match way with
                | Descending =>
                    let back := Same constr:(@Identity.symmetry $ty $current $next $e) in
                    (way,
                      Some (match known with
                            | Some k => join index ty next current first back k
                            | None => back
                            end))
                | _ =>
                    (way,
                      Some (match known with
                            | Some k => join index ty first current next k (Same e)
                            | None => Same e
                            end))
                end
            | Less => upward (fun () => order_step index ty current next true reasons)
            | LessEqual => upward (fun () => order_step index ty current next false reasons)
            | Greater => downward true
            | GreaterEqual => downward false
            | Related r =>
                upward (fun () =>
                  Named r (proved_step index constr:($r $current $next) reasons))
            | Conditional =>
                upward (fun () =>
                  propositions index "->";
                  Implied (proved_step index constr:(\forall (_ : $current), $next) reasons))
            | Biconditional =>
                upward (fun () =>
                  propositions index "<->";
                  Equated (proved_step index constr:(@Biconditional $current $next) reasons))
            end in
          go (Int.add index 1) next way' known' rest
    end in
  let (final, way, known) := go 1 first Undetermined None steps in
  let (low, high) :=
    match way with
    | Descending => (final, first)
    | _ => (first, final)
    end in
  match known with
  | None => malformed c
  | Some (Same e) => (constr:(@Identity $ty $first $final), e, None)
  | Some (Strict s p) =>
      let weaker :=
        match orders () with
        | Some laws =>
            let closure := laws.(closure) in
            let inclusion := laws.(inclusion) in
            Some (constr:($closure $ty $s $low $high), constr:($inclusion $ty $s $low $high $p))
        | None => None
        end in
      (constr:($s $low $high), p, weaker)
  | Some (Weak _ r p) => (constr:($r $low $high), p, None)
  | Some (Named r p) => (constr:($r $first $final), p, None)
  | Some (Implied p) => (constr:(\forall (_ : $first), $final), p, None)
  | Some (Equated p) =>
      (constr:(@Biconditional $first $final), p,
        Some (constr:(\forall (_ : $first), $final),
              constr:(@Biconditional.Law.forward.elimination $first $final $p)))
  end.

(* The goal closed by the chain's proof, or by the proof of the weaker
 * statement. The proof goes in without a cast, which
 * [let proof h : T := euclid ...] would refuse at the top of its value.
 *)
Ltac2 close (statement : constr) (proof : constr) (weaker : (constr * constr) option) :=
  let goal := Control.goal () in
  let fits (p : constr) : bool :=
    Control.once_plus (fun () => Control.refine (fun () => p); true) (fun _ => false) in
  if fits proof
  then ()
  else
    let refuse () :=
      Local.refuse [says "euclid: the chain proves "; Message.of_constr statement;
                    says ", but the goal is "; Message.of_constr goal] in
    match weaker with
    | Some (_, p) => if fits p then () else refuse ()
    | None => refuse ()
    end.

Ltac2 euclid_term (c : unit -> constr) :=
  let (statement, proof, weaker) := derive (Local.checked "euclid" c) in
  close statement proof weaker.

Ltac2 euclid_tactic (c : unit -> constr) (name : Std.intro_pattern option) :=
  Control.enter (fun () =>
    let (statement, proof, weaker) := derive (Local.checked "euclid" c) in
    match name with
    | Some p =>
        Auxiliary.must_be_new "euclid" p;
        Std.specialize (constr:($proof : $statement), Std.NoBindings) (Some p)
    | None => close statement proof weaker
    end).

(* [ltac2:] is what lets a term run the steps: it opens a goal, the tactic
 * builds the proof, and the proof is the term.
 *)
#[global]
Notation "'euclid' c" := (ltac2:(euclid_term (fun () => constr:($preterm:c))))
  (only parsing).

(* One notation with the name optional: two that open with the same chain
 * cannot be told apart by the parser.
 *)
#[global]
Ltac2 Notation "euclid" c(thunk(lconstr)) name(opt(seq("|-", intropattern))) :=
  euclid_tactic c name.
