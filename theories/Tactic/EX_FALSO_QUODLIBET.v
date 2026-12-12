(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Constr Control Ind Int Message Std.

(* Ex falso quodlibet: from what cannot exist, anything.
 *
 *   ex <H> quodlibet    <H> : Falsum |- any goal
 *   ex <H> quodlibet    <H> : <a> = <b> |- any goal, <a> and <b> built by two
 *                       different constructors, as [discriminate <H>]
 *
 * Closes the goal outright, whatever its sort, [Prop] or [Type]; <H> is a
 * hypothesis or any term, parenthesised when it is an application. Rocq's
 * [exfalso] is another step: it turns the goal into [Falsum] and leaves it to
 * be proved, where this one needs the proof in hand.
 *
 * The type of <H> is computed first, a definition standing for what it is
 * defined as, and the context is left as it was. It is then either an
 * inductive with no constructor -- [Falsum] for a proposition, [Empty] for
 * a type, the same principle at two sorts; this layer sits below both and
 * names neither -- or an equation [<a> = <b>] whose sides compute to terms
 * that two different constructors build, at the head or at any depth below
 * it, which no proof can be. Anything else is refused: an equation that
 * needs a case analysis to be seen as impossible, and a function such as
 * [\neg A], to be applied first: [ex (<H> <argument>) quodlibet].
 *
 * A type with no constructor closes the goal by
 * [match <H> return <goal> with end], which has no branch to write.
 *)

Ltac2 has_no_constructor (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Ind inductive _ => Int.equal (Ind.nconstructors (Ind.data inductive)) 0
  | _ => false
  end.

Ltac2 ex_refuse (m : string) :=
  Control.zero
    (Tactic_failure
      (Some
        (Message.concat
          (Message.of_string "ex quodlibet: the premise is ")
          (Message.of_string m)))).

Ltac2 ex_quodlibet (h : unit -> constr) :=
  Control.enter (fun () =>
    let h := Local.checked "ex quodlibet" h in
    let t := Std.eval_hnf (Constr.type h) in
    let neither () :=
      ex_refuse "neither an empty type nor an identity between distinct constructors" in
    if has_no_constructor t
    then
      Control.refine (fun () =>
        let goal := Control.goal () in
        constr:(match $h return $goal with end))
    else if Auxiliary.is_equation t
    then
      Control.once_plus
        (fun () =>
          Std.discriminate false (Some (Std.ElimOnConstr (fun () => (h, Std.NoBindings)))))
        (fun _ => neither ())
    else
      match Constr.Unsafe.kind t with
      | Constr.Unsafe.Prod _ _ => ex_refuse "a function, to be applied first"
      | _ => neither ()
      end).

#[global]
Ltac2 Notation "ex" h(thunk(constr)) "quodlibet" :=
  ex_quodlibet h.
