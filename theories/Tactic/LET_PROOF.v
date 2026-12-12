(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Constr Control Fresh Std.

(* let proof <p> := <e>                     pose proof (<e>) as <p>
 * let proof <p> : <T> := <e>               pose proof (<e> : <T>) as <p>
 *
 * [:=] reads "is defined as", as in [Definition]: the binding is neither an
 * equation to be proved nor an assignment. [let proof] adds <e> as a
 * hypothesis, its type alone, named by <p> or destructured by it.
 *
 * A name already in the context is shadowed, not refused:
 *
 *   let proof h : A -> Falsum := h    retypes [h] in place, by [change]
 *   let proof h := h                  drops the body of [h], by [clearbody]
 *   let proof h := lemma h            binds [h] to the result
 *
 * With the same name on the right, [h] stays where it is: [let proof] may
 * give it a new type, which must be convertible with the old, and then
 * drops its body, so that [h] becomes a hypothesis; it does nothing to a
 * hypothesis already of that type. Otherwise the old [h] is replaced: gone
 * from the context, and, if it was a definition, written out in the new
 * body where it was mentioned. When another hypothesis depends on the old
 * [h], nothing happens and [clear] says which.
 *
 * Declared at level 5 beside Ltac2's own [let <x> := <v> in <e>], which
 * these notations shadow: in a proof, and in any file importing this one,
 * Ltac2's [let ... in] no longer parses. <T> and <e> are terms at level
 * 200, so that neither an application nor an operator needs parentheses.
 * When <T> is given, <e> is read against it, so
 * [let proof h : A \Disjunction B := a \disj _] finds the side left open. The type
 * is written before [:=] only: a cast at the top of <e> is refused.
 *)

(* The helpers come first: they use Ltac2's [let ... in], which the
 * notations below take over.
 *)

Ltac2 drop_body (x : ident) :=
  Control.once_plus (fun () => Std.clearbody [x]) (fun _ => ()).

Ltac2 pose_proof (e : constr) (x : ident) :=
  Std.specialize (e, Std.NoBindings) (Some (Std.IntroNaming (Std.IntroIdentifier x))).

(* [let proof h := h] keeps the name and drops the body: [clearbody] leaves
 * every hypothesis that mentions [h] valid, where a replacement would have
 * to clear [h] and so refuse. On a hypothesis with no body it does nothing.
 *)
Ltac2 let_proof (h : ident) (e : constr) :=
  if Local.in_context h
  then
    if Constr.equal e (Control.hyp h)
    then drop_body h
    else (let y := Fresh.in_goal h in pose_proof e y; Auxiliary.shadow_with h y)
  else pose_proof e h.

Ltac2 let_proof_typed (h : ident) (t : constr) (e : constr) :=
  if Local.in_context h
  then
    if Constr.equal e (Control.hyp h)
    then (Auxiliary.retype "let proof" e h t; drop_body h)
    else (let y := Fresh.in_goal h in pose_proof constr:($e : $t) y; Auxiliary.shadow_with h y)
  else pose_proof constr:($e : $t) h.

(* <T> and <e> arrive unread, so that [Local.checked] can read them twice;
 * <T> is read first, and <e> against it.
 *)
Ltac2 typed_proof (who : string) (t : unit -> constr) (e : preterm) : constr :=
  let t := Local.checked who t in
  let e := Auxiliary.value who (Auxiliary.read_as who t e) in
  constr:($e : $t).

Ltac2 let_proof_typed_read (h : ident) (t : unit -> constr) (e : preterm) :=
  let t := Local.checked "let proof" t in
  let_proof_typed h t (Auxiliary.value "let proof" (Auxiliary.read_as "let proof" t e)).

(* The intro-pattern forms are declared before the name forms: of two rules
 * that both accept a bare name, the later one is tried first, and a name
 * must reach the helpers that know how to shadow.
 *)
#[global]
Ltac2 Notation "let" "proof" p(intropattern) ":=" e(thunk(lconstr)) : 5 :=
  Control.enter (fun () =>
    Std.specialize (Auxiliary.value "let proof" e, Std.NoBindings) (Some p)).

#[global]
Ltac2 Notation "let" "proof" p(intropattern) ":" t(thunk(lconstr)) ":=" e(lpreterm) : 5 :=
  Control.enter (fun () =>
    Std.specialize (typed_proof "let proof" t e, Std.NoBindings) (Some p)).

#[global]
Ltac2 Notation "let" "proof" h(ident) ":=" e(thunk(lconstr)) : 5 :=
  Control.enter (fun () => let_proof h (Auxiliary.value "let proof" e)).

#[global]
Ltac2 Notation "let" "proof" h(ident) ":" t(thunk(lconstr)) ":=" e(lpreterm) : 5 :=
  Control.enter (fun () => let_proof_typed_read h t e).

