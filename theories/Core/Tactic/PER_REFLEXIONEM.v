(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Falsum.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Deduction.Verum.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Array Constr Control Fresh Int Message Std Unification.

(* Per reflexionem: a statement proved by computing the test that decides it.
 *
 *   per reflexionem <law>     the law is <law>
 *   per reflexionem? <law>    as [per reflexionem <law>], and where it
 *                             refuses, the goal is left as it was, with no
 *                             error
 *
 * A law of reflection is a biconditional with a test on its left side and
 * the statement that the test decides on its right side:
 *
 *   \forall ..., f x1 ... xn = true \Biconditional P x1 ... xn
 *   \forall ..., Assert (f x1 ... xn) \Biconditional P x1 ... xn
 *
 * The goal is [P a1 ... an] or [\neg P a1 ... an], and the test [f a1 ... an]
 * is computed. [P a1 ... an] is closed where the test holds, and
 * [\neg P a1 ... an] where it fails. Refused: a statement whose test fails, a
 * negation whose test holds, and a test that computes to neither, as a test
 * on a variable does.
 *
 * In general the left side is an equation, a proposition that a value decides, or another
 * proposition. An equation holds where its sides compute to the same term and fails where
 * they compute to two different constructors. A proposition that a value decides, as
 * [Assert b] is decided by [b], holds where that value computes to the one its file names
 * and fails where it computes to the other. Another proposition holds where it computes
 * to [\Verum] and fails where it computes to [\Falsum].
 *
 * <law> is a law by name, a law put to arguments in parentheses, or a name
 * of the context; a law that takes a proof before its statement is written
 * with that proof. Its right side becomes the goal, or the statement under
 * [\neg], for some values of its binders, or is a statement that computes to
 * the goal.
 *)

Ltac2 Type exn ::= [ Not_a_biconditional | Binders (int) | Unfixed ].

Ltac2 Type verdict := [ Holds | Fails | Neither ].

Ltac2 says (s : string) : message := Message.of_string s.

Ltac2 refuse (m : string) :=
  Local.refuse [says "per reflexionem: "; says m].

Ltac2 head (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f _ => f
  | _ => t
  end.

Ltac2 is_constructor (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => true
  | _ => false
  end.

(* The two sides of <t> when it is a biconditional as written. *)
Ltac2 sides (t : constr) : (constr * constr) option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f args =>
      if Constr.equal f constr:(@Biconditional)
      then Some (Array.get args 0, Array.get args 1)
      else None
  | _ => None
  end.

(* The statement under [\neg] when <t> is a negation as written. *)
Ltac2 negated (t : constr) : constr option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f args =>
      if Constr.equal f constr:(Negation)
      then Some (Array.get args 0)
      else None
  | _ => None
  end.

(* The number of binders in front of the statement of a law of type <t>,
 * which has to be a biconditional as written.
 *)
Ltac2 rec binders (n : int) (t : constr) : int :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ body => binders (Int.add n 1) body
  | _ =>
      match sides t with
      | Some _ => n
      | None => Control.zero Not_a_biconditional
      end
  end.

(* <law> put to <n> holes. *)
Ltac2 rec applied (law : preterm) (n : int) : preterm :=
  if Int.equal n 0 then law else applied preterm:($preterm:law _) (Int.sub n 1).

(* <law>, which has <n> binders, with those binders fixed so that its right
 * side is <statement>, and its left side; [None] when no values of the
 * binders make it so, or when a binder is left without a value. The law is
 * typed against a biconditional with <statement> on its right, so that the
 * statement fixes the types before an instance of a class is looked for. A
 * law that does not fit is given up through [Control.zero], which undoes
 * the holes and the constraints that its typing made.
 *)
Ltac2 reflecting (law : preterm) (n : int) (statement : constr) : (constr * constr) option :=
  Control.once_plus
    (fun () =>
      let t := open_constr:(Biconditional _ $statement) in
      let instance :=
        Constr.Pretype.pretype
          Constr.Pretype.Flags.open_constr_flags_with_tc
          (Constr.Pretype.expected_oftype t)
          (applied law n) in
      if Constr.has_evar instance
      then Control.zero Unfixed
      else
        match sides (Constr.type instance) with
        | Some (left, _) => Some (instance, left)
        | None => Control.zero Unfixed
        end)
    (fun _ => None).

(* <t> computed until a constructor or a term that computes no further
 * stands at its head, as the comparison of two types computes. [Std.eval_hnf]
 * reaches the same term many times slower.
 *)
Ltac2 weak_head (t : constr) : constr :=
  Std.eval_lazy
    { Std.rStrength := Std.Head; Std.rBeta := true; Std.rMatch := true; Std.rFix := true;
      Std.rCofix := true; Std.rZeta := true; Std.rDelta := true; Std.rConst := [] }
    t.

(* The propositions that a value decides, each with its head, the value at which it holds
 * and the proof of that, the value at which it fails and the refutation of that. The
 * deciding value is the last argument. A file that declares such a proposition adds it
 * with [#[global] Ltac2 Set PER_REFLEXIONEM.decided as known].
 *)
Ltac2 mutable decided : unit -> (constr * constr * constr * constr * constr) list :=
  fun () => [].

(* The entry of [decided] whose head is <f>. *)
Ltac2 rec decision (f : constr) (known : (constr * constr * constr * constr * constr) list)
  : (constr * constr * constr * constr) option :=
  match known with
  | [] => None
  | entry :: rest =>
      let (head, yes, proof, no, refutation) := entry in
      if Constr.equal f head then Some (yes, proof, no, refutation) else decision f rest
  end.

(* What the test <left> computes to, and <left> as computed: an equation
 * with each side computed to its head, a proposition that a value decides at that value
 * as computed, or the proposition computed to its head.
 *)
Ltac2 computed (left : constr) : verdict * constr :=
  let proposition () :=
    let v := weak_head left in
    if Constr.equal v constr:(\Verum)
    then (Holds, v)
    else if Constr.equal v constr:(\Falsum) then (Fails, v) else (Neither, v) in
  match Constr.Unsafe.kind left with
  | Constr.Unsafe.App f args =>
      if Constr.equal f constr:(@Identity)
      then
        let x := weak_head (Array.get args 1) in
        let y := weak_head (Array.get args 2) in
        let t := Constr.Unsafe.make (Constr.Unsafe.App f [| Array.get args 0; x; y |]) in
        if Bool.neg (if is_constructor (head x) then is_constructor (head y) else false)
        then (Neither, t)
        else if Bool.neg (Constr.equal (head x) (head y))
        then (Fails, t)
        else if Unification.conv_full x y
        then (Holds, t)
        else (Neither, t)
      else
        match decision f (decided ()) with
        | Some (yes, _, no, _) =>
            let last := Int.sub (Array.length args) 1 in
            let v := weak_head (Array.get args last) in
            let put (x : constr) :=
              let a := Array.copy args in
              Array.set a last x;
              Constr.Unsafe.make (Constr.Unsafe.App f a) in
            if Constr.equal v yes
            then (Holds, put yes)
            else if Constr.equal v no then (Fails, put no) else (Neither, left)
        | None => proposition ()
        end
  | _ => proposition ()
  end.

Ltac2 neither () :=
  refuse "the test does not compute to true or to false".

(* <rule>, an elimination of the biconditional <instance>, put to <premise>.
 * The term is built as it stands and typed when the proof ends, so that the
 * tactic computes the test once.
 *)
Ltac2 eliminated (rule : constr) (instance : constr) (premise : constr) : constr :=
  match sides (Constr.type instance) with
  | Some (left, right) =>
      Constr.Unsafe.make (Constr.Unsafe.App rule [| left; right; instance; premise |])
  | None => Control.zero Not_a_biconditional
  end.

(* Closes the goal, the right side of <instance>: <left> holds by
 * [Identity.reflexivity], by the proof [decided] names or by [\verum] where the test
 * computes so.
 *)
Ltac2 affirm (instance : constr) (left : constr) :=
  let proof :=
    match Constr.Unsafe.kind left with
    | Constr.Unsafe.App f args =>
        if Constr.equal f constr:(@Identity)
        then
          let y := Array.get args 2 in
          constr:(Identity.reflexivity $y)
        else
          match decision f (decided ()) with
          | Some (_, proof, _, _) => proof
          | None => constr:(\verum)
          end
    | _ => constr:(\verum)
    end in
  if Unification.conv_full (Constr.type proof) left
  then
    Std.exact_no_check
      (eliminated constr:(@Biconditional.Law.forward.elimination) instance proof)
  else
    match computed left with
    | (Fails, _) => refuse "the statement is false"
    | _ => neither ()
    end.

(* Closes the goal, the negation of the right side of <instance>: from that
 * right side <left> follows, which is impossible as computed.
 *)
Ltac2 deny (instance : constr) (left : constr) :=
  match computed left with
  | (Fails, t) =>
      let h := Fresh.in_goal @h in
      Std.intro (Some h) None;
      let p := Control.hyp h in
      let e := eliminated constr:(@Biconditional.Law.backward.elimination) instance p in
      let k := Fresh.in_goal @k in
      Std.assert
        (Std.AssertType
          (Some (Std.IntroNaming (Std.IntroIdentifier k))) t
          (Some (fun () => Std.exact_no_check e)));
      let absurd () :=
        match Constr.Unsafe.kind t with
        | Constr.Unsafe.App f _ =>
            match decision f (decided ()) with
            | Some (_, _, _, refutation) =>
                Constr.Unsafe.make (Constr.Unsafe.App refutation [| Control.hyp k |])
            | None => Control.hyp k
            end
        | _ => Control.hyp k
        end in
      EX_FALSO_QUODLIBET.ex_quodlibet absurd
  | (Holds, _) => refuse "the statement is true, so its negation is not provable"
  | (Neither, _) => neither ()
  end.

(* Closes the goal by <law>, which has <n> binders: the goal is its right
 * side, or the negation of that.
 *)
Ltac2 reflect (law : preterm) (n : int) :=
  let goal := Control.goal () in
  match reflecting law n goal with
  | Some (instance, left) => affirm instance left
  | None =>
      match negated goal with
      | Some statement =>
          match reflecting law n statement with
          | Some (instance, left) => deny instance left
          | None => refuse "the law does not reflect the goal"
          end
      | None => refuse "the law does not reflect the goal"
      end
  end.

(* The number of binders of <law>. The law is typed alone to count them and
 * that typing is undone, so that it leaves no hole behind.
 *)
Ltac2 counted (law : preterm) : int :=
  match
    Control.case (fun () =>
      let c :=
        Constr.Pretype.pretype
          Constr.Pretype.Flags.open_constr_flags_no_tc
          Constr.Pretype.expected_without_type_constraint
          law in
      Control.zero (Binders (binders 0 (Constr.type c))))
  with
  | Val result => let (n, _) := result in n
  | Err e =>
      match e with
      | Binders n => n
      | Not_a_biconditional => refuse "the law is not a biconditional"
      | _ => Control.zero e
      end
  end.

(* Where not <strict>, a refusal leaves the goal as it was. *)
Ltac2 per_reflexionem (strict : bool) (law : preterm) :=
  Control.enter (fun () =>
    Local.check_preterm "per reflexionem" law;
    let attempt () := reflect law (counted law) in
    if strict
    then attempt ()
    else Control.once_plus attempt (fun _ => ())).

#[global]
Ltac2 Notation "per" "reflexionem" law(preterm) :=
  per_reflexionem true law.

#[global]
Ltac2 Notation "per" "reflexionem" "?" law(preterm) :=
  per_reflexionem false law.
