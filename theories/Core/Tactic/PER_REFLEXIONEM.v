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
 *   per reflexionem                  the law is the registered one that fits
 *                                    the goal
 *   per reflexionem <law>            the law is <law>
 *   per reflexionem?                 as [per reflexionem], and where it
 *                                    refuses, the goal is left as it was,
 *                                    with no error
 *   per reflexionem, sed fusius      as [per reflexionem], and the law that
 *   per reflexionem?, sed fusius     closes the goal is printed; the comma
 *                                    may be left out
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
 * In general the left side is an equation or another proposition. An
 * equation holds where its sides compute to the same term and fails where
 * they compute to two different constructors; another proposition holds
 * where it computes to [\Verum] and fails where it computes to [\Falsum].
 *
 * Without <law>, exactly one registered law must fit: its right side has
 * the head of the goal, or of the statement under [\neg], and becomes that
 * statement for some values of its binders. <law> is a law by name, a law
 * put to arguments in parentheses, or a name of the context; a law that
 * takes a proof before its statement is written with that proof. The right
 * side of <law> may also be a statement that computes to the goal.
 *
 * [sed fusius] prints one line for each goal: the law that closes it, and
 * for a goal that [per reflexionem?] leaves, the refusal it would give.
 * Tactic notations, not term notations, so [sed] and [fusius] stay free as
 * names.
 *)

(* The registered laws. The file that proves a law adds it after the law
 * with [#[global] Ltac2 Set PER_REFLEXIONEM.laws as known], so that it is
 * registered wherever that file is loaded.
 *)
Ltac2 mutable laws : unit -> constr list := fun () => [].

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

(* The head of the right side of a law of type <t>, as it is stated below
 * its binders.
 *)
Ltac2 rec right_head (t : constr) : constr option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ body => right_head body
  | _ =>
      match sides t with
      | Some (_, right) => Some (head right)
      | None => None
      end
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

(* The laws of <known> that reflect <statement>. A law is tried only when
 * the head of its right side is the head of <statement>.
 *)
Ltac2 rec registered (known : constr list) (statement : constr) : (constr * constr) list :=
  match known with
  | [] => []
  | law :: rest =>
      let others := registered rest statement in
      let t := Constr.type law in
      match right_head t with
      | Some h =>
          if Constr.equal h (head statement)
          then
            match reflecting preterm:($law) (binders 0 t) statement with
            | Some found => found :: others
            | None => others
            end
          else others
      | None => others
      end
  end.

(* <t> computed until a constructor or a term that computes no further
 * stands at its head, as the comparison of two types computes. [Std.eval_hnf]
 * reaches the same term many times slower.
 *)
Ltac2 weak_head (t : constr) : constr :=
  Std.eval_lazy
    { Std.rStrength := Std.Head; Std.rBeta := true; Std.rMatch := true; Std.rFix := true;
      Std.rCofix := true; Std.rZeta := true; Std.rDelta := true; Std.rConst := [] }
    t.

(* What the test <left> computes to, and <left> as computed: an equation
 * with each side computed to its head, or the proposition computed to its
 * head.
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
      else proposition ()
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
 * [Identity.reflexivity] or by [I] where the test computes so.
 *)
Ltac2 affirm (instance : constr) (left : constr) :=
  let proof :=
    match Constr.Unsafe.kind left with
    | Constr.Unsafe.App f args =>
        if Constr.equal f constr:(@Identity)
        then
          let y := Array.get args 2 in
          constr:(Identity.reflexivity $y)
        else constr:(I)
    | _ => constr:(I)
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
      EX_FALSO_QUODLIBET.ex_quodlibet (fun () => Control.hyp k)
  | (Holds, _) => refuse "the statement is true, so its negation is not provable"
  | (Neither, _) => neither ()
  end.

(* The line that [sed fusius] prints for the law of <instance>. *)
Ltac2 closing (instance : constr) : message :=
  Message.concat (says "per reflexionem: `")
    (Message.concat (Message.of_constr (head instance)) (says "` closes the goal")).

(* <candidates> gives the laws that reflect a statement; <none> is the
 * refusal when neither the goal nor the statement under its [\neg] has one.
 * With <verbose>, the law that closes the goal is printed; the line is
 * worded before the goal is closed and printed after.
 *)
Ltac2 reflect (candidates : constr -> (constr * constr) list) (none : string) (verbose : bool) :=
  let goal := Control.goal () in
  let several () :=
    refuse "more than one registered law reflects the goal; name one" in
  let closed (close : constr -> constr -> unit) (instance : constr) (left : constr) :=
    let said := closing instance in
    close instance left;
    if verbose then Message.print said else () in
  match candidates goal with
  | [(instance, left)] => closed affirm instance left
  | _ :: _ :: _ => several ()
  | [] =>
      match negated goal with
      | Some statement =>
          match candidates statement with
          | [(instance, left)] => closed deny instance left
          | _ :: _ :: _ => several ()
          | [] => refuse none
          end
      | None => refuse none
      end
  end.

(* Where not <strict>, a refusal leaves the goal as it was, and with
 * <verbose> it is printed.
 *)
Ltac2 per_reflexionem (strict : bool) (verbose : bool) :=
  Control.enter (fun () =>
    let attempt () :=
      reflect (registered (laws ())) "no registered law reflects the goal" verbose in
    if strict
    then attempt ()
    else
      Control.once_plus attempt
        (fun e =>
          if verbose
          then
            match e with
            | Tactic_failure said =>
                match said with
                | Some m => Message.print m
                | None => Message.print (Message.of_exn e)
                end
            | _ => Message.print (Message.of_exn e)
            end
          else ())).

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

Ltac2 per_reflexionem_by (law : preterm) :=
  Control.enter (fun () =>
    Local.check_preterm "per reflexionem" law;
    let n := counted law in
    reflect
      (fun statement =>
        match reflecting law n statement with
        | Some pair => [pair]
        | None => []
        end)
      "the law does not reflect the goal"
      false).

Ltac2 Notation "per" "reflexionem" :=
  per_reflexionem true false.

Ltac2 Notation "per" "reflexionem" law(preterm) :=
  per_reflexionem_by law.

Ltac2 Notation "per" "reflexionem" "?" :=
  per_reflexionem false false.

Ltac2 Notation "per" "reflexionem" "," "sed" "fusius" :=
  per_reflexionem true true.

Ltac2 Notation "per" "reflexionem" "sed" "fusius" :=
  per_reflexionem true true.

Ltac2 Notation "per" "reflexionem" "?" "," "sed" "fusius" :=
  per_reflexionem false true.

Ltac2 Notation "per" "reflexionem" "?" "sed" "fusius" :=
  per_reflexionem false true.
