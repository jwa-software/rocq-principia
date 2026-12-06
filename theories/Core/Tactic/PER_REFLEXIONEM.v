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
From Ltac2 Require Array Constr Control Fresh Message Std Unification.

(* Per reflexionem: a statement proved by computing the test that decides it.
 *
 *   per reflexionem          the law is the registered one that fits the goal
 *   per reflexionem <law>    the law is <law>
 *
 * A law of reflection is a biconditional with a test on its left side and
 * the statement that the test decides on its right side:
 *
 *   forall ..., f x1 ... xn = true <-> P x1 ... xn
 *   forall ..., Assert (f x1 ... xn) <-> P x1 ... xn
 *
 * The goal is [P a1 ... an] or [~ P a1 ... an], and the test [f a1 ... an]
 * is computed. [P a1 ... an] is closed where the test holds, and
 * [~ P a1 ... an] where it fails. Refused: a statement whose test fails, a
 * negation whose test holds, and a test that computes to neither, as a test
 * on a variable does.
 *
 * In general the left side is an equation or another proposition. An
 * equation holds where its sides compute to the same term and fails where
 * they compute to two different constructors; another proposition holds
 * where it computes to [Verum] and fails where it computes to [Falsum].
 *
 * Without <law>, exactly one registered law must fit: its right side has
 * the head of the goal, or of the statement under [~], and becomes that
 * statement for some values of its binders. <law> is a law by name, a law
 * put to arguments in parentheses, or a name of the context; a law that
 * takes a proof before its statement is written with that proof. The right
 * side of <law> may also be a statement that computes to the goal.
 *)

(* The registered laws. The file that proves a law adds it after the law
 * with [#[global] Ltac2 Set PER_REFLEXIONEM.laws as known], so that it is
 * registered wherever that file is loaded.
 *)
Ltac2 mutable laws : unit -> constr list := fun () => [].

Ltac2 Type exn ::= [ Not_a_biconditional ].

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
      if Constr.equal f constr:(@Biconditional.T)
      then Some (Array.get args 0, Array.get args 1)
      else None
  | _ => None
  end.

(* The statement under [~] when <t> is a negation as written. *)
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

(* <law> put to a hole for each binder in front of its statement, with the
 * two sides of that statement. An instance of a class is not looked for
 * here: the goal fixes the types first.
 *)
Ltac2 rec opened (law : constr) : constr * constr * constr :=
  let t := Constr.type law in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ _ =>
      opened
        (Constr.Pretype.pretype
          Constr.Pretype.Flags.open_constr_flags_no_tc
          Constr.Pretype.expected_without_type_constraint
          preterm:($law _))
  | _ =>
      match sides t with
      | Some (left, right) => (law, left, right)
      | None => Control.zero Not_a_biconditional
      end
  end.

(* <law> with its binders fixed so that its right side is <statement>, and
 * its left side; [None] when no values of the binders make it so, or when a
 * binder is left without a value.
 *)
Ltac2 reflecting (law : constr) (statement : constr) : (constr * constr) option :=
  Control.once_plus
    (fun () =>
      let (instance, left, right) := opened law in
      Std.unify right statement;
      Std.resolve_tc instance;
      if Constr.has_evar instance then None else Some (instance, left))
    (fun e =>
      match e with
      | Not_a_biconditional => Control.zero e
      | _ => None
      end).

(* The laws of <known> that reflect <statement>. A law is tried only when
 * the head of its right side is the head of <statement>.
 *)
Ltac2 rec registered (known : constr list) (statement : constr) : (constr * constr) list :=
  match known with
  | [] => []
  | law :: rest =>
      let others := registered rest statement in
      match right_head (Constr.type law) with
      | Some h =>
          if Constr.equal h (head statement)
          then
            match reflecting law statement with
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
    if Constr.equal v constr:(Verum)
    then (Holds, v)
    else if Constr.equal v constr:(Falsum) then (Fails, v) else (Neither, v) in
  match Constr.Unsafe.kind left with
  | Constr.Unsafe.App f args =>
      if Constr.equal f constr:(@Identity.T)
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
        if Constr.equal f constr:(@Identity.T)
        then
          let y := Array.get args 2 in
          constr:(Identity.reflexivity $y)
        else constr:(I)
    | _ => constr:(I)
    end in
  if Unification.conv_full (Constr.type proof) left
  then
    Std.exact_no_check
      (eliminated constr:(@Biconditional.forward.elimination) instance proof)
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
      let e := eliminated constr:(@Biconditional.backward.elimination) instance p in
      let k := Fresh.in_goal @k in
      Std.assert
        (Std.AssertType
          (Some (Std.IntroNaming (Std.IntroIdentifier k))) t
          (Some (fun () => Std.exact_no_check e)));
      EX_FALSO_QUODLIBET.ex_quodlibet (fun () => Control.hyp k)
  | (Holds, _) => refuse "the statement is true, so its negation is not provable"
  | (Neither, _) => neither ()
  end.

(* <candidates> gives the laws that reflect a statement; <none> is the
 * refusal when neither the goal nor the statement under its [~] has one.
 *)
Ltac2 reflect (candidates : constr -> (constr * constr) list) (none : string) :=
  let goal := Control.goal () in
  let several () :=
    refuse "more than one registered law reflects the goal; name one" in
  match candidates goal with
  | [(instance, left)] => affirm instance left
  | _ :: _ :: _ => several ()
  | [] =>
      match negated goal with
      | Some statement =>
          match candidates statement with
          | [(instance, left)] => deny instance left
          | _ :: _ :: _ => several ()
          | [] => refuse none
          end
      | None => refuse none
      end
  end.

Ltac2 per_reflexionem () :=
  Control.enter (fun () =>
    reflect (registered (laws ())) "no registered law reflects the goal").

Ltac2 per_reflexionem_by (law : preterm) :=
  Control.enter (fun () =>
    Local.check_preterm "per reflexionem" law;
    let law :=
      Constr.Pretype.pretype
        Constr.Pretype.Flags.open_constr_flags_no_tc
        Constr.Pretype.expected_without_type_constraint
        law in
    reflect
      (fun statement =>
        match Control.case (fun () => reflecting law statement) with
        | Val result =>
            let (found, _) := result in
            match found with
            | Some pair => [pair]
            | None => []
            end
        | Err _ => refuse "the law is not a biconditional"
        end)
      "the law does not reflect the goal").

Ltac2 Notation "per" "reflexionem" :=
  per_reflexionem ().

Ltac2 Notation "per" "reflexionem" law(preterm) :=
  per_reflexionem_by law.
