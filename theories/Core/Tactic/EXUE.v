(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Array Constr Constructor Control Fresh Ind Int List Message Std String.

(* Exue: one layer of a constructor taken off an equation.
 *
 *   exue <H> |- <names>    <H> : C a1 ... an = C b1 ... bn
 *                          |- <name1> : a1 = b1, ..., <namen> : an = bn
 *
 * <H> is a hypothesis or any term, parenthesised when it is an application.
 * The two sides are computed until a constructor stands at their head, and
 * it must be the same constructor on both. One equation enters the context
 * for each argument of that constructor, left to right, an equation of two
 * equal arguments included; the goal is left as it was. <names> are as many
 * as the constructor has arguments, each of them new.
 *
 * Only the outermost constructor is taken off: an argument that is itself
 * built by a constructor gives an equation to take apart by another line.
 * Refused: a premise that is no equation, a side that no constructor builds,
 * two different constructors, a constructor without an argument, and a
 * constructor that has an argument whose type depends on another argument.
 *)

Ltac2 says (s : string) : message := Message.of_string s.

Ltac2 refuse (ms : message list) :=
  Local.refuse (says "exue: " :: ms).

Ltac2 head_and_arguments (t : constr) : constr * constr array :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f args => (f, args)
  | _ => (t, Array.empty)
  end.

Ltac2 is_constructor (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => true
  | _ => false
  end.

(* <n> written with its unit, [1 argument] and [2 arguments]. *)
Ltac2 counted (n : int) (unit : string) : message :=
  Message.concat (Message.of_int n)
    (says (if Int.equal n 1 then String.app " " unit else String.app " " (String.app unit "s"))).

(* <n> fresh names introduced, in the order of the binders. *)
Ltac2 rec introduce (n : int) : ident list :=
  if Int.equal n 0
  then []
  else
    (let y := Fresh.in_goal @y in
     Std.intro (Some y) None;
     y :: introduce (Int.sub n 1)).

(* Closes a goal [<T> -> <A>] by the function that gives the <i>th argument
 * of the constructor numbered <index>, and <default> on every other
 * constructor; <arities> holds the number of arguments of each constructor.
 *)
Ltac2 project (arities : int list) (index : int) (i : int) (default : constr) :=
  let x := Fresh.in_goal @x in
  Std.intro (Some x) None;
  Std.case false (Control.hyp x, Std.NoBindings);
  let rec branches (j : int) (ns : int list) : (unit -> unit) list :=
    match ns with
    | [] => []
    | n :: rest =>
        (fun () =>
          let names := introduce n in
          if Int.equal j index
          then
            (let y := List.nth names i in
             Control.refine (fun () => Control.hyp y))
          else Control.refine (fun () => default))
        :: branches (Int.add j 1) rest
    end in
  Control.dispatch (branches 0 arities).

(* The equation of the <i>th arguments, proved from <e> by the congruence of
 * [=] under the function of [project].
 *)
Ltac2 argument_equation
  (e : constr) (ty : constr) (arities : int list) (index : int) (a : constr) (b : constr)
  (i : int) : constr :=
  let t := Constr.type a in
  let f := constr:(ltac2:(project arities index i a) : forall (_ : $ty), $t) in
  constr:(Identity.congruence $f $e : $a = $b).

Ltac2 exue (h : unit -> constr) (names : ident list) :=
  Control.enter (fun () =>
    let e := Local.checked "exue" h in
    let not_an_identity () := refuse [says "the premise is not an identity"] in
    match Constr.Unsafe.kind (Constr.type e) with
    | Constr.Unsafe.App head args =>
        if Bool.neg (Int.equal (Array.length args) 3)
        then not_an_identity ()
        else if Bool.neg (Auxiliary.is_equality head)
        then not_an_identity ()
        else
          let ty := Array.get args 0 in
          let (c1, args1) := head_and_arguments (Std.eval_hnf (Array.get args 1)) in
          let (c2, args2) := head_and_arguments (Std.eval_hnf (Array.get args 2)) in
          if Bool.neg (if is_constructor c1 then is_constructor c2 else false)
          then refuse [says "a side is not built by a constructor"]
          else if Bool.neg (Constr.equal c1 c2)
          then refuse [says "the two sides are not built by the same constructor"]
          else
            match Constr.Unsafe.kind c1 with
            | Constr.Unsafe.Constructor c _ =>
                let arities :=
                  Array.to_list (Ind.constructor_nargs (Ind.data (Constructor.inductive c))) in
                let index := Constructor.index c in
                let n := List.nth arities index in
                let parameters := Int.sub (Array.length args1) n in
                if Int.equal n 0
                then refuse [says "the constructor takes no argument"]
                else if Bool.neg (Int.equal (List.length names) n)
                then
                  refuse [says "the constructor takes "; counted n "argument"; says " where ";
                          counted (List.length names) "name";
                          says (if Int.equal (List.length names) 1
                                then " is written"
                                else " are written")]
                else
                  (List.iter
                    (fun k =>
                      Auxiliary.must_be_new "exue" (Std.IntroNaming (Std.IntroIdentifier k)))
                    names;
                   let proofs :=
                     Control.once_plus
                       (fun () =>
                         List.mapi
                           (fun i _ =>
                             argument_equation e ty arities index
                               (Array.get args1 (Int.add parameters i))
                               (Array.get args2 (Int.add parameters i)) i)
                           names)
                       (fun _ =>
                         refuse [says "the type of an argument depends on another argument"]) in
                   List.iter2
                     (fun k proof =>
                       Std.specialize (proof, Std.NoBindings)
                         (Some (Std.IntroNaming (Std.IntroIdentifier k))))
                     names proofs)
            | _ => refuse [says "a side is not built by a constructor"]
            end
    | _ => not_an_identity ()
    end).

Ltac2 Notation "exue" h(thunk(constr)) "|-" names(list1(ident)) :=
  exue h names.
