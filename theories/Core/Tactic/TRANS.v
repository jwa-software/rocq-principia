(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Message Std.

(* The transitivity of [=].
 *
 *   trans <H1>, <H2>    A = B, B = C |- A = C
 *
 * The premises in that order, the right side of <H1> being the left side of
 * <H2>. Bare, it is a term; [trans <H1>, <H2> |- <p>] is a tactic, and <p>
 * must be new. Anything but two equations that chain is refused. Nothing
 * anywhere may be named [trans].
 *)
#[global]
Notation "'trans' H1 , H2" := (Identity.transitivity H1 H2)
  (only parsing).

Ltac2 trans_turnstile (h1 : unit -> constr) (h2 : unit -> constr) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    let c1 := Local.checked "trans" h1 in
    let c2 := Local.checked "trans" h2 in
    Auxiliary.must_be_equation "trans" c1;
    Auxiliary.must_be_equation "trans" c2;
    Auxiliary.must_be_new "trans" p;
    Control.once_plus
      (fun () =>
        Std.specialize (constr:(Identity.transitivity $c1 $c2), Std.NoBindings) (Some p))
      (fun _ =>
        Local.refuse [Message.of_string "trans: "; Message.of_constr (Constr.type c1);
                      Message.of_string " and "; Message.of_constr (Constr.type c2);
                      Message.of_string " do not chain, the right side of the first";
                      Message.of_string " not being the left side of the second"])).

#[global]
Ltac2 Notation "trans" h1(thunk(constr)) "," h2(thunk(constr)) "|-" p(intropattern) :=
  trans_turnstile h1 h2 p.
