(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Control Message Std.

(* mv <H> <name>    rename <H> into <name>
 *
 * [mv] takes exactly the old name and then the new one. It fails when <H>
 * is not in the context, and it never overwrites: a <name> already in the
 * context is an error, and nothing changes.
 *)

Ltac2 rename (h : ident) (name : ident) :=
  Control.enter (fun () =>
    if Local.in_context h
    then
      if Local.in_context name
      then
        Local.refuse [Message.of_string "mv: "; Message.of_ident name;
                      Message.of_string " is already in the context, and mv never overwrites"]
      else Std.rename [(h, name)]
    else Local.refuse [Message.of_string "mv: "; Message.of_ident h;
                      Message.of_string " is not in the context"]).

#[global]
Ltac2 Notation "mv" h(context_name) name(ident) :=
  rename (Local.context_ident "mv" h) name.
