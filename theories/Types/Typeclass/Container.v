(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Container. (* Container *)

(* [C] is a container of elements of [A] when [Contains a c] states that [a]
 * is in [c]. It states no law: a law would tie membership to another
 * operation, and so belongs to the class of that operation.
 *)
(* Container.T *)
Class T (C : \Universe) (A : \Universe) : \Universe :=
  { Contains : A -> C -> \Prop }.

#[global]
Arguments Contains : simpl never.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Container := T.

End Container. (* Container *)

#[export]
Abbreviation Container := Container.T.

(* [(\in)] is membership itself, and [(\ni)] the same relation with its arguments exchanged. *)
#[global]
Notation "( \in )" := Container.Contains
  : principia_type_scope.
#[global]
Notation "( \ni )" := (\swap Container.Contains)
  : principia_type_scope.

(* [a \in c] and [c \ni a] are the same proposition written two ways, so no law is stated for
 * them; the first is the one printed.
 *)
#[global]
Notation "a \in c" := (Container.Contains a c).

#[global]
Notation "c \ni a" := (Container.Contains a c) (only parsing).

#[global]
Notation "a \notin c" := (~ (Container.Contains a c)).

#[global]
Notation "c \notni a" := (~ (Container.Contains a c)) (only parsing).
#[global]
Notation "( \notin )" := (fun a c . ~ (Container.Contains a c)) (only parsing).
#[global]
Notation "( \notni )" := (fun c a . ~ (Container.Contains a c)) (only parsing).
