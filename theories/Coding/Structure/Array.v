(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Types.Collection.List.Fixed.

Module Array. (* Array *)

(* [Array] is the name programs give [List.Fixed]. Each name below is that
 * type's own given again, an abbreviation of its operation or an alias of its
 * module, so a law or an instance of the one is a law or an instance of the
 * other.
 *)
#[export]
Abbreviation T := List.Fixed.T.

#[export]
Abbreviation Array := T.

#[export]
Abbreviation map := List.Fixed.map.

#[export]
Abbreviation make := List.Fixed.repeat.

#[export]
Abbreviation get := List.Fixed.get.

#[export]
Abbreviation equal_to := List.Fixed.equal_to.

#[export]
Abbreviation set := List.Fixed.set.

Module Law. (* Array.Law *)

Module conversion := List.Fixed.Law.conversion. (* Array.Law.conversion *)

Module mapping := List.Fixed.Law.mapping. (* Array.Law.mapping *)

Module equality := List.Fixed.Law.equality. (* Array.Law.equality *)

Module making := List.Fixed.Law.repeating. (* Array.Law.making *)

Module setting := List.Fixed.Law.setting. (* Array.Law.setting *)

End Law. (* Array.Law *)

End Array. (* Array *)

#[export]
Abbreviation Array := Array.T.
