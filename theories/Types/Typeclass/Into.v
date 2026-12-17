(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Into. (* Into *)

(* A conversion [into] from a value of [A] to one of [B]. *)
(* Into.T *)
Class T (A : \Universe) (B : \Universe) : \Universe :=
  { into : A -> B }.

#[global]
Arguments into : simpl never.

#[global]
Hint Mode T ! ! : typeclass_instances.

#[export]
Abbreviation Into := T.

(* [A \Into B] is the class of a conversion from [A] to [B]; [a \into B] is [a] converted to
 * [B], and [(\into B)] the conversion by itself.
 *)
#[global]
Notation "A \Into B" := (Into.T A B)
  (at level 70, no associativity)
  : principia_type_scope.
#[global]
Notation "( \Into )" := Into.T (only parsing)
  : principia_type_scope.
#[global]
Notation "( \into B )" := (@Into.into _ B _)
  : principia_type_scope.
#[global]
Notation "a \into B" := (@Into.into _ B _ a)
  (at level 61, B at level 10, left associativity)
  : principia_type_scope.

Module Injection. (* Into.Injection *)

(* The conversion from [A] to [B] is injective: two values it converts alike are equal. *)
(* Into.Injection.T *)
Class T (A : \Universe) (B : \Universe) {I : A \Into B} : \Prop :=
  { injectivity
    : \forall (x : A) (y : A), x \into B = y \into B -> x = y }.

#[global]
Hint Mode T ! ! - : typeclass_instances.

#[export]
Abbreviation Injection := T.

End Injection. (* Into.Injection *)

#[export]
Abbreviation Injection := Injection.T.

Module Retraction. (* Into.Retraction *)

(* A value of [B] converted to [A] and back is the same value. *)
(* Into.Retraction.T *)
Class T (A : \Universe) (B : \Universe) {I : A \Into B} {J : B \Into A} : \Prop :=
  { retraction
    : \forall (b : B), b \into A \into B = b }.

#[global]
Hint Mode T ! ! - - : typeclass_instances.

#[export]
Abbreviation Retraction := T.

End Retraction. (* Into.Retraction *)

#[export]
Abbreviation Retraction := Retraction.T.

Module Section. (* Into.Section *)

(* A value of [A] converted to [B] and back is the same value. *)
(* Into.Section.T *)
Class T (A : \Universe) (B : \Universe) {I : A \Into B} {J : B \Into A} : \Prop :=
  { section
    : \forall (a : A), a \into B \into A = a }.

#[global]
Hint Mode T ! ! - - : typeclass_instances.

#[export]
Abbreviation Section := T.

End Section. (* Into.Section *)

#[export]
Abbreviation Section := Section.T.

Module Isomorphism. (* Into.Isomorphism *)

(* [A] and [B] are isomorphic when each converts to the other and back to the same value. *)
(* Into.Isomorphism.T *)
Class T (A : \Universe) (B : \Universe) {I : A \Into B} {J : B \Into A} : \Prop :=
  { into_retraction
    :: Into.Retraction A B
  ; into_section
    :: Into.Section A B }.

#[global]
Hint Mode T ! ! - - : typeclass_instances.

#[export]
Abbreviation Isomorphism := T.

End Isomorphism. (* Into.Isomorphism *)

#[export]
Abbreviation Isomorphism := Isomorphism.T.

(* [A \Isomorphic B] states that [A] and [B] are isomorphic by their conversions. *)
#[global]
Notation "A \Isomorphic B" := (Into.Isomorphism.T A B)
  (at level 70, no associativity)
  : principia_type_scope.
#[global]
Notation "( \Isomorphic )" := Into.Isomorphism.T (only parsing)
  : principia_type_scope.

Module Law. (* Into.Law *)

Module section. (* Into.Law.section *)

(* Into.Law.section.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {B : \Universe} {I : A \Into B} {J : B \Into A}
      {S : Into.Section A B} (x : A) (y : A),
      x \into B = y \into B -> x = y.
Proof.
  intros A B I J S x y e.
  euclid &x
    = &x \into B \into A   per Into.Section.section (B := &B) &x
    = &y \into B \into A   per &e
    = &y                     per Into.Section.section (B := &B) &y.
Qed.

End section. (* Into.Law.section *)

End Law. (* Into.Law *)

End Into. (* Into *)

Export (notations) Into.

#[export]
Abbreviation Into := Into.T.

#[export]
Existing Instance Into.Isomorphism.into_retraction.

#[export]
Existing Instance Into.Isomorphism.into_section.

#[export]
Instance Into_Section_injection
  : \forall {A : \Universe} {B : \Universe} {I : A \Into B} {J : B \Into A}
      {S : Into.Section A B}, Into.Injection A B :=
  \fun (A : \Universe) (B : \Universe) (I : A \Into B) (J : B \Into A) (S : Into.Section A B) .
    ({| Into.Injection.injectivity := @Into.Law.section.injectivity A B I J S |}).

(* [mutatis mutandis] moves along the conversion of every [Into.Injection], by its injectivity. *)
#[global]
Ltac2 Set MUTATIS_MUTANDIS.injection :=
  fun a b => (constr:(@Into.into $a $b _), constr:(@Into.Injection.injectivity $a $b _ _)).
