(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Hasher.Polynomial.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.

#[local]
Unset Elimination Schemes.

Module Hasher. (* Hasher *)

Module Polynomial. (* Hasher.Polynomial *)

Module Octet. (* Hasher.Polynomial.Octet *)

(* The hasher over a [Ring] that takes one step of Horner's rule for each
 * octet, eight bits, in place of one for each bit.
 *)
Module Model (R : Hasher.Polynomial.Ring). (* Hasher.Polynomial.Octet.Model *)

(* The state of the octet hasher: the value so far of the polynomial whose
 * coefficients are the octets read, eight bits each, and the bits read since
 * the last octet, after a leading [1] that tells how many there are.
 *)
(* Hasher.Polynomial.Octet.Model.T *)
Inductive T : \Universe :=
  | introduction : \Nat0.Fast -> \Nat0.Fast -> T.

(* Hasher.Polynomial.Octet.Model.radix *)
(* [\Nat0.Fast] *)
Definition radix := R.radix.

(* Hasher.Polynomial.Octet.Model.modulus *)
(* [\Nat.Fast] *)
Definition modulus := R.modulus.

Module hasher. (* Hasher.Polynomial.Octet.Model.hasher *)

(* The leading coefficient [1], and no bit read yet. *)
(* Hasher.Polynomial.Octet.Model.hasher.initial *)
(* [T] *)
Definition initial := introduction 1%nat0_fast 1%nat0_fast.

(* The bit is put after the bits read since the last octet. When they make
 * an octet, the leading [1] then standing at bit 8, the octet is one step of
 * Horner's rule, the octet taken by keeping eight bits and the remainder by
 * [R.reduce], and the bits start again from [1].
 *)
(* Hasher.Polynomial.Octet.Model.hasher.absorb *)
(* [\Bool -> T -> T] *)
Definition absorb := \fun (b : \Bool) (p : T) .
  match p with
  | introduction h buffer =>
      match Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast with
      | true  =>
          introduction
            (R.reduce (h \mul radix \add (Nat0.Fast.append.bit b buffer \and 11111111))%nat0_fast)
            1%nat0_fast
      | false => introduction h (Nat0.Fast.append.bit b buffer)
      end
  end.

(* The bits read since the last octet, with their leading [1], as one more
 * coefficient, so that bits short of an octet still count.
 *)
(* Hasher.Polynomial.Octet.Model.hasher.squeeze *)
(* [T -> \Nat0.Fast] *)
Definition squeeze := \fun (p : T) .
  match p with
  | introduction h buffer => R.reduce (h \mul radix \add buffer)
  end.

End hasher. (* Hasher.Polynomial.Octet.Model.hasher *)

Module Law. (* Hasher.Polynomial.Octet.Model.Law *)

Module absorbing. (* Hasher.Polynomial.Octet.Model.Law.absorbing *)

(* A completed octet is one step of Horner's rule. *)
(* Hasher.Polynomial.Octet.Model.Law.absorbing.completion *)
Theorem completion
  : \forall (b : \Bool) (h : \Nat0.Fast) (buffer : \Nat0.Fast),
      Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast = true
      -> hasher.absorb b (introduction h buffer)
         = introduction
             ((h \mul radix \add (Nat0.Fast.append.bit b buffer \modulo 100000000%nat_fast))
               \modulo modulus)%nat0_fast
             1%nat0_fast.
Proof.
  intros b h buffer e.
  let proof octet
    : (Nat0.Fast.append.bit b buffer \and 11111111
       = Nat0.Fast.append.bit b buffer \modulo 100000000%nat_fast)%nat0_fast
    := Nat0.Fast.Law.bitwise.and.remainder 1000%nat_fast 11111111%nat0_fast
         (Nat0.Fast.append.bit b buffer) (Identity.reflexivity _).
  let proof word
    := R.Law.reduction.specification
         (h \mul radix \add (Nat0.Fast.append.bit b buffer \modulo 100000000%nat_fast))%nat0_fast.
  unfold hasher.absorb in |- *.
  leibniz
    -> &e,
    -> &octet,
    -> &word
    in |- *.
  quod idem est.
Qed.

(* A bit short of an octet is only kept. *)
(* Hasher.Polynomial.Octet.Model.Law.absorbing.accumulation *)
Theorem accumulation
  : \forall (b : \Bool) (h : \Nat0.Fast) (buffer : \Nat0.Fast),
      Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast = false
      -> hasher.absorb b (introduction h buffer) = introduction h (Nat0.Fast.append.bit b buffer).
Proof.
  intros b h buffer e.
  unfold hasher.absorb in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

End absorbing. (* Hasher.Polynomial.Octet.Model.Law.absorbing *)

Module squeezing. (* Hasher.Polynomial.Octet.Model.Law.squeezing *)

(* Every code is below [modulus]. *)
(* Hasher.Polynomial.Octet.Model.Law.squeezing.boundedness *)
Theorem boundedness
  : \forall (p : T), (hasher.squeeze p < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros p.
  match &p with | h buffer end.
  unfold hasher.squeeze in |- *.
  leibniz (R.Law.reduction.specification (&h \mul radix \add &buffer)) in |- *.
  ipso (Nat0.Fast.Law.division.remainder.boundedness (&h \mul radix \add &buffer) modulus).
Qed.

End squeezing. (* Hasher.Polynomial.Octet.Model.Law.squeezing *)

End Law. (* Hasher.Polynomial.Octet.Model.Law *)

End Model. (* Hasher.Polynomial.Octet.Model *)

Include Model Hasher.Polynomial.Power.

End Octet. (* Hasher.Polynomial.Octet *)

#[export]
Abbreviation Octet := Octet.T.

Module Mersenne. (* Hasher.Polynomial.Mersenne *)

(* The octet hasher modulo the Mersenne prime 2^61 \sub 1. *)
Module Octet. (* Hasher.Polynomial.Mersenne.Octet *)

Include Hasher.Polynomial.Octet.Model Hasher.Polynomial.Prime.

End Octet. (* Hasher.Polynomial.Mersenne.Octet *)

#[export]
Abbreviation Octet := Octet.T.

End Mersenne. (* Hasher.Polynomial.Mersenne *)

End Polynomial. (* Hasher.Polynomial *)

End Hasher. (* Hasher *)

(* Declared outside [Module Hasher]: inside it, [Hasher] names that module,
 * not the class.
 *)
#[export]
Instance Hasher_Polynomial_Octet_hasher
  : Hasher Hasher.Polynomial.Octet \Nat0.Fast :=
  {| Hasher.initial := Hasher.Polynomial.Octet.hasher.initial
   ; Hasher.absorb  := Hasher.Polynomial.Octet.hasher.absorb
   ; Hasher.squeeze := Hasher.Polynomial.Octet.hasher.squeeze |}.

#[export]
Instance Hasher_Polynomial_Mersenne_Octet_hasher
  : Hasher Hasher.Polynomial.Mersenne.Octet \Nat0.Fast :=
  {| Hasher.initial := Hasher.Polynomial.Mersenne.Octet.hasher.initial
   ; Hasher.absorb  := Hasher.Polynomial.Mersenne.Octet.hasher.absorb
   ; Hasher.squeeze := Hasher.Polynomial.Mersenne.Octet.hasher.squeeze |}.
