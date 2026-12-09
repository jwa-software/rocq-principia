(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Hasher.

Local Unset Elimination Schemes.

Module Hasher. (* Hasher *)

Module Polynomial. (* Hasher.Polynomial *)

(* The state of the polynomial hasher: the value so far of the polynomial
 * whose coefficients are the bits read, the first the highest, at [radix],
 * modulo [modulus].
 *)
(* Hasher.Polynomial.T *)
Inductive T : Type :=
  | introduction : Nat0.Fast -> T.

Abbreviation Polynomial := T.

(* 2^64. The low bits of a code depend only on the low bits read, so they
 * spread less evenly than the high ones; a Mersenne prime modulus such as
 * 2^61 - 1 spreads every bit, with codes of 61 bits.
 *)
(* Hasher.Polynomial.modulus *)
(* [Nat.Fast] *)
Definition modulus := 10000000000000000000000000000000000000000000000000000000000000000%nat_fast.

(* 2^64 - 1, the Mersenne number whose 64 binary digits are all [1]: a value
 * with only these bits kept is its remainder modulo [modulus].
 *)
(* Hasher.Polynomial.mersenne *)
(* [Nat0.Fast] *)
Definition mersenne := 1111111111111111111111111111111111111111111111111111111111111111%nat0_fast.

(* The point at which the polynomial is evaluated: 1000003, a prime. *)
(* Hasher.Polynomial.radix *)
(* [Nat0.Fast] *)
Definition radix := 11110100001001000011%nat0_fast.

(* The bit as a coefficient: [0] or [1]. *)
(* Hasher.Polynomial.digit *)
(* [Bool -> Nat0.Fast] *)
Definition digit := fun (b : Bool) .
  match b with
  | false => 0%nat0_fast
  | true  => 1%nat0_fast
  end.

Module hasher. (* Hasher.Polynomial.hasher *)

(* The leading coefficient [1], so that bits [0] read first still count. *)
(* Hasher.Polynomial.hasher.initial *)
(* [Polynomial] *)
Definition initial := introduction 1%nat0_fast.

(* One step of Horner's rule: the value so far times [radix], plus the bit,
 * modulo [modulus]. The remainder is taken by keeping the bits of
 * [mersenne]: it is exactly the remainder modulo 2^64, by
 * [Nat0.Fast.Law.conjunction.remainder], and about twice as fast as the
 * division, which it replaces.
 *)
(* Hasher.Polynomial.hasher.absorb *)
(* [Bool -> Polynomial -> Polynomial] *)
Definition absorb := fun (b : Bool) (p : Polynomial) .
  match p with
  | introduction h => introduction ((h * radix + digit b) && mersenne)%nat0_fast
  end.

(* The value so far, modulo [modulus]. *)
(* Hasher.Polynomial.hasher.squeeze *)
(* [Polynomial -> Nat0.Fast] *)
Definition squeeze := fun (p : Polynomial) .
  match p with
  | introduction h => (h %. modulus)%nat0_fast
  end.

End hasher. (* Hasher.Polynomial.hasher *)

Module Law. (* Hasher.Polynomial.Law *)

Module absorbing. (* Hasher.Polynomial.Law.absorbing *)

(* Reading a bit is one step of Horner's rule. *)
(* Hasher.Polynomial.Law.absorbing.specification *)
Theorem specification
  : forall (b : Bool) (h : Nat0.Fast),
      hasher.absorb b (introduction h) = introduction ((h * radix + digit b) %. modulus)%nat0_fast.
Proof.
  intros b h.
  let proof r
    : ((h * radix + digit b) && mersenne = (h * radix + digit b) %. modulus)%nat0_fast
    := Nat0.Fast.Law.conjunction.remainder 1000000%nat_fast mersenne (h * radix + digit b)%nat0_fast
         (Identity.reflexivity _).
  congru introduction, &r |- e.
  ipso &e.
Qed.

End absorbing. (* Hasher.Polynomial.Law.absorbing *)

Module squeezing. (* Hasher.Polynomial.Law.squeezing *)

(* Every code is below [modulus]. *)
(* Hasher.Polynomial.Law.squeezing.boundedness *)
Theorem boundedness
  : forall (p : Polynomial), (hasher.squeeze p < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros p.
  match &p with | h end.
  ipso (Nat0.Fast.Law.division.remainder.boundedness &h modulus).
Qed.

End squeezing. (* Hasher.Polynomial.Law.squeezing *)

End Law. (* Hasher.Polynomial.Law *)

Module Octet. (* Hasher.Polynomial.Octet *)

(* The state of the octet hasher: the value so far of the polynomial whose
 * coefficients are the octets read, eight bits each, and the bits read since
 * the last octet, after a leading [1] that tells how many there are.
 *)
(* Hasher.Polynomial.Octet.T *)
Inductive T : Type :=
  | introduction : Nat0.Fast -> Nat0.Fast -> T.

Abbreviation Octet := T.

Module hasher. (* Hasher.Polynomial.Octet.hasher *)

(* The leading coefficient [1], and no bit read yet. *)
(* Hasher.Polynomial.Octet.hasher.initial *)
(* [Octet] *)
Definition initial := introduction 1%nat0_fast 1%nat0_fast.

(* The bit is put after the bits read since the last octet. When they make
 * an octet, the leading [1] then standing at bit 8, the octet is one step of
 * Horner's rule, with the remainders taken by keeping bits, and the bits
 * start again from [1].
 *)
(* Hasher.Polynomial.Octet.hasher.absorb *)
(* [Bool -> Octet -> Octet] *)
Definition absorb := fun (b : Bool) (p : Octet) .
  match p with
  | introduction h buffer =>
      match Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast with
      | true  =>
          introduction
            ((h * radix + (Nat0.Fast.append.bit b buffer && 11111111)) && mersenne)%nat0_fast
            1%nat0_fast
      | false => introduction h (Nat0.Fast.append.bit b buffer)
      end
  end.

(* The bits read since the last octet, with their leading [1], as one more
 * coefficient, so that bits short of an octet still count.
 *)
(* Hasher.Polynomial.Octet.hasher.squeeze *)
(* [Octet -> Nat0.Fast] *)
Definition squeeze := fun (p : Octet) .
  match p with
  | introduction h buffer => ((h * radix + buffer) && mersenne)%nat0_fast
  end.

End hasher. (* Hasher.Polynomial.Octet.hasher *)

Module Law. (* Hasher.Polynomial.Octet.Law *)

Module absorbing. (* Hasher.Polynomial.Octet.Law.absorbing *)

(* A completed octet is one step of Horner's rule. *)
(* Hasher.Polynomial.Octet.Law.absorbing.completion *)
Theorem completion
  : forall (b : Bool) (h : Nat0.Fast) (buffer : Nat0.Fast),
      Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast = true
      -> hasher.absorb b (introduction h buffer)
         = introduction
             ((h * radix + (Nat0.Fast.append.bit b buffer %. 100000000%nat_fast)) %. modulus)%nat0_fast
             1%nat0_fast.
Proof.
  intros b h buffer e.
  let proof octet
    : (Nat0.Fast.append.bit b buffer && 11111111
       = Nat0.Fast.append.bit b buffer %. 100000000%nat_fast)%nat0_fast
    := Nat0.Fast.Law.conjunction.remainder 1000%nat_fast 11111111%nat0_fast
         (Nat0.Fast.append.bit b buffer) (Identity.reflexivity _).
  let proof word
    : ((h * radix + (Nat0.Fast.append.bit b buffer %. 100000000%nat_fast)) && mersenne
       = (h * radix + (Nat0.Fast.append.bit b buffer %. 100000000%nat_fast)) %. modulus)%nat0_fast
    := Nat0.Fast.Law.conjunction.remainder 1000000%nat_fast mersenne
         (h * radix + (Nat0.Fast.append.bit b buffer %. 100000000%nat_fast))%nat0_fast
         (Identity.reflexivity _).
  simpl hasher.absorb in |- *.
  leibniz &e, &octet, &word in |- *.
  quod idem est.
Qed.

(* A bit short of an octet is only kept. *)
(* Hasher.Polynomial.Octet.Law.absorbing.accumulation *)
Theorem accumulation
  : forall (b : Bool) (h : Nat0.Fast) (buffer : Nat0.Fast),
      Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast = false
      -> hasher.absorb b (introduction h buffer) = introduction h (Nat0.Fast.append.bit b buffer).
Proof.
  intros b h buffer e.
  simpl hasher.absorb in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

End absorbing. (* Hasher.Polynomial.Octet.Law.absorbing *)

Module squeezing. (* Hasher.Polynomial.Octet.Law.squeezing *)

(* Every code is below [modulus]. *)
(* Hasher.Polynomial.Octet.Law.squeezing.boundedness *)
Theorem boundedness
  : forall (p : Octet), (hasher.squeeze p < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros p.
  match &p with | h buffer end.
  let proof word
    : ((&h * radix + &buffer) && mersenne = (&h * radix + &buffer) %. modulus)%nat0_fast
    := Nat0.Fast.Law.conjunction.remainder 1000000%nat_fast mersenne
         (&h * radix + &buffer)%nat0_fast (Identity.reflexivity _).
  simpl hasher.squeeze in |- *.
  leibniz &word in |- *.
  ipso (Nat0.Fast.Law.division.remainder.boundedness (&h * radix + &buffer)%nat0_fast modulus).
Qed.

End squeezing. (* Hasher.Polynomial.Octet.Law.squeezing *)

End Law. (* Hasher.Polynomial.Octet.Law *)

End Octet. (* Hasher.Polynomial.Octet *)

Abbreviation Octet := Octet.T.

End Polynomial. (* Hasher.Polynomial *)

Abbreviation Polynomial := Polynomial.T.

End Hasher. (* Hasher *)

(* Declared outside [Module Hasher]: inside it, [Hasher] names that module,
 * not the class.
 *)
#[export] Instance Hasher_Polynomial_hasher
  : Hasher Hasher.Polynomial Nat0.Fast :=
  {| Hasher.initial := Hasher.Polynomial.hasher.initial
   ; Hasher.absorb  := Hasher.Polynomial.hasher.absorb
   ; Hasher.squeeze := Hasher.Polynomial.hasher.squeeze |}.

#[export] Instance Hasher_Polynomial_Octet_hasher
  : Hasher Hasher.Polynomial.Octet Nat0.Fast :=
  {| Hasher.initial := Hasher.Polynomial.Octet.hasher.initial
   ; Hasher.absorb  := Hasher.Polynomial.Octet.hasher.absorb
   ; Hasher.squeeze := Hasher.Polynomial.Octet.hasher.squeeze |}.
