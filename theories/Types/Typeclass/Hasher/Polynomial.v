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

(* The numbers modulo [modulus] in which a polynomial hasher evaluates: the
 * point [radix], and [reduce], which takes the remainder in a way of its own
 * and gives what the division would.
 *)
Module Type Ring. (* Hasher.Polynomial.Ring *)

(* Hasher.Polynomial.Ring.radix *)
Parameter Inline radix : Nat0.Fast.

(* Hasher.Polynomial.Ring.modulus *)
Parameter Inline modulus : Nat.Fast.

(* Hasher.Polynomial.Ring.reduce *)
Parameter Inline reduce : Nat0.Fast -> Nat0.Fast.

Module Law. (* Hasher.Polynomial.Ring.Law *)

Module reduction. (* Hasher.Polynomial.Ring.Law.reduction *)

(* Hasher.Polynomial.Ring.Law.reduction.specification *)
Parameter specification
  : forall (n : Nat0.Fast), reduce n = (n %. modulus)%nat0_fast.

End reduction. (* Hasher.Polynomial.Ring.Law.reduction *)

End Law. (* Hasher.Polynomial.Ring.Law *)

End Ring. (* Hasher.Polynomial.Ring *)

(* The bit hasher and the octet hasher over a [Ring]. *)
Module Model (R : Ring). (* Hasher.Polynomial.Model *)

(* The state of the polynomial hasher: the value so far of the polynomial
 * whose coefficients are the bits read, the first the highest, at [radix],
 * modulo [modulus].
 *)
(* Hasher.Polynomial.Model.T *)
Inductive T : Type :=
  | introduction : Nat0.Fast -> T.

(* Hasher.Polynomial.Model.radix *)
(* [Nat0.Fast] *)
Definition radix := R.radix.

(* Hasher.Polynomial.Model.modulus *)
(* [Nat.Fast] *)
Definition modulus := R.modulus.

(* The bit as a coefficient: [0] or [1]. *)
(* Hasher.Polynomial.Model.digit *)
(* [Bool -> Nat0.Fast] *)
Definition digit := fun (b : Bool) .
  match b with
  | false => 0%nat0_fast
  | true  => 1%nat0_fast
  end.

Module hasher. (* Hasher.Polynomial.Model.hasher *)

(* The leading coefficient [1], so that bits [0] read first still count. *)
(* Hasher.Polynomial.Model.hasher.initial *)
(* [T] *)
Definition initial := introduction 1%nat0_fast.

(* One step of Horner's rule: the value so far times [radix], plus the bit,
 * modulo [modulus], the remainder taken by [R.reduce].
 *)
(* Hasher.Polynomial.Model.hasher.absorb *)
(* [Bool -> T -> T] *)
Definition absorb := fun (b : Bool) (p : T) .
  match p with
  | introduction h => introduction (R.reduce (h * radix + digit b)%nat0_fast)
  end.

(* The value so far, modulo [modulus]. *)
(* Hasher.Polynomial.Model.hasher.squeeze *)
(* [T -> Nat0.Fast] *)
Definition squeeze := fun (p : T) .
  match p with
  | introduction h => R.reduce h
  end.

End hasher. (* Hasher.Polynomial.Model.hasher *)

Module Law. (* Hasher.Polynomial.Model.Law *)

Module absorbing. (* Hasher.Polynomial.Model.Law.absorbing *)

(* Reading a bit is one step of Horner's rule. *)
(* Hasher.Polynomial.Model.Law.absorbing.specification *)
Theorem specification
  : forall (b : Bool) (h : Nat0.Fast),
      hasher.absorb b (introduction h) = introduction ((h * radix + digit b) %. modulus)%nat0_fast.
Proof.
  intros b h.
  congru introduction, (R.Law.reduction.specification (h * radix + digit b)%nat0_fast) |- facto.
  ipso facto.
Qed.

End absorbing. (* Hasher.Polynomial.Model.Law.absorbing *)

Module squeezing. (* Hasher.Polynomial.Model.Law.squeezing *)

(* Every code is below [modulus]. *)
(* Hasher.Polynomial.Model.Law.squeezing.boundedness *)
Theorem boundedness
  : forall (p : T), (hasher.squeeze p < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros p.
  match p with | h end.
  simpl hasher.squeeze in |- *.
  leibniz (R.Law.reduction.specification h) in |- *.
  ipso (Nat0.Fast.Law.division.remainder.boundedness h modulus).
Qed.

End squeezing. (* Hasher.Polynomial.Model.Law.squeezing *)

End Law. (* Hasher.Polynomial.Model.Law *)

Module Octet. (* Hasher.Polynomial.Model.Octet *)

(* The state of the octet hasher: the value so far of the polynomial whose
 * coefficients are the octets read, eight bits each, and the bits read since
 * the last octet, after a leading [1] that tells how many there are.
 *)
(* Hasher.Polynomial.Model.Octet.T *)
Inductive T : Type :=
  | introduction : Nat0.Fast -> Nat0.Fast -> T.

Module hasher. (* Hasher.Polynomial.Model.Octet.hasher *)

(* The leading coefficient [1], and no bit read yet. *)
(* Hasher.Polynomial.Model.Octet.hasher.initial *)
(* [T] *)
Definition initial := introduction 1%nat0_fast 1%nat0_fast.

(* The bit is put after the bits read since the last octet. When they make
 * an octet, the leading [1] then standing at bit 8, the octet is one step of
 * Horner's rule, the octet taken by keeping eight bits and the remainder by
 * [R.reduce], and the bits start again from [1].
 *)
(* Hasher.Polynomial.Model.Octet.hasher.absorb *)
(* [Bool -> T -> T] *)
Definition absorb := fun (b : Bool) (p : T) .
  match p with
  | introduction h buffer =>
      match Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast with
      | true  =>
          introduction
            (R.reduce (h * radix + (Nat0.Fast.append.bit b buffer && 11111111))%nat0_fast)
            1%nat0_fast
      | false => introduction h (Nat0.Fast.append.bit b buffer)
      end
  end.

(* The bits read since the last octet, with their leading [1], as one more
 * coefficient, so that bits short of an octet still count.
 *)
(* Hasher.Polynomial.Model.Octet.hasher.squeeze *)
(* [T -> Nat0.Fast] *)
Definition squeeze := fun (p : T) .
  match p with
  | introduction h buffer => R.reduce (h * radix + buffer)%nat0_fast
  end.

End hasher. (* Hasher.Polynomial.Model.Octet.hasher *)

Module Law. (* Hasher.Polynomial.Model.Octet.Law *)

Module absorbing. (* Hasher.Polynomial.Model.Octet.Law.absorbing *)

(* A completed octet is one step of Horner's rule. *)
(* Hasher.Polynomial.Model.Octet.Law.absorbing.completion *)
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
    := R.Law.reduction.specification
         (h * radix + (Nat0.Fast.append.bit b buffer %. 100000000%nat_fast))%nat0_fast.
  simpl hasher.absorb in |- *.
  leibniz &e, &octet, &word in |- *.
  quod idem est.
Qed.

(* A bit short of an octet is only kept. *)
(* Hasher.Polynomial.Model.Octet.Law.absorbing.accumulation *)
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

End absorbing. (* Hasher.Polynomial.Model.Octet.Law.absorbing *)

Module squeezing. (* Hasher.Polynomial.Model.Octet.Law.squeezing *)

(* Every code is below [modulus]. *)
(* Hasher.Polynomial.Model.Octet.Law.squeezing.boundedness *)
Theorem boundedness
  : forall (p : T), (hasher.squeeze p < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intros p.
  match &p with | h buffer end.
  simpl hasher.squeeze in |- *.
  leibniz (R.Law.reduction.specification (&h * radix + &buffer)%nat0_fast) in |- *.
  ipso (Nat0.Fast.Law.division.remainder.boundedness (&h * radix + &buffer)%nat0_fast modulus).
Qed.

End squeezing. (* Hasher.Polynomial.Model.Octet.Law.squeezing *)

End Law. (* Hasher.Polynomial.Model.Octet.Law *)

End Octet. (* Hasher.Polynomial.Model.Octet *)

Abbreviation Octet := Octet.T.

End Model. (* Hasher.Polynomial.Model *)

(* The numbers modulo 2^64. The low bits of a code depend only on the low
 * bits read, so they spread less evenly than the high ones; [Mersenne]
 * spreads every bit.
 *)
Module Power <: Ring. (* Hasher.Polynomial.Power *)

(* 1000003, a prime. *)
(* Hasher.Polynomial.Power.radix *)
(* [Nat0.Fast] *)
Definition radix := 11110100001001000011%nat0_fast.

(* 2^64. *)
(* Hasher.Polynomial.Power.modulus *)
(* [Nat.Fast] *)
Definition modulus := 10000000000000000000000000000000000000000000000000000000000000000%nat_fast.

(* 2^64 - 1, the Mersenne number whose 64 binary digits are all [1]: a value
 * with only these bits kept is its remainder modulo [modulus].
 *)
(* Hasher.Polynomial.Power.mersenne *)
(* [Nat0.Fast] *)
Definition mersenne := 1111111111111111111111111111111111111111111111111111111111111111%nat0_fast.

(* The remainder taken by keeping the bits of [mersenne]: exactly the
 * remainder modulo 2^64, by [Nat0.Fast.Law.conjunction.remainder], and about
 * twice as fast as the division, which it replaces.
 *)
(* Hasher.Polynomial.Power.reduce *)
(* [Nat0.Fast -> Nat0.Fast] *)
Definition reduce := fun (n : Nat0.Fast) . (n && mersenne)%nat0_fast.

Module Law. (* Hasher.Polynomial.Power.Law *)

Module reduction. (* Hasher.Polynomial.Power.Law.reduction *)

(* Hasher.Polynomial.Power.Law.reduction.specification *)
Theorem specification
  : forall (n : Nat0.Fast), reduce n = (n %. modulus)%nat0_fast.
Proof.
  intros n.
  ipso (Nat0.Fast.Law.conjunction.remainder 1000000%nat_fast mersenne &n (Identity.reflexivity _)).
Qed.

End reduction. (* Hasher.Polynomial.Power.Law.reduction *)

End Law. (* Hasher.Polynomial.Power.Law *)

End Power. (* Hasher.Polynomial.Power *)

Include Model Power.

(* The numbers modulo the Mersenne prime 2^61 - 1, in which every bit of a
 * code depends on every bit read; the codes have 61 bits.
 *)
Module Prime <: Ring. (* Hasher.Polynomial.Prime *)

(* 1000003, a prime. *)
(* Hasher.Polynomial.Prime.radix *)
(* [Nat0.Fast] *)
Definition radix := 11110100001001000011%nat0_fast.

(* 2^61 - 1, whose 61 binary digits are all [1]. *)
(* Hasher.Polynomial.Prime.modulus *)
(* [Nat.Fast] *)
Definition modulus := 1111111111111111111111111111111111111111111111111111111111111%nat_fast.

(* The remainder of a number of the bits above the lowest 61 folded onto
 * them: the same remainder, by [Nat0.Fast.Law.conjunction.folding], of a
 * number at most a few bits longer than [modulus], so that the division
 * that follows is short.
 *)
(* Hasher.Polynomial.Prime.reduce *)
(* [Nat0.Fast -> Nat0.Fast] *)
Definition reduce := fun (n : Nat0.Fast) .
  (((n && Nat0.Fast.Positive modulus) + Nat0.Fast.shift.right n 111101%nat0_fast) %. modulus)%nat0_fast.

Module Law. (* Hasher.Polynomial.Prime.Law *)

Module reduction. (* Hasher.Polynomial.Prime.Law.reduction *)

(* Hasher.Polynomial.Prime.Law.reduction.specification *)
Theorem specification
  : forall (n : Nat0.Fast), reduce n = (n %. modulus)%nat0_fast.
Proof.
  intros n.
  let proof f := Nat0.Fast.Law.conjunction.folding 111101%nat_fast modulus &n (Identity.reflexivity _).
  symm in &f.
  ipso &f.
Qed.

End reduction. (* Hasher.Polynomial.Prime.Law.reduction *)

End Law. (* Hasher.Polynomial.Prime.Law *)

End Prime. (* Hasher.Polynomial.Prime *)

(* The polynomial hasher and its octet hasher modulo the Mersenne prime
 * 2^61 - 1.
 *)
Module Mersenne. (* Hasher.Polynomial.Mersenne *)

Include Model Prime.

End Mersenne. (* Hasher.Polynomial.Mersenne *)

Abbreviation Mersenne := Mersenne.T.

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

#[export] Instance Hasher_Polynomial_Mersenne_hasher
  : Hasher Hasher.Polynomial.Mersenne Nat0.Fast :=
  {| Hasher.initial := Hasher.Polynomial.Mersenne.hasher.initial
   ; Hasher.absorb  := Hasher.Polynomial.Mersenne.hasher.absorb
   ; Hasher.squeeze := Hasher.Polynomial.Mersenne.hasher.squeeze |}.

#[export] Instance Hasher_Polynomial_Mersenne_Octet_hasher
  : Hasher Hasher.Polynomial.Mersenne.Octet Nat0.Fast :=
  {| Hasher.initial := Hasher.Polynomial.Mersenne.Octet.hasher.initial
   ; Hasher.absorb  := Hasher.Polynomial.Mersenne.Octet.hasher.absorb
   ; Hasher.squeeze := Hasher.Polynomial.Mersenne.Octet.hasher.squeeze |}.
