(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Closure.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.WF.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Decrement.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

Module Nat. (* Nat *)

Module Fast. (* Nat.Fast *)

(* A positive number in binary, its leading bit innermost: [Unity] is 1,
 * [b :: 0] appends a 0 at the low end of [b] and [b :: 1] appends a 1, so
 * six, 110 in binary, is [Unity :: 1 :: 0]. The leading bit is always 1, so
 * every positive number has exactly one term; [Nat0]'s counterpart [Nat0.Fast]
 * adds zero on top.
 *)
(* Nat.Fast.T *)
Inductive T : \Universe :=
  | Unity      : T
  | AppendZero : T -> T
  | AppendOne  : T -> T.

#[export]
Abbreviation Fast := T.

(* The type written as a word. *)
#[global]
Notation "\Nat.Fast" := T (only parsing)
  : principia_type_scope.

(* A postfix that binds tighter than application, so a chain reads
 * [b :: 1 :: 0] and an application is written [(f b) :: 0]. It stays out of
 * [Export (notations) Nat.Fast]: where it is imported, a list [x :: 1 :: l]
 * reads [x :: 1] as a bit.
 *)
Module Bits. (* Nat.Fast.Bits *)

#[global]
Notation "b :: 0" := (AppendZero b)
  : principia_nat_fast_scope.
#[global]
Notation "b :: 1" := (AppendOne b)
  : principia_nat_fast_scope.

End Bits. (* Nat.Fast.Bits *)

Import Bits.

#[local]
Open Scope principia_nat_fast_scope.

(* Nat.Fast.induction *)
Definition induction
  : \forall (P : Fast -> \Prop),
      P Unity ->
      (\forall (b : Fast), P b -> P (b :: 0)) ->
      (\forall (b : Fast), P b -> P (b :: 1)) ->
      \forall (b : Fast), P b
  := \fun (P : Fast -> \Prop)
      (unity : P Unity)
      (append_zero : \forall (b : Fast), P b -> P (b :: 0))
      (append_one : \forall (b : Fast), P b -> P (b :: 1)) .
      fix go (b : Fast) : P b :=
        match b with
        | Unity   => unity
        | b' :: 0 => append_zero b' (go b')
        | b' :: 1 => append_one b' (go b')
        end.

(* Nat.Fast.increment *)
(* [Fast -> Fast] *)
Fixpoint increment (b : Fast) : Fast :=
  match b with
  | Unity   => Unity :: 0
  | b' :: 0 => b' :: 1
  | b' :: 1 => (increment b') :: 0
  end.

#[export]
Instance Nat_Fast_increment
  : Increment Fast Fast :=
  {| Increment.increment := increment |}.

(* The number of bits of [b], its leading 1 included. *)
(* Nat.Fast.length *)
(* [Fast -> Fast] *)
Fixpoint length (b : Fast) : Fast :=
  match b with
  | Unity   => Unity
  | b' :: 0 => \increment (length b')
  | b' :: 1 => \increment (length b')
  end.

(* [b] with [bit] written after its lowest bit: [2b], or [2b \add 1] when [bit]
 * is [true]. [Nat0.Fast] carries the same operation on its own type, and
 * takes its arguments in the same order.
 *)
Module append. (* Nat.Fast.append *)

(* Nat.Fast.append.bit *)
(* [\Bool -> Fast -> Fast] *)
Definition bit := \fun (bit : \Bool) (b : Fast) .
  match bit with
  | true  => b :: 1
  | false => b :: 0
  end.

End append. (* Nat.Fast.append *)

Module add. (* Nat.Fast.add *)

(* [b] incremented when [bit] is [true] and left alone when it is [false]:
 * a carry added to a number, where [append.bit] writes a bit beside one.
 *)
(* Nat.Fast.add.bit *)
(* [\Bool -> Fast -> Fast] *)
Definition bit := \fun (bit : \Bool) (b : Fast) .
  match bit with
  | true  => \increment b
  | false => b
  end.

Module avec. (* Nat.Fast.add.avec *)

(* Bit by bit from the least significant end, the carry passed on: [a \add b]
 * when [carried] is [false], [a \add b \add 1] when it is [true]. Each bit is read
 * once, so a sum costs as many steps as the longer operand has bits.
 *
 * Every case is [append.bit <this bit> <the rest>], so each reads as the
 * arithmetic it stands for rather than as an entry in a table. The bit is
 * [carried] where the two bits taken from [a] and [b] sum to an even number,
 * and its negation where they sum to an odd one. The rest is what is left
 * to add, and takes a carry of its own wherever the column can reach two.
 *
 * The carry is threaded rather than dropped: [a \add b \add 1] is [\increment (a \add b)],
 * so the carried cases are redundant in principle, but [AppendOne] meeting [AppendOne]
 * would then call [increment] once per digit and a sum would cost the square of
 * its length instead of its length.
 *)
(* Nat.Fast.add.avec.carry *)
(* [\Bool -> Fast -> Fast -> Fast] *)
Fixpoint carry (carried : \Bool) (a : Fast) (b : Fast) : Fast :=
  match a, b with
  | Unity, Unity     => append.bit carried Unity
  | Unity, b' :: 0   => append.bit (\not carried) (add.bit carried b')
  | Unity, b' :: 1   => append.bit carried (\increment b')
  | a' :: 0, Unity   => append.bit (\not carried) (add.bit carried a')
  | a' :: 0, b' :: 0 => append.bit carried (carry false a' b')
  | a' :: 0, b' :: 1 => append.bit (\not carried) (carry carried a' b')
  | a' :: 1, Unity   => append.bit carried (\increment a')
  | a' :: 1, b' :: 0 => append.bit (\not carried) (carry carried a' b')
  | a' :: 1, b' :: 1 => append.bit carried (carry true a' b')
  end.

End avec. (* Nat.Fast.add.avec *)

End add. (* Nat.Fast.add *)

(* Nat.Fast.add *)
(* [Fast -> Fast -> Fast] *)
Definition add := \fun (a : Fast) (b : Fast) . add.avec.carry false a b.

#[export]
Instance Nat_Fast_add
  : Add Fast Fast Fast :=
  {| Add.add := add |}.

(* Shift and add: [2a \mul b] is [a \mul b] shifted, [(2a \add 1) \mul b] adds [b]. *)
(* Nat.Fast.mul *)
(* [Fast -> Fast -> Fast] *)
Fixpoint mul (a : Fast) (b : Fast) : Fast :=
  match a with
  | Unity   => b
  | a' :: 0 => (mul a' b) :: 0
  | a' :: 1 => b \add ((mul a' b) :: 0)
  end.

#[export]
Instance Nat_Fast_mul
  : Mul Fast Fast Fast :=
  {| Mul.mul := mul |}.

(* Nat.Fast.square *)
(* [Fast -> Fast] *)
Definition square := \fun (b : Fast) . b \mul b.

(* Squaring once per bit of the exponent: [a \pow 2n] squares [a \pow n] instead
 * of computing it twice, so a power costs as many steps as [n] has bits.
 *)
(* Nat.Fast.power *)
(* [Fast -> Fast -> Fast] *)
Fixpoint power (a : Fast) (n : Fast) : Fast :=
  match n with
  | Unity   => a
  | n' :: 0 => square (power a n')
  | n' :: 1 => a \mul square (power a n')
  end.

#[export]
Instance Nat_Fast_pow
  : Pow Fast Fast Fast :=
  {| Pow.pow := power |}.

Module Difference. (* Nat.Fast.Difference *)

(* Where [a] sits relative to [b], which is all [a \sub b] can report when only
 * positives exist: less, equal, or greater by this much.
 *)
(* Nat.Fast.Difference.T *)
Inductive T : \Universe :=
  | Less : T
  | Equal : T
  | Greater : Fast -> T.

#[export]
Abbreviation Difference := T.

Module append. (* Nat.Fast.Difference.append *)

(* [2d] for a difference [d]. *)
(* Nat.Fast.Difference.append.zero *)
(* [Difference -> Difference] *)
Definition zero := \fun (d : Difference) .
  match d with
  | Less      => Less
  | Equal     => Equal
  | Greater p => Greater (p :: 0)
  end.

(* [2d \add 1]: from zero it reaches one. *)
(* Nat.Fast.Difference.append.one *)
(* [Difference -> Difference] *)
Definition one := \fun (d : Difference) .
  match d with
  | Less      => Less
  | Equal     => Greater Unity
  | Greater p => Greater (p :: 1)
  end.

(* [2d], or [2d \add 1] when [bit] is [true]: the counterpart of [append.bit] on
 * [Fast], and what lets one arm below answer for both borrows.
 *)
(* Nat.Fast.Difference.append.bit *)
(* [\Bool -> Difference -> Difference] *)
Definition bit := \fun (bit : \Bool) (d : Difference) .
  match bit with
  | true  => Difference.append.one d
  | false => Difference.append.zero d
  end.

End append. (* Nat.Fast.Difference.append *)

End Difference. (* Nat.Fast.Difference *)

#[export]
Abbreviation Difference := Difference.T.

Module difference. (* Nat.Fast.difference *)

Module avec. (* Nat.Fast.difference.avec *)

(* Bit by bit from the least significant end, the borrow passed on as
 * [add.avec.carry] passes its carry: [a \sub b] when [borrowed] is [false],
 * [a \sub b \sub 1] when it is [true].
 *
 * Seven of the nine cases answer for both borrows at once, in the shape
 * [Difference.append.bit <this bit> <the rest>] that every case of
 * [add.avec.carry] has. Two cannot. At [Unity] against [Unity] the answer is
 * [Equal] or [Less], and neither is a bit appended to anything. At [AppendOne]
 * against [Unity] the borrow decides whether the rest is [a'] or [a' \sub 1],
 * which are answers of different shapes rather than one answer under two
 * bits. Those two keep a [match borrowed] of their own.
 *)
(* Nat.Fast.difference.avec.borrow *)
(* [\Bool -> Fast -> Fast -> Difference] *)
Fixpoint borrow (borrowed : \Bool) (a : Fast) (b : Fast) : Difference :=
  match a, b with
  | Unity, Unity     =>
      match borrowed with
      | true  => Difference.Less
      | false => Difference.Equal
      end
  | Unity, _ :: 0    => Difference.Less
  | Unity, _ :: 1    => Difference.Less
  | a' :: 0, Unity   => Difference.append.bit (\not borrowed) (borrow false a' Unity)
  | a' :: 0, b' :: 0 => Difference.append.bit borrowed (borrow borrowed a' b')
  | a' :: 0, b' :: 1 => Difference.append.bit (\not borrowed) (borrow true a' b')
  | a' :: 1, Unity   =>
      match borrowed with
      | true  => Difference.append.bit true (borrow false a' Unity)
      | false => Difference.Greater (a' :: 0)
      end
  | a' :: 1, b' :: 0 => Difference.append.bit (\not borrowed) (borrow false a' b')
  | a' :: 1, b' :: 1 => Difference.append.bit borrowed (borrow borrowed a' b')
  end.

End avec. (* Nat.Fast.difference.avec *)

End difference. (* Nat.Fast.difference *)

(* Nat.Fast.difference *)
(* [Fast -> Fast -> Difference] *)
Definition difference := \fun (a : Fast) (b : Fast) . difference.avec.borrow false a b.

(* Nat.Fast.LessThan *)
(* [Fast -> Fast -> \Prop] *)
Definition LessThan := \fun (a : Fast) (b : Fast) . \forsome (k : Fast), a \add k = b.

#[global]
Notation "'(<)'" := LessThan (only parsing)
  : principia_nat_fast_scope.
#[global]
Notation "'(>)'" := (\swap LessThan) (only parsing)
  : principia_nat_fast_scope.

#[global]
Notation "a < b" := (LessThan a b) (only parsing)
  : principia_nat_fast_scope.

(* Nat.Fast.LessThanOrEqualTo *)
(* [Fast -> Fast -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

#[global]
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_nat_fast_scope.
#[global]
Notation "'(>=)'" := (\swap LessThanOrEqualTo) (only parsing)
  : principia_nat_fast_scope.

#[global]
Notation "a <= b" := (LessThanOrEqualTo a b) (only parsing)
  : principia_nat_fast_scope.

#[global]
Notation "a > b" := (b < a) (only parsing)
  : principia_nat_fast_scope.

#[global]
Notation "a >= b" := (LessThanOrEqualTo b a) (only parsing)
  : principia_nat_fast_scope.

(* Nat.Fast.equal_to *)
(* [Fast -> Fast -> \Bool] *)
Definition equal_to := \fun (a : Fast) (b : Fast) .
  match difference a b with
  | Difference.Equal => true
  | _                => false
  end.

Module hash. (* Nat.Fast.hash *)

Module absorb. (* Nat.Fast.hash.absorb *)

(* The bits of [a] below its leading [1], the most significant first, each
 * after a [1].
 *)
(* Nat.Fast.hash.absorb.digits *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Fast -> S -> S] *)
Fixpoint digits {S : \Universe} {Code : \Universe} {H : Hasher S Code} (a : Fast) (s : S) : S :=
  match a with
  | Unity         => s
  | AppendZero a' => Hasher.absorb false (Hasher.absorb true (digits a' s))
  | AppendOne a'  => Hasher.absorb true (Hasher.absorb true (digits a' s))
  end.

End absorb. (* Nat.Fast.hash.absorb *)

(* [a] read into a hasher: its digits, then a [0], so that the bits of one
 * number never begin those of another.
 *)
(* Nat.Fast.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Fast -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (a : Fast) (s : S) .
  Hasher.absorb false (absorb.digits a s).

End hash. (* Nat.Fast.hash *)

(* Nat.Fast.less_than *)
(* [Fast -> Fast -> \Bool] *)
Definition less_than := \fun (a : Fast) (b : Fast) .
  match difference a b with
  | Difference.Less => true
  | _               => false
  end.


(* [a \sub b], [None] unless it is positive, as [Nat.sub] is. *)
(* Nat.Fast.sub *)
(* [Fast -> Fast -> Option Fast] *)
Definition sub := \fun (a : Fast) (b : Fast) .
  match difference a b with
  | Difference.Greater p => Some p
  | _                    => None
  end.

#[export]
Instance Nat_Fast_sub
  : Sub Fast Fast (Option Fast) :=
  {| Sub.sub := sub |}.

Module sub. (* Nat.Fast.sub *)

(* [Unity] where [\sub] has nothing, as [Nat.sub.saturating] does. *)
(* Nat.Fast.sub.saturating *)
(* [Fast -> Fast -> Fast] *)
Definition saturating := \fun (a : Fast) (b : Fast) .
  match a \sub b with
  | Some k => k
  | None   => Unity
  end.

End sub. (* Nat.Fast.sub *)

(* One less than [b], [None] when [b] is [Unity]. *)
(* Nat.Fast.decrement *)
(* [Fast -> Option Fast] *)
Definition decrement := \fun (b : Fast) . b \sub Unity.

#[export]
Instance Nat_Fast_decrement
  : Decrement Fast (Option Fast) :=
  {| Decrement.decrement := decrement |}.

Module decrement. (* Nat.Fast.decrement *)

(* One less than [b], and [Unity] when [b] is [Unity]. *)
(* Nat.Fast.decrement.saturating *)
(* [Fast -> Fast] *)
Definition saturating := \fun (b : Fast) . sub.saturating b Unity.

End decrement. (* Nat.Fast.decrement *)

Module select. (* Nat.Fast.select *)

(* The digit [high] before [rest] when [carry] is set, [low] otherwise. *)
(* Nat.Fast.select.digit *)
(* [\Bool -> (Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
 *   -> (Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
 *   -> Literal.DEC.Unsigned -> Literal.DEC.Unsigned]
 *)
Definition digit :=
  \fun (carry : \Bool)
    (low : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (high : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (rest : Literal.DEC.Unsigned) .
    match carry with
    | true  => high rest
    | false => low rest
    end.

End select. (* Nat.Fast.select *)

Module double. (* Nat.Fast.double *)

Module dec. (* Nat.Fast.double.dec *)

Module avec. (* Nat.Fast.double.dec.avec *)

(* The carry out and the digits of twice [d] plus [carried], [d] the most
 * significant digit first: [carried] goes in at the lowest digit and each
 * digit passes its own carry up.
 *)
(* Nat.Fast.double.dec.avec.carry *)
(* [\Bool -> Literal.DEC.Unsigned -> \Bool \Product Literal.DEC.Unsigned] *)
Fixpoint carry (carried : \Bool) (d : Literal.DEC.Unsigned) : \Bool \Product Literal.DEC.Unsigned :=
  match d with
  | Literal.DEC.Unsigned.End
    =>
      (carried \product Literal.DEC.Unsigned.End)
  | Literal.DEC.Unsigned.Zero d'
    =>
      let r := carry carried d' in
      (false \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.One (\pi_2 r)))
  | Literal.DEC.Unsigned.One d'
    =>
      let r := carry carried d' in
      (false \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Two Literal.DEC.Unsigned.Three (\pi_2 r)))
  | Literal.DEC.Unsigned.Two d'
    =>
      let r := carry carried d' in
      (false \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.Five (\pi_2 r)))
  | Literal.DEC.Unsigned.Three d'
    =>
      let r := carry carried d' in
      (false \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Six Literal.DEC.Unsigned.Seven (\pi_2 r)))
  | Literal.DEC.Unsigned.Four d'
    =>
      let r := carry carried d' in
      (false \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Eight Literal.DEC.Unsigned.Nine (\pi_2 r)))
  | Literal.DEC.Unsigned.Five d'
    =>
      let r := carry carried d' in
      (true \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.One (\pi_2 r)))
  | Literal.DEC.Unsigned.Six d'
    =>
      let r := carry carried d' in
      (true \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Two Literal.DEC.Unsigned.Three (\pi_2 r)))
  | Literal.DEC.Unsigned.Seven d'
    =>
      let r := carry carried d' in
      (true \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.Five (\pi_2 r)))
  | Literal.DEC.Unsigned.Eight d'
    =>
      let r := carry carried d' in
      (true \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Six Literal.DEC.Unsigned.Seven (\pi_2 r)))
  | Literal.DEC.Unsigned.Nine d'
    =>
      let r := carry carried d' in
      (true \product
        (select.digit (\pi_1 r) Literal.DEC.Unsigned.Eight Literal.DEC.Unsigned.Nine (\pi_2 r)))
  end.

End avec. (* Nat.Fast.double.dec.avec *)

End dec. (* Nat.Fast.double.dec *)

End double. (* Nat.Fast.double *)

Module represent. (* Nat.Fast.represent *)

(* The digits of [b] written before [rest]. *)
(* Nat.Fast.represent.digits *)
(* [Fast -> Literal.DEC.Unsigned -> Literal.DEC.Unsigned] *)
Fixpoint digits (b : Fast) (rest : Literal.DEC.Unsigned) : Literal.DEC.Unsigned :=
  match b with
  | Unity   => Literal.DEC.Unsigned.One rest
  | b' :: 0 => digits b' (Literal.DEC.Unsigned.Zero rest)
  | b' :: 1 => digits b' (Literal.DEC.Unsigned.One rest)
  end.

(* Nat.Fast.represent.numeral *)
(* [Fast -> Literal.Unsigned] *)
Definition numeral := \fun (b : Fast) .
  Literal.Unsigned.DEC (represent.digits b Literal.DEC.Unsigned.End).

(* The decimal digits of [b], built bit by bit from the most significant: each
 * bit doubles the digits so far and adds itself, so no division is needed.
 *)
(* Nat.Fast.represent.dec *)
(* [Fast -> Literal.DEC.Unsigned] *)
Fixpoint dec (b : Fast) : Literal.DEC.Unsigned :=
  let grow := \fun (r : \Bool \Product Literal.DEC.Unsigned) .
    (select.digit (\pi_1 r) (\identity)
      Literal.DEC.Unsigned.One (\pi_2 r)) in
  match b with
  | Unity   => Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End
  | b' :: 0 => grow (double.dec.avec.carry false (dec b'))
  | b' :: 1 => grow (double.dec.avec.carry true (dec b'))
  end.

Module numeral. (* Nat.Fast.represent.numeral *)

(* Nat.Fast.represent.numeral.dec *)
(* [Fast -> Literal.Unsigned] *)
Definition dec := Literal.Unsigned.DEC \compose represent.dec.

End numeral. (* Nat.Fast.represent.numeral *)

End represent. (* Nat.Fast.represent *)

Module interpret. (* Nat.Fast.interpret *)

(* [acc] with the digits [d] appended, [None] once a digit is neither 0 nor
 * 1.
 *)
(* Nat.Fast.interpret.digits *)
(* [Fast -> Literal.DEC.Unsigned -> Option Fast] *)
Fixpoint digits (acc : Fast) (d : Literal.DEC.Unsigned) : Option Fast :=
  match d with
  | Literal.DEC.Unsigned.End     => Some acc
  | Literal.DEC.Unsigned.Zero d' => digits (acc :: 0) d'
  | Literal.DEC.Unsigned.One d'  => digits (acc :: 1) d'
  | _                            => None
  end.

(* The number a literal's digits spell in binary. The leading bit of a [Fast]
 * is 1, so a literal opening with any other digit is refused.
 *)
(* Nat.Fast.interpret.numeral *)
(* [Literal.Unsigned -> Option Fast] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d =>
      match d with
      | Literal.DEC.Unsigned.One d' => interpret.digits Unity d'
      | _                           => None
      end
  | Literal.Unsigned.HEX _ => None
  end.

(* [acc] with the decimal digits [d] appended, the most significant first, each
 * step [acc \mul ten \add d]; a digit 0 only multiplies. The literals are declared
 * at the end of this file, so ten and the digits are written as
 * constructors.
 *)
(* Nat.Fast.interpret.dec *)
(* [Fast -> Literal.DEC.Unsigned -> Fast] *)
Fixpoint dec (acc : Fast) (d : Literal.DEC.Unsigned) : Fast :=
  let ten := Unity :: 0 :: 1 :: 0 in
  match d with
  | Literal.DEC.Unsigned.End      => acc
  | Literal.DEC.Unsigned.Zero d'  => dec (acc \mul ten) d'
  | Literal.DEC.Unsigned.One d'   => dec (acc \mul ten \add Unity) d'
  | Literal.DEC.Unsigned.Two d'   => dec (acc \mul ten \add (Unity :: 0)) d'
  | Literal.DEC.Unsigned.Three d' => dec (acc \mul ten \add (Unity :: 1)) d'
  | Literal.DEC.Unsigned.Four d'  => dec (acc \mul ten \add (Unity :: 0 :: 0)) d'
  | Literal.DEC.Unsigned.Five d'  => dec (acc \mul ten \add (Unity :: 0 :: 1)) d'
  | Literal.DEC.Unsigned.Six d'   => dec (acc \mul ten \add (Unity :: 1 :: 0)) d'
  | Literal.DEC.Unsigned.Seven d' => dec (acc \mul ten \add (Unity :: 1 :: 1)) d'
  | Literal.DEC.Unsigned.Eight d' => dec (acc \mul ten \add (Unity :: 0 :: 0 :: 0)) d'
  | Literal.DEC.Unsigned.Nine d'  => dec (acc \mul ten \add (Unity :: 0 :: 0 :: 1)) d'
  end.

Module numeral. (* Nat.Fast.interpret.numeral *)

(* The number a literal's digits spell in decimal. A [Fast] is never 0, so
 * a literal opening with 0 is refused.
 *)
(* Nat.Fast.interpret.numeral.dec *)
(* [Literal.Unsigned -> Option Fast] *)
Definition dec := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d =>
      match d with
      | Literal.DEC.Unsigned.One d'   => Some (interpret.dec Unity d')
      | Literal.DEC.Unsigned.Two d'   => Some (interpret.dec (Unity :: 0) d')
      | Literal.DEC.Unsigned.Three d' => Some (interpret.dec (Unity :: 1) d')
      | Literal.DEC.Unsigned.Four d'  => Some (interpret.dec (Unity :: 0 :: 0) d')
      | Literal.DEC.Unsigned.Five d'  => Some (interpret.dec (Unity :: 0 :: 1) d')
      | Literal.DEC.Unsigned.Six d'   => Some (interpret.dec (Unity :: 1 :: 0) d')
      | Literal.DEC.Unsigned.Seven d' => Some (interpret.dec (Unity :: 1 :: 1) d')
      | Literal.DEC.Unsigned.Eight d' => Some (interpret.dec (Unity :: 0 :: 0 :: 0) d')
      | Literal.DEC.Unsigned.Nine d'  => Some (interpret.dec (Unity :: 0 :: 0 :: 1) d')
      | _                             => None
      end
  | Literal.Unsigned.HEX _ => None
  end.

End numeral. (* Nat.Fast.interpret.numeral *)

End interpret. (* Nat.Fast.interpret *)

(* The conversions to and from [Nat], used to state the laws: the one into [Nat] is unary, so
 * it is for proofs, not for computing.
 *)
#[export]
Instance Nat_Fast_into_nat
  : Fast \Into \Nat :=
  {| Into.into :=
      fix nat (b : Fast) : \Nat :=
        match b with
        | Unity   => Nat.One
        | b' :: 0 => (nat b' \add nat b')
        | b' :: 1 => Nat.Successor (nat b' \add nat b')
        end |}.

#[export]
Instance Nat_into_nat_fast
  : \Nat \Into Fast :=
  {| Into.into :=
      fix fast (n : \Nat) : Fast :=
        match n with
        | Nat.One          => Unity
        | Nat.Successor n' => \increment fast n'
        end |}.

Module Law1. (* Nat.Fast.Law *)

Module conversion. (* Nat.Fast.Law.conversion *)

Module into. (* Nat.Fast.Law.conversion.into *)

Module nat. (* Nat.Fast.Law.conversion.into.nat *)

Module case. (* Nat.Fast.Law.conversion.into.nat.case *)

(* Nat.Fast.Law.conversion.into.nat.case.base *)
Theorem base
  : Unity \into \Nat = Nat.One.
Proof.
  quod idem est.
Qed.

Module recurrence. (* Nat.Fast.Law.conversion.into.nat.case.recurrence *)

(* Nat.Fast.Law.conversion.into.nat.case.recurrence.zero *)
Theorem zero
  : \forall (b : Fast), (b :: 0) \into \Nat = (b \into \Nat) \add (b \into \Nat).
Proof.
  intro b.
  quod idem est.
Qed.

(* Nat.Fast.Law.conversion.into.nat.case.recurrence.one *)
Theorem one
  : \forall (b : Fast),
      (b :: 1) \into \Nat = Nat.Successor ((b \into \Nat) \add (b \into \Nat)).
Proof.
  intro b.
  quod idem est.
Qed.

End recurrence. (* Nat.Fast.Law.conversion.into.nat.case.recurrence *)

End case. (* Nat.Fast.Law.conversion.into.nat.case *)

End nat. (* Nat.Fast.Law.conversion.into.nat *)

End into. (* Nat.Fast.Law.conversion.into *)

Module from. (* Nat.Fast.Law.conversion.from *)

Module nat. (* Nat.Fast.Law.conversion.from.nat *)

Module case. (* Nat.Fast.Law.conversion.from.nat.case *)

(* Nat.Fast.Law.conversion.from.nat.case.base *)
Theorem base
  : Nat.One \into Fast = Unity.
Proof.
  quod idem est.
Qed.

(* Nat.Fast.Law.conversion.from.nat.case.recurrence *)
Theorem recurrence
  : \forall (n : \Nat), (Nat.Successor n) \into Fast = \increment (n \into Fast).
Proof.
  intro n.
  quod idem est.
Qed.

End case. (* Nat.Fast.Law.conversion.from.nat.case *)

End nat. (* Nat.Fast.Law.conversion.from.nat *)

End from. (* Nat.Fast.Law.conversion.from *)

(* Nat.Fast.Law.conversion.incrementation *)
Theorem incrementation
  : \forall (b : Fast), (\increment b) \into \Nat = Nat.Successor (b \into \Nat).
Proof.
  intro b.
  unfold (\increment _) in |- *.
  simpl.
  match b with
  | Unity
  | AppendZero (b' by IH)
  | AppendOne (b' by IH)
  end by Nat.Fast.induction; try? [quod idem est].
  simpl.
  leibniz (conversion.into.nat.case.recurrence.zero (increment &b')) in |- *.
  leibniz (conversion.into.nat.case.recurrence.one &b') in |- *.
  leibniz &IH in |- *.
  ipso
    (congru Nat.Successor,
      (Nat.Law.addition.right.successor (&b' \into \Nat) (&b' \into \Nat))).
Qed.

(* Nat.Fast.Law.conversion.retraction *)
Theorem retraction
  : \forall (n : \Nat), n \into Fast \into \Nat = n.
Proof.
  intro n.
  match n with | One | Successor (n' by IH) end by Nat.induction; try? [quod idem est].
  leibniz (conversion.from.nat.case.recurrence &n') in |- *.
  leibniz (conversion.incrementation (&n' \into Fast)) in |- *.
  leibniz &IH in |- *.
  quod idem est.
Qed.

(* Nat.Fast.Law.conversion.doubling *)
Lemma doubling
  : \forall (n : \Nat), (n \add n) \into Fast = (n \into Fast) :: 0.
Proof.
  intro n.
  match n with | One | Successor (n' by IH) end by Nat.induction; try? [quod idem est].
  leibniz (Nat.Law.addition.successor &n' &n') in |- *.
  leibniz (conversion.from.nat.case.recurrence (Nat.Successor (&n' \add &n'))) in |- *.
  leibniz (conversion.from.nat.case.recurrence (&n' \add &n')) in |- *.
  leibniz (conversion.from.nat.case.recurrence &n') in |- *.
  leibniz &IH in |- *.
  quod idem est.
Qed.

(* Nat.Fast.Law.conversion.section *)
Theorem section
  : \forall (b : Fast), b \into \Nat \into Fast = b.
Proof.
  intro b.
  match b with
  | Unity
  | AppendZero (b' by IH)
  | AppendOne (b' by IH)
  end by Nat.Fast.induction.
  -
    quod idem est.
  -
    leibniz (conversion.into.nat.case.recurrence.zero &b') in |- *.
    leibniz (conversion.doubling (&b' \into \Nat)) in |- *.
    leibniz &IH in |- *.
    quod idem est.
  -
    leibniz (conversion.into.nat.case.recurrence.one &b') in |- *.
    leibniz (conversion.from.nat.case.recurrence ((&b' \into \Nat) \add (&b' \into \Nat)))
      in |- *.
    leibniz (conversion.doubling (&b' \into \Nat)) in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

(* Nat.Fast.Law.conversion.carry *)
Lemma carry
  : \forall (carry : \Bool) (a : Fast) (b : Fast),
      (add.avec.carry carry a b) \into \Nat
      = match carry with
        | true  => Nat.Successor ((a \into \Nat) \add (b \into \Nat))
        | false => ((a \into \Nat) \add (b \into \Nat))
        end.
Proof.
  intros carry a.
  extro &carry.
  match a with
  | Unity
  | AppendZero (a' by IH)
  | AppendOne (a' by IH)
  end by Nat.Fast.induction.
  -
    intros carry b.
    match b with
    | Unity
    | AppendZero b'
    | AppendOne b'
    end.
    +
      match &carry with | true | false end; quod idem est.
    +
      match &carry with | true | false end; try? [quod idem est].
      simpl.
      leibniz (conversion.into.nat.case.recurrence.zero (\increment &b')) in |- *.
      leibniz (conversion.into.nat.case.recurrence.zero &b') in |- *.
      leibniz (conversion.incrementation &b') in |- *.
      leibniz (Nat.Law.addition.successor (&b' \into \Nat) (&b' \into \Nat)) in |- *.
      quod idem est.
    +
      match &carry with | true | false end.
      *
        simpl.
        leibniz (conversion.into.nat.case.recurrence.one (\increment &b')) in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &b') in |- *.
        leibniz (conversion.incrementation &b') in |- *.
        leibniz (Nat.Law.addition.successor (&b' \into \Nat) (&b' \into \Nat)) in |- *.
        quod idem est.
      *
        simpl.
        leibniz (conversion.into.nat.case.recurrence.zero (\increment &b')) in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &b') in |- *.
        leibniz (conversion.incrementation &b') in |- *.
        leibniz (Nat.Law.addition.successor (&b' \into \Nat) (&b' \into \Nat)) in |- *.
        quod idem est.
  -
    intros carry b.
    match b with | Unity | AppendZero b' | AppendOne b' end.
    +
      match &carry with | true | false end.
      *
        simpl.
        leibniz (conversion.into.nat.case.recurrence.zero (\increment &a')) in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &a') in |- *.
        leibniz conversion.into.nat.case.base in |- *.
        leibniz (conversion.incrementation &a') in |- *.
        leibniz (Nat.Law.addition.commutativity ((&a' \into \Nat) \add (&a' \into \Nat))
          Nat.One)
          in |- *.
        leibniz (Nat.Law.addition.successor (&a' \into \Nat) (&a' \into \Nat)) in |- *.
        quod idem est.
      *
        simpl.
        leibniz (conversion.into.nat.case.recurrence.one &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &a') in |- *.
        leibniz conversion.into.nat.case.base in |- *.
        leibniz (Nat.Law.addition.commutativity ((&a' \into \Nat) \add (&a' \into \Nat))
          Nat.One)
          in |- *.
        quod idem est.
    +
      match &carry with | true | false end.
      *
        simpl.
        let proof e
          : (add.avec.carry false &a' &b') \into \Nat
            = ((&a' \into \Nat) \add (&b' \into \Nat))
          := &IH false &b'.
        leibniz (conversion.into.nat.case.recurrence.one (add.avec.carry false &a' &b'))
          in |- *.
        leibniz &e in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &b') in |- *.
        leibniz (Nat.Law.addition.interchange (&a' \into \Nat) (&a' \into \Nat)
          (&b' \into \Nat) (&b' \into \Nat))
          in |- *.
        quod idem est.
      *
        simpl.
        let proof e
          : (add.avec.carry false &a' &b') \into \Nat
            = ((&a' \into \Nat) \add (&b' \into \Nat))
          := &IH false &b'.
        leibniz (conversion.into.nat.case.recurrence.zero (add.avec.carry false &a' &b'))
          in |- *.
        leibniz &e in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &b') in |- *.
        leibniz (Nat.Law.addition.interchange (&a' \into \Nat) (&a' \into \Nat)
          (&b' \into \Nat) (&b' \into \Nat))
          in |- *.
        quod idem est.
    +
      match &carry with | true | false end.
      *
        simpl.
        let proof e
          : (add.avec.carry true &a' &b') \into \Nat
            = Nat.Successor ((&a' \into \Nat) \add (&b' \into \Nat))
          := &IH true &b'.
        leibniz (conversion.into.nat.case.recurrence.zero (add.avec.carry true &a' &b'))
          in |- *.
        leibniz &e in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &b') in |- *.
        leibniz (Nat.Law.addition.successor ((&a' \into \Nat) \add (&b' \into \Nat))
                                        ((&a' \into \Nat) \add (&b' \into \Nat))) in |- *.
        leibniz (Nat.Law.addition.right.successor ((&a' \into \Nat) \add (&a' \into \Nat))
                                              ((&b' \into \Nat) \add (&b' \into \Nat)))
                                                in |- *.
        leibniz (Nat.Law.addition.interchange (&a' \into \Nat) (&a' \into \Nat)
          (&b' \into \Nat) (&b' \into \Nat))
          in |- *.
        quod idem est.
      *
        simpl.
        let proof e
          : (add.avec.carry false &a' &b') \into \Nat
            = ((&a' \into \Nat) \add (&b' \into \Nat))
          := &IH false &b'.
        leibniz (conversion.into.nat.case.recurrence.one (add.avec.carry false &a' &b'))
          in |- *.
        leibniz &e in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &b') in |- *.
        leibniz (Nat.Law.addition.right.successor ((&a' \into \Nat) \add (&a' \into \Nat))
                                              ((&b' \into \Nat) \add (&b' \into \Nat)))
                                                in |- *.
        leibniz (Nat.Law.addition.interchange (&a' \into \Nat) (&a' \into \Nat)
          (&b' \into \Nat) (&b' \into \Nat))
          in |- *.
        quod idem est.
  -
    intros carry b.
    match b with | Unity | AppendZero b' | AppendOne b' end.
    +
      match &carry with | true | false end.
      *
        simpl.
        leibniz (conversion.into.nat.case.recurrence.one (\increment &a')) in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &a') in |- *.
        leibniz conversion.into.nat.case.base in |- *.
        leibniz (conversion.incrementation &a') in |- *.
        leibniz (Nat.Law.addition.commutativity
          (Nat.Successor ((&a' \into \Nat) \add (&a' \into \Nat))) Nat.One)
          in |- *.
        leibniz (Nat.Law.addition.successor (&a' \into \Nat) (&a' \into \Nat)) in |- *.
        quod idem est.
      *
        simpl.
        leibniz (conversion.into.nat.case.recurrence.zero (\increment &a')) in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &a') in |- *.
        leibniz conversion.into.nat.case.base in |- *.
        leibniz (conversion.incrementation &a') in |- *.
        leibniz (Nat.Law.addition.commutativity
          (Nat.Successor ((&a' \into \Nat) \add (&a' \into \Nat))) Nat.One)
          in |- *.
        leibniz (Nat.Law.addition.successor (&a' \into \Nat) (&a' \into \Nat)) in |- *.
        quod idem est.
    +
      match &carry with | true | false end.
      *
        simpl.
        let proof e
          : (add.avec.carry true &a' &b') \into \Nat
            = Nat.Successor ((&a' \into \Nat) \add (&b' \into \Nat))
          := &IH true &b'.
        leibniz (conversion.into.nat.case.recurrence.zero (add.avec.carry true &a' &b'))
          in |- *.
        leibniz &e in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &b') in |- *.
        leibniz (Nat.Law.addition.successor ((&a' \into \Nat) \add (&b' \into \Nat))
                                        ((&a' \into \Nat) \add (&b' \into \Nat))) in |- *.
        leibniz (symm
          (Nat.Law.addition.interchange (&a' \into \Nat) (&a' \into \Nat)
            (&b' \into \Nat) (&b' \into \Nat)))
          in |- *.
        quod idem est.
      *
        simpl.
        let proof e
          : (add.avec.carry false &a' &b') \into \Nat
            = ((&a' \into \Nat) \add (&b' \into \Nat))
          := &IH false &b'.
        leibniz (conversion.into.nat.case.recurrence.one (add.avec.carry false &a' &b'))
          in |- *.
        leibniz &e in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &b') in |- *.
        leibniz (symm
          (Nat.Law.addition.interchange (&a' \into \Nat) (&a' \into \Nat)
            (&b' \into \Nat) (&b' \into \Nat)))
          in |- *.
        quod idem est.
    +
      match &carry with | true | false end.
      *
        simpl.
        let proof e
          : (add.avec.carry true &a' &b') \into \Nat
            = Nat.Successor ((&a' \into \Nat) \add (&b' \into \Nat))
          := &IH true &b'.
        leibniz (conversion.into.nat.case.recurrence.one (add.avec.carry true &a' &b'))
          in |- *.
        leibniz &e in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &b') in |- *.
        leibniz (Nat.Law.addition.successor ((&a' \into \Nat) \add (&b' \into \Nat))
                                        ((&a' \into \Nat) \add (&b' \into \Nat))) in |- *.
        leibniz (Nat.Law.addition.successor ((&a' \into \Nat) \add (&a' \into \Nat))
                                        ((&b' \into \Nat) \add (&b' \into \Nat))) in |- *.
        leibniz (symm
          (Nat.Law.addition.interchange (&a' \into \Nat) (&a' \into \Nat)
            (&b' \into \Nat) (&b' \into \Nat)))
          in |- *.
        quod idem est.
      *
        simpl.
        let proof e
          : (add.avec.carry true &a' &b') \into \Nat
            = Nat.Successor ((&a' \into \Nat) \add (&b' \into \Nat))
          := &IH true &b'.
        leibniz (conversion.into.nat.case.recurrence.zero (add.avec.carry true &a' &b'))
          in |- *.
        leibniz &e in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &a') in |- *.
        leibniz (conversion.into.nat.case.recurrence.one &b') in |- *.
        leibniz (Nat.Law.addition.successor ((&a' \into \Nat) \add (&b' \into \Nat))
                                        ((&a' \into \Nat) \add (&b' \into \Nat))) in |- *.
        leibniz (Nat.Law.addition.successor ((&a' \into \Nat) \add (&a' \into \Nat))
                                        ((&b' \into \Nat) \add (&b' \into \Nat))) in |- *.
        leibniz (symm
          (Nat.Law.addition.interchange (&a' \into \Nat) (&a' \into \Nat)
            (&b' \into \Nat) (&b' \into \Nat)))
          in |- *.
        quod idem est.
Qed.

(* Nat.Fast.Law.conversion.addition *)
Theorem addition
  : \forall (a : Fast) (b : Fast),
        (a \add b) \into \Nat = ((a \into \Nat) \add (b \into \Nat)).
Proof.
  intros a b.
  ipso (conversion.carry false &a &b).
Qed.

(* Nat.Fast.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (a : Fast) (b : Fast),
        (a \mul b) \into \Nat = ((a \into \Nat) \mul (b \into \Nat)).
Proof.
  intros a b.
  match a with
  | Unity
  | AppendZero (a' by IH)
  | AppendOne (a' by IH)
  end by Nat.Fast.induction.
  -
    quod idem est.
  -
    unfold (_ \mul _) at 1 in |- *.
    simpl.
    leibniz (conversion.into.nat.case.recurrence.zero (mul &a' &b)) in |- *.
    leibniz (conversion.into.nat.case.recurrence.zero &a') in |- *.
    let proof IH
      : (mul &a' &b) \into \Nat = (&a' \into \Nat) \mul (&b \into \Nat)
      := &IH.
    leibniz &IH in |- *.
    leibniz (Nat.Law.multiplication.right.distributivity.over.addition
              (&b \into \Nat) (&a' \into \Nat) (&a' \into \Nat)) in |- *.
    quod idem est.
  -
    let proof e := conversion.addition &b ((mul &a' &b) :: 0).
    unfold (_ \mul _) at 1 in |- *.
    simpl.
    leibniz &e in |- *.
    leibniz (conversion.into.nat.case.recurrence.zero (mul &a' &b)) in |- *.
    leibniz (conversion.into.nat.case.recurrence.one &a') in |- *.
    let proof IH
      : (mul &a' &b) \into \Nat = (&a' \into \Nat) \mul (&b \into \Nat)
      := &IH.
    leibniz &IH in |- *.
    leibniz (symm (Nat.Law.multiplication.right.distributivity.over.addition
              (&b \into \Nat) (&a' \into \Nat) (&a' \into \Nat))) in |- *.
    quod idem est.
Qed.

(* Nat.Fast.Law.conversion.squaring *)
Theorem squaring
  : \forall (b : Fast), (square b) \into \Nat = Nat.square (b \into \Nat).
Proof.
  intro b.
  unfold square, Nat.square in |- *.
  ipso (conversion.multiplication &b &b).
Qed.

(* Nat.Fast.Law.conversion.appending *)
Theorem appending
  : \forall (bit : \Bool) (b : Fast),
      (append.bit bit b) \into \Nat = Nat.append.bit bit (b \into \Nat).
Proof.
  intros bit b.
  match &bit with | true | false end; quod idem est.
Qed.

(* Nat.Fast.Law.conversion.exponentiation *)
Theorem exponentiation
  : \forall (a : Fast) (n : Fast),
        (a \pow n) \into \Nat = ((a \into \Nat) \pow (n \into \Nat)).
Proof.
  intros a n.
  lemma split : \forall (x : \Nat) (k : \Nat) (l : \Nat),
    (x \pow k \mul x \pow l = x \pow (k \add l)).
  {
    intros x k l.
    match k with | One | Successor (k' by IH') end by Nat.induction; try? [quod idem est].
    euclid x \pow Nat.Successor k' \mul x \pow l
      = (x \mul x \pow k') \mul x \pow l   per definitionem
      = x
        \mul (x \pow k' \mul x \pow l) per Nat.Law.multiplication.associativity x (x \pow k')
          (x \pow l)
      = x \mul x \pow (k' \add l)          per IH'
      = x \pow (Nat.Successor k' \add l)   per definitionem.
  }
  match n with
  | Unity
  | AppendZero (n' by IH)
  | AppendOne (n' by IH)
  end by Nat.Fast.induction.
  -
    quod idem est.
  -
    unfold (_ \pow _) at 1 in |- *.
    simpl.
    unfold square in |- *.
    leibniz (conversion.multiplication (power &a &n') (power &a &n')) in |- *.
    let proof IH
      : (power &a &n') \into \Nat = (&a \into \Nat) \pow (&n' \into \Nat)
      := &IH.
    leibniz &IH in |- *.
    leibniz (&split (&a \into \Nat) (&n' \into \Nat) (&n' \into \Nat)) in |- *.
    quod idem est.
  -
    unfold (_ \pow _) at 1 in |- *.
    simpl.
    leibniz (conversion.multiplication &a (square (power &a &n'))) in |- *.
    unfold square in |- *.
    leibniz (conversion.multiplication (power &a &n') (power &a &n')) in |- *.
    let proof IH
      : (power &a &n') \into \Nat = (&a \into \Nat) \pow (&n' \into \Nat)
      := &IH.
    leibniz &IH in |- *.
    leibniz (&split (&a \into \Nat) (&n' \into \Nat) (&n' \into \Nat)) in |- *.
    quod idem est.
Qed.

Module difference. (* Nat.Fast.Law.conversion.difference *)

(* A difference [d] stands for [m \sub n] when its outcome agrees with [m] and
 * [n]; the lemmas below carry that agreement through the operations
 * [difference.avec.borrow] applies to the difference of the rest.
 *)
(* Nat.Fast.Law.conversion.difference.doubling *)
Lemma doubling
  : \forall (d : Difference) (m : \Nat) (n : \Nat),
      match d with
      | Difference.Less      => (m < n)%n
      | Difference.Equal     => m = n
      | Difference.Greater p => (n \add (p \into \Nat)) = m
      end ->
      match Difference.append.zero d with
      | Difference.Less      => (m \add m < n \add n)%n
      | Difference.Equal     => (m \add m) = (n \add n)
      | Difference.Greater p => (n \add n \add (p \into \Nat)) = (m \add m)
      end.
Proof.
  intros d m n.
  match d : Difference with | Less | Equal | Greater p end.
  -
    intro h.
    simpl.
    unfold Nat.LessThan in &h |- *.
    match &h : Exists with
    | introduction k e
    end.
    exists (&k \add &k).
    leibniz (symm &e) in |- *.
    leibniz (Nat.Law.addition.interchange &m &k &m &k) in |- *.
    quod idem est.
  -
    intro h.
    simpl.
    leibniz &h in |- *.
    quod idem est.
  -
    intro h.
    simpl.
    leibniz (symm &h) in |- *.
    leibniz (Nat.Law.addition.interchange &n (&p \into \Nat) &n (&p \into \Nat))
      in |- *.
    quod idem est.
Qed.

Module doubling. (* Nat.Fast.Law.conversion.difference.doubling *)

(* Nat.Fast.Law.conversion.difference.doubling.successor *)
Lemma successor
  : \forall (d : Difference) (m : \Nat) (n : \Nat),
      match d with
      | Difference.Less      => (m < n)%n
      | Difference.Equal     => m = n
      | Difference.Greater p => (n \add (p \into \Nat)) = m
      end ->
      match Difference.append.one d with
      | Difference.Less      => (Nat.Successor (m \add m) < n \add n)%n
      | Difference.Equal     => Nat.Successor (m \add m) = (n \add n)
      | Difference.Greater p => (n \add n \add (p \into \Nat)) = Nat.Successor (m \add m)
      end.
Proof.
  intros d m n.
  match d : Difference with | Less | Equal | Greater p end.
  -
    intro h.
    simpl.
    unfold Nat.LessThan in &h |- *.
    match &h : Exists with | introduction k e end.
    match &k with | One | Successor k' end.
    +
      exists Nat.One.
      euclid Nat.Successor (&m \add &m) \add Nat.One
        = (&m \add &m)
          \add (Nat.One \add Nat.One) per Nat.Law.addition.right.successor (&m \add &m) Nat.One
        = (&m \add Nat.One)
          \add (&m \add Nat.One) per Nat.Law.addition.interchange &m Nat.One &m Nat.One
        = &n \add &n                               per &e.
    +
      exists (&k' \add Nat.Successor &k').
      euclid Nat.Successor (&m \add &m) \add (&k' \add Nat.Successor &k')
        = (&m \add &m) \add Nat.Successor (&k' \add Nat.Successor &k')
          per Nat.Law.addition.right.successor (&m \add &m) (&k' \add Nat.Successor &k')
        = (&m \add &m) \add (Nat.Successor &k' \add Nat.Successor &k') per definitionem
        = (&m \add Nat.Successor &k') \add (&m \add Nat.Successor &k')
          per Nat.Law.addition.interchange &m (Nat.Successor &k') &m (Nat.Successor &k')
        = &n \add &n per &e.
  -
    intro h.
    simpl.
    leibniz &h in |- *.
    leibniz conversion.into.nat.case.base in |- *.
    leibniz (Nat.Law.addition.commutativity (&n \add &n) Nat.One) in |- *.
    quod idem est.
  -
    intro h.
    simpl.
    leibniz (conversion.into.nat.case.recurrence.one &p) in |- *.
    leibniz (Nat.Law.addition.right.successor (&n \add &n)
      ((&p \into \Nat) \add (&p \into \Nat)))
      in |- *.
    leibniz (symm &h) in |- *.
    leibniz (Nat.Law.addition.interchange &n (&p \into \Nat) &n (&p \into \Nat))
      in |- *.
    quod idem est.
Qed.

End doubling. (* Nat.Fast.Law.conversion.difference.doubling *)

(* Nat.Fast.Law.conversion.difference.cancellation *)
Lemma cancellation
  : \forall (d : Difference) (m : \Nat) (n : \Nat),
      match d with
      | Difference.Less      => (Nat.Successor m < Nat.Successor n)%n
      | Difference.Equal     => Nat.Successor m = Nat.Successor n
      | Difference.Greater p => (Nat.Successor n \add (p \into \Nat)) = Nat.Successor m
      end
      \Biconditional
      match d with
      | Difference.Less      => (m < n)%n
      | Difference.Equal     => m = n
      | Difference.Greater p => (n \add (p \into \Nat)) = m
      end.
Proof.
  intros d m n.
  match d : Difference with | Less | Equal | Greater p end.
  -
    divide et impera.
    +
      ipso (@Nat.Law.successor.order.monotonicity.inversion &m &n).
    +
      ipso (@Nat.Law.successor.order.monotonicity &m &n).
  -
    divide et impera.
    +
      ipso (@Nat.Law.successor.injectivity &m &n).
    +
      intro e.
      ipso (congru Nat.Successor, &e).
  -
    divide et impera.
    +
      intro e.
      ipso (Nat.Law.successor.injectivity &e).
    +
      intro e.
      ipso (congru Nat.Successor, &e).
Qed.

End difference. (* Nat.Fast.Law.conversion.difference *)

(* Nat.Fast.Law.conversion.borrow *)
Lemma borrow
  : \forall (borrow : \Bool) (a : Fast) (b : Fast),
      match borrow with
      | true  =>
          match difference.avec.borrow true a b with
          | Difference.Less      => ((a \into \Nat) < Nat.Successor (b \into \Nat))%n
          | Difference.Equal     => (a \into \Nat) = Nat.Successor (b \into \Nat)
          | Difference.Greater p =>
            (Nat.Successor (b \into \Nat) \add (p \into \Nat)) = (a \into \Nat)
          end
      | false =>
          match difference.avec.borrow false a b with
          | Difference.Less      => ((a \into \Nat) < (b \into \Nat))%n
          | Difference.Equal     => (a \into \Nat) = (b \into \Nat)
          | Difference.Greater p =>
            ((b \into \Nat) \add (p \into \Nat)) = (a \into \Nat)
          end
      end.
Proof.
  intros borrow a.
  extro &borrow.
  match a with
  | Unity
  | AppendZero (a' by IH)
  | AppendOne (a' by IH)
  end by Nat.Fast.induction.
  -
    intros borrow b.
    match b with
    | Unity
    | AppendZero b'
    | AppendOne b'
    end.
    +
      match borrow with | true | false end; try? [quod idem est].
      simpl.
      unfold Nat.LessThan in |- *.
      exists Nat.One.
      quod idem est.
    +
      match borrow with | true | false end.
      *
        simpl.
        unfold Nat.LessThan in |- *.
        exists ((&b' \into \Nat) \add (&b' \into \Nat)).
        quod idem est.
      *
        simpl.
        unfold Nat.LessThan in |- *.
        leibniz (conversion.into.nat.case.recurrence.zero &b') in |- *.
        match (&b' \into \Nat) with | One | Successor k end.
        --
          exists Nat.One.
          quod idem est.
        --
          exists (&k \add Nat.Successor &k).
          quod idem est.
    +
      match borrow with | true | false end.
      *
        simpl.
        unfold Nat.LessThan in |- *.
        exists (Nat.Successor ((&b' \into \Nat) \add (&b' \into \Nat))).
        quod idem est.
      *
        simpl.
        unfold Nat.LessThan in |- *.
        exists ((&b' \into \Nat) \add (&b' \into \Nat)).
        quod idem est.
  -
    intros borrow b.
    match b with
    | Unity
    | AppendZero b'
    | AppendOne b'
    end.
    +
      match borrow with | true | false end.
      *
        let proof facto := conversion.difference.doubling
          (difference.avec.borrow false &a' Unity) (&a' \into \Nat) Nat.One
            (&IH false Unity).
        ipso facto.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference.avec.borrow false &a' Unity) (&a' \into \Nat) Nat.One
                        (&IH false Unity).
        let proof facto := modus aequans
          (conversion.difference.cancellation
            (Difference.append.one (difference.avec.borrow false &a' Unity))
            ((&a' \into \Nat) \add (&a' \into \Nat)) Nat.One),
          &h.
        ipso facto.
    +
      match borrow with | true | false end.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference.avec.borrow true &a' &b') (&a' \into \Nat)
                        (Nat.Successor (&b' \into \Nat)) (&IH true &b').
        leibniz (Nat.Law.addition.successor (&b' \into \Nat) (&b' \into \Nat)) in &h.
        let proof facto := modus aequans
          (conversion.difference.cancellation
            (Difference.append.one (difference.avec.borrow true &a' &b'))
            ((&a' \into \Nat) \add (&a' \into \Nat))
            (Nat.Successor ((&b' \into \Nat) \add (&b' \into \Nat)))),
          &h.
        ipso facto.
      *
        let proof facto := conversion.difference.doubling
          (difference.avec.borrow false &a' &b') (&a' \into \Nat) (&b' \into \Nat)
          (&IH false &b').
        ipso facto.
    +
      match borrow with | true | false end.
      *
        let proof h := conversion.difference.doubling
                        (difference.avec.borrow true &a' &b') (&a' \into \Nat)
                        (Nat.Successor (&b' \into \Nat)) (&IH true &b').
        leibniz (Nat.Law.addition.successor (&b' \into \Nat) (&b' \into \Nat)) in &h.
        ipso &h.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference.avec.borrow true &a' &b') (&a' \into \Nat)
                        (Nat.Successor (&b' \into \Nat)) (&IH true &b').
        leibniz (Nat.Law.addition.successor (&b' \into \Nat) (&b' \into \Nat)) in &h.
        let proof facto := modus aequans
          (conversion.difference.cancellation
            (Difference.append.one (difference.avec.borrow true &a' &b'))
            ((&a' \into \Nat) \add (&a' \into \Nat))
            (Nat.Successor ((&b' \into \Nat) \add (&b' \into \Nat)))),
          &h.
        ipso facto.
  -
    intros borrow b.
    match b with
    | Unity
    | AppendZero b'
    | AppendOne b'
    end.
    +
      match borrow with
      | true
      | false
      end; try? [quod idem est].
      let proof facto
        := conversion.difference.doubling.successor
          (difference.avec.borrow false &a' Unity)
          (&a' \into \Nat)
          Nat.One
          (&IH false Unity).
      ipso facto.
    +
      match borrow with
      | true
      | false
      end.
      *
        let proof h
          := conversion.difference.doubling
            (difference.avec.borrow false &a' &b')
            (&a' \into \Nat)
            (&b' \into \Nat)
            (&IH false &b').
        let proof facto
          := modus aequans
              (conversion.difference.cancellation
                (Difference.append.zero (difference.avec.borrow false &a' &b'))
                ((&a' \into \Nat) \add (&a' \into \Nat))
                ((&b' \into \Nat) \add (&b' \into \Nat))),
            &h.
        ipso facto.
      *
        let proof facto := conversion.difference.doubling.successor
          (difference.avec.borrow false &a' &b') (&a' \into \Nat) (&b' \into \Nat)
          (&IH false &b').
        ipso facto.
    +
      match borrow with
      | true
      | false
      end.
      *
        let proof facto
          := conversion.difference.doubling.successor
            (difference.avec.borrow true &a' &b')
            (&a' \into \Nat)
            (Nat.Successor (&b' \into \Nat))
            (&IH true &b').
        leibniz (Nat.Law.addition.successor (&b' \into \Nat) (&b' \into \Nat)) in facto.
        ipso facto.
      *
        let proof h
          := conversion.difference.doubling
            (difference.avec.borrow false &a' &b')
            (&a' \into \Nat)
            (&b' \into \Nat)
            (&IH false &b').
        let proof facto
          := modus aequans
            (conversion.difference.cancellation
              (Difference.append.zero (difference.avec.borrow false &a' &b'))
              ((&a' \into \Nat) \add (&a' \into \Nat))
              ((&b' \into \Nat) \add (&b' \into \Nat))),
            &h.
        ipso facto.
Qed.

(* What each outcome of [difference] says of the two numbers. *)
(* Nat.Fast.Law.conversion.difference *)
Lemma difference
  : \forall (a : Fast) (b : Fast),
      match Nat.Fast.difference a b with
      | Difference.Less      => ((a \into \Nat) < (b \into \Nat))%n
      | Difference.Equal     => (a \into \Nat) = (b \into \Nat)
      | Difference.Greater p => ((b \into \Nat) \add (p \into \Nat)) = (a \into \Nat)
      end.
Proof.
  intros a b.
  ipso (conversion.borrow false &a &b).
Qed.

Module comparison. (* Nat.Fast.Law.conversion.comparison *)

(* Nat.Fast.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (a : Fast) (b : Fast),
      equal_to a b = ((a \into \Nat) == (b \into \Nat)).
Proof.
  intros a b.
  unfold equal_to in |- *.
  let proof h := conversion.difference &a &b.
  extro &h.
  match (Nat.Fast.difference &a &b) : Difference with | Less | Equal | Greater p end; intro h.
  - match ((&a \into \Nat) == (&b \into \Nat)) with
    | true
    | false
    end |- c; try? [quod idem est].
    let proof e
      := modus aequans (Setoid.Decidable.reflection (&a \into \Nat) (&b \into \Nat)),
        &c.
    leibniz &e in &h.
    let proof falso := Nat.Law.order.strict.irreflexivity (&b \into \Nat) &h.
    ex falso quodlibet.
  - ipso
    (modus aequans (Setoid.Decidable.reflection (&a \into \Nat) (&b \into \Nat)), &h).
  - match ((&a \into \Nat) == (&b \into \Nat)) with
    | true
    | false
    end |- c; try? [quod idem est].
    let proof e
      := modus aequans (Setoid.Decidable.reflection (&a \into \Nat) (&b \into \Nat)),
        &c.
    lemma greater
      : ((&b \into \Nat) < (&a \into \Nat))%n.
    {
      unfold Nat.LessThan in |- *.
      exists (&p \into \Nat).
      ipso &h.
    }
    leibniz &e in &greater.
    ex (Nat.Law.order.strict.irreflexivity (&b \into \Nat) &greater) quodlibet.
Qed.

(* Nat.Fast.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (a : Fast) (b : Fast),
      less_than a b = ((a \into \Nat) \precedes (b \into \Nat)).
Proof.
  intros a b.
  unfold less_than in |- *.
  let proof h := conversion.difference &a &b.
  extro &h.
  match (Nat.Fast.difference &a &b) : Difference with | Less | Equal | Greater p end; intro h.
  - ipso (modus aequans (Ordered.reflection (&a \into \Nat) (&b \into \Nat)), &h).
  - match ((&a \into \Nat) \precedes (&b \into \Nat)) with
    | true
    | false
    end |- c; try? [quod idem est].
    let proof less
      := modus aequans (Ordered.reflection (&a \into \Nat) (&b \into \Nat)), &c.
    leibniz &h in &less.
    ex (Nat.Law.order.strict.irreflexivity (&b \into \Nat) &less) quodlibet.
  - match ((&a \into \Nat) \precedes (&b \into \Nat)) with
    | true
    | false
    end |- c; try? [quod idem est].
    let proof less
      := modus aequans (Ordered.reflection (&a \into \Nat) (&b \into \Nat)), &c.
    lemma greater
      : ((&b \into \Nat) < (&a \into \Nat))%n.
    {
      unfold Nat.LessThan in |- *.
      exists (&p \into \Nat).
      ipso &h.
    }
    let proof falso
      := Nat.Law.order.strict.irreflexivity
          (&a \into \Nat)
          (Nat.Law.order.strict.transitivity &less &greater).
    ex &falso quodlibet.
Qed.

End comparison. (* Nat.Fast.Law.conversion.comparison *)

(* Nat.Fast.Law.conversion.subtraction *)
Theorem subtraction
  : \forall (a : Fast) (b : Fast),
      (\into \Nat) \map (a \sub b) = ((a \into \Nat) \sub (b \into \Nat)).
Proof.
  intros a b.
  unfold (_ \sub _) at 1 in |- *.
  unfold (_ \map _) in |- *.
  simpl.
  unfold sub in |- *.
  let proof h := conversion.difference &a &b.
  extro &h.
  match (Nat.Fast.difference &a &b) : Difference with
  | Less
  | Equal
  | Greater p
  end.
  -
    intro h.
    simpl.
    let proof le
      : ((&a \into \Nat) <= (&b \into \Nat))%n
      := _ \disj &h.
    ipso (Nat.Law.subtraction.truncation &le).
  -
    intro h.
    simpl.
    let proof le
      : ((&a \into \Nat) <= (&b \into \Nat))%n
      := &h \disj _.
    ipso (Nat.Law.subtraction.truncation &le).
  -
    intro h.
    simpl.
    leibniz (symm &h) in |- *.
    leibniz
      (Nat.Law.addition.commutativity (&b \into \Nat) (&p \into \Nat)) in |- *.
    ipso (Nat.Law.subtraction.inversion.addition (&p \into \Nat) (&b \into \Nat)).
Qed.

Module subtraction. (* Nat.Fast.Law.conversion.subtraction *)

(* Nat.Fast.Law.conversion.subtraction.saturating *)
Theorem saturating
  : \forall (a : Fast) (b : Fast),
      (sub.saturating a b) \into \Nat
        = Nat.sub.saturating (a \into \Nat) (b \into \Nat).
Proof.
  intros a b.
  unfold sub.saturating, Nat.sub.saturating in |- *.
  let proof e := conversion.subtraction &a &b.
  extro &e.
  match (&a \sub &b) with
  | None
  | Some k
  end.
  -
    intro e.
    unfold (_ \map _) in &e.
    simpl &e.
    leibniz (symm &e) in |- *.
    quod idem est.
  -
    intro e.
    unfold (_ \map _) in &e.
    simpl &e.
    leibniz (symm &e) in |- *.
    quod idem est.
Qed.

End subtraction. (* Nat.Fast.Law.conversion.subtraction *)

Module decrementation. (* Nat.Fast.Law.conversion.decrementation *)

(* Nat.Fast.Law.conversion.decrementation.saturating *)
Theorem saturating
  : \forall (b : Fast),
      (decrement.saturating b) \into \Nat = Nat.decrement.saturating (b \into \Nat).
Proof.
  intro b.
  ipso (conversion.subtraction.saturating b Unity).
Qed.

End decrementation. (* Nat.Fast.Law.conversion.decrementation *)

(* Nat.Fast.Law.conversion.decrementation *)
Theorem decrementation
  : \forall (b : Fast), (\into \Nat) \map (\decrement b) = \decrement (b \into \Nat).
Proof.
  intro b.
  ipso (conversion.subtraction b Unity).
Qed.

(* Nat.Fast.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {a : Fast} {b : Fast}, (a \into \Nat) = (b \into \Nat) -> a = b.
Proof.
  intros a b e.
  leibniz
    <- (conversion.section &a),
    <- (conversion.section &b)
    in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* Nat.Fast.Law.conversion.order *)
Theorem order
  : \forall (a : Fast) (b : Fast),
        LessThan a b \Biconditional Nat.LessThan (a \into \Nat) (b \into \Nat).
Proof.
  intros a b.
  divide et impera.
  -
    intro h.
    unfold LessThan in &h.
    match &h : Exists with
    | introduction k e
    end.
    unfold Nat.LessThan in |- *.
    exists (&k \into \Nat).
    leibniz (symm &e) in |- *.
    leibniz (conversion.addition &a &k) in |- *.
    quod idem est.
  -
    intro h.
    unfold Nat.LessThan in &h.
    match &h : Exists with
    | introduction j e
    end.
    unfold LessThan in |- *.
    exists (&j \into Fast).
    lemma f
      : (&a \add (&j \into Fast)) \into \Nat = (&b \into \Nat).
    {
      leibniz
        -> (conversion.addition &a (&j \into Fast)),
        -> (conversion.retraction &j)
        in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

Module reflexive. (* Nat.Fast.Law.conversion.reflexive *)

(* Nat.Fast.Law.conversion.reflexive.order *)
Theorem order
  : \forall (a : Fast) (b : Fast),
      LessThanOrEqualTo a b
        \Biconditional Nat.LessThanOrEqualTo (a \into \Nat) (b \into \Nat).
Proof.
  intros a b.
  unfold LessThanOrEqualTo, Nat.LessThanOrEqualTo in |- *.
  divide et impera.
  -
    intro h.
    match &h : Disjunction with
    | introduction_left e
    | introduction_right l
    end.
    + disj (congru (\into \Nat), &e), _.
    + disj _, (modus aequans (conversion.order &a &b), &l).
  -
    intro h.
    match &h : Disjunction with
    | introduction_left e
    | introduction_right l
    end.
    + disj (conversion.injectivity &e), _.
    + disj _, (modus aequans (conversion.order &a &b), &l).
Qed.

End reflexive. (* Nat.Fast.Law.conversion.reflexive *)

(* The conversion and the laws with which [mutatis mutandis] moves a statement
 * about [Nat.Fast] into [Nat], set at the end of [conversion], after the laws
 * they name, so that every later proof can use the tactic.
 *)
#[global]
Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Into.into Fast \Nat Nat_Fast_into_nat),
      constr:(@Nat.Fast.Law1.conversion.injectivity))
    :: known ().

#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Nat.Fast.Law1.conversion.incrementation)
    :: constr:(@Nat.Fast.Law1.conversion.decrementation)
    :: constr:(@Nat.Fast.Law1.conversion.decrementation.saturating)
    :: constr:(@Nat.Fast.Law1.conversion.addition)
    :: constr:(@Nat.Fast.Law1.conversion.multiplication)
    :: constr:(@Nat.Fast.Law1.conversion.squaring)
    :: constr:(@Nat.Fast.Law1.conversion.appending)
    (* A literal is written with the constructors, which the law on [append.bit]
     * does not match as written; computing [into] on them would double the term
     * at every bit.
     *)
    :: constr:(((\fun (b : Fast) . Nat.Fast.Law1.conversion.appending false b)
                : \forall (b : Fast),
                    (Nat.Fast.AppendZero b) \into \Nat
                    = Nat.append.bit false (b \into \Nat)))
    :: constr:(((\fun (b : Fast) . Nat.Fast.Law1.conversion.appending true b)
                : \forall (b : Fast),
                    (Nat.Fast.AppendOne b) \into \Nat
                    = Nat.append.bit true (b \into \Nat)))
    :: constr:(@Nat.Fast.Law1.conversion.exponentiation)
    :: constr:(@Nat.Fast.Law1.conversion.comparison.equality)
    :: constr:(@Nat.Fast.Law1.conversion.comparison.strict)
    :: constr:(@Nat.Fast.Law1.conversion.subtraction)
    :: constr:(@Nat.Fast.Law1.conversion.subtraction.saturating)
    :: constr:(@Nat.Fast.Law1.conversion.order)
    :: constr:(@Nat.Fast.Law1.conversion.reflexive.order)
    :: known ().

End conversion. (* Nat.Fast.Law.conversion *)

Module addition. (* Nat.Fast.Law.addition *)

(* Nat.Fast.Law.addition.associativity *)
Theorem associativity
  : \forall (a : Fast) (b : Fast) (c : Fast), (a \add b) \add c = a \add (b \add c).
Proof.
  intros a b c.
  lemma f
    : ((&a \add &b) \add &c) \into \Nat = (&a \add (&b \add &c)) \into \Nat.
  {
    leibniz
      -> (conversion.addition (&a \add &b) &c),
      -> (conversion.addition &a &b),
      -> (conversion.addition &a (&b \add &c)),
      -> (conversion.addition &b &c)
      in |- *.
    let proof facto
      := Nat.Law.addition.associativity (&a \into \Nat) (&b \into \Nat)
        (&c \into \Nat).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat.Fast.Law.addition.commutativity *)
Theorem commutativity : \forall (a : Fast) (b : Fast), a \add b = b \add a.
Proof.
  intros a b.
  lemma f : (&a \add &b) \into \Nat = (&b \add &a) \into \Nat.
  {
    leibniz
      -> (conversion.addition &a &b),
      -> (conversion.addition &b &a)
      in |- *.
    let proof facto := Nat.Law.addition.commutativity (&a \into \Nat) (&b \into \Nat).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat.Fast.Law.addition.cancellativity *)
Theorem cancellativity
  : \forall (a : Fast) (b : Fast) (c : Fast),
    (a \add b = a \add c -> b = c) \Conjunction (a \add b = c \add b -> a = c).
Proof.
  intros a b c.
  let proof n :=
    Nat.Law.addition.cancellativity (&a \into \Nat) (&b \into \Nat)
      (&c \into \Nat).
  match &n with | introduction l r end.
  divide et impera.
  -
    intro e.
    let proof f := congru (\into \Nat), &e.
    leibniz
      -> (conversion.addition &a &b),
      -> (conversion.addition &a &c)
      in &f.
    ipso (conversion.injectivity (&l &f)).
  -
    intro e.
    let proof f := congru (\into \Nat), &e.
    leibniz
      -> (conversion.addition &a &b),
      -> (conversion.addition &c &b)
      in &f.
    ipso (conversion.injectivity (&r &f)).
Qed.

End addition. (* Nat.Fast.Law.addition *)

Module multiplication. (* Nat.Fast.Law.multiplication *)

(* Nat.Fast.Law.multiplication.associativity *)
Theorem associativity
  : \forall (a : Fast) (b : Fast) (c : Fast), (a \mul b) \mul c = a \mul (b \mul c).
Proof.
  intros a b c.
  lemma f : ((&a \mul &b) \mul &c) \into \Nat = (&a \mul (&b \mul &c)) \into \Nat.
  {
    leibniz
      -> (conversion.multiplication (&a \mul &b) &c),
      -> (conversion.multiplication &a &b),
      -> (conversion.multiplication &a (&b \mul &c)),
      -> (conversion.multiplication &b &c)
      in |- *.
    let proof facto
      := Nat.Law.multiplication.associativity (&a \into \Nat) (&b \into \Nat)
        (&c \into \Nat).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat.Fast.Law.multiplication.commutativity *)
Theorem commutativity : \forall (a : Fast) (b : Fast), a \mul b = b \mul a.
Proof.
  intros a b.
  lemma f : (&a \mul &b) \into \Nat = (&b \mul &a) \into \Nat.
  {
    leibniz
      -> (conversion.multiplication &a &b),
      -> (conversion.multiplication &b &a)
      in |- *.
    let proof facto :=
      Nat.Law.multiplication.commutativity (&a \into \Nat) (&b \into \Nat).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat.Fast.Law.multiplication.identity *)
Theorem identity
  : \forall (b : Fast), (Unity \mul b = b) \Conjunction (b \mul Unity = b).
Proof.
  intro b.
  divide et impera; try? [quod idem est].
  lemma f : (&b \mul Unity) \into \Nat = (&b \into \Nat).
  {
    leibniz (conversion.multiplication &b Unity) in |- *.
    ipso (Nat.Law.multiplication.right.identity (&b \into \Nat)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat.Fast.Law.multiplication.cancellativity *)
Theorem cancellativity
  : \forall (a : Fast) (b : Fast) (c : Fast),
      (a \mul b = a \mul c -> b = c) \Conjunction (a \mul b = c \mul b -> a = c).
Proof.
  intros a b c.
  let proof n :=
    Nat.Law.multiplication.cancellativity (&a \into \Nat) (&b \into \Nat)
      (&c \into \Nat).
  match &n : Conjunction with | introduction l r end.
  divide et impera.
  -
    intro e.
    let proof f := congru (\into \Nat), &e.
    leibniz
      -> (conversion.multiplication &a &b),
      -> (conversion.multiplication &a &c)
      in &f.
    ipso (conversion.injectivity (&l &f)).
  -
    intro e.
    let proof f := congru (\into \Nat), &e.
    leibniz
      -> (conversion.multiplication &a &b),
      -> (conversion.multiplication &c &b)
      in &f.
    ipso (conversion.injectivity (&r &f)).
Qed.

End multiplication. (* Nat.Fast.Law.multiplication *)

Module order. (* Nat.Fast.Law.order *)

Module strict. (* Nat.Fast.Law.order.strict *)

(* Nat.Fast.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {a : Fast} {b : Fast} {c : Fast}, a < b -> b < c -> a < c.
Proof.
  intros a b c h1 h2.
  let proof n := Nat.Law.order.strict.transitivity
                  (modus aequans (conversion.order &a &b), &h1)
                  (modus aequans (conversion.order &b &c), &h2).
  ipso (modus aequans (conversion.order &a &c), &n).
Qed.

(* Nat.Fast.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (b : Fast), \neg (b < b).
Proof.
  intro b.
  mutatis mutandis (Fast -> \Nat) in |- *.
  ipso (Nat.Law.order.strict.irreflexivity (&b \into \Nat)).
Qed.

(* Nat.Fast.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (a : Fast) (b : Fast), (a < b) \Disjunction (a = b) \Disjunction (b < a).
Proof.
  intros a b.
  let proof t := Nat.Law.order.strict.trichotomy (&a \into \Nat) (&b \into \Nat).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj (modus aequans (conversion.order &a &b), &less), _.
  - match &rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.injectivity &equal) \disj _)).
    + ipso (_ \disj (_ \disj (modus aequans (conversion.order &b &a), &greater))).
Qed.

(* Nat.Fast.Law.order.strict.reflection *)
Theorem reflection
  : \forall (a : Fast) (b : Fast), less_than a b = true \Biconditional a < b.
Proof.
  intros a b.
  leibniz (conversion.comparison.strict &a &b) in |- *.
  let proof r := Ordered.reflection (&a \into \Nat) (&b \into \Nat).
  divide et impera.
  - intro c.
    ipso (modus aequans (conversion.order &a &b), (modus aequans &r, &c)).
  - intro h.
    ipso (modus aequans &r, (modus aequans (conversion.order &a &b), &h)).
Qed.

End strict. (* Nat.Fast.Law.order.strict *)

End order. (* Nat.Fast.Law.order *)

Module equality. (* Nat.Fast.Law.equality *)

(* Nat.Fast.Law.equality.reflection *)
Theorem reflection
  : \forall (a : Fast) (b : Fast), equal_to a b = true \Biconditional a = b.
Proof.
  intros a b.
  leibniz (conversion.comparison.equality &a &b) in |- *.
  let proof r := Setoid.Decidable.reflection (&a \into \Nat) (&b \into \Nat).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity (modus aequans &r, &e)).
  - intro e.
    ipso (modus aequans &r, (congru (\into \Nat), &e)).
Qed.

End equality. (* Nat.Fast.Law.equality *)

Module length. (* Nat.Fast.Law.length *)

(* [b] has [length b] bits: [2^(length b \sub 1) <= b < 2^(length b)]. *)
(* Nat.Fast.Law.length.boundedness *)
Theorem boundedness
  : \forall (b : Fast),
        b < (Unity :: 0) \pow length b \Conjunction (Unity :: 0) \pow length b <= (b :: 0).
Proof.
  intro b.
  lemma doubling : \forall (l : Fast),
    (Unity :: 0) \pow (\increment l) = ((Unity :: 0) \pow l) :: 0.
  {
    intro l.
    mutatis mutandis (Fast -> \Nat) in |- *.
    quod idem est.
  }
  lemma doubled : \forall (x : Fast) (y : Fast), x < y -> (x :: 0) < (y :: 0).
  {
    intros x y h.
    unfold LessThan in &h |- *.
    match &h : Exists with | introduction k e end.
    exists (&k :: 0).
    leibniz (symm &e) in |- *.
    quod idem est.
  }
  lemma kept : \forall (x : Fast) (y : Fast), x <= y -> (x :: 0) <= (y :: 0).
  {
    intros x y h.
    match &h : Disjunction with | introduction_left same | introduction_right less end.
    - leibniz &same in |- *.
      ipso (Closure.Reflexive.Law.reflexivity (&y :: 0)).
    - ipso (Closure.Reflexive.Law.inclusion _ _ (&doubled &x &y &less)).
  }
  lemma left : \forall (x : Fast) (y : Fast) (z : Fast), x <= y -> y < z -> x < z.
  {
    intros x y z h k.
    match &h : Disjunction with | introduction_left same | introduction_right less end.
    - leibniz &same in |- *.
      ipso &k.
    - ipso (order.strict.transitivity &less &k).
  }
  lemma right : \forall (x : Fast) (y : Fast) (z : Fast), x < y -> y <= z -> x < z.
  {
    intros x y z h k.
    match &k : Disjunction with | introduction_left same | introduction_right less end.
    - leibniz (symm &same) in |- *.
      ipso &h.
    - ipso (order.strict.transitivity &h &less).
  }
  lemma tight : \forall (c : Fast), (\increment c) <= (Unity :: 0) \pow length c.
  {
    intro c.
    match &c with
    | Unity | AppendZero (c' by IH) | AppendOne (c' by IH)
    end by Nat.Fast.induction.
    - ipso (Closure.Reflexive.Law.reflexivity (Unity :: 0)).
    - lemma unfolding : length (&c' :: 0) = (\increment (length &c')).
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&doubling (length &c'))
        in |- *.
      lemma step : (&c' :: 1) < ((\increment &c') :: 0).
      {
        unfold LessThan in |- *.
        exists Unity.
        quod idem est.
      }
      let proof facto := Closure.Reflexive.Law.inclusion _ _ (&right _ _ _ &step (&kept _ _ &IH)).
      ipso facto.
    - lemma unfolding : length (&c' :: 1) = (\increment (length &c')).
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&doubling (length &c'))
        in |- *.
      ipso (&kept _ _ &IH).
  }
  lemma lower : \forall (c : Fast), (Unity :: 0) \pow length c <= (c :: 0).
  {
    intro c.
    match &c with
    | Unity | AppendZero (c' by IH) | AppendOne (c' by IH)
    end by Nat.Fast.induction.
    - ipso (Closure.Reflexive.Law.reflexivity (Unity :: 0)).
    - lemma unfolding : length (&c' :: 0) = (\increment (length &c')).
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&doubling (length &c'))
        in |- *.
      ipso (&kept _ _ &IH).
    - lemma unfolding : length (&c' :: 1) = (\increment (length &c')).
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&doubling (length &c'))
        in |- *.
      lemma step : ((&c' :: 0) :: 0) < ((&c' :: 1) :: 0).
      {
        lemma inner : (&c' :: 0) < (&c' :: 1).
        {
          unfold LessThan in |- *.
          exists Unity.
          quod idem est.
        }
        ipso (&doubled _ _ &inner).
      }
      let proof facto := Closure.Reflexive.Law.inclusion _ _ (&left _ _ _ (&kept _ _ &IH) &step).
      ipso facto.
  }
  lemma below : &b < (\increment &b).
  {
    unfold LessThan in |- *.
    exists Unity.
    mutatis mutandis (Fast -> \Nat) in |- *.
    leibniz (Nat.Law.addition.commutativity (&b \into \Nat) Nat.One) in |- *.
    quod idem est.
  }
  ipso ((&right _ _ _ &below (&tight &b)) \conj (&lower &b)).
Qed.

End length. (* Nat.Fast.Law.length *)

Module dec. (* Nat.Fast.Law.dec *)

Module leading. (* Nat.Fast.Law.dec.leading *)

(* The digits of a [Fast] open with a digit from 1 to 9: there is a first
 * digit, since [b] is not 0, and doubling keeps it from being 0, as a carry
 * out of it becomes a new first digit 1.
 *)
(* Nat.Fast.Law.dec.leading.positivity *)
Theorem positivity
  : \forall (b : Fast),
      match represent.dec b with
      | Literal.DEC.Unsigned.End    => \Falsum
      | Literal.DEC.Unsigned.Zero _ => \Falsum
      | _                             => \Verum
      end.
Proof.
  intro b.
  match &b with
  | Unity | AppendZero (b' by IH) | AppendOne (b' by IH)
  end by Nat.Fast.induction.
  - simpl.
    ipso \verum.
  - simpl.
    match
      (represent.dec &b')
      : Literal.DEC.Unsigned
    with
    | End
    | Zero  d
    | One   d
    | Two   d
    | Three d
    | Four  d
    | Five  d
    | Six   d
    | Seven d
    | Eight d
    | Nine  d
    end.
    + ex &IH quodlibet.
    + ex &IH quodlibet.
    + simpl.
      match (double.dec.avec.carry false &d) : Product with
      | introduction o e
      end.
      match &o with | true | false end; simpl; ipso \verum.
    + simpl.
      match (double.dec.avec.carry false &d) : Product with | introduction o e end.
      match &o with | true | false end; simpl; ipso \verum.
    + simpl.
      match (double.dec.avec.carry false &d) : Product with | introduction o e end.
      match &o with | true | false end; simpl; ipso \verum.
    + simpl.
      match (double.dec.avec.carry false &d) : Product with | introduction o e end.
      match &o with | true | false end; simpl; ipso \verum.
    + simpl.
      ipso \verum.
    + simpl.
      ipso \verum.
    + simpl.
      ipso \verum.
    + simpl.
      ipso \verum.
    + simpl.
      ipso \verum.
  - simpl.
    match (represent.dec &b') : Literal.DEC.Unsigned with
    | End | Zero d | One d | Two d | Three d | Four d
    | Five d | Six d | Seven d | Eight d | Nine d
    end.
    + ex &IH quodlibet.
    + ex &IH quodlibet.
    + simpl. match (double.dec.avec.carry true &d) : Product with | introduction o e end.
      match &o with | true | false end; simpl; ipso \verum.
    + simpl. match (double.dec.avec.carry true &d) : Product with | introduction o e end.
      match &o with | true | false end; simpl; ipso \verum.
    + simpl. match (double.dec.avec.carry true &d) : Product with | introduction o e end.
      match &o with | true | false end; simpl; ipso \verum.
    + simpl. match (double.dec.avec.carry true &d) : Product with | introduction o e end.
      match &o with | true | false end; simpl; ipso \verum.
    + simpl.
      ipso \verum.
    + simpl.
      ipso \verum.
    + simpl.
      ipso \verum.
    + simpl.
      ipso \verum.
    + simpl.
      ipso \verum.
Qed.

End leading. (* Nat.Fast.Law.dec.leading *)

End dec. (* Nat.Fast.Law.dec *)

End Law1. (* Nat.Fast.Law *)
Import Law1.

#[export]
Instance Nat_Fast_comparable
  : Comparable Fast :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := equality.reflection |}.

#[export]
Instance Nat_Fast_hash
  : Hash Fast :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Nat_Fast_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := order.strict.reflection
   ; Ordered.irreflexivity := order.strict.irreflexivity
   ; Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.trichotomy    := order.strict.trichotomy |}.

#[export]
Instance Nat_Fast_into_nat_isomorphism
  : Fast \Isomorphic \Nat :=
  {| Into.Isomorphism.into_retraction :=
      {| Into.Retraction.retraction := conversion.retraction |}
   ; Into.Isomorphism.into_section :=
      {| Into.Section.section := conversion.section |} |}.

(* The tests, [compare], [min] and [max] as the instances above write them, moved into
 * [Nat] by [mutatis mutandis] along the conversion into [Nat], an order embedding.
 *)
#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(Comparable.Law.equality.injection
              (CA := Nat_Fast_comparable) (CB := Nat.Nat_comparable)
              (\into \Nat) (@Nat.Fast.Law1.conversion.injectivity))
    :: constr:(Ordered.Law.order.strict.embedding
                  (OA := Nat_Fast_ordered) (OB := Nat.Nat_ordered)
                  (\into \Nat) Nat.Fast.Law1.conversion.order)
    :: constr:(Ordered.Law.minimum.embedding
                  (OA := Nat_Fast_ordered) (OB := Nat.Nat_ordered)
                  (\into \Nat) Nat.Fast.Law1.conversion.order)
    :: constr:(Ordered.Law.maximum.embedding
                  (OA := Nat_Fast_ordered) (OB := Nat.Nat_ordered)
                  (\into \Nat) Nat.Fast.Law1.conversion.order)
    :: constr:(Ordered.Law.comparison.embedding
                  (OA := Nat_Fast_ordered) (OB := Nat.Nat_ordered)
                  (\into \Nat) Nat.Fast.Law1.conversion.order)
    :: known ().

Module Law2. (* Nat.Fast.Law *)

Module maximum. (* Nat.Fast.Law.maximum *)

(* Nat.Fast.Law.maximum.identity *)
Theorem identity
  : \forall (b : Fast), (\max Unity b = b) \Conjunction (\max b Unity = b).
Proof.
  intro b.
  divide et impera.
  - match &b with | Unity | AppendZero b' | AppendOne b' end; quod idem est.
  - unfold (\max) in |- *.
    let proof e
      : (&b \precedes Unity) = ((&b \into \Nat) \precedes Nat.One)
      := conversion.comparison.strict &b Unity.
    leibniz &e in |- *.
    match (&b \into \Nat) with | One | Successor n end; quod idem est.
Qed.

End maximum. (* Nat.Fast.Law.maximum *)

End Law2. (* Nat.Fast.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Nat.Fast.Law *)

Module order. (* Nat.Fast.order *)

Module strict. (* Nat.Fast.order.strict *)

(* Nat.Fast.order.strict.wellfoundedness *)
Theorem wellfoundedness : \forall (b : Fast), Accessible (<) b.
Proof.
  intro b.
  lemma descent
    : Induction.Step (Induced Nat.LessThan (\into \Nat)) (\fun (x : Fast) . Accessible (<) x).
  {
    intros x recurse.
    let proof facto := Accessible.introduction
      (\fun (y : Fast) (h : y < &x) .
        &recurse y
          (Induced.Law.introduction (modus aequans (Nat.Fast.Law.conversion.order y &x), h))).
    ipso facto.
  }
  let proof facto := Accessible.recursion &descent &b
    (@WF.accessibility _ _ (WF.induced.preservation Nat.LessThan (\into \Nat)
      {| WF.accessibility := Nat.order.strict.wellfoundedness |}) &b).
  ipso facto.
Defined.

End strict. (* Nat.Fast.order.strict *)

End order. (* Nat.Fast.order *)

End Fast. (* Nat.Fast *)

#[export]
Abbreviation Fast := Fast.T.

End Nat. (* Nat *)

Export (notations) Nat.Fast.

(* A number of the type is written in binary digits under its scope,
 * [1011%nat_fast] for eleven, and a closed one prints that way; a literal with
 * any other digit, or opening with 0, is refused. It is also written in
 * decimal digits under the decimal scope, [11%nat_fast_decimal] for the same
 * eleven. The binary notation is declared again last, so a closed number
 * prints in binary unless the decimal scope is open.
 *)
#[global]
Number Notation Nat.Fast Nat.Fast.interpret.numeral Nat.Fast.represent.numeral
  : principia_nat_fast_scope.
#[global]
Number Notation Nat.Fast Nat.Fast.interpret.numeral.dec Nat.Fast.represent.numeral.dec
  : principia_nat_fast_decimal_scope.
#[global]
Number Notation Nat.Fast Nat.Fast.interpret.numeral Nat.Fast.represent.numeral
  : principia_nat_fast_scope.

#[export]
Instance Nat_Fast_less_than_well_founded
  : WF (<)%nat_fast :=
  {| WF.accessibility := Nat.Fast.order.strict.wellfoundedness |}.

#[export]
Existing Instance Nat.Fast.Nat_Fast_add.
#[export]
Existing Instance Nat.Fast.Nat_Fast_into_nat.
#[export]
Existing Instance Nat.Fast.Nat_into_nat_fast.
#[export]
Existing Instance Nat.Fast.Nat_Fast_into_nat_isomorphism.
#[export]
Existing Instance Nat.Fast.Nat_Fast_decrement.
#[export]
Existing Instance Nat.Fast.Nat_Fast_increment.
#[export]
Existing Instance Nat.Fast.Nat_Fast_mul.
#[export]
Existing Instance Nat.Fast.Nat_Fast_pow.
#[export]
Existing Instance Nat.Fast.Nat_Fast_sub.
#[export]
Existing Instance Nat.Fast.Nat_Fast_comparable.
#[export]
Existing Instance Nat.Fast.Nat_Fast_hash.
#[export]
Existing Instance Nat.Fast.Nat_Fast_ordered.

#[export]
Instance Nat_Fast_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Nat.Fast.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance Nat_Fast_add_semigroup
  : Semi.Group (A := \Nat.Fast) (\add) :=
  {| Semi.Group.associativity :=
    {| Associative.associativity := Nat.Fast.Law.addition.associativity |} |}.

#[export]
Instance Nat_Fast_add_cancellative
  : Cancellative (A := \Nat.Fast) (\add) :=
  {| Cancellative.cancellativity := Nat.Fast.Law.addition.cancellativity |}.

#[export]
Instance Nat_Fast_mul_cancellative
  : Cancellative (A := \Nat.Fast) (\mul) :=
  {| Cancellative.cancellativity := Nat.Fast.Law.multiplication.cancellativity |}.

#[export]
Instance Nat_Fast_mul_monoid
  : Monoid (\mul) Nat.Fast.Unity :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Nat.Fast.Law.multiplication.associativity |} |}
   ; Monoid.identity := Nat.Fast.Law.multiplication.identity |}.

#[export]
Instance Nat_Fast_add_commutative
  : Commutative (A := \Nat.Fast) (\add) :=
  {| Commutative.commutativity := Nat.Fast.Law.addition.commutativity |}.

#[export]
Instance Nat_Fast_mul_commutative
  : Commutative (A := \Nat.Fast) (\mul) :=
  {| Commutative.commutativity := Nat.Fast.Law.multiplication.commutativity |}.

#[export]
Instance Nat_Fast_min_semigroup
  : Semi.Group (A := \Nat.Fast) (\min) :=
  {| Semi.Group.associativity :=
    {| Associative.associativity := Ordered.Law.minimum.associativity |} |}.

#[export]
Instance Nat_Fast_max_monoid
  : Monoid (\max) Nat.Fast.Unity :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Ordered.Law.maximum.associativity |} |}
   ; Monoid.identity := Nat.Fast.Law.maximum.identity |}.

#[export]
Instance Nat_Fast_min_commutative
  : Commutative (A := \Nat.Fast) (\min) :=
  {| Commutative.commutativity := Ordered.Law.minimum.commutativity |}.

#[export]
Instance Nat_Fast_max_commutative
  : Commutative (A := \Nat.Fast) (\max) :=
  {| Commutative.commutativity := Ordered.Law.maximum.commutativity |}.
