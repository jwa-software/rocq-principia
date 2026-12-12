(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Group.
From Principia Require Import Algebra.Idempotent.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Algebra.Semi.Ring.
From Principia Require Import Algebra.Tropical.
From Principia Require Import Core.All.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Order.
From Principia Require Import Relation.WF.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Tactic.UNFOLD.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Decrement.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.
From Principia Require Import Types.Typeclass.Xor.

#[local]
Unset Elimination Schemes.

Module Nat0. (* Nat0 *)

(* A short spelling for this file only. *)
#[local]
Abbreviation two := (Nat.Successor Nat.One) (only parsing).

Module Fast. (* Nat0.Fast *)

Import Nat.Fast.Bits.

(* [Positive] wraps a [Nat.Fast], so addition, multiplication, powers, comparison
 * and subtraction here reduce to the [Nat.Fast] operation plus the [Zero] cases,
 * as [Nat0] does over [Nat].
 *)
(* Nat0.Fast.T *)
Inductive T : \Universe :=
  | Zero     : T
  | Positive : Nat.Fast -> T.

#[export]
Abbreviation Fast := T.

(* The type written as a word. *)
#[global]
Notation "\Nat0.Fast" := T (only parsing)
  : principia_type_scope.

(* Short spellings for this module only. [+ p] is a prefix, apart from the
 * infix [+].
 *)
#[warnings="-notation-overridden"]
#[local]
Notation "0" := Zero (only parsing).
#[warnings="-notation-overridden"]
#[local]
Notation "+ p" := (Positive p)
  (at level 35, right associativity, only parsing).

(* Nat0.Fast.add *)
(* [Fast -> Fast -> Fast] *)
Definition add := \fun (m : Fast) (n : Fast) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => + (p \add q)
      end
  end.

#[export]
Instance Nat0_Fast_add
  : Add Fast Fast Fast :=
  {| Add.add := add |}.

(* Nat0.Fast.mul *)
(* [Fast -> Fast -> Fast] *)
Definition mul := \fun (m : Fast) (n : Fast) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => + (p \mul q)
      end
  end.

#[export]
Instance Nat0_Fast_mul
  : Mul Fast Fast Fast :=
  {| Mul.mul := mul |}.

#[local]
Open Scope principia_nat0_fast_scope.

(* Nat0.Fast.increment *)
(* [Fast -> Fast] *)
Definition increment := \fun (n : Fast) .
  match n with
  | 0   => + Nat.Fast.Unity
  | + p => + (\increment p)
  end.

#[export]
Instance Nat0_Fast_increment
  : Increment Fast Fast :=
  {| Increment.increment := increment |}.

(* [n \add 1] as a [Nat.Fast], which it always is. *)
(* Nat0.Fast.successor *)
(* [Fast -> \Nat.Fast] *)
Definition successor := \fun (n : Fast) .
  match n with
  | 0   => Nat.Fast.Unity
  | + p => \increment p
  end.

(* Nat0.Fast.power *)
(* [Fast -> Fast -> Fast] *)
Definition power := \fun (m : Fast) (n : Fast) .
  match n with
  | 0   => + Nat.Fast.Unity
  | + q =>
      match m with
      | 0   => 0
      | + p => + (p \pow q)
      end
  end.

#[export]
Instance Nat0_Fast_pow
  : Pow Fast Fast Fast :=
  {| Pow.pow := power |}.

(* Nat0.Fast.LessThan *)
(* [Fast -> Fast -> \Prop] *)
Definition LessThan := \fun (m : Fast) (n : Fast) .
  \forsome (k : \Nat.Fast), m \add (+ k) = n.

#[global]
Notation "m < n" := (LessThan m n) (only parsing)
  : principia_nat0_fast_scope.

(* Nat0.Fast.LessThanOrEqualTo *)
(* [Fast -> Fast -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

#[global]
Notation "m <= n" := (LessThanOrEqualTo m n) (only parsing)
  : principia_nat0_fast_scope.

#[global]
Notation "m > n" := (LessThan n m) (only parsing)
  : principia_nat0_fast_scope.
#[global]
Notation "m >= n" := (LessThanOrEqualTo n m) (only parsing)
  : principia_nat0_fast_scope.

#[global]
Notation "'(<)'" := LessThan (only parsing)
  : principia_nat0_fast_scope.
#[global]
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_nat0_fast_scope.

(* Nat0.Fast.equal_to *)
(* [Fast -> Fast -> \Bool] *)
Definition equal_to := \fun (m : Fast) (n : Fast) .
  match m, n with
  | 0,   0   => true
  | + p, + q => (p == q)
  | _,   _   => false
  end.

Module hash. (* Nat0.Fast.hash *)

(* A bit for the constructor, then the [Nat.Fast] by [Nat.Fast.hash.absorb]. *)
(* Nat0.Fast.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Fast -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (n : Fast) (s : S) .
  match n with
  | 0   => Hasher.absorb false s
  | + p => Nat.Fast.hash.absorb p (Hasher.absorb true s)
  end.

End hash. (* Nat0.Fast.hash *)

(* Nat0.Fast.less_than *)
(* [Fast -> Fast -> \Bool] *)
Definition less_than := \fun (m : Fast) (n : Fast) .
  match m, n with
  | 0,   + _ => true
  | + p, + q => (p \precedes q)
  | _,   _   => false
  end.


(* [m \sub n], [None] when [n] is the greater, as [Nat0.sub] is. *)
(* Nat0.Fast.sub *)
(* [Fast -> Fast -> Option Fast] *)
Definition sub := \fun (m : Fast) (n : Fast) .
  match m with
  | 0 =>
      match n with
      | 0   => Some 0
      | + _ => None
      end
  | + p =>
      match n with
      | 0   => Some (+ p)
      | + q =>
          match Nat.Fast.difference p q with
          | Nat.Fast.Difference.Less      => None
          | Nat.Fast.Difference.Equal     => Some 0
          | Nat.Fast.Difference.Greater d => Some (+ d)
          end
      end
  end.

#[export]
Instance Nat0_Fast_sub
  : Sub Fast Fast (Option Fast) :=
  {| Sub.sub := sub |}.

Module sub. (* Nat0.Fast.sub *)

(* [m \sub n], and [0] where [\sub] has nothing. *)
(* Nat0.Fast.sub.saturating *)
(* [Fast -> Fast -> Fast] *)
Definition saturating := \fun (m : Fast) (n : Fast) .
  match m \sub n with
  | Some k => k
  | None   => 0
  end.

End sub. (* Nat0.Fast.sub *)

Module decrement. (* Nat0.Fast.decrement *)

(* One less than [n], and [0] when [n] is [0]. *)
(* Nat0.Fast.decrement.saturating *)
(* [Fast -> Fast] *)
Definition saturating := \fun (n : Fast) . sub.saturating n (+ Nat.Fast.Unity).

End decrement. (* Nat0.Fast.decrement *)

(* One less than [n], [None] when [n] is [0]. *)
(* Nat0.Fast.decrement *)
(* [Fast -> Option Fast] *)
Definition decrement := \fun (n : Fast) .
  match n with
  | 0   => None
  | + _ => Some (decrement.saturating n)
  end.

#[export]
Instance Nat0_Fast_decrement
  : Decrement Fast (Option Fast) :=
  {| Decrement.decrement := decrement |}.

Module append. (* Nat0.Fast.append *)

(* [n] with [bit] written after its lowest bit: [2n], or [2n \add 1] when [bit]
 * is [true].
 *)
(* Nat0.Fast.append.bit *)
(* [\Bool -> Fast -> Fast] *)
Definition bit := \fun (bit : \Bool) (n : Fast) .
  match n with
  | 0 =>
      match bit with
      | true  => + Nat.Fast.Unity
      | false => 0
      end
  | + p =>
      match bit with
      | true  => + (p :: 1)%nat_fast
      | false => + (p :: 0)%nat_fast
      end
  end.

End append. (* Nat0.Fast.append *)

(* Every number is [0] or a number with a bit appended, so a law holds of
 * every number once it holds of [0] and survives the appending.
 *)
(* Nat0.Fast.induction *)
Definition induction
  : \forall (P : Fast -> \Prop),
      P 0 ->
      (\forall (bit : \Bool) (n : Fast), P n -> P (append.bit bit n)) ->
      \forall (n : Fast), P n
  := \fun (P : Fast -> \Prop)
      (zero : P 0)
      (step : \forall (bit : \Bool) (n : Fast), P n -> P (append.bit bit n))
      (n : Fast) .
      match n with
      | 0   => zero
      | + p =>
          Nat.Fast.induction (\fun (q : \Nat.Fast) . P (+ q))
            (step true 0 zero)
            (\fun (q : \Nat.Fast) (h : P (+ q)) . step false (+ q) h)
            (\fun (q : \Nat.Fast) (h : P (+ q)) . step true (+ q) h)
            p
      end.

(* [n] with its lowest bit dropped. *)
(* Nat0.Fast.halve *)
(* [Fast -> Fast] *)
Definition halve := \fun (n : Fast) .
  match n with
  | 0              => 0
  | + Nat.Fast.Unity  => 0
  | + (p :: 0)%nat_fast => + p
  | + (p :: 1)%nat_fast => + p
  end.

Module divide. (* Nat0.Fast.divide *)

Module euclidean. (* Nat0.Fast.divide.euclidean *)

(* One step of long division: [bit] is written after the remainder, and the
 * divisor [d] is taken away from the result when it fits, the quotient
 * gaining a 1 in that case and a 0 otherwise.
 *)
(* Nat0.Fast.divide.euclidean.step *)
(* [\Bool -> Fast \Product Fast -> \Nat.Fast -> Fast \Product Fast] *)
Definition step := \fun (bit : \Bool) (x : Fast \Product Fast) (d : \Nat.Fast) .
  match x with
  | (quotient \product remainder) =>
      match append.bit bit remainder \sub (+ d) with
      | Some remainder' => ((append.bit true quotient) \product remainder')
      | None            => ((append.bit false quotient) \product (append.bit bit remainder))
      end
  end.

Module nat. (* Nat0.Fast.divide.euclidean.nat *)

(* Long division of [p] by [d], the bits of [p] brought down from the
 * leading one.
 *)
(* Nat0.Fast.divide.euclidean.nat.fast *)
(* [\Nat.Fast -> \Nat.Fast -> Fast \Product Fast] *)
Fixpoint fast (p : \Nat.Fast) (d : \Nat.Fast) : Fast \Product Fast :=
  match p with
  | Nat.Fast.Unity     => divide.euclidean.step true (0 \product 0) d
  | (p' :: 0)%nat_fast => divide.euclidean.step false (fast p' d) d
  | (p' :: 1)%nat_fast => divide.euclidean.step true (fast p' d) d
  end.

End nat. (* Nat0.Fast.divide.euclidean.nat *)

End euclidean. (* Nat0.Fast.divide.euclidean *)

(* The quotient and the remainder of [n] by [d]. The divisor is a [Nat.Fast], so
 * it is never zero.
 *)
(* Nat0.Fast.divide.euclidean *)
(* [Fast -> \Nat.Fast -> Fast \Product Fast] *)
Definition euclidean := \fun (n : Fast) (d : \Nat.Fast) .
  match n with
  | 0   => (0 \product 0)
  | + p => divide.euclidean.nat.fast p d
  end.

End divide. (* Nat0.Fast.divide *)

(* Nat0.Fast.divide *)
(* [Fast -> \Nat.Fast -> Fast] *)
Definition divide := \fun (n : Fast) (d : \Nat.Fast) . \pi_1 (divide.euclidean n d).

#[export]
Instance Nat0_Fast_div
  : Div Fast \Nat.Fast Fast :=
  {| Div.div := divide |}.

(* Nat0.Fast.modulo *)
(* [Fast -> \Nat.Fast -> Fast] *)
Definition modulo := \fun (n : Fast) (d : \Nat.Fast) . \pi_2 (divide.euclidean n d).

#[export]
Instance Nat0_Fast_modulo
  : Modulo Fast \Nat.Fast Fast :=
  {| Modulo.modulo := modulo |}.

Module root. (* Nat0.Fast.root *)

Module square. (* Nat0.Fast.root.square *)

(* From the root [q] and the remainder [rho] of [c], those of [4 \mul c \add b]:
 * twice [q], plus one when [4 \mul q \add 1] fits in [4 \mul rho \add b].
 *)
(* Nat0.Fast.root.square.step *)
(* [Fast \Product Fast -> Fast -> Fast \Product Fast] *)
Definition step := \fun (x : Fast \Product Fast) (b : Fast) .
  match x with
  | (q \product rho) =>
      let remainder := (+ 100%nat_fast) \mul rho \add b in
      let trial := (+ 100%nat_fast) \mul q \add (+ Nat.Fast.Unity) in
      match less_than remainder trial with
      | true  => (((+ 10%nat_fast) \mul q) \product remainder)
      | false =>
        (((+ 10%nat_fast) \mul q \add (+ Nat.Fast.Unity)) \product (sub.saturating remainder trial))
      end
  end.

Module nat. (* Nat0.Fast.root.square.nat *)

(* The integer square root [q] of [n] and the remainder [n \sub q \mul q], two bits
 * of [n] at a time from its leading ones.
 *)
(* Nat0.Fast.root.square.nat.fast *)
(* [\Nat.Fast -> Fast \Product Fast] *)
Fixpoint fast (n : \Nat.Fast) : Fast \Product Fast :=
  match n with
  | Nat.Fast.Unity                 => ((+ Nat.Fast.Unity) \product 0)
  | (Nat.Fast.Unity :: 0)%nat_fast => ((+ Nat.Fast.Unity) \product (+ Nat.Fast.Unity))
  | (Nat.Fast.Unity :: 1)%nat_fast => ((+ Nat.Fast.Unity) \product (+ 10%nat_fast))
  | (c :: 0 :: 0)%nat_fast         => root.square.step (fast c) 0
  | (c :: 0 :: 1)%nat_fast         => root.square.step (fast c) (+ Nat.Fast.Unity)
  | (c :: 1 :: 0)%nat_fast         => root.square.step (fast c) (+ 10%nat_fast)
  | (c :: 1 :: 1)%nat_fast         => root.square.step (fast c) (+ 11%nat_fast)
  end.

End nat. (* Nat0.Fast.root.square.nat *)

End square. (* Nat0.Fast.root.square *)

(* The integer square root [q] of [n] and the remainder [n \sub q \mul q]. *)
(* Nat0.Fast.root.square *)
(* [Fast -> Fast \Product Fast] *)
Definition square := \fun (n : Fast) .
  match n with
  | 0   => (0 \product 0)
  | + p => root.square.nat.fast p
  end.

End root. (* Nat0.Fast.root *)

(* [d] divides [n] when some multiple of [d] is [n]. *)
(* Nat0.Fast.Divides *)
(* [Fast -> Fast -> \Prop] *)
Definition Divides := \fun (d : Fast) (n : Fast) .
  \forsome (k : Fast), d \mul k = n.

Module Euclid. (* Nat0.Fast.Euclid *)

Module with'. (* Nat0.Fast.Euclid.with' *)

(* Euclid's algorithm on [a] and [b], two steps for each bit of [bound] below
 * its leading one. Two steps at least halve [b], so while [b] is at most
 * [bound] the steps never run out: at [Nat.Fast.Unity], [b] is [0] or [1], and [1]
 * divides [a].
 *)
(* Nat0.Fast.Euclid.with'.fuel *)
(* [\Nat.Fast -> Fast -> Fast -> Fast] *)
Fixpoint fuel (bound : \Nat.Fast) (a : Fast) (b : Fast) : Fast :=
  match b with
  | 0   => a
  | + q =>
      match bound with
      | Nat.Fast.Unity                 => + q
      | (f :: 0)%nat_fast | (f :: 1)%nat_fast =>
          match a \modulo q with
          | 0   => + q
          | + r => fuel f (+ r) ((+ q) \modulo r)
          end
      end
  end.

End with'. (* Nat0.Fast.Euclid.with' *)

End Euclid. (* Nat0.Fast.Euclid *)

(* The greatest common divisor, [b] itself serving as the fuel. *)
(* Nat0.Fast.gcd *)
(* [Fast -> Fast -> Fast] *)
Definition gcd := \fun (a : Fast) (b : Fast) .
  match b with
  | 0   => a
  | + q => Euclid.with'.fuel q a (+ q)
  end.

(* Whether [a] and [b] share no divisor but one. *)
(* Nat0.Fast.coprime *)
(* [Fast -> Fast -> \Bool] *)
Definition coprime := \fun (a : Fast) (b : Fast) . equal_to (gcd a b) (+ Nat.Fast.Unity).

Module and. (* Nat0.Fast.and *)

Module nat. (* Nat0.Fast.and.nat *)

(* Bit by bit from the least significant end, a number reading as 0s past
 * its leading 1; the bits of the result may all be 0.
 *)
(* Nat0.Fast.and.nat.fast *)
(* [\Nat.Fast -> \Nat.Fast -> Fast] *)
Fixpoint fast (p : \Nat.Fast) (q : \Nat.Fast) : Fast :=
  match p, q with
  | Nat.Fast.Unity, Nat.Fast.Unity     => + Nat.Fast.Unity
  | Nat.Fast.Unity, (_ :: 0)%nat_fast    => 0
  | Nat.Fast.Unity, (_ :: 1)%nat_fast    => + Nat.Fast.Unity
  | (_ :: 0)%nat_fast, Nat.Fast.Unity    => 0
  | (p' :: 0)%nat_fast, (q' :: 0)%nat_fast => append.bit false (fast p' q')
  | (p' :: 0)%nat_fast, (q' :: 1)%nat_fast => append.bit false (fast p' q')
  | (_ :: 1)%nat_fast, Nat.Fast.Unity    => + Nat.Fast.Unity
  | (p' :: 1)%nat_fast, (q' :: 0)%nat_fast => append.bit false (fast p' q')
  | (p' :: 1)%nat_fast, (q' :: 1)%nat_fast => append.bit true (fast p' q')
  end.

End nat. (* Nat0.Fast.and.nat *)

End and. (* Nat0.Fast.and *)

(* Nat0.Fast.and *)
(* [Fast -> Fast -> Fast] *)
Definition and := \fun (m : Fast) (n : Fast) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => and.nat.fast p q
      end
  end.

#[export]
Instance Nat0_Fast_and
  : And Fast Fast Fast :=
  {| And.and := and |}.

Module or. (* Nat0.Fast.or *)

Module nat. (* Nat0.Fast.or.nat *)

(* As [and.nat.fast], each bit the [or] of the two. *)
(* Nat0.Fast.or.nat.fast *)
(* [\Nat.Fast -> \Nat.Fast -> Fast] *)
Fixpoint fast (p : \Nat.Fast) (q : \Nat.Fast) : Fast :=
  match p, q with
  | Nat.Fast.Unity, Nat.Fast.Unity     => + Nat.Fast.Unity
  | Nat.Fast.Unity, (q' :: 0)%nat_fast   => + (q' :: 1)%nat_fast
  | Nat.Fast.Unity, (q' :: 1)%nat_fast   => + (q' :: 1)%nat_fast
  | (p' :: 0)%nat_fast, Nat.Fast.Unity   => + (p' :: 1)%nat_fast
  | (p' :: 0)%nat_fast, (q' :: 0)%nat_fast => append.bit false (fast p' q')
  | (p' :: 0)%nat_fast, (q' :: 1)%nat_fast => append.bit true (fast p' q')
  | (p' :: 1)%nat_fast, Nat.Fast.Unity   => + (p' :: 1)%nat_fast
  | (p' :: 1)%nat_fast, (q' :: 0)%nat_fast => append.bit true (fast p' q')
  | (p' :: 1)%nat_fast, (q' :: 1)%nat_fast => append.bit true (fast p' q')
  end.

End nat. (* Nat0.Fast.or.nat *)

End or. (* Nat0.Fast.or *)

(* Nat0.Fast.or *)
(* [Fast -> Fast -> Fast] *)
Definition or := \fun (m : Fast) (n : Fast) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => or.nat.fast p q
      end
  end.

#[export]
Instance Nat0_Fast_or
  : Or Fast Fast Fast :=
  {| Or.or := or |}.

Module xor. (* Nat0.Fast.xor *)

Module nat. (* Nat0.Fast.xor.nat *)

(* As [and.nat.fast], each bit the [xor] of the two. *)
(* Nat0.Fast.xor.nat.fast *)
(* [\Nat.Fast -> \Nat.Fast -> Fast] *)
Fixpoint fast (p : \Nat.Fast) (q : \Nat.Fast) : Fast :=
  match p, q with
  | Nat.Fast.Unity, Nat.Fast.Unity     => 0
  | Nat.Fast.Unity, (q' :: 0)%nat_fast   => + (q' :: 1)%nat_fast
  | Nat.Fast.Unity, (q' :: 1)%nat_fast   => + (q' :: 0)%nat_fast
  | (p' :: 0)%nat_fast, Nat.Fast.Unity   => + (p' :: 1)%nat_fast
  | (p' :: 0)%nat_fast, (q' :: 0)%nat_fast => append.bit false (fast p' q')
  | (p' :: 0)%nat_fast, (q' :: 1)%nat_fast => append.bit true (fast p' q')
  | (p' :: 1)%nat_fast, Nat.Fast.Unity   => + (p' :: 0)%nat_fast
  | (p' :: 1)%nat_fast, (q' :: 0)%nat_fast => append.bit true (fast p' q')
  | (p' :: 1)%nat_fast, (q' :: 1)%nat_fast => append.bit false (fast p' q')
  end.

End nat. (* Nat0.Fast.xor.nat *)

End xor. (* Nat0.Fast.xor *)

(* Nat0.Fast.xor *)
(* [Fast -> Fast -> Fast] *)
Definition xor := \fun (m : Fast) (n : Fast) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => xor.nat.fast p q
      end
  end.

#[export]
Instance Nat0_Fast_xor
  : Xor Fast Fast Fast :=
  {| Xor.xor := xor |}.

Module shift. (* Nat0.Fast.shift *)

Module left. (* Nat0.Fast.shift.left *)

Module nat. (* Nat0.Fast.shift.left.nat *)

(* [n] with [k] 0s appended, read off the bits of [k]: [k :: 0] appends [k]
 * twice, [k :: 1] twice and one more.
 *)
(* Nat0.Fast.shift.left.nat.fast *)
(* [Fast -> \Nat.Fast -> Fast] *)
Fixpoint fast (n : Fast) (k : \Nat.Fast) : Fast :=
  match k with
  | Nat.Fast.Unity     => append.bit false n
  | (k' :: 0)%nat_fast => fast (fast n k') k'
  | (k' :: 1)%nat_fast => append.bit false (fast (fast n k') k')
  end.

End nat. (* Nat0.Fast.shift.left.nat *)

End left. (* Nat0.Fast.shift.left *)

(* [n] with [k] 0s appended, [n \mul 2 \pow k]. *)
(* Nat0.Fast.shift.left *)
(* [Fast -> Fast -> Fast] *)
Definition left := \fun (n : Fast) (k : Fast) .
  match k with
  | 0    => n
  | + k' => shift.left.nat.fast n k'
  end.

Module right. (* Nat0.Fast.shift.right *)

Module nat. (* Nat0.Fast.shift.right.nat *)

(* [n] with its [k] lowest bits dropped, read off the bits of [k]: [k :: 0]
 * drops [k] twice, [k :: 1] one first and then [k] twice.
 *)
(* Nat0.Fast.shift.right.nat.fast *)
(* [Fast -> \Nat.Fast -> Fast] *)
Fixpoint fast (n : Fast) (k : \Nat.Fast) : Fast :=
  match k with
  | Nat.Fast.Unity     => halve n
  | (k' :: 0)%nat_fast => fast (fast n k') k'
  | (k' :: 1)%nat_fast => fast (fast (halve n) k') k'
  end.

End nat. (* Nat0.Fast.shift.right.nat *)

End right. (* Nat0.Fast.shift.right *)

(* [n] with its [k] lowest bits dropped. *)
(* Nat0.Fast.shift.right *)
(* [Fast -> Fast -> Fast] *)
Definition right := \fun (n : Fast) (k : Fast) .
  match k with
  | 0    => n
  | + k' => shift.right.nat.fast n k'
  end.

End shift. (* Nat0.Fast.shift *)

(* Whether some [d] with [lo <= d < lo \add w] and [d \mul d <= n] divides [n]. The
 * range is halved down to single candidates, and once [lo \mul lo] passes [n] no
 * candidate from [lo] on qualifies, so the search stops there.
 *)
(* Nat0.Fast.trial *)
(* [Fast -> Fast -> \Nat.Fast -> \Bool] *)
Fixpoint trial (n : Fast) (lo : Fast) (w : \Nat.Fast) : \Bool :=
  match less_than n (lo \mul lo) with
  | true  => false
  | false =>
      match w with
      | Nat.Fast.Unity =>
          match lo with
          | 0   => false
          | + q =>
              match n \modulo q with
              | 0   => true
              | + _ => false
              end
          end
      | (w' :: 0)%nat_fast => (trial n lo w') \or (trial n (lo \add (+ w')) w')
      | (w' :: 1)%nat_fast =>
          (trial n lo w') \or
            ((trial n (lo \add (+ w')) w') \or
              match less_than n
                ((lo \add (+ (w' :: 0)%nat_fast)) \mul (lo \add (+ (w' :: 0)%nat_fast))) with
              | true  => false
              | false =>
                  match n \modulo (match lo with
                              | 0   => (w' :: 0)%nat_fast
                              | + q => (q \add (w' :: 0))%nat_fast
                              end) with
                  | 0   => true
                  | + _ => false
                  end
              end)
      end
  end.

Module test. (* Nat0.Fast.test *)

(* Bit [i] of [n], [true] for 1, counted from 0 at the lowest bit. *)
(* Nat0.Fast.test.bit *)
(* [Fast -> Fast -> \Bool] *)
Definition bit := \fun (n : Fast) (i : Fast) .
  match shift.right n i with
  | 0              => false
  | + Nat.Fast.Unity  => true
  | + (_ :: 0)%nat_fast => false
  | + (_ :: 1)%nat_fast => true
  end.

(* [n] above one is prime when no [d] from [2] with [d \mul d <= n] divides it;
 * the range [2, 2 \add n) holds every such [d].
 *)
(* Nat0.Fast.test.prime *)
(* [Fast -> \Bool] *)
Definition prime := \fun (n : Fast) .
  match n with
  | 0                => false
  | + Nat.Fast.Unity => false
  | + p              => \not (trial n (+ 10%nat_fast) p)
  end.

End test. (* Nat0.Fast.test *)

Module convert. (* Nat0.Fast.convert *)

Module into. (* Nat0.Fast.convert.into *)

Module nat. (* Nat0.Fast.convert.into.nat *)

(* Nat0.Fast.convert.into.nat.fast *)
(* [Fast -> Option \Nat.Fast] *)
Definition fast := \fun (n : Fast) .
  match n with
  | 0   => None
  | + p => Some p
  end.

End nat. (* Nat0.Fast.convert.into.nat *)

(* Nat0.Fast.convert.into.numeral *)
(* [Fast -> Literal.Unsigned] *)
Definition numeral := \fun (n : Fast) .
  match n with
  | 0   => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | + p => Nat.Fast.convert.into.numeral p
  end.

(* [n] in decimal digits, the most significant first. *)
(* Nat0.Fast.convert.into.dec *)
(* [Fast -> Literal.DEC.Unsigned] *)
Definition dec := \fun (n : Fast) .
  match n with
  | 0   => Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End
  | + p => Nat.Fast.convert.into.dec p
  end.

Module numeral. (* Nat0.Fast.convert.into.numeral *)

(* Nat0.Fast.convert.into.numeral.dec *)
(* [Fast -> Literal.Unsigned] *)
Definition dec := \fun (n : Fast) .
  Literal.Unsigned.DEC (convert.into.dec n).

End numeral. (* Nat0.Fast.convert.into.numeral *)

(* The conversions to and from [Nat0], used to state the laws: they
 * go through [Nat], which is unary, so they are for proofs, not for
 * computing.
 *)
(* Nat0.Fast.convert.into.nat0 *)
(* [Fast -> \Nat0] *)
Definition nat0 := \fun (n : Fast) .
  match n with
  | 0   => Nat0.Zero
  | + p => Nat0.Positive (Nat.Fast.convert.into.nat p)
  end.

End into. (* Nat0.Fast.convert.into *)

Module from. (* Nat0.Fast.convert.from *)

(* [acc] with the digits [d] appended, [None] once a digit is neither 0 nor
 * 1.
 *)
(* Nat0.Fast.convert.from.digits *)
(* [Fast -> Literal.DEC.Unsigned -> Option Fast] *)
Fixpoint digits (acc : Fast) (d : Literal.DEC.Unsigned)
  : Option Fast :=
  match d with
  | Literal.DEC.Unsigned.End     => Some acc
  | Literal.DEC.Unsigned.Zero d' => digits (append.bit false acc) d'
  | Literal.DEC.Unsigned.One d'  => digits (append.bit true  acc) d'
  | _                              => None
  end.

(* The number a literal's digits spell in binary. *)
(* Nat0.Fast.convert.from.numeral *)
(* [Literal.Unsigned -> Option Fast] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => convert.from.digits 0 d
  | Literal.Unsigned.HEX _ => None
  end.

(* [acc] with the decimal digits [d] appended, the most significant first,
 * each step [acc \mul 1010 \add d] in binary digits:
 * [convert.from.dec 0 (One (Two (Three End)))] is [1111011], the
 * decimal 123.
 *)
(* Nat0.Fast.convert.from.dec *)
(* [Fast -> Literal.DEC.Unsigned -> Fast] *)
Fixpoint dec (acc : Fast) (d : Literal.DEC.Unsigned) : Fast :=
  match d with
  | Literal.DEC.Unsigned.End      => acc
  | Literal.DEC.Unsigned.Zero d'  => dec (acc \mul (+ 1010%nat_fast)) d'
  | Literal.DEC.Unsigned.One d'   => dec (acc \mul (+ 1010%nat_fast) \add (+ 1%nat_fast)) d'
  | Literal.DEC.Unsigned.Two d'   => dec (acc \mul (+ 1010%nat_fast) \add (+ 10%nat_fast)) d'
  | Literal.DEC.Unsigned.Three d' => dec (acc \mul (+ 1010%nat_fast) \add (+ 11%nat_fast)) d'
  | Literal.DEC.Unsigned.Four d'  =>
      dec (acc \mul (+ 1010%nat_fast) \add (+ 100%nat_fast)) d'
  | Literal.DEC.Unsigned.Five d'  =>
      dec (acc \mul (+ 1010%nat_fast) \add (+ 101%nat_fast)) d'
  | Literal.DEC.Unsigned.Six d'   =>
      dec (acc \mul (+ 1010%nat_fast) \add (+ 110%nat_fast)) d'
  | Literal.DEC.Unsigned.Seven d' =>
      dec (acc \mul (+ 1010%nat_fast) \add (+ 111%nat_fast)) d'
  | Literal.DEC.Unsigned.Eight d' =>
      dec (acc \mul (+ 1010%nat_fast) \add (+ 1000%nat_fast)) d'
  | Literal.DEC.Unsigned.Nine d'  =>
      dec (acc \mul (+ 1010%nat_fast) \add (+ 1001%nat_fast)) d'
  end.

(* [n] with the hexadecimal digits [h] appended, the most significant first,
 * each step [n \mul 10000 \add h] in binary digits.
 *)
(* Nat0.Fast.convert.from.hex *)
(* [Fast -> Literal.HEX.Unsigned -> Fast] *)
Fixpoint hex (n : Fast) (h : Literal.HEX.Unsigned) : Fast :=
  match h with
  | Literal.HEX.Unsigned.End         => n
  | Literal.HEX.Unsigned.Zero h'     =>
      hex (n \mul (+ 10000%nat_fast)) h'
  | Literal.HEX.Unsigned.One h'      =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1%nat_fast)) h'
  | Literal.HEX.Unsigned.Two h'      =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 10%nat_fast)) h'
  | Literal.HEX.Unsigned.Three h'    =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 11%nat_fast)) h'
  | Literal.HEX.Unsigned.Four h'     =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 100%nat_fast)) h'
  | Literal.HEX.Unsigned.Five h'     =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 101%nat_fast)) h'
  | Literal.HEX.Unsigned.Six h'      =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 110%nat_fast)) h'
  | Literal.HEX.Unsigned.Seven h'    =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 111%nat_fast)) h'
  | Literal.HEX.Unsigned.Eight h'    =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1000%nat_fast)) h'
  | Literal.HEX.Unsigned.Nine h'     =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1001%nat_fast)) h'
  | Literal.HEX.Unsigned.Ten h'      =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1010%nat_fast)) h'
  | Literal.HEX.Unsigned.Eleven h'   =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1011%nat_fast)) h'
  | Literal.HEX.Unsigned.Twelve h'   =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1100%nat_fast)) h'
  | Literal.HEX.Unsigned.Thirteen h' =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1101%nat_fast)) h'
  | Literal.HEX.Unsigned.Fourteen h' =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1110%nat_fast)) h'
  | Literal.HEX.Unsigned.Fifteen h'  =>
      hex (n \mul (+ 10000%nat_fast) \add (+ 1111%nat_fast)) h'
  end.

Module numeral. (* Nat0.Fast.convert.from.numeral *)

(* The number a literal's digits spell in decimal. *)
(* Nat0.Fast.convert.from.numeral.dec *)
(* [Literal.Unsigned -> Option Fast] *)
Definition dec := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => Some (convert.from.dec 0 d)
  | Literal.Unsigned.HEX _ => None
  end.

End numeral. (* Nat0.Fast.convert.from.numeral *)

(* Nat0.Fast.convert.from.nat0 *)
(* [\Nat0 -> Fast] *)
Definition nat0 := \fun (n : \Nat0) .
  match n with
  | Nat0.Zero       => 0
  | Nat0.Positive p => + Nat.Fast.convert.from.nat p
  end.

End from. (* Nat0.Fast.convert.from *)

End convert. (* Nat0.Fast.convert *)

Module Law1. (* Nat0.Fast.Law *)

Module conversion. (* Nat0.Fast.Law.conversion *)

(* Nat0.Fast.Law.conversion.incrementation *)
Theorem incrementation
  : \forall (n : Fast),
      convert.into.nat0 (\increment n) = (\increment (convert.into.nat0 n)).
Proof.
  intro n.
  match n with | | p end; try? [quod idem est].
  simpl.
  leibniz (Nat.Fast.Law.conversion.incrementation &p) in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.conversion.successor *)
Theorem successor
  : \forall (n : Fast),
      Nat.Fast.convert.into.nat (Fast.successor n) = Nat0.successor (Fast.convert.into.nat0 n).
Proof.
  intro n.
  match n with | | p end; try? [quod idem est].
  unfold Fast.successor, Fast.convert.into.nat0 in |- *.
  unfold Nat0.successor in |- *.
  ipso (Nat.Fast.Law.conversion.incrementation &p).
Qed.

(* Nat0.Fast.Law.conversion.retraction *)
Theorem retraction
  : \forall (n : \Nat0), convert.into.nat0 (convert.from.nat0 n) = n.
Proof.
  intro n.
  match n with | | p end; try? [quod idem est].
  simpl.
  leibniz (Nat.Fast.Law.conversion.retraction &p) in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.conversion.section *)
Theorem section
  : \forall (n : Fast), convert.from.nat0 (convert.into.nat0 n) = n.
Proof.
  intro n.
  match n with | | p end; try? [quod idem est].
  simpl.
  leibniz (Nat.Fast.Law.conversion.section &p) in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.conversion.addition *)
Theorem addition
  : \forall (m : Fast) (n : Fast),
      convert.into.nat0 (m \add n)
      = (convert.into.nat0 m \add convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end; try? [quod idem est].
  let proof e := Nat.Fast.Law.conversion.addition &p &q.
  simpl.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.conversion.multiplication *)
Theorem multiplication
  : \forall (m : Fast) (n : Fast),
      convert.into.nat0 (m \mul n)
      = (convert.into.nat0 m \mul convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end; try? [quod idem est].
  simpl.
  leibniz (Nat.Fast.Law.conversion.multiplication &p &q) in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.conversion.exponentiation *)
Theorem exponentiation
  : \forall (m : Fast) (n : Fast),
      convert.into.nat0 (m \pow n)
      = (convert.into.nat0 m \pow convert.into.nat0 n).
Proof.
  intros m n.
  match n with | | q end; match m with | | p end; try? [quod idem est].
  simpl.
  leibniz (Nat.Fast.Law.conversion.exponentiation &p &q) in |- *.
  quod idem est.
Qed.

Module comparison. (* Nat0.Fast.Law.conversion.comparison *)

(* Nat0.Fast.Law.conversion.comparison.equality *)
Theorem equality
  : \forall (m : Fast) (n : Fast),
      equal_to m n = ((convert.into.nat0 m) == (convert.into.nat0 n)).
Proof.
  intros m n.
  match &m with | Zero | Positive p end; match &n with | Zero | Positive q end;
    try? [quod idem est].
  let proof facto
    := Comparable.Law.equality.injection Nat.Fast.convert.into.nat
        (@Nat.Fast.Law.conversion.injectivity) &p &q.
  ipso facto.
Qed.

(* Nat0.Fast.Law.conversion.comparison.strict *)
Theorem strict
  : \forall (m : Fast) (n : Fast),
      less_than m n = ((convert.into.nat0 m) \precedes (convert.into.nat0 n)).
Proof.
  intros m n.
  match &m with | Zero | Positive p end; match &n with | Zero | Positive q end;
    try? [quod idem est].
  let proof facto
    := Ordered.Law.order.strict.embedding Nat.Fast.convert.into.nat
        Nat.Fast.Law.conversion.order &p &q.
  ipso facto.
Qed.

End comparison. (* Nat0.Fast.Law.conversion.comparison *)

(* Nat0.Fast.Law.conversion.subtraction *)
Theorem subtraction
  : \forall (m : Fast) (n : Fast),
      convert.into.nat0 \map (m \sub n)
      = ((convert.into.nat0 m) \sub (convert.into.nat0 n)).
Proof.
  intros m n.
  unfold (_ \map _) in |- *.
  match m with | | p end; match n with | | q end.
  -
    simpl.
    lemma sum
      : (Nat0.Zero \add Nat0.Zero) = Nat0.Zero.
    {
      quod idem est.
    }
    modus aequans
      (Nat0.Law.subtraction.specification
        Nat0.Zero Nat0.Zero Nat0.Zero),
      &sum
    |- e.
    ipso &e.
  -
    simpl.
    lemma below
      : (Nat0.Zero < Nat0.Positive (Nat.Fast.convert.into.nat &q))%n0.
    {
      unfold Nat0.LessThan in |- *.
      exists (Nat.Fast.convert.into.nat &q).
      quod idem est.
    }
    ipso (Nat0.Law.subtraction.truncation &below).
  -
    simpl.
    lemma sum
      : (Nat0.Zero \add Nat0.Positive (Nat.Fast.convert.into.nat &p))
        = Nat0.Positive (Nat.Fast.convert.into.nat &p).
    {
      quod idem est.
    }
    modus aequans
      (Nat0.Law.subtraction.specification
        (Nat0.Positive (Nat.Fast.convert.into.nat &p)) Nat0.Zero
        (Nat0.Positive (Nat.Fast.convert.into.nat &p))),
      &sum
    |- e.
    ipso &e.
  -
    unfold (_ \sub _) at 1 in |- *.
    simpl.
    let proof h := Nat.Fast.Law.conversion.difference &p &q.
    extro &h.
    match (Nat.Fast.difference &p &q) with | | | d end.
    +
      intro h.
      simpl.
      lemma below
        : (Nat0.Positive (Nat.Fast.convert.into.nat &p)
          < Nat0.Positive (Nat.Fast.convert.into.nat &q))%n0.
      {
        unfold Nat0.LessThan in |- *.
        unfold Nat.LessThan in &h.
        match &h with | k e end.
        exists &k.
        ipso (congru Nat0.Positive, &e).
      }
      ipso (Nat0.Law.subtraction.truncation &below).
    +
      intro h.
      simpl.
      lemma sum
        : (Nat0.Positive (Nat.Fast.convert.into.nat &q) \add Nat0.Zero)
          = Nat0.Positive (Nat.Fast.convert.into.nat &p).
      {
        ipso (congru Nat0.Positive, &h).
      }
      modus aequans
        (Nat0.Law.subtraction.specification
          (Nat0.Positive (Nat.Fast.convert.into.nat &p))
          (Nat0.Positive (Nat.Fast.convert.into.nat &q)) Nat0.Zero),
        &sum
      |- e.
      ipso &e.
    +
      intro h.
      simpl.
      lemma sum
        : (Nat0.Positive (Nat.Fast.convert.into.nat &q)
          \add Nat0.Positive (Nat.Fast.convert.into.nat &d))
          = Nat0.Positive (Nat.Fast.convert.into.nat &p).
      {
        ipso (congru Nat0.Positive, &h).
      }
      modus aequans
        (Nat0.Law.subtraction.specification
          (Nat0.Positive (Nat.Fast.convert.into.nat &p))
          (Nat0.Positive (Nat.Fast.convert.into.nat &q))
          (Nat0.Positive (Nat.Fast.convert.into.nat &d))),
        &sum
      |- e.
      ipso &e.
Qed.

Module subtraction. (* Nat0.Fast.Law.conversion.subtraction *)

(* Nat0.Fast.Law.conversion.subtraction.saturating *)
Theorem saturating
  : \forall (m : Fast) (n : Fast),
      convert.into.nat0 (sub.saturating m n)
      = Nat0.sub.saturating (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end; try? [quod idem est].
  simpl.
  unfold sub.saturating in |- *.
  unfold (_ \sub _) at 1 in |- *.
  simpl.
  let proof h := Nat.Fast.Law.conversion.difference &p &q.
  extro &h.
  match (Nat.Fast.difference &p &q) with | | | d end.
  -
    intro h.
    simpl.
    let proof le
      : (Nat.Fast.convert.into.nat &p <= Nat.Fast.convert.into.nat &q)%n
      := _ \disj &h.
    leibniz (Nat.Law.subtraction.truncation &le) in |- *.
    quod idem est.
  -
    intro h.
    simpl.
    let proof le
      : (Nat.Fast.convert.into.nat &p <= Nat.Fast.convert.into.nat &q)%n
      := &h \disj _.
    leibniz (Nat.Law.subtraction.truncation &le) in |- *.
    quod idem est.
  -
    intro h.
    simpl.
    leibniz (symm &h) in |- *.
    leibniz (Nat.Law.addition.commutativity (Nat.Fast.convert.into.nat &q)
      (Nat.Fast.convert.into.nat &d)) in |- *.
    leibniz
      (Nat.Law.subtraction.inversion.addition
        (Nat.Fast.convert.into.nat &d) (Nat.Fast.convert.into.nat &q)) in |- *.
    quod idem est.
Qed.

End subtraction. (* Nat0.Fast.Law.conversion.subtraction *)

Module decrementation. (* Nat0.Fast.Law.conversion.decrementation *)

(* Nat0.Fast.Law.conversion.decrementation.saturating *)
Theorem saturating
  : \forall (n : Fast),
      convert.into.nat0 (decrement.saturating n) = Nat0.decrement.saturating (convert.into.nat0 n).
Proof.
  intro n.
  ipso (conversion.subtraction.saturating n (+ Nat.Fast.Unity)).
Qed.

End decrementation. (* Nat0.Fast.Law.conversion.decrementation *)

(* Nat0.Fast.Law.conversion.decrementation *)
Theorem decrementation
  : \forall (n : Fast), convert.into.nat0 \map (\decrement n) = \decrement (convert.into.nat0 n).
Proof.
  intro n.
  match &n with | | b end.
  - quod idem est.
  - ipso (congru Some, (conversion.decrementation.saturating (+ &b))).
Qed.

(* Nat0.Fast.Law.conversion.injectivity *)
Theorem injectivity
  : \forall {m : Fast} {n : Fast},
      convert.into.nat0 m = convert.into.nat0 n -> m = n.
Proof.
  intros m n e.
  leibniz
    <- (conversion.section &m),
    <- (conversion.section &n)
    in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.conversion.order *)
Theorem order
  : \forall (m : Fast) (n : Fast),
      LessThan m n \Biconditional Nat0.LessThan (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  divide et impera.
  -
    intro h.
    unfold LessThan in &h.
    match &h with | k e end.
    unfold Nat0.LessThan in |- *.
    exists (Nat.Fast.convert.into.nat &k).
    leibniz (symm &e) in |- *.
    leibniz (conversion.addition &m (+ &k)) in |- *.
    quod idem est.
  -
    intro h.
    unfold Nat0.LessThan in &h.
    match &h with | j e end.
    unfold LessThan in |- *.
    exists (Nat.Fast.convert.from.nat &j).
    lemma f : convert.into.nat0 (&m \add (+ Nat.Fast.convert.from.nat &j)) = convert.into.nat0 &n.
    {
      leibniz (conversion.addition &m (+ Nat.Fast.convert.from.nat &j)) in |- *.
      simpl.
      leibniz (Nat.Fast.Law.conversion.retraction &j) in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

Module reflexive. (* Nat0.Fast.Law.conversion.reflexive *)

(* Nat0.Fast.Law.conversion.reflexive.order *)
Theorem order
  : \forall (m : Fast) (n : Fast),
      LessThanOrEqualTo m n
      \Biconditional Nat0.LessThanOrEqualTo (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  unfold LessThanOrEqualTo, Nat0.LessThanOrEqualTo in |- *.
  divide et impera.
  -
    intro h.
    match &h with | e | l end.
    + ipso ((congru convert.into.nat0, &e) \disj _).
    + ipso (_ \disj (modus aequans (conversion.order &m &n), &l)).
  -
    intro h.
    match &h with | e | l end.
    + ipso ((conversion.injectivity &e) \disj _).
    + ipso (_ \disj (modus aequans (conversion.order &m &n), &l)).
Qed.

End reflexive. (* Nat0.Fast.Law.conversion.reflexive *)

(* Nat0.Fast.Law.conversion.appending *)
Theorem appending
  : \forall (bit : \Bool) (n : Fast),
      convert.into.nat0 (append.bit bit n)
      = match bit with
        | true  => \increment (convert.into.nat0 n \add convert.into.nat0 n)
        | false => (convert.into.nat0 n \add convert.into.nat0 n)
        end.
Proof.
  intros bit n.
  match n with | | p end; match bit with | | end; quod idem est.
Qed.

(* Nat0.Fast.Law.conversion.halving *)
Theorem halving
  : \forall (n : Fast),
      convert.into.nat0 (halve n) = (convert.into.nat0 n \div two).
Proof.
  intro n.
  match n with | | p end; try? [quod idem est].
  match p with | | p' | p' end.
  -
    quod idem est.
  -
    lemma witness
      : ((convert.into.nat0 (+ &p') \mul (two : \Nat0)) \add Nat0.Zero
          = convert.into.nat0 (+ (&p' :: 0)%nat_fast))%n0
        \Conjunction (Nat0.Zero < two)%n0.
    {
      divide et impera.
      -
        ipso (congru Nat0.Positive,
          (Nat.Law.multiplication.commutativity (Nat.Fast.convert.into.nat &p') two)).
      -
        unfold Nat0.LessThan in |- *.
        exists two.
        quod idem est.
    }
    match (Nat0.Law.division.uniqueness
        (convert.into.nat0 (+ (&p' :: 0)%nat_fast)) two
        (convert.into.nat0 (+ &p')) Nat0.Zero &witness)
      with | quotient _ end.
    unfold halve in |- *.
    ipso &quotient.
  -
    lemma witness
      : ((convert.into.nat0 (+ &p') \mul (two : \Nat0)) \add (Nat.One : \Nat0)
          = convert.into.nat0 (+ (&p' :: 1)%nat_fast))%n0
        \Conjunction (Nat.One < two)%n0.
    {
      divide et impera.
      -
        leibniz (Nat0.Law.addition.commutativity (convert.into.nat0 (+ &p') \mul (two : \Nat0))
          (Nat.One : \Nat0))
          in |- *.
        ipso (congru Nat0.Positive,
          (congru Nat.Successor,
          (Nat.Law.multiplication.commutativity (Nat.Fast.convert.into.nat &p') two))).
      -
        unfold Nat0.LessThan in |- *.
        exists Nat.One.
        quod idem est.
    }
    match (Nat0.Law.division.uniqueness
        (convert.into.nat0 (+ (&p' :: 1)%nat_fast)) two
        (convert.into.nat0 (+ &p')) Nat.One &witness)
      with | quotient _ end.
    unfold halve in |- *.
    ipso &quotient.
Qed.

Module left. (* Nat0.Fast.Law.conversion.left *)

(* Nat0.Fast.Law.conversion.left.shifting *)
Theorem shifting
  : \forall (n : Fast) (k : Fast),
      convert.into.nat0 (shift.left n k)
      = Nat0.shift.left (convert.into.nat0 n) (convert.into.nat0 k).
Proof.
  let proof doubling := Nat0.Law.multiplication.right.doubling.
  lemma appended
    : \forall (p : \Nat.Fast) (m : Fast),
        convert.into.nat0 (shift.left.nat.fast m p)
        = (convert.into.nat0 m
          \mul Nat0.Positive (two \pow Nat.Fast.convert.into.nat p))%n0.
  {
    intro p.
    match p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    -
      intro m.
      simpl.
      leibniz (conversion.appending false &m) in |- *.
      simpl.
      ipso (&doubling (convert.into.nat0 &m)).
    -
      intro m.
      simpl.
      leibniz
        -> (&IH (shift.left.nat.fast &m &p')),
        -> (&IH &m),
        -> (Nat0.Law.multiplication.associativity
          (convert.into.nat0 &m)
          (Nat0.Positive (two \pow Nat.Fast.convert.into.nat &p'))
          (Nat0.Positive (two \pow Nat.Fast.convert.into.nat &p')))
        in |- *.
      let proof square
        : Nat0.Positive
          (two \pow (Nat.Fast.convert.into.nat &p' \add Nat.Fast.convert.into.nat &p'))
          = Nat0.Positive (two \pow Nat.Fast.convert.into.nat &p')
            \mul Nat0.Positive (two \pow Nat.Fast.convert.into.nat &p')
        := Nat0.Law.exponentiation.addition.homomorphism
          (Nat0.Positive two)
          (Nat0.Positive (Nat.Fast.convert.into.nat &p'))
          (Nat0.Positive (Nat.Fast.convert.into.nat &p')).
      leibniz (symm &square) in |- *.
      quod idem est.
    -
      intro m.
      simpl.
      leibniz (conversion.appending false (shift.left.nat.fast (shift.left.nat.fast &m &p') &p'))
        in |- *.
      simpl.
      leibniz
        -> (&IH (shift.left.nat.fast &m &p')),
        -> (&IH &m),
        -> (Nat0.Law.multiplication.associativity
          (convert.into.nat0 &m)
          (Nat0.Positive (two \pow Nat.Fast.convert.into.nat &p'))
          (Nat0.Positive (two \pow Nat.Fast.convert.into.nat &p')))
        in |- *.
      let proof square
        : Nat0.Positive
          (two \pow (Nat.Fast.convert.into.nat &p' \add Nat.Fast.convert.into.nat &p'))
          = Nat0.Positive (two \pow Nat.Fast.convert.into.nat &p')
            \mul Nat0.Positive (two \pow Nat.Fast.convert.into.nat &p')
        := Nat0.Law.exponentiation.addition.homomorphism
          (Nat0.Positive two)
          (Nat0.Positive (Nat.Fast.convert.into.nat &p'))
          (Nat0.Positive (Nat.Fast.convert.into.nat &p')).
      leibniz
        <- &square,
        <- (Nat0.Law.multiplication.left.distributivity.over.addition
              (convert.into.nat0 &m)
              (Nat0.Positive
                (two
                  \pow (Nat.Fast.convert.into.nat &p' \add Nat.Fast.convert.into.nat &p')))
              (Nat0.Positive
                (two
                  \pow (Nat.Fast.convert.into.nat &p' \add Nat.Fast.convert.into.nat &p'))))
        in |- *.
      quod idem est.
  }
  intros n k.
  unfold Nat0.shift.left in |- *.
  match k with | | p end.
  -
    unfold shift.left in |- *.
    simpl.
    ipso (Nat0.Law.multiplication.right.identity (convert.into.nat0 &n)).
  -
    unfold shift.left in |- *.
    simpl.
    ipso (&appended &p &n).
Qed.

End left. (* Nat0.Fast.Law.conversion.left *)

Module right. (* Nat0.Fast.Law.conversion.right *)

(* Nat0.Fast.Law.conversion.right.shifting *)
Theorem shifting
  : \forall (n : Fast) (k : Fast),
      convert.into.nat0 (shift.right n k)
      = Nat0.shift.right (convert.into.nat0 n) (convert.into.nat0 k).
Proof.
  lemma dropped
    : \forall (p : \Nat.Fast) (m : Fast),
        convert.into.nat0 (shift.right.nat.fast m p)
        = (convert.into.nat0 m \div (two \pow Nat.Fast.convert.into.nat p))%n0.
  {
    intro p.
    match p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    -
      intro m.
      simpl.
      ipso (conversion.halving &m).
    -
      intro m.
      simpl.
      euclid convert.into.nat0 (shift.right.nat.fast (shift.right.nat.fast &m &p') &p')
        = (convert.into.nat0 (shift.right.nat.fast &m &p')
            \div (two \pow Nat.Fast.convert.into.nat &p'))%n0
            per &IH (shift.right.nat.fast &m &p')
        = ((convert.into.nat0 &m \div (two \pow Nat.Fast.convert.into.nat &p'))
            \div (two \pow Nat.Fast.convert.into.nat &p'))%n0
            per &IH &m
        = (convert.into.nat0 &m
            \div (two \pow Nat.Fast.convert.into.nat &p'
              \mul two \pow Nat.Fast.convert.into.nat &p'))%n0
            per Nat0.Law.division.iteration (convert.into.nat0 &m)
                  (two \pow Nat.Fast.convert.into.nat &p') (two \pow Nat.Fast.convert.into.nat &p')
        = (convert.into.nat0 &m
            \div (two \pow (Nat.Fast.convert.into.nat &p' \add Nat.Fast.convert.into.nat &p')))%n0
            per Nat0.Law.positive.injectivity
                  (Nat0.Law.exponentiation.addition.homomorphism
                    (Nat0.Positive two)
                    (Nat0.Positive (Nat.Fast.convert.into.nat &p'))
                    (Nat0.Positive (Nat.Fast.convert.into.nat &p'))).
    -
      intro m.
      simpl.
      leibniz?
        (&IH (shift.right.nat.fast (halve &m) &p')),
        (&IH (halve &m)),
        (conversion.halving &m),
        (Nat0.Law.division.iteration (convert.into.nat0 &m)
          two
          (two \pow Nat.Fast.convert.into.nat &p')),
        (Nat0.Law.division.iteration (convert.into.nat0 &m)
          (two \mul two \pow Nat.Fast.convert.into.nat &p')
          (two \pow Nat.Fast.convert.into.nat &p')),
        (Nat.Law.multiplication.associativity
          two
          (two \pow Nat.Fast.convert.into.nat &p')
          (two \pow Nat.Fast.convert.into.nat &p')),
        (Nat0.Law.positive.injectivity
            (Nat0.Law.exponentiation.addition.homomorphism
              (Nat0.Positive two)
              (Nat0.Positive (Nat.Fast.convert.into.nat &p'))
              (Nat0.Positive (Nat.Fast.convert.into.nat &p'))))
        in |- *.
      quod idem est.
  }
  intros n k.
  match k with | | p end; try? [quod idem est].
  unfold shift.right in |- *.
  simpl.
  ipso (&dropped &p &n).
Qed.

End right. (* Nat0.Fast.Law.conversion.right *)

Module division. (* Nat0.Fast.Law.conversion.division *)

(* Nat0.Fast.Law.conversion.division.step *)
Lemma step
  : \forall (bit : \Bool) (x : Fast \Product Fast) (d : \Nat.Fast) (n : Fast),
      ((convert.into.nat0 (\pi_1 x) \mul (Nat.Fast.convert.into.nat d : \Nat0))
        \add convert.into.nat0 (\pi_2 x)
        = convert.into.nat0 n)
      \Conjunction (convert.into.nat0 (\pi_2 x) < Nat.Fast.convert.into.nat d)%n0 ->
      ((convert.into.nat0 (\pi_1 (divide.euclidean.step bit x d))
        \mul (Nat.Fast.convert.into.nat d : \Nat0))
        \add convert.into.nat0 (\pi_2 (divide.euclidean.step bit x d))
        = convert.into.nat0 (append.bit bit n))
      \Conjunction (convert.into.nat0 (\pi_2 (divide.euclidean.step bit x d))
                    < Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros bit x d n h.
  match x with | q r end.
  unfold \pi_1, \pi_2 in &h.
  match &h with | e below end.
  lemma doubling
    : (((convert.into.nat0 &q \add convert.into.nat0 &q)
      \mul (Nat.Fast.convert.into.nat &d : \Nat0))
        \add (convert.into.nat0 &r \add convert.into.nat0 &r)
        = convert.into.nat0 &n \add convert.into.nat0 &n).
  {
    leibniz (Nat0.Law.multiplication.right.distributivity.over.addition
      (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &q) (convert.into.nat0 &q)) in |- *.
    leibniz (Nat0.Law.addition.interchange
      (convert.into.nat0 &q \mul (Nat.Fast.convert.into.nat &d : \Nat0))
        (convert.into.nat0 &q \mul (Nat.Fast.convert.into.nat &d : \Nat0))
      (convert.into.nat0 &r) (convert.into.nat0 &r)) in |- *.
    leibniz &e in |- *.
    quod idem est.
  }
  lemma sum
    : (((convert.into.nat0 &q \add convert.into.nat0 &q)
      \mul (Nat.Fast.convert.into.nat &d : \Nat0))
        \add convert.into.nat0 (append.bit &bit &r)
        = convert.into.nat0 (append.bit &bit &n)).
  {
    leibniz
      -> (conversion.appending &bit &r),
      -> (conversion.appending &bit &n)
      in |- *.
    match bit with | | end.
    -
      leibniz
        -> (Nat0.Law.incrementation.specification
          (convert.into.nat0 &r \add convert.into.nat0 &r)),
        -> (Nat0.Law.incrementation.specification
          (convert.into.nat0 &n \add convert.into.nat0 &n))
        in |- *.
      leibniz (Nat0.Law.addition.left.commutativity
        ((convert.into.nat0 &q \add convert.into.nat0 &q)
          \mul (Nat.Fast.convert.into.nat &d : \Nat0)) Nat.One
        (convert.into.nat0 &r \add convert.into.nat0 &r)) in |- *.
      leibniz &doubling in |- *.
      quod idem est.
    -
      ipso &doubling.
  }
  lemma bound
    : (convert.into.nat0 (append.bit &bit &r)
      < (Nat.Fast.convert.into.nat &d : \Nat0) \add (Nat.Fast.convert.into.nat &d : \Nat0))%n0.
  {
    unfold Nat0.LessThan in &below.
    match &below with | k ek end.
    leibniz (symm &ek) in |- *.
    leibniz (Nat0.Law.addition.interchange (convert.into.nat0 &r) k (convert.into.nat0 &r) k)
      in |- *.
    leibniz (conversion.appending &bit &r) in |- *.
    match bit with | | end.
    -
      leibniz
        -> (Nat0.Law.incrementation.specification
          (convert.into.nat0 &r \add convert.into.nat0 &r)),
        -> (Nat0.Law.addition.commutativity Nat.One
          (convert.into.nat0 &r \add convert.into.nat0 &r))
        in |- *.
      lemma one : (Nat.One < (k : \Nat0) \add (k : \Nat0))%n0.
      {
        unfold Nat0.LessThan in |- *.
        match k with | | k' end.
        +
          exists Nat.One.
          quod idem est.
        +
          exists (&k' \add Nat.Successor &k').
          quod idem est.
      }
      let proof facto := Nat0.Law.addition.order.strict.monotonicity
        (convert.into.nat0 &r \add convert.into.nat0 &r) Nat.One
          ((k : \Nat0) \add (k : \Nat0)) &one.
      ipso facto.
    -
      unfold Nat0.LessThan in |- *.
      exists (&k \add &k).
      quod idem est.
  }
  unfold divide.euclidean.step in |- *.
  let proof s := conversion.subtraction (append.bit &bit &r) (+ &d).
  extro &s.
  match (append.bit &bit &r \sub (+ &d)) with | | r' end.
  -
    intro s.
    let proof s
      : None = ((convert.into.nat0 (append.bit &bit &r))
        \sub (Nat.Fast.convert.into.nat &d : \Nat0))
      := &s.
    unfold \pi_1, \pi_2 in |- *.
    let proof a
      : convert.into.nat0 (append.bit false &q) = (convert.into.nat0 &q \add convert.into.nat0 &q)
      := conversion.appending false &q.
    leibniz &a in |- *.
    divide et impera.
    +
      ipso &sum.
    +
      match (Ordered.trichotomy
          (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d))
        with | less | rest end.
      *
        ipso &less.
      *
        match &rest with | same | greater end.
        {
          lemma plus
            : ((Nat.Fast.convert.into.nat &d : \Nat0) \add Nat0.Zero
              = convert.into.nat0 (append.bit &bit &r)).
          {
            leibniz &same in |- *.
            quod idem est.
          }
          modus aequans
            (Nat0.Law.subtraction.specification
              (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d) Nat0.Zero),
            &plus
          |- f.
          ex (trans &s, &f) quodlibet.
        }
        {
          unfold Nat0.LessThan in &greater.
          match &greater with | k ek end.
          modus aequans
            (Nat0.Law.subtraction.specification
              (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d) k),
            &ek
          |- f.
          ex (trans &s, &f) quodlibet.
        }
  -
    intro s.
    let proof s
      : ((convert.into.nat0 (append.bit &bit &r)) \sub (Nat.Fast.convert.into.nat &d : \Nat0))
        = Some (convert.into.nat0 &r')
      := symm &s.
    modus aequans
      (Nat0.Law.subtraction.specification
        (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d)
          (convert.into.nat0 &r')),
      &s
    |- f.
    unfold \pi_1, \pi_2 in |- *.
    let proof a
      : convert.into.nat0 (append.bit true &q)
        = \increment (convert.into.nat0 &q \add convert.into.nat0 &q)
      := conversion.appending true &q.
    leibniz &a in |- *.
    divide et impera.
    +
      leibniz (Nat0.Law.incrementation.specification
        (convert.into.nat0 &q \add convert.into.nat0 &q)) in |- *.
      leibniz (Nat0.Law.multiplication.right.distributivity.over.addition
        (Nat.Fast.convert.into.nat &d) Nat.One
          (convert.into.nat0 &q \add convert.into.nat0 &q)) in |- *.
      leibniz (Nat0.Law.multiplication.left.identity (Nat.Fast.convert.into.nat &d)) in |- *.
      leibniz (Nat0.Law.addition.commutativity
        (Nat.Fast.convert.into.nat &d)
          ((convert.into.nat0 &q \add convert.into.nat0 &q)
          \mul (Nat.Fast.convert.into.nat &d : \Nat0)))
        in |- *.
      leibniz (Nat0.Law.addition.associativity
        ((convert.into.nat0 &q \add convert.into.nat0 &q)
          \mul (Nat.Fast.convert.into.nat &d : \Nat0))
        (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &r')) in |- *.
      leibniz &f in |- *.
      ipso &sum.
    +
      leibniz (symm &f) in &bound.
      let proof facto := Nat0.Law.addition.order.strict.cancellation
        (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &r')
          (Nat.Fast.convert.into.nat &d) &bound.
      ipso facto.
Qed.

(* Nat0.Fast.Law.conversion.division.specification *)
Lemma specification
  : \forall (n : Fast) (d : \Nat.Fast),
      ((convert.into.nat0 (n \div d) \mul (Nat.Fast.convert.into.nat d : \Nat0))
        \add convert.into.nat0 (n \modulo d)
        = convert.into.nat0 n)%n0
      \Conjunction (convert.into.nat0 (n \modulo d) < Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros n d.
  lemma base
    : ((convert.into.nat0 (\pi_1 (Zero \product Zero)) \mul (Nat.Fast.convert.into.nat &d : \Nat0))
      \add convert.into.nat0 (\pi_2 (Zero \product Zero))
        = convert.into.nat0 Zero)
      \Conjunction (convert.into.nat0 (\pi_2 (Zero \product Zero))
                    < Nat.Fast.convert.into.nat &d)%n0.
  {
    simpl.
    divide et impera; try? [quod idem est].
    unfold Nat0.LessThan in |- *.
    exists (Nat.Fast.convert.into.nat &d).
    quod idem est.
  }
  match n with | | p end.
  -
    ipso &base.
  -
    lemma quotient : (+ &p) \div &d = \pi_1 (divide.euclidean.nat.fast &p &d).
    {
      quod idem est.
    }
    lemma remainder : (+ &p) \modulo &d = \pi_2 (divide.euclidean.nat.fast &p &d).
    {
      quod idem est.
    }
    leibniz
      -> &quotient,
      -> &remainder
      in |- *.
    rm quotient remainder.
    match p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    +
      lemma unfolding : divide.euclidean.nat.fast Nat.Fast.Unity &d
        = divide.euclidean.step true (0 \product 0) &d.
      {
        quod idem est.
      }
      lemma appended : + Nat.Fast.Unity = append.bit true 0.
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> &appended
        in |- *.
      ipso (conversion.division.step true (0 \product 0) &d 0 &base).
    +
      lemma unfolding
        : divide.euclidean.nat.fast (&p' :: 0)%nat_fast &d
          = divide.euclidean.step false (divide.euclidean.nat.fast &p' &d) &d.
      {
        quod idem est.
      }
      lemma appended : + (&p' :: 0)%nat_fast = append.bit false (+ &p').
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> &appended
        in |- *.
      let proof facto
        := conversion.division.step false (divide.euclidean.nat.fast &p' &d) &d (+ &p') &IH.
      ipso facto.
    +
      lemma unfolding
        : divide.euclidean.nat.fast (&p' :: 1)%nat_fast &d
          = divide.euclidean.step true (divide.euclidean.nat.fast &p' &d) &d.
      {
        quod idem est.
      }
      lemma appended : + (&p' :: 1)%nat_fast = append.bit true (+ &p').
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> &appended
        in |- *.
      ipso (conversion.division.step true (divide.euclidean.nat.fast &p' &d) &d (+ &p') &IH).
Qed.

End division. (* Nat0.Fast.Law.conversion.division *)

(* Nat0.Fast.Law.conversion.division *)
Theorem division
  : \forall (n : Fast) (d : \Nat.Fast),
      convert.into.nat0 (n \div d) = (convert.into.nat0 n \div Nat.Fast.convert.into.nat d).
Proof.
  intros n d.
  let proof u := Nat0.Law.division.uniqueness
    (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
    (convert.into.nat0 (&n \div &d)) (convert.into.nat0 (&n \modulo &d))
    (conversion.division.specification &n &d).
  match &u with | quotient _ end.
  ipso &quotient.
Qed.

(* Nat0.Fast.Law.conversion.modulo *)
Theorem modulo
  : \forall (n : Fast) (d : \Nat.Fast),
      convert.into.nat0 (n \modulo d) = (convert.into.nat0 n \modulo Nat.Fast.convert.into.nat d).
Proof.
  intros n d.
  let proof u := Nat0.Law.division.uniqueness
    (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
    (convert.into.nat0 (&n \div &d)) (convert.into.nat0 (&n \modulo &d))
    (conversion.division.specification &n &d).
  match &u with | _ remainder end.
  ipso &remainder.
Qed.

(* Nat0.Fast.Law.conversion.divisibility *)
Theorem divisibility
  : \forall (d : Fast) (n : Fast),
      Divides d n \Biconditional Nat0.Divides (convert.into.nat0 d) (convert.into.nat0 n).
Proof.
  intros d n.
  divide et impera.
  -
    intro h.
    unfold Divides in &h.
    match &h with | k e end.
    unfold Nat0.Divides in |- *.
    exists (convert.into.nat0 &k).
    leibniz?
      (conversion.multiplication &d &k),
      &e
      in |- *.
    quod idem est.
  -
    intro h.
    unfold Nat0.Divides in &h.
    match &h with | k e end.
    unfold Divides in |- *.
    exists (convert.from.nat0 &k).
    lemma f : convert.into.nat0 (&d \mul convert.from.nat0 &k) = convert.into.nat0 &n.
    {
      leibniz
        -> (conversion.multiplication &d (convert.from.nat0 &k)),
        -> (conversion.retraction &k)
        in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

(* [0] converts into [Nat0.Zero], by computation. *)
(* Nat0.Fast.Law.conversion.zero *)
#[local]
Lemma zero : convert.into.nat0 0 = Nat0.Zero.
Proof.
  quod idem est.
Qed.

Module gcd. (* Nat0.Fast.Law.conversion.gcd *)

(* Nat0.Fast.Law.conversion.gcd.sufficiency *)
Lemma sufficiency
  : \forall (fuel : \Nat.Fast) (a : Fast) (b : Fast),
      (convert.into.nat0 b <= Nat.Fast.convert.into.nat fuel)%n0 ->
      convert.into.nat0 (Euclid.with'.fuel fuel a b)
      = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
Proof.
  intro fuel.
  lemma magnitude : \forall (p : \Nat.Fast), convert.into.nat0 (+ p) = Nat.Fast.convert.into.nat p.
  {
    intro p.
    quod idem est.
  }
  lemma odd
    : \forall (f : \Nat.Fast),
        (\forall (a : Fast) (b : Fast),
          (convert.into.nat0 b <= Nat.Fast.convert.into.nat f)%n0 ->
          convert.into.nat0 (Euclid.with'.fuel f a b)
          = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b)) ->
        \forall (a : Fast) (b : Fast),
          (convert.into.nat0 b <= Nat.Fast.convert.into.nat (f :: 1)%nat_fast)%n0 ->
          convert.into.nat0 (Euclid.with'.fuel (f :: 1)%nat_fast a b)
          = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
  {
    intros f IH a b h.
    match b with | | q end.
    -
      lemma facto : convert.into.nat0 (Euclid.with'.fuel (&f :: 1)%nat_fast &a 0)
        = convert.into.nat0 &a.
      {
        quod idem est.
      }
      leibniz
        -> &facto,
        -> conversion.zero
        in |- *.
      ipso (Nat0.Law.gcd.zero (convert.into.nat0 &a)).
    -
      leibniz (&magnitude &q) in &h.
      lemma unfolding
        : Euclid.with'.fuel (&f :: 1)%nat_fast &a (+ &q)
          = match &a \modulo &q with
            | 0   => + &q
            | + r => Euclid.with'.fuel &f (+ r) ((+ &q) \modulo r)
            end.
      {
        quod idem est.
      }
      leibniz &unfolding in |- *.
      let proof rec
        : Nat0.gcd (convert.into.nat0 &a) (convert.into.nat0 (+ &q))
          = Nat0.gcd (convert.into.nat0 (+ &q))
            (convert.into.nat0 &a \modulo Nat.Fast.convert.into.nat &q)
        := Nat0.Law.gcd.recurrence (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      leibniz (symm (conversion.modulo &a &q)) in &rec.
      leibniz &rec in |- *.
      let proof s
        := Nat0.Law.division.remainder.boundedness (convert.into.nat0 &a)
          (Nat.Fast.convert.into.nat &q).
      leibniz (symm (conversion.modulo &a &q)) in &s.
      extro &s.
      match (&a \modulo &q) with | | r end.
      +
        intro s.
        leibniz conversion.zero in |- *.
        ipso (Nat0.Law.gcd.zero (convert.into.nat0 (+ &q))).
      +
        intro s.
        leibniz (&magnitude &r) in &s.
        let proof m
          : convert.into.nat0 ((+ &q) \modulo &r)
            = ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
          := conversion.modulo (+ &q) &r.
        lemma halving
          : (((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
            \add ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
              < Nat.Fast.convert.into.nat &q)%n0.
        {
          match (Nat0.Law.division.specification (Nat.Fast.convert.into.nat &q)
            (Nat.Fast.convert.into.nat &r))
            with | e t end.
          extro &e.
          match ((Nat.Fast.convert.into.nat &q : \Nat0) \div Nat.Fast.convert.into.nat &r) with
          | | k
          end.
          *
            intro e.
            let proof e
              : ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                = Nat0.Positive (Nat.Fast.convert.into.nat &q)
              := &e.
            let proof c := Nat0.Law.order.strict.transitivity &t &s.
            leibniz &e in &c.
            ex (Nat0.Law.order.strict.irreflexivity (Nat.Fast.convert.into.nat &q) &c) quodlibet.
          *
            intro e.
            let proof one := Nat0.Law.addition.order.strict.monotonicity
              ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
              (Nat.Fast.convert.into.nat &r) &t.
            leibniz (Nat0.Law.addition.commutativity
              ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                (Nat.Fast.convert.into.nat &r)) in &one.
            let proof extension
              := Nat0.Law.multiplication.right.order.extensivity &k (Nat.Fast.convert.into.nat &r).
            unfold Nat0.LessThanOrEqualTo in &extension.
            match &extension with | same | larger end.
            {
              leibniz (symm &same) in &e.
              leibniz &e in &one.
              ipso &one.
            }
            {
              let proof two := Nat0.Law.addition.order.strict.monotonicity
                ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                  (Nat.Fast.convert.into.nat &r)
                  ((k : \Nat0) \mul (Nat.Fast.convert.into.nat &r : \Nat0))
                &larger.
              leibniz
                -> (Nat0.Law.addition.commutativity
                  ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                    (Nat.Fast.convert.into.nat &r)),
                -> (Nat0.Law.addition.commutativity
                  ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                    ((k : \Nat0) \mul (Nat.Fast.convert.into.nat &r : \Nat0)))
                in &two.
              leibniz &e in &two.
              ipso (Nat0.Law.order.strict.transitivity &one &two).
            }
        }
        lemma bound :
          (((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
          <= Nat.Fast.convert.into.nat &f)%n0.
        {
          lemma below
            : (((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
              \add ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                < Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
          {
            unfold Nat0.LessThanOrEqualTo in &h.
            match &h with | same | less end.
            -
              leibniz (symm &same) in |- *.
              ipso &halving.
            -
              ipso (Nat0.Law.order.strict.transitivity &halving &less).
          }
          lemma twice
            : Nat0.Positive (Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)
              = (((Nat.Fast.convert.into.nat &f : \Nat0)
                \add (Nat.Fast.convert.into.nat &f : \Nat0)) \add (Nat.One : \Nat0)).
          {
            ipso (congru Nat0.Positive,
              (Nat.Law.addition.commutativity
                (Nat.Fast.convert.into.nat &f \add Nat.Fast.convert.into.nat &f) Nat.One)).
          }
          leibniz &twice in &below.
          modus aequans
            (Nat0.Law.order.discreteness
              (((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                \add ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r))
              ((Nat.Fast.convert.into.nat &f : \Nat0) \add (Nat.Fast.convert.into.nat &f : \Nat0))),
            &below
          |- doubled.
          unfold Nat0.LessThanOrEqualTo in |- *.
          match (Ordered.trichotomy
              ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                (Nat.Fast.convert.into.nat &f : \Nat0))
            with | less | rest end.
          -
            disj _, &less.
          -
            match &rest with | same | greater end.
            {
              disj &same, _.
            }
            {
              let proof one := Nat0.Law.addition.order.strict.monotonicity
                (Nat.Fast.convert.into.nat &f) (Nat.Fast.convert.into.nat &f)
                  ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat
                  &r) &greater.
              let proof two := Nat0.Law.addition.order.strict.monotonicity
                ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                  (Nat.Fast.convert.into.nat &f)
                ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat
                  &r) &greater.
              leibniz (Nat0.Law.addition.commutativity
                ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
                  (Nat.Fast.convert.into.nat &f)) in &two.
              let proof three := Nat0.Law.order.strict.transitivity &one &two.
              unfold Nat0.LessThanOrEqualTo in &doubled.
              match &doubled with | equal | smaller end.
              -
                leibniz &equal in &three.
                ex (Nat0.Law.order.strict.irreflexivity _ &three) quodlibet.
              -
                ex (Nat0.Law.order.strict.irreflexivity _
                  (Nat0.Law.order.strict.transitivity &three &smaller)) quodlibet.
            }
        }
        leibniz (symm &m) in &bound.
        leibniz (&IH (+ &r) ((+ &q) \modulo &r) &bound) in |- *.
        let proof rec
          : Nat0.gcd (convert.into.nat0 (+ &q)) (convert.into.nat0 (+ &r))
            = Nat0.gcd (convert.into.nat0 (+ &r))
              ((Nat.Fast.convert.into.nat &q : \Nat0) \modulo Nat.Fast.convert.into.nat &r)
          := Nat0.Law.gcd.recurrence (convert.into.nat0 (+ &q)) (Nat.Fast.convert.into.nat &r).
        leibniz (symm &m) in &rec.
        ipso &rec.
  }
  match fuel with | | f by IH | f by IH end per Nat.Fast.induction.
  -
    intros a b h.
    match b with | | q end.
    +
      lemma facto : convert.into.nat0 (Euclid.with'.fuel Nat.Fast.Unity &a 0)
        = convert.into.nat0 &a.
      {
        quod idem est.
      }
      leibniz
        -> &facto,
        -> conversion.zero
        in |- *.
      ipso (Nat0.Law.gcd.zero (convert.into.nat0 &a)).
    +
      lemma unfolding : Euclid.with'.fuel Nat.Fast.Unity &a (+ &q) = + &q.
      {
        quod idem est.
      }
      leibniz &unfolding in |- *.
      let proof s
        := Nat0.Law.division.remainder.boundedness (convert.into.nat0 &a)
          (Nat.Fast.convert.into.nat &q).
      lemma unit : Nat.Fast.convert.into.nat Nat.Fast.Unity = Nat.One.
      {
        quod idem est.
      }
      leibniz
        -> (&magnitude &q),
        -> &unit
        in &h.
      lemma one : ((convert.into.nat0 &a \modulo Nat.Fast.convert.into.nat &q) < Nat.One)%n0.
      {
        unfold Nat0.LessThanOrEqualTo in &h.
        match &h with | same | less end.
        -
          leibniz &same in &s.
          ipso &s.
        -
          ipso (Nat0.Law.order.strict.transitivity &s &less).
      }
      lemma vanishing : (convert.into.nat0 &a \modulo Nat.Fast.convert.into.nat &q) = Nat0.Zero.
      {
        unfold Nat0.LessThan in &one.
        match &one with | k e end.
        extro &e.
        match (convert.into.nat0 &a \modulo Nat.Fast.convert.into.nat &q) with | | x end.
        -
          intro e.
          quod idem est.
        -
          intro e.
          let proof e
            : Nat0.Positive (&x \add &k) = Nat0.Positive Nat.One
            := &e.
          let proof e := Nat0.Law.positive.injectivity &e.
          match x with | | x' end; ex &e quodlibet.
      }
      let proof rec
        : Nat0.gcd (convert.into.nat0 &a) (convert.into.nat0 (+ &q))
          = Nat0.gcd (convert.into.nat0 (+ &q))
            (convert.into.nat0 &a \modulo Nat.Fast.convert.into.nat &q)
        := Nat0.Law.gcd.recurrence (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      leibniz
        -> &rec,
        -> &vanishing
        in |- *.
      ipso (Nat0.Law.gcd.zero (convert.into.nat0 (+ &q))).
  -
    intros a b h.
    lemma step :
      (Nat.Fast.convert.into.nat (&f :: 0)%nat_fast
      < Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
    {
      unfold Nat0.LessThan in |- *.
      exists Nat.One.
      ipso (congru Nat0.Positive,
        (Nat.Law.addition.commutativity
        (Nat.Fast.convert.into.nat &f \add Nat.Fast.convert.into.nat &f) Nat.One)).
    }
    lemma weaker : (convert.into.nat0 &b <= Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
    {
      unfold Nat0.LessThanOrEqualTo in &h |- *.
      match &h with | same | less end.
      -
        leibniz &same in |- *.
        disj _, &step.
      -
        ipso (_ \disj (Nat0.Law.order.strict.transitivity &less &step)).
    }
    lemma same : Euclid.with'.fuel (&f :: 0)%nat_fast &a &b
      = Euclid.with'.fuel (&f :: 1)%nat_fast &a &b.
    {
      match b with | | q end; quod idem est.
    }
    leibniz &same in |- *.
    ipso (&odd &f &IH &a &b &weaker).
  -
    ipso (&odd &f &IH).
Qed.

End gcd. (* Nat0.Fast.Law.conversion.gcd *)

(* Nat0.Fast.Law.conversion.gcd *)
Theorem gcd
  : \forall (a : Fast) (b : Fast),
      convert.into.nat0 (gcd a b) = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
Proof.
  intros a b.
  match b with | | q end.
  -
    lemma facto : convert.into.nat0 (gcd &a 0) = convert.into.nat0 &a.
    {
      quod idem est.
    }
    leibniz
      -> &facto,
      -> conversion.zero
      in |- *.
    ipso (Nat0.Law.gcd.zero (convert.into.nat0 &a)).
  -
    lemma enough : (convert.into.nat0 (+ &q) <= Nat.Fast.convert.into.nat &q)%n0.
    {
      unfold Nat0.LessThanOrEqualTo in |- *.
      lemma same : convert.into.nat0 (+ &q) = Nat.Fast.convert.into.nat &q.
      {
        quod idem est.
      }
      disj &same, _.
    }
    unfold gcd in |- *.
    ipso (conversion.gcd.sufficiency &q &a (+ &q) &enough).
Qed.

(* Nat0.Fast.Law.conversion.coprime *)
Theorem coprime
  : \forall (a : Fast) (b : Fast),
      coprime a b = Nat0.coprime (convert.into.nat0 a) (convert.into.nat0 b).
Proof.
  intros a b.
  unfold coprime, Nat0.coprime in |- *.
  leibniz
    -> (conversion.comparison.equality (Fast.gcd &a &b) (+ Nat.Fast.Unity)),
    -> (conversion.gcd &a &b)
    in |- *.
  quod idem est.
Qed.

(* A function that takes [0] on each side as [Nat0.combine.bitwise op keep] does, and
 * an appended bit on each argument as [op] of the two bits, converts into
 * [Nat0.combine.bitwise op keep].
 *)
(* Nat0.Fast.Law.conversion.every_operation *)
#[local]
Lemma every_operation
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool) (f : Fast -> Fast -> Fast),
      (\forall (c : \Bool), op false c = keep \and c) ->
      (\forall (b : \Bool), op b false = keep \and b) ->
      (\forall (n : Fast),
        convert.into.nat0 (f 0 n) = Nat0.combine.bitwise.rest keep (convert.into.nat0 n)) ->
      (\forall (m : Fast),
        convert.into.nat0 (f m 0) = Nat0.combine.bitwise.rest keep (convert.into.nat0 m)) ->
      (\forall (b : \Bool) (c : \Bool) (m : Fast) (n : Fast),
        append.bit (op b c) (f m n) = f (append.bit b m) (append.bit c n)) ->
      \forall (m : Fast) (n : Fast),
        convert.into.nat0 (f m n)
        = Nat0.combine.bitwise op keep (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros op keep f left right former latter appended.
  lemma converted
    : \forall (b : \Bool) (n : Fast),
        convert.into.nat0 (append.bit b n) = Nat0.append.bit b (convert.into.nat0 n).
  {
    intros b n.
    ipso (conversion.appending &b &n).
  }
  intro m.
  match &m with | | b m' by IH end per Nat0.Fast.induction.
  -
    intro n.
    euclid convert.into.nat0 (&f 0 &n)
      = Nat0.combine.bitwise.rest &keep (convert.into.nat0 &n)   per &former &n
      = Nat0.combine.bitwise &op &keep Nat0.Zero (convert.into.nat0 &n)   per definitionem
      = Nat0.combine.bitwise &op &keep (convert.into.nat0 0) (convert.into.nat0 &n)
          per conversion.zero.
  -
    intro n.
    match &n with | | c n' by _ end per Nat0.Fast.induction.
    +
      euclid convert.into.nat0 (&f (append.bit &b &m') 0)
        = Nat0.combine.bitwise.rest &keep (convert.into.nat0 (append.bit &b &m'))
            per &latter (append.bit &b &m')
        = Nat0.combine.bitwise &op &keep (convert.into.nat0 (append.bit &b &m')) Nat0.Zero
            per Nat0.Law.combination.bitwise.right.zero &op &keep &left &right
                  (convert.into.nat0 (append.bit &b &m'))
        = Nat0.combine.bitwise &op &keep (convert.into.nat0 (append.bit &b &m'))
            (convert.into.nat0 0)
            per conversion.zero.
    +
      euclid convert.into.nat0 (&f (append.bit &b &m') (append.bit &c &n'))
        = convert.into.nat0 (append.bit (&op &b &c) (&f &m' &n'))   per &appended &b &c &m' &n'
        = Nat0.append.bit (&op &b &c) (convert.into.nat0 (&f &m' &n'))
            per &converted (&op &b &c) (&f &m' &n')
        = Nat0.append.bit (&op &b &c)
            (Nat0.combine.bitwise &op &keep (convert.into.nat0 &m') (convert.into.nat0 &n'))
            per &IH &n'
        = Nat0.combine.bitwise &op &keep (Nat0.append.bit &b (convert.into.nat0 &m'))
            (Nat0.append.bit &c (convert.into.nat0 &n'))
            per Nat0.Law.appending.distributivity.over.combination.bitwise
                  &op &keep &left &b &c (convert.into.nat0 &m') (convert.into.nat0 &n')
        = Nat0.combine.bitwise &op &keep (Nat0.append.bit &b (convert.into.nat0 &m'))
            (convert.into.nat0 (append.bit &c &n'))
            per &converted &c &n'
        = Nat0.combine.bitwise &op &keep (convert.into.nat0 (append.bit &b &m'))
            (convert.into.nat0 (append.bit &c &n'))
            per &converted &b &m'.
Qed.

(* Nat0.Fast.Law.conversion.and *)
Theorem and
  : \forall (m : Fast) (n : Fast),
      convert.into.nat0 (m \and n) = (convert.into.nat0 m) \and (convert.into.nat0 n).
Proof.
  lemma right : \forall (b : \Bool), (b \and false) = (false \and b).
  {
    intro b.
    match &b with | | end; quod idem est.
  }
  lemma former : \forall (n : Fast), convert.into.nat0 (0 \and n) = Nat0.Zero.
  {
    intro n.
    quod idem est.
  }
  lemma latter : \forall (m : Fast), convert.into.nat0 (m \and 0) = Nat0.Zero.
  {
    intro m.
    match &m with | | p end; quod idem est.
  }
  lemma appended
    : \forall (b : \Bool) (c : \Bool) (m : Fast) (n : Fast),
        append.bit (b \and c) (m \and n) = append.bit b m \and append.bit c n.
  {
    intros b c m n.
    match &m with | | p end; match &n with | | q end; match &b with | | end;
      match &c with | | end; quod idem est.
  }
  let proof facto
    := every_operation (\and) false Fast.and (\fun (c : \Bool) . Identity.reflexivity _) &right
        &former &latter &appended.
  ipso facto.
Qed.

(* Nat0.Fast.Law.conversion.or *)
Theorem or
  : \forall (m : Fast) (n : Fast),
      convert.into.nat0 (m \or n) = (convert.into.nat0 m) \or (convert.into.nat0 n).
Proof.
  lemma right : \forall (b : \Bool), (b \or false) = (true \and b).
  {
    intro b.
    match &b with | | end; quod idem est.
  }
  lemma former : \forall (n : Fast), convert.into.nat0 (0 \or n) = convert.into.nat0 n.
  {
    intro n.
    quod idem est.
  }
  lemma latter : \forall (m : Fast), convert.into.nat0 (m \or 0) = convert.into.nat0 m.
  {
    intro m.
    match &m with | | p end; quod idem est.
  }
  lemma appended
    : \forall (b : \Bool) (c : \Bool) (m : Fast) (n : Fast),
        append.bit (b \or c) (m \or n) = append.bit b m \or append.bit c n.
  {
    intros b c m n.
    match &m with | | p end; match &n with | | q end; match &b with | | end;
      match &c with | | end; quod idem est.
  }
  let proof facto
    := every_operation (\or) true Fast.or (\fun (c : \Bool) . Identity.reflexivity _) &right
        &former &latter &appended.
  ipso facto.
Qed.

(* Nat0.Fast.Law.conversion.xor *)
Theorem xor
  : \forall (m : Fast) (n : Fast),
      convert.into.nat0 (m \xor n) = (convert.into.nat0 m) \xor (convert.into.nat0 n).
Proof.
  lemma right : \forall (b : \Bool), (b \xor false) = (true \and b).
  {
    intro b.
    match &b with | | end; quod idem est.
  }
  lemma former : \forall (n : Fast), convert.into.nat0 (0 \xor n) = convert.into.nat0 n.
  {
    intro n.
    quod idem est.
  }
  lemma latter : \forall (m : Fast), convert.into.nat0 (m \xor 0) = convert.into.nat0 m.
  {
    intro m.
    match &m with | | p end; quod idem est.
  }
  lemma appended
    : \forall (b : \Bool) (c : \Bool) (m : Fast) (n : Fast),
        append.bit (b \xor c) (m \xor n) = append.bit b m \xor append.bit c n.
  {
    intros b c m n.
    match &m with | | p end; match &n with | | q end; match &b with | | end;
      match &c with | | end; quod idem est.
  }
  let proof facto
    := every_operation (\xor) true Fast.xor (\fun (c : \Bool) . Identity.reflexivity _) &right
        &former &latter &appended.
  ipso facto.
Qed.

(* Nat0.Fast.Law.conversion.bit *)
Theorem bit
  : \forall (n : Fast) (i : Fast),
      test.bit n i = Nat0.test.bit (convert.into.nat0 n) (convert.into.nat0 i).
Proof.
  lemma parity
    : \forall (s : Fast),
        match s with
        | 0                   => false
        | + Nat.Fast.Unity    => true
        | + (_ :: 0)%nat_fast => false
        | + (_ :: 1)%nat_fast => true
        end
        = Nat0.test.bit (convert.into.nat0 s) Nat0.Zero.
  {
    intro s.
    match s with | | p end.
    -
      simpl.
      ipso (Nat0.Law.bit.absence Nat0.Zero).
    -
      match p with | | q | q end.
      +
        lemma appended
          : convert.into.nat0 (+ Nat.Fast.Unity) = Nat0.append.bit true (convert.into.nat0 0).
        {
          ipso (conversion.appending true 0).
        }
        leibniz &appended in |- *.
        ipso (Nat0.Law.bit.parity true (convert.into.nat0 0)).
      +
        lemma appended
          : convert.into.nat0 (+ (&q :: 0)%nat_fast)
            = Nat0.append.bit false (convert.into.nat0 (+ &q)).
        {
          ipso (conversion.appending false (+ &q)).
        }
        leibniz &appended in |- *.
        ipso (Nat0.Law.bit.parity false (convert.into.nat0 (+ &q))).
      +
        lemma appended
          : convert.into.nat0 (+ (&q :: 1)%nat_fast)
            = Nat0.append.bit true (convert.into.nat0 (+ &q)).
        {
          ipso (conversion.appending true (+ &q)).
        }
        leibniz &appended in |- *.
        ipso (Nat0.Law.bit.parity true (convert.into.nat0 (+ &q))).
  }
  intros n i.
  unfold test.bit in |- *.
  leibniz
    -> (&parity (shift.right &n &i)),
    -> (conversion.right.shifting &n &i)
    in |- *.
  quod idem est.
Qed.

(* The conversion and the laws with which [mutatis mutandis] moves a statement
 * about [Nat0.Fast] into [Nat0], set inside [conversion], after the laws they
 * name, so that every later proof can use the tactic, [primality] too. The laws of
 * [append.bit] and [halve] state their right side by what the [Nat0] operation
 * computes, so they are read at the statement that names the operation.
 *)
#[local]
Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Nat0.Fast.convert.into.nat0), constr:(@Nat0.Fast.Law1.conversion.injectivity))
    :: known ().

#[local]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Nat0.Fast.Law1.conversion.incrementation)
    :: constr:(@Nat0.Fast.Law1.conversion.decrementation)
    :: constr:(@Nat0.Fast.Law1.conversion.decrementation.saturating)
    :: constr:(@Nat0.Fast.Law1.conversion.successor)
    :: constr:(@Nat0.Fast.Law1.conversion.addition)
    :: constr:(@Nat0.Fast.Law1.conversion.multiplication)
    :: constr:(@Nat0.Fast.Law1.conversion.exponentiation)
    :: constr:(@Nat0.Fast.Law1.conversion.comparison.equality)
    :: constr:(@Nat0.Fast.Law1.conversion.comparison.strict)
    :: constr:(@Nat0.Fast.Law1.conversion.subtraction)
    :: constr:(@Nat0.Fast.Law1.conversion.subtraction.saturating)
    :: constr:(@Nat0.Fast.Law1.conversion.division)
    :: constr:(@Nat0.Fast.Law1.conversion.modulo)
    :: constr:(@Nat0.Fast.Law1.conversion.gcd)
    :: constr:(@Nat0.Fast.Law1.conversion.coprime)
    :: constr:(@Nat0.Fast.Law1.conversion.and)
    :: constr:(@Nat0.Fast.Law1.conversion.or)
    :: constr:(@Nat0.Fast.Law1.conversion.xor)
    :: constr:(@Nat0.Fast.Law1.conversion.bit)
    :: constr:((@Nat0.Fast.Law1.conversion.appending
                : \forall (bit : \Bool) (n : Fast),
                    Nat0.Fast.convert.into.nat0 (Nat0.Fast.append.bit bit n)
                    = Nat0.append.bit bit (Nat0.Fast.convert.into.nat0 n)))
    :: constr:((@Nat0.Fast.Law1.conversion.halving
                : \forall (n : Fast),
                    Nat0.Fast.convert.into.nat0 (Nat0.Fast.halve n)
                    = Nat0.halve (Nat0.Fast.convert.into.nat0 n)))
    :: constr:(@Nat0.Fast.Law1.conversion.left.shifting)
    :: constr:(@Nat0.Fast.Law1.conversion.right.shifting)
    :: constr:(@Nat0.Fast.Law1.conversion.order)
    :: constr:(@Nat0.Fast.Law1.conversion.reflexive.order)
    :: constr:(@Nat0.Fast.Law1.conversion.divisibility)
    :: known ().

(* [test.prime] tries the divisors [d] from 2 with [d \mul d <= n], [Nat0.test.prime] every one
 * from 2 to [n \sub 1]; both are [true] exactly when [n] is prime.
 *)
(* Nat0.Fast.Law.conversion.primality *)
Theorem primality
  : \forall (n : Fast), test.prime n = Nat0.test.prime (Fast.convert.into.nat0 n).
Proof.
  intro n.
  lemma squaring
    : \forall (a : \Nat0) (b : \Nat0), (a <= b)%n0 -> (a \mul a <= b \mul b)%n0.
  {
    intros a b h.
    let proof first := Nat0.Law.multiplication.left.order.monotonicity &a &a &b &h.
    let proof second := Nat0.Law.multiplication.left.order.monotonicity &b &a &b &h.
    leibniz (Nat0.Law.multiplication.commutativity &b &a) in &second.
    euclid (&a \mul &a)
      <= (&a \mul &b)   per &first
      <= (&b \mul &b)   per &second.
  }
  lemma magnitude
    : \forall (p : \Nat.Fast),
        convert.into.nat0 (+ p) = Nat0.Positive (Nat.Fast.convert.into.nat p).
  {
    intro p.
    quod idem est.
  }
  lemma exhaustion
    : \forall (a : \Nat0) (b : \Nat0),
        (convert.into.nat0 &n < a \mul a)%n0 ->
        (false = true
          \Biconditional \forsome (d : \Nat0),
                (a <= d)%n0 \Conjunction (d < b)%n0
                  \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
                \Conjunction Nat0.Divides d (convert.into.nat0 &n)).
  {
    intros a b h.
    divide et impera.
    -
      quod est absurdum.
    -
      intro r.
      match &r with | d hd end.
      match &hd with | low rest end.
      match &rest with | _ rest' end.
      match &rest' with | small _ end.
      euclid convert.into.nat0 &n
        <  (&a \mul &a)           per &h
        <= (&d \mul &d)           per &squaring &a &d &low
        <= convert.into.nat0 &n   per &small
        |- loop.
      ex (Nat0.Law.order.strict.irreflexivity (convert.into.nat0 &n) &loop) quodlibet.
  }
  lemma guard
    : \forall (q : \Nat.Fast) (y : \Bool),
        ((convert.into.nat0 &n < convert.into.nat0 (+ q) \mul convert.into.nat0 (+ q))%n0
          \Conjunction (match less_than &n ((+ q) \mul (+ q)) with
                        | true  => false
                        | false => y
                        end) = false)
        \Disjunction ((convert.into.nat0 (+ q) \mul convert.into.nat0 (+ q)
          <= convert.into.nat0 &n)%n0
                        \Conjunction (match less_than &n ((+ q) \mul (+ q)) with
                                      | true  => false
                                      | false => y
                                      end) = y).
  {
    intros q y.
    match (less_than &n ((+ &q) \mul (+ &q))) with | true | false end |- c;
      mutatis mutandis (Fast -> \Nat0) in &c;
      leibniz (symm (&magnitude &q)) in &c.
    - let proof below := modus aequans (Ordered.reflection _ _), &c.
      ipso ((&below \conj (refl false)) \disj _).
    - let proof above := modus aequans (Ordered.Law.order.strict.refutation _ _), &c.
      ipso (_ \disj (&above \conj (refl &y))).
  }
  lemma raising
    : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0),
        (b <= c)%n0 ->
        (\forsome (d : \Nat0),
          (a <= d)%n0 \Conjunction (d < b)%n0 \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
          \Conjunction Nat0.Divides d (convert.into.nat0 &n)) ->
        \forsome (d : \Nat0),
          (a <= d)%n0 \Conjunction (d < c)%n0 \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
          \Conjunction Nat0.Divides d (convert.into.nat0 &n).
  {
    intros a b c bc r.
    match &r with | d hd end.
    match &hd with | low rest end.
    match &rest with | high rest' end.
    exists &d.
    let proof facto
      := &low \conj ((Closure.Reflexive.Law.right.absorption &high &bc) \conj &rest').
    ipso facto.
  }
  lemma lowering
    : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0),
        (a <= b)%n0 ->
        (\forsome (d : \Nat0),
          (b <= d)%n0 \Conjunction (d < c)%n0 \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
          \Conjunction Nat0.Divides d (convert.into.nat0 &n)) ->
        \forsome (d : \Nat0),
          (a <= d)%n0 \Conjunction (d < c)%n0 \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
          \Conjunction Nat0.Divides d (convert.into.nat0 &n).
  {
    intros a b c ab r.
    match &r with | d hd end.
    match &hd with | low rest end.
    exists &d.
    ipso ((Closure.Reflexive.Law.transitivity &a &b &d &ab &low) \conj &rest).
  }
  lemma splitting
    : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0),
        (\forsome (d : \Nat0),
          (a <= d)%n0 \Conjunction (d < c)%n0 \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
          \Conjunction Nat0.Divides d (convert.into.nat0 &n)) ->
        (\forsome (d : \Nat0),
          (a <= d)%n0 \Conjunction (d < b)%n0 \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
          \Conjunction Nat0.Divides d (convert.into.nat0 &n))
        \Disjunction (\forsome (d : \Nat0),
                        (b <= d)%n0 \Conjunction (d < c)%n0
                          \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
                        \Conjunction Nat0.Divides d (convert.into.nat0 &n)).
  {
    intros a b c r.
    match &r with | d hd end.
    match &hd with | low rest end.
    match &rest with | high rest' end.
    match (Ordered.trichotomy &d &b) with | below | rest'' end.
    -
      ipso ((Exists.introduction &d (&low \conj (&below \conj &rest'))) \disj _).
    -
      match &rest'' with | same | above end.
      +
        ipso (_ \disj
          (Exists.introduction &d (((symm &same) \disj _) \conj (&high \conj &rest')))).
      +
        ipso (_ \disj
          (Exists.introduction &d ((_ \disj &above) \conj (&high \conj &rest')))).
  }
  lemma extension : \forall (a : \Nat0) (b : \Nat0), (a <= a \add b)%n0.
  {
    intros a b.
    let proof facto := Nat0.Law.addition.right.order.extensivity &b &a.
    leibniz (Nat0.Law.addition.commutativity &b &a) in facto.
    ipso facto.
  }
  lemma sum
    : \forall (a : \Nat.Fast) (b : \Nat.Fast),
        convert.into.nat0 (+ (a \add b))
        = (convert.into.nat0 (+ a) \add convert.into.nat0 (+ b))%n0.
  {
    intros a b.
    mutatis mutandis (Fast -> \Nat0), (\Nat.Fast -> \Nat) in |- *.
    quod idem est.
  }
  lemma doubling
    : \forall (a : \Nat.Fast),
        convert.into.nat0 (+ (a :: 0)%nat_fast)
        = (convert.into.nat0 (+ a) \add convert.into.nat0 (+ a))%n0.
  {
    intro a.
    quod idem est.
  }
  lemma oddness
    : \forall (a : \Nat.Fast),
        convert.into.nat0 (+ (a :: 1)%nat_fast)
        = ((convert.into.nat0 (+ a) \add convert.into.nat0 (+ a))
          \add convert.into.nat0 (+ Nat.Fast.Unity))%n0.
  {
    intro a.
    ipso (congru Nat0.Positive,
      (Nat.Law.addition.commutativity
      (Nat.Fast.convert.into.nat &a \add Nat.Fast.convert.into.nat &a) Nat.One)).
  }
  lemma single
    : \forall (q : \Nat.Fast),
        trial &n (+ q) Nat.Fast.Unity = true
        \Biconditional \forsome (d : \Nat0),
              (convert.into.nat0 (+ q) <= d)%n0
              \Conjunction (d
                            < convert.into.nat0 (+ q) \add convert.into.nat0 (+ Nat.Fast.Unity))%n0
              \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
              \Conjunction Nat0.Divides d (convert.into.nat0 &n).
  {
    intro q.
    lemma unfolding
      : trial &n (+ &q) Nat.Fast.Unity
        = match less_than &n ((+ &q) \mul (+ &q)) with
          | true  => false
          | false =>
              match &n \modulo &q with
              | 0   => true
              | + _ => false
              end
          end.
    {
      quod idem est.
    }
    leibniz &unfolding in |- *.
    match (&guard &q (match &n \modulo &q with | 0 => true | + _ => false end)) with
    | failed | passed
    end.
    -
      match &failed with | below e end.
      leibniz &e in |- *.
      ipso (&exhaustion _ _ &below).
    -
      match &passed with | reached e end.
      leibniz &e in |- *.
      match (&n \modulo &q) with | | r end |- m.
      +
        divide et impera.
        *
          intro t.
          exists (convert.into.nat0 (+ &q)).
          lemma step
            : (convert.into.nat0 (+ &q)
              < convert.into.nat0 (+ &q) \add convert.into.nat0 (+ Nat.Fast.Unity))%n0.
          {
            unfold Nat0.LessThan in |- *.
            exists Nat.One.
            leibniz (&magnitude Nat.Fast.Unity) in |- *.
            quod idem est.
          }
          mutatis mutandis (Fast -> \Nat0) in &m.
          modus aequans (Nat0.Law.divisibility.remainder _ _), &m |- dv.
          leibniz (symm (&magnitude &q)) in &dv.
          ipso (((refl (convert.into.nat0 (+ &q))) \disj _) \conj
            (&step \conj (&reached \conj &dv))).
        *
          intro h.
          quod idem est.
      +
        divide et impera.
        *
          quod est absurdum.
        *
          intro h.
          match &h with | d hd end.
          match &hd with | low rest end.
          match &rest with | high rest' end.
          match &rest' with | _ dv end.
          leibniz (&magnitude Nat.Fast.Unity) in &high.
          modus aequans (Nat0.Law.order.discreteness _ _), &high |- up.
          let proof same
            := Closure.Reflexive.Law.antisymmetry &d (convert.into.nat0 (+ &q)) &up &low.
          leibniz
            -> &same,
            -> (&magnitude &q)
            in &dv.
          modus aequans (Nat0.Law.divisibility.remainder _ _), &dv |- z.
          mutatis mutandis (Fast -> \Nat0) in &m.
          leibniz &z in &m.
          ex &m quodlibet.
  }
  lemma specification
    : \forall (w : \Nat.Fast) (q : \Nat.Fast),
        trial &n (+ q) w = true
        \Biconditional \forsome (d : \Nat0),
              (convert.into.nat0 (+ q) <= d)%n0
              \Conjunction (d < convert.into.nat0 (+ q) \add convert.into.nat0 (+ w))%n0
              \Conjunction (d \mul d <= convert.into.nat0 &n)%n0
              \Conjunction Nat0.Divides d (convert.into.nat0 &n).
  {
    intro w.
    match &w with | | w' by IH | w' by IH end per Nat.Fast.induction.
    -
      ipso &single.
    -
      intro q.
      lemma unfolding
        : trial &n (+ &q) (&w' :: 0)%nat_fast
          = match less_than &n ((+ &q) \mul (+ &q)) with
            | true  => false
            | false => (trial &n (+ &q) &w') \or (trial &n (+ (&q \add &w')) &w')
            end.
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&doubling &w')
        in |- *.
      let proof first := &IH &q.
      let proof second := &IH (&q \add &w').
      leibniz
        -> (&sum &q &w'),
        -> (Nat0.Law.addition.associativity
          (convert.into.nat0 (+ &q)) (convert.into.nat0 (+ &w')) (convert.into.nat0 (+ &w')))
        in &second.
      match (&guard &q ((trial &n (+ &q) &w') \or (trial &n (+ (&q \add &w')) &w')))
      with
      | failed | passed
      end.
      +
        match &failed with | below e end.
        leibniz &e in |- *.
        ipso (&exhaustion _ _ &below).
      +
        match &passed with | _ e end.
        leibniz &e in |- *.
        lemma middle
          : (convert.into.nat0 (+ &q) \add convert.into.nat0 (+ &w')
            <= convert.into.nat0 (+ &q)
              \add (convert.into.nat0 (+ &w') \add convert.into.nat0 (+ &w')))%n0.
        {
          ipso (Nat0.Law.addition.order.monotonicity _ _ _ (&extension _ _)).
        }
        match (trial &n (+ &q) &w') with | | end |- a.
        *
          divide et impera.
          --
            intro t.
            ipso (&raising _ _ _ &middle (modus aequans &first, (refl true))).
          --
            intro h.
            quod idem est.
        *
          unfold (\or) in |- *.
          divide et impera.
          --
            intro t.
            ipso (&lowering _ _ _ (&extension _ _) (modus aequans &second, &t)).
          --
            intro h.
            match (&splitting _ (convert.into.nat0 (+ &q) \add convert.into.nat0 (+ &w'))%n0 _ &h)
            with
            | low | high
            end.
            ++
              let proof t := modus aequans &first, &low.
              ex &t quodlibet.
            ++
              ipso (modus aequans &second, &high).
    -
      intro q.
      lemma unfolding
        : trial &n (+ &q) (&w' :: 1)%nat_fast
          = match less_than &n ((+ &q) \mul (+ &q)) with
            | true  => false
            | false =>
                (trial &n (+ &q) &w') \or
                  ((trial &n (+ (&q \add &w')) &w') \or
                    (trial &n (+ (&q \add (&w' :: 0))%nat_fast) Nat.Fast.Unity))
            end.
      {
        quod idem est.
      }
      leibniz
        -> &unfolding,
        -> (&oddness &w')
        in |- *.
      let proof first := &IH &q.
      let proof second := &IH (&q \add &w').
      leibniz
        -> (&sum &q &w'),
        -> (Nat0.Law.addition.associativity
          (convert.into.nat0 (+ &q)) (convert.into.nat0 (+ &w')) (convert.into.nat0 (+ &w')))
        in &second.
      let proof third := &single (&q \add (&w' :: 0))%nat_fast.
      leibniz
        -> (&sum &q (&w' :: 0)%nat_fast),
        -> (&doubling &w'),
        -> (Nat0.Law.addition.associativity
          (convert.into.nat0 (+ &q))
          (convert.into.nat0 (+ &w') \add convert.into.nat0 (+ &w'))%n0
          (convert.into.nat0 (+ Nat.Fast.Unity)))
        in &third.
      match (&guard &q
              ((trial &n (+ &q) &w') \or
                ((trial &n (+ (&q \add &w')) &w') \or
                  (trial &n (+ (&q \add (&w' :: 0))%nat_fast) Nat.Fast.Unity))))
      with
      | failed | passed
      end.
      +
        match &failed with | below e end.
        leibniz &e in |- *.
        ipso (&exhaustion _ _ &below).
      +
        match &passed with | _ e end.
        leibniz &e in |- *.
        lemma middle
          : (convert.into.nat0 (+ &q) \add convert.into.nat0 (+ &w')
            <= convert.into.nat0 (+ &q)
              \add ((convert.into.nat0 (+ &w') \add convert.into.nat0 (+ &w'))
                \add convert.into.nat0 (+ Nat.Fast.Unity)))%n0.
        {
          ipso (Nat0.Law.addition.order.monotonicity _ _ _
                  (Closure.Reflexive.Law.transitivity _ _ _ (&extension _ _) (&extension _ _))).
        }
        lemma last
          : (convert.into.nat0 (+ &q)
            \add (convert.into.nat0 (+ &w') \add convert.into.nat0 (+ &w'))
            <= convert.into.nat0 (+ &q)
              \add ((convert.into.nat0 (+ &w') \add convert.into.nat0 (+ &w'))
                \add convert.into.nat0 (+ Nat.Fast.Unity)))%n0.
        {
          ipso (Nat0.Law.addition.order.monotonicity _ _ _ (&extension _ _)).
        }
        match (trial &n (+ &q) &w') with | | end |- a.
        *
          divide et impera.
          --
            intro t.
            ipso (&raising _ _ _ &middle (modus aequans &first, (refl true))).
          --
            intro h.
            quod idem est.
        *
          unfold (\or) in |- *.
          match (trial &n (+ (&q \add &w')) &w') with | | end |- b.
          --
            divide et impera.
            ++
              intro t.
              let proof facto := &lowering _ _ _ (&extension _ _)
                (&raising _ _ _ &last (modus aequans &second, (refl true))).
              ipso facto.
            ++
              intro h.
              quod idem est.
          --
            divide et impera.
            ++
              intro t.
              let proof facto := &lowering _ _ _ (&extension _ _) (modus aequans &third, &t).
              ipso facto.
            ++
              intro h.
              match (&splitting _ (convert.into.nat0 (+ &q) \add convert.into.nat0 (+ &w'))%n0 _ &h)
              with
              | low | high
              end.
              **
                let proof t := modus aequans &first, &low.
                ex &t quodlibet.
              **
                match (&splitting _
                        (convert.into.nat0 (+ &q)
                          \add (convert.into.nat0 (+ &w') \add convert.into.nat0 (+ &w')))%n0
                        _ &high)
                with
                | low' | high'
                end.
                ---
                  let proof t := modus aequans &second, &low'.
                  ex &t quodlibet.
                ---
                  ipso (modus aequans &third, &high').
  }
  lemma positivity : \forall (a : \Nat.Fast), (Nat0.Zero < convert.into.nat0 (+ a))%n0.
  {
    intro a.
    unfold Nat0.LessThan in |- *.
    exists (Nat.Fast.convert.into.nat &a).
    quod idem est.
  }
  lemma one : \increment (Nat0.Zero \add Nat0.Zero) = Nat0.Positive Nat.One.
  {
    quod idem est.
  }
  match &n with | | p end; try? [quod idem est].
  lemma decision
    : (Nat0.Positive Nat.One < convert.into.nat0 (+ &p))%n0 ->
      \not (trial (+ &p) (+ 10%nat_fast) &p)
      = Nat0.test.prime (convert.into.nat0 (+ &p)).
  {
    intro above.
    lemma two : convert.into.nat0 (+ 10%nat_fast) = Nat0.Positive two.
    {
      quod idem est.
    }
    let proof s := &specification &p 10%nat_fast.
    leibniz &two in &s.
    match (trial (+ &p) (+ 10%nat_fast) &p) with | | end |- t.
    +
      modus aequans &s, (refl true) |- r.
      match &r with | d hd end.
      match &hd with | low rest end.
      match &rest with | _ rest' end.
      match &rest' with | small dv end.
      lemma step : (Nat0.Positive Nat.One < Nat0.Positive two)%n0.
      {
        unfold Nat0.LessThan in |- *.
        exists Nat.One.
        quod idem est.
      }
      let proof big := Closure.Reflexive.Law.right.absorption &step &low.
      lemma below : (&d < convert.into.nat0 (+ &p))%n0.
      {
        match &d with | | k end.
        -
          ex (Nat0.Law.order.strict.irreflexivity Nat0.Zero
                (Closure.Reflexive.Law.left.absorption (Nat0.Law.order.bottom _) &big))
            quodlibet.
        -
          let proof grow := Nat0.Law.multiplication.left.order.strict.monotonicity &k _ _ &big.
          leibniz (Nat0.Law.multiplication.right.identity (Nat0.Positive &k)) in &grow.
          ipso (Closure.Reflexive.Law.right.absorption &grow &small).
      }
      match (Nat0.test.prime (convert.into.nat0 (+ &p))) with | | end |- e; try? [quod idem est].
      modus aequans (Nat0.Law.primality.reflection _), &e |- prime.
      unfold Nat0.Prime in &prime.
      match &prime with | _ only end.
      match (&only &d &dv) with | same | whole end.
      *
        leibniz &same in &big.
        ex (Nat0.Law.order.strict.irreflexivity _ &big) quodlibet.
      *
        leibniz &whole in &below.
        ex (Nat0.Law.order.strict.irreflexivity _ &below) quodlibet.
    +
      lemma prime : Nat0.Prime (convert.into.nat0 (+ &p)).
      {
        match (Nat0.Law.primality.dichotomy _ &above) with | prime | composite end.
        -
          ipso &prime.
        -
          match (Nat0.Law.compositeness.divisor.boundedness _ &composite) with | d hd end.
          match &hd with | big rest end.
          match &rest with | small dv end.
          lemma low : (Nat0.Positive two <= &d)%n0.
          {
            let proof facto := Nat0.Law.order.succession _ _ &big.
            lemma next
              : (Nat0.Positive Nat.One \add Nat0.Positive Nat.One)
                = Nat0.Positive two.
            {
              quod idem est.
            }
            leibniz &next in facto.
            ipso facto.
          }
          lemma within : (&d <= convert.into.nat0 (+ &p))%n0.
          {
            let proof scaled
              := Nat0.Law.multiplication.left.order.monotonicity &d _ _ (_ \disj &big).
            leibniz (Nat0.Law.multiplication.right.identity &d) in &scaled.
            ipso (Closure.Reflexive.Law.transitivity _ _ _ &scaled &small).
          }
          lemma ahead
            : (convert.into.nat0 (+ &p)
              < Nat0.Positive two \add convert.into.nat0 (+ &p))%n0.
          {
            unfold Nat0.LessThan in |- *.
            exists two.
            ipso (Nat0.Law.addition.commutativity _ _).
          }
          let proof hit
            := modus aequans &s,
              (Exists.introduction &d
                (&low \conj
                  ((Closure.Reflexive.Law.left.absorption &within &ahead) \conj
                    (&small \conj &dv)))).
          ex &hit quodlibet.
      }
      modus aequans (Nat0.Law.primality.reflection _), &prime |- e.
      lemma truth : \not false = true.
      {
        quod idem est.
      }
      leibniz &truth in |- *.
      ipso &e.
  }
  match &p with | | p' | p' end.
  -
    quod idem est.
  -
    lemma unfolding
      : test.prime (+ (&p' :: 0)%nat_fast)
        = \not (trial (+ (&p' :: 0)%nat_fast) (+ 10%nat_fast) (&p' :: 0)%nat_fast).
    {
      quod idem est.
    }
    lemma above : (Nat0.Positive Nat.One < convert.into.nat0 (+ (&p' :: 0)%nat_fast))%n0.
    {
      leibniz (&doubling &p') in |- *.
      let proof facto := Nat0.Law.order.doubling _ _ (&positivity &p').
      leibniz &one in facto.
      ipso facto.
    }
    leibniz &unfolding in |- *.
    ipso (&decision &above).
  -
    lemma unfolding
      : test.prime (+ (&p' :: 1)%nat_fast)
        = \not (trial (+ (&p' :: 1)%nat_fast) (+ 10%nat_fast) (&p' :: 1)%nat_fast).
    {
      quod idem est.
    }
    lemma above : (Nat0.Positive Nat.One < convert.into.nat0 (+ (&p' :: 1)%nat_fast))%n0.
    {
      leibniz (&oddness &p') in |- *.
      let proof doubled := Nat0.Law.order.doubling _ _ (&positivity &p').
      leibniz &one in &doubled.
      ipso (Closure.Reflexive.Law.right.absorption &doubled (&extension _ _)).
    }
    leibniz &unfolding in |- *.
    ipso (&decision &above).
Qed.

Module primality. (* Nat0.Fast.Law.conversion.primality *)

(* The test on binary numbers decides the primality of a unary number, which
 * is converted first.
 *)
(* Nat0.Fast.Law.conversion.primality.reflection *)
Theorem reflection
  : \forall (n : \Nat0), test.prime (convert.from.nat0 n) = true \Biconditional Nat0.Prime n.
Proof.
  intros n.
  lemma agreement : test.prime (convert.from.nat0 &n) = Nat0.test.prime &n.
  {
    leibniz (conversion.primality (convert.from.nat0 &n)) in |- *.
    leibniz (conversion.retraction &n) in |- *.
    quod idem est.
  }
  leibniz &agreement in |- *.
  ipso (Nat0.Law.primality.reflection &n).
Qed.

End primality. (* Nat0.Fast.Law.conversion.primality *)

End conversion. (* Nat0.Fast.Law.conversion *)

Module addition. (* Nat0.Fast.Law.addition *)

(* Nat0.Fast.Law.addition.associativity *)
Theorem associativity
  : \forall (l : Fast) (m : Fast) (n : Fast),
      (l \add m) \add n = l \add (m \add n).
Proof.
  intros l m n.
  lemma f : convert.into.nat0 ((&l \add &m) \add &n) = convert.into.nat0 (&l \add (&m \add &n)).
  {
    leibniz
      -> (conversion.addition (&l \add &m) &n),
      -> (conversion.addition &l &m),
      -> (conversion.addition &l (&m \add &n)),
      -> (conversion.addition &m &n)
      in |- *.
    let proof facto := Nat0.Law.addition.associativity
      (convert.into.nat0 &l) (convert.into.nat0 &m) (convert.into.nat0 &n).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat0.Fast.Law.addition.commutativity *)
Theorem commutativity
  : \forall (m : Fast) (n : Fast), m \add n = n \add m.
Proof.
  intros m n.
  lemma f : convert.into.nat0 (&m \add &n) = convert.into.nat0 (&n \add &m).
  {
    leibniz
      -> (conversion.addition &m &n),
      -> (conversion.addition &n &m)
      in |- *.
    let proof facto
      := Nat0.Law.addition.commutativity (convert.into.nat0 &m) (convert.into.nat0 &n).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat0.Fast.Law.addition.identity *)
Theorem identity
  : \forall (n : Fast), (0 \add n = n) \Conjunction (n \add 0 = n).
Proof.
  intro n.
  divide et impera; try? [quod idem est].
  match n with | | p end; quod idem est.
Qed.

(* Nat0.Fast.Law.addition.cancellativity *)
Theorem cancellativity
  : \forall (m : Fast) (n : Fast) (k : Fast),
    (m \add n = m \add k -> n = k) \Conjunction (m \add n = k \add n -> m = k).
Proof.
  intros m n k.
  let proof c := Nat0.Law.addition.cancellativity
                  (convert.into.nat0 &m) (convert.into.nat0 &n) (convert.into.nat0 &k).
  match &c with | l r end.
  divide et impera.
  -
    intro e.
    let proof f := congru convert.into.nat0, &e.
    leibniz
      -> (conversion.addition &m &n),
      -> (conversion.addition &m &k)
      in &f.
    ipso (conversion.injectivity (&l &f)).
  -
    intro e.
    let proof f := congru convert.into.nat0, &e.
    leibniz
      -> (conversion.addition &m &n),
      -> (conversion.addition &k &n)
      in &f.
    ipso (conversion.injectivity (&r &f)).
Qed.

(* Nat0.Fast.Law.addition.conicality *)
Theorem conicality
  : \forall (m : Fast) (n : Fast), m \add n = 0 -> m = 0 \Conjunction n = 0.
Proof.
  intros m n e.
  match m with | | p end; match n with | | q end; try? [quod est absurdum].
  divide et impera; quod idem est.
Qed.

End addition. (* Nat0.Fast.Law.addition *)

Module multiplication. (* Nat0.Fast.Law.multiplication *)

(* Nat0.Fast.Law.multiplication.associativity *)
Theorem associativity
  : \forall (l : Fast) (m : Fast) (n : Fast),
      (l \mul m) \mul n = l \mul (m \mul n).
Proof.
  intros l m n.
  lemma f : convert.into.nat0 ((&l \mul &m) \mul &n) = convert.into.nat0 (&l \mul (&m \mul &n)).
  {
    leibniz
      -> (conversion.multiplication (&l \mul &m) &n),
      -> (conversion.multiplication &l &m),
      -> (conversion.multiplication &l (&m \mul &n)),
      -> (conversion.multiplication &m &n)
      in |- *.
    let proof facto := Nat0.Law.multiplication.associativity
      (convert.into.nat0 &l) (convert.into.nat0 &m) (convert.into.nat0 &n).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat0.Fast.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall (m : Fast) (n : Fast), m \mul n = n \mul m.
Proof.
  intros m n.
  lemma f : convert.into.nat0 (&m \mul &n) = convert.into.nat0 (&n \mul &m).
  {
    leibniz
      -> (conversion.multiplication &m &n),
      -> (conversion.multiplication &n &m)
      in |- *.
    let proof facto := Nat0.Law.multiplication.commutativity
      (convert.into.nat0 &m) (convert.into.nat0 &n).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat0.Fast.Law.multiplication.identity *)
Theorem identity
  : \forall (n : Fast),
    ((+ Nat.Fast.Unity) \mul n = n) \Conjunction (n \mul (+ Nat.Fast.Unity) = n).
Proof.
  intro n.
  divide et impera.
  -
    match n with | | p end; quod idem est.
  -
    match n with | | p end; try? [quod idem est].
    let proof i := Nat.Fast.Law.multiplication.identity &p.
    match &i with | l r end.
    ipso (congru Positive, &r).
Qed.

(* Nat0.Fast.Law.multiplication.annihilativity *)
Theorem annihilativity
  : \forall (n : Fast), (0 \mul n = 0) \Conjunction (n \mul 0 = 0).
Proof.
  intro n.
  divide et impera; try? [quod idem est].
  match n with | | p end; quod idem est.
Qed.

(* Nat0.Fast.Law.multiplication.integrality *)
Theorem integrality
  : \forall (m : Fast) (n : Fast), m \mul n = 0 -> m = 0 \Disjunction n = 0.
Proof.
  intros m n e.
  match m with | | p end.
  -
    ipso ((refl 0) \disj _).
  -
    match n with | | q end; try? [quod est absurdum].
    ipso (_ \disj (refl 0)).
Qed.

Module distributivity. (* Nat0.Fast.Law.multiplication.distributivity *)

Module over. (* Nat0.Fast.Law.multiplication.distributivity.over *)

(* Nat0.Fast.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : Fast) (y : Fast) (z : Fast),
      (x \mul (y \add z) = (x \mul y) \add (x \mul z))
        \Conjunction ((y \add z) \mul x = (y \mul x) \add (z \mul x)).
Proof.
  intros x y z.
  let proof d := Nat0.Law.multiplication.distributivity.over.addition
                  (convert.into.nat0 &x) (convert.into.nat0 &y) (convert.into.nat0 &z).
  match &d with | l r end.
  divide et impera.
  -
    lemma f : convert.into.nat0 (&x \mul (&y \add &z))
      = convert.into.nat0 ((&x \mul &y) \add (&x \mul &z)).
    {
      leibniz
        -> (conversion.multiplication &x (&y \add &z)),
        -> (conversion.addition &y &z),
        -> (conversion.addition (&x \mul &y) (&x \mul &z)),
        -> (conversion.multiplication &x &y),
        -> (conversion.multiplication &x &z)
        in |- *.
      ipso &l.
    }
    ipso (conversion.injectivity &f).
  -
    lemma f : convert.into.nat0 ((&y \add &z) \mul &x)
      = convert.into.nat0 ((&y \mul &x) \add (&z \mul &x)).
    {
      leibniz
        -> (conversion.multiplication (&y \add &z) &x),
        -> (conversion.addition &y &z),
        -> (conversion.addition (&y \mul &x) (&z \mul &x)),
        -> (conversion.multiplication &y &x),
        -> (conversion.multiplication &z &x)
        in |- *.
      ipso &r.
    }
    ipso (conversion.injectivity &f).
Qed.

End over. (* Nat0.Fast.Law.multiplication.distributivity.over *)

End distributivity. (* Nat0.Fast.Law.multiplication.distributivity *)

End multiplication. (* Nat0.Fast.Law.multiplication *)

Module division. (* Nat0.Fast.Law.division *)

Module remainder. (* Nat0.Fast.Law.division.remainder *)

(* A remainder is below the divisor, as [Nat0.Law.division.remainder.boundedness]
 * states it for [Nat0].
 *)
(* Nat0.Fast.Law.division.remainder.boundedness *)
Theorem boundedness : \forall (n : Fast) (d : \Nat.Fast), (n \modulo d) < + d.
Proof.
  intros n d.
  let proof r := Nat0.Law.division.remainder.boundedness
    (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d).
  leibniz (symm (conversion.modulo &n &d)) in &r.
  ipso (modus aequans (conversion.order (&n \modulo &d) (+ &d)), &r).
Qed.

End remainder. (* Nat0.Fast.Law.division.remainder *)

End division. (* Nat0.Fast.Law.division *)

Module order. (* Nat0.Fast.Law.order *)

Module strict. (* Nat0.Fast.Law.order.strict *)

(* Nat0.Fast.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {l : Fast} {m : Fast} {n : Fast},
      l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  let proof k := Nat0.Law.order.strict.transitivity
                  (modus aequans (conversion.order &l &m), &h1)
                  (modus aequans (conversion.order &m &n), &h2).
  ipso (modus aequans (conversion.order &l &n), &k).
Qed.

(* Nat0.Fast.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (n : Fast), \neg (n < n).
Proof.
  intro n.
  unfold (\neg _) in |- *.
  intro h.
  let proof falso
    := Nat0.Law.order.strict.irreflexivity (convert.into.nat0 &n)
        (modus aequans (conversion.order &n &n), &h).
  ex &falso quodlibet.
Qed.

(* Nat0.Fast.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (m : Fast) (n : Fast), (m < n) \Disjunction (m = n) \Disjunction (n < m).
Proof.
  intros m n.
  let proof t := Nat0.Law.order.strict.trichotomy (convert.into.nat0 &m) (convert.into.nat0 &n).
  match &t : Disjunction with | introduction_left less | introduction_right rest end.
  - disj (modus aequans (conversion.order &m &n), &less), _.
  - match &rest : Disjunction with | introduction_left equal | introduction_right greater end.
    + ipso (_ \disj ((conversion.injectivity &equal) \disj _)).
    + ipso (_ \disj (_ \disj (modus aequans (conversion.order &n &m), &greater))).
Qed.

(* Nat0.Fast.Law.order.strict.reflection *)
Theorem reflection
  : \forall (m : Fast) (n : Fast), less_than m n = true \Biconditional m < n.
Proof.
  intros m n.
  leibniz (conversion.comparison.strict &m &n) in |- *.
  let proof r := Ordered.reflection (convert.into.nat0 &m) (convert.into.nat0 &n).
  divide et impera.
  - intro c.
    ipso (modus aequans (conversion.order &m &n), (modus aequans &r, &c)).
  - intro h.
    ipso (modus aequans &r, (modus aequans (conversion.order &m &n), &h)).
Qed.

End strict. (* Nat0.Fast.Law.order.strict *)

End order. (* Nat0.Fast.Law.order *)

Module equality. (* Nat0.Fast.Law.equality *)

(* Nat0.Fast.Law.equality.reflection *)
Theorem reflection
  : \forall (m : Fast) (n : Fast), equal_to m n = true \Biconditional m = n.
Proof.
  intros m n.
  leibniz (conversion.comparison.equality &m &n) in |- *.
  let proof r := Setoid.Decidable.reflection (convert.into.nat0 &m) (convert.into.nat0 &n).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity (modus aequans &r, &e)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.nat0, &e)).
Qed.

End equality. (* Nat0.Fast.Law.equality *)

End Law1. (* Nat0.Fast.Law *)
Import Law1.

#[global]
Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Nat0.Fast.convert.into.nat0), constr:(@Nat0.Fast.Law1.conversion.injectivity))
    :: known ().

#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Nat0.Fast.Law1.conversion.incrementation)
    :: constr:(@Nat0.Fast.Law1.conversion.decrementation)
    :: constr:(@Nat0.Fast.Law1.conversion.decrementation.saturating)
    :: constr:(@Nat0.Fast.Law1.conversion.successor)
    :: constr:(@Nat0.Fast.Law1.conversion.addition)
    :: constr:(@Nat0.Fast.Law1.conversion.multiplication)
    :: constr:(@Nat0.Fast.Law1.conversion.exponentiation)
    :: constr:(@Nat0.Fast.Law1.conversion.comparison.equality)
    :: constr:(@Nat0.Fast.Law1.conversion.comparison.strict)
    :: constr:(@Nat0.Fast.Law1.conversion.subtraction)
    :: constr:(@Nat0.Fast.Law1.conversion.subtraction.saturating)
    :: constr:(@Nat0.Fast.Law1.conversion.division)
    :: constr:(@Nat0.Fast.Law1.conversion.modulo)
    :: constr:(@Nat0.Fast.Law1.conversion.gcd)
    :: constr:(@Nat0.Fast.Law1.conversion.coprime)
    :: constr:(@Nat0.Fast.Law1.conversion.and)
    :: constr:(@Nat0.Fast.Law1.conversion.or)
    :: constr:(@Nat0.Fast.Law1.conversion.xor)
    :: constr:(@Nat0.Fast.Law1.conversion.bit)
    :: constr:((@Nat0.Fast.Law1.conversion.appending
                : \forall (bit : \Bool) (n : Fast),
                    Nat0.Fast.convert.into.nat0 (Nat0.Fast.append.bit bit n)
                    = Nat0.append.bit bit (Nat0.Fast.convert.into.nat0 n)))
    :: constr:((@Nat0.Fast.Law1.conversion.halving
                : \forall (n : Fast),
                    Nat0.Fast.convert.into.nat0 (Nat0.Fast.halve n)
                    = Nat0.halve (Nat0.Fast.convert.into.nat0 n)))
    :: constr:(@Nat0.Fast.Law1.conversion.left.shifting)
    :: constr:(@Nat0.Fast.Law1.conversion.right.shifting)
    :: constr:(@Nat0.Fast.Law1.conversion.order)
    :: constr:(@Nat0.Fast.Law1.conversion.reflexive.order)
    :: constr:(@Nat0.Fast.Law1.conversion.divisibility)
    :: known ().

#[export]
Instance Nat0_Fast_comparable
  : Comparable Fast :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := equality.reflection |}.

#[export]
Instance Nat0_Fast_hash
  : Hash Fast :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Nat0_Fast_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := order.strict.reflection
   ; Ordered.irreflexivity := order.strict.irreflexivity
   ; Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.trichotomy    := order.strict.trichotomy |}.

(* The tests, [compare], [min] and [max] as the instances above write them, moved into
 * [Nat0] by [mutatis mutandis] along [convert.into.nat0], an order embedding.
 *)
#[global]
Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(Comparable.Law.equality.injection
              (CA := Nat0_Fast_comparable) (CB := Nat0.Nat0_comparable)
              convert.into.nat0 (@Nat0.Fast.Law1.conversion.injectivity))
    :: constr:(Ordered.Law.order.strict.embedding
                  (OA := Nat0_Fast_ordered) (OB := Nat0.Nat0_ordered)
                  convert.into.nat0 Nat0.Fast.Law1.conversion.order)
    :: constr:(Ordered.Law.minimum.embedding
                  (OA := Nat0_Fast_ordered) (OB := Nat0.Nat0_ordered)
                  convert.into.nat0 Nat0.Fast.Law1.conversion.order)
    :: constr:(Ordered.Law.maximum.embedding
                  (OA := Nat0_Fast_ordered) (OB := Nat0.Nat0_ordered)
                  convert.into.nat0 Nat0.Fast.Law1.conversion.order)
    :: constr:(Ordered.Law.comparison.embedding
                  (OA := Nat0_Fast_ordered) (OB := Nat0.Nat0_ordered)
                  convert.into.nat0 Nat0.Fast.Law1.conversion.order)
    :: known ().

Module Law2. (* Nat0.Fast.Law *)

Module radication. (* Nat0.Fast.Law.radication *)

Module square. (* Nat0.Fast.Law.radication.square *)

(* Three laws of [Nat0] stated for [Fast], which the proofs below share. *)
(* Nat0.Fast.Law.radication.square.order_bottom *)
#[local]
Lemma order_bottom : \forall (x : Fast), 0 <= x.
Proof.
  intro x.
  mutatis mutandis (Fast -> \Nat0) in |- *.
  ipso (Nat0.Law.order.bottom (convert.into.nat0 &x)).
Qed.

(* Nat0.Fast.Law.radication.square.order_succession *)
#[local]
Lemma order_succession
  : \forall (x : Fast) (y : Fast), x < y -> x \add (+ Nat.Fast.Unity) <= y.
Proof.
  intros x y h.
  mutatis mutandis (Fast -> \Nat0), (\Nat.Fast -> \Nat) in &h |- *.
  ipso (Nat0.Law.order.succession (convert.into.nat0 &x) (convert.into.nat0 &y) &h).
Qed.

(* Nat0.Fast.Law.radication.square.multiplication_left_order_monotonicity *)
#[local]
Lemma multiplication_left_order_monotonicity
  : \forall (k : Fast) (x : Fast) (y : Fast), x <= y -> k \mul x <= k \mul y.
Proof.
  intros k x y h.
  mutatis mutandis (Fast -> \Nat0) in &h |- *.
  let proof facto := Nat0.Law.multiplication.left.order.monotonicity
    (convert.into.nat0 &k) (convert.into.nat0 &x) (convert.into.nat0 &y) &h.
  ipso facto.
Qed.

(* From a root [q] of [n] with remainder [rho], [root.square.step] gives a
 * root of [4 \mul n \add b] with its remainder, for a digit [b] below 4. The
 * statement names [root.square.step], which has no counterpart in [Nat0], so
 * each law of [Nat0] it needs is stated for [Fast] in a lemma of its own.
 *)
(* Nat0.Fast.Law.radication.square.step *)
Lemma step
  : \forall (q : Fast) (rho : Fast) (n : Fast) (b : Fast) (q' : Fast) (rho' : Fast),
      q \mul q \add rho = n
      -> rho <= q \add q
      -> b <= (+ 11%nat_fast)
      -> root.square.step (q \product rho) b = (q' \product rho')
      -> q' \mul q' \add rho' = (+ 100%nat_fast) \mul n \add b \Conjunction rho' <= q' \add q'.
Proof.
  intros q rho n b q' rho' hn hr hb e.
  lemma multiplication_interchange
    : \forall (w : Fast) (x : Fast) (y : Fast) (z : Fast),
      (w \mul x) \mul (y \mul z) = (w \mul y) \mul (x \mul z).
  {
    intros w x y z.
    mutatis mutandis (Fast -> \Nat0) in |- *.
    let proof facto := Nat0.Law.multiplication.interchange
      (convert.into.nat0 &w) (convert.into.nat0 &x) (convert.into.nat0 &y)
      (convert.into.nat0 &z).
    ipso facto.
  }
  lemma addition_interchange
    : \forall (w : Fast) (x : Fast) (y : Fast) (z : Fast),
      (w \add x) \add (y \add z) = (w \add y) \add (x \add z).
  {
    intros w x y z.
    mutatis mutandis (Fast -> \Nat0) in |- *.
    let proof facto := Nat0.Law.addition.interchange
      (convert.into.nat0 &w) (convert.into.nat0 &x) (convert.into.nat0 &y)
      (convert.into.nat0 &z).
    ipso facto.
  }
  lemma addition_order_cancellation
    : \forall (k : Fast) (x : Fast) (y : Fast), k \add x <= k \add y -> x <= y.
  {
    intros k x y h.
    mutatis mutandis (Fast -> \Nat0) in &h |- *.
    let proof facto := Nat0.Law.addition.order.cancellation
      (convert.into.nat0 &k) (convert.into.nat0 &x) (convert.into.nat0 &y) &h.
    ipso facto.
  }
  lemma subtraction_saturating_specification
    : \forall (x : Fast) (y : Fast), y <= x -> y \add sub.saturating x y = x.
  {
    intros x y h.
    mutatis mutandis (Fast -> \Nat0) in &h |- *.
    ipso (Nat0.Law.subtraction.saturating.specification &h).
  }
  lemma addition_order_accumulation
    : \forall (w : Fast) (x : Fast) (y : Fast) (z : Fast), w <= y -> x <= z -> w \add x <= y \add z.
  {
    intros w x y z h k.
    mutatis mutandis (Fast -> \Nat0) in &h, &k |- *.
    let proof facto := Nat0.Law.addition.order.accumulation
      (convert.into.nat0 &w) (convert.into.nat0 &x) (convert.into.nat0 &y)
      (convert.into.nat0 &z) &h &k.
    ipso facto.
  }
  lemma unfolded
    : root.square.step (&q \product &rho) &b
      = match
          (((+ 100%nat_fast) \mul &rho \add &b)
            \precedes ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity)))
        with
        | true  => (((+ 10%nat_fast) \mul &q) \product ((+ 100%nat_fast) \mul &rho \add &b))
        | false =>
            (((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity)) \product
              (sub.saturating
                ((+ 100%nat_fast) \mul &rho \add &b)
                  ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity))))
        end.
  {
    quod idem est.
  }
  leibniz &unfolded in &e.
  lemma square : ((+ 10%nat_fast) \mul &q) \mul ((+ 10%nat_fast) \mul &q)
    = (+ 100%nat_fast) \mul (&q \mul &q).
  {
    leibniz (&multiplication_interchange (+ 10%nat_fast) &q (+ 10%nat_fast) &q) in |- *.
    quod idem est.
  }
  lemma total
    : (+ 100%nat_fast) \mul (&q \mul &q) \add ((+ 100%nat_fast) \mul &rho \add &b)
      = (+ 100%nat_fast) \mul &n \add &b.
  {
    match (multiplication.distributivity.over.addition (+ 100%nat_fast) (&q \mul &q) &rho)
      with | spread _ end.
    euclid (+ 100%nat_fast) \mul (&q \mul &q) \add ((+ 100%nat_fast) \mul &rho \add &b)
      = ((+ 100%nat_fast) \mul (&q \mul &q) \add (+ 100%nat_fast) \mul &rho) \add &b
          per addition.associativity ((+ 100%nat_fast) \mul (&q \mul &q))
            ((+ 100%nat_fast) \mul &rho) &b
      = (+ 100%nat_fast) \mul (&q \mul &q \add &rho) \add &b   per &spread
      = (+ 100%nat_fast) \mul &n \add &b                 per &hn.
  }
  lemma four : (+ 100%nat_fast) \mul &q = (+ 10%nat_fast) \mul &q \add (+ 10%nat_fast) \mul &q.
  {
    match (multiplication.distributivity.over.addition &q (+ 10%nat_fast) (+ 10%nat_fast))
      with | _ spread end.
    ipso &spread.
  }
  match
    (((+ 100%nat_fast) \mul &rho \add &b)
      \precedes ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity)))
    with | true | false end |- c.
  - let proof e
      : (((+ 10%nat_fast) \mul &q) \product ((+ 100%nat_fast) \mul &rho \add &b))
        = (&q' \product &rho')
      := &e.
    match (Product.Law.introduction.injectivity &e) with | qe re end.
    leibniz
      <- &qe,
      <- &re
      in |- *.
    divide et impera.
    + leibniz &square in |- *.
      ipso &total.
    + let proof law := Ordered.reflection
        ((+ 100%nat_fast) \mul &rho \add &b) ((+ 100%nat_fast) \mul &q \add (+ 1%nat_fast)).
      let proof below
        := modus aequans &law, &c.
      let proof up := radication.square.order_succession _ _ &below.
      leibniz
        -> (addition.commutativity ((+ 100%nat_fast) \mul &rho \add &b) (+ Nat.Fast.Unity)),
        -> (addition.commutativity ((+ 100%nat_fast) \mul &q) (+ Nat.Fast.Unity))
        in &up.
      let proof cut := &addition_order_cancellation _ _ _ &up.
      leibniz &four in &cut.
      ipso &cut.
  - let proof e
      : (((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity)) \product
          (sub.saturating
            ((+ 100%nat_fast) \mul &rho \add &b)
              ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity))))
        = (&q' \product &rho')
      := &e.
    match (Product.Law.introduction.injectivity &e) with | qe re end.
    leibniz
      <- &qe,
      <- &re
      in |- *.
    let proof law3 := Ordered.Law.order.strict.refutation
      ((+ 100%nat_fast) \mul &rho \add &b) ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity)).
    let proof fits
      := modus aequans &law3, &c.
    let proof rest := &subtraction_saturating_specification _ _ &fits.
    lemma squared
      : ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
        \mul ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
        = (+ 100%nat_fast) \mul (&q \mul &q)
          \add ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity)).
    {
      match
        (multiplication.distributivity.over.addition
          ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity)) ((+ 10%nat_fast) \mul &q)
            (+ Nat.Fast.Unity))
        with | _ outer end.
      match
        (multiplication.distributivity.over.addition
          ((+ 10%nat_fast) \mul &q) ((+ 10%nat_fast) \mul &q) (+ Nat.Fast.Unity))
        with | inner _ end.
      match (multiplication.identity ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))) with
      | one _
      end.
      match (multiplication.identity ((+ 10%nat_fast) \mul &q)) with | _ unit end.
      euclid ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
          \mul ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
        = (((+ 10%nat_fast) \mul &q) \mul ((+ 10%nat_fast) \mul &q) \add (+ 10%nat_fast) \mul &q)
            \add ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
            per &outer, &inner, &one, &unit
        = ((+ 10%nat_fast) \mul &q) \mul ((+ 10%nat_fast) \mul &q)
            \add ((+ 10%nat_fast) \mul &q \add ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity)))
            per addition.associativity
                  (((+ 10%nat_fast) \mul &q) \mul ((+ 10%nat_fast) \mul &q))
                    ((+ 10%nat_fast) \mul &q)
                  ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
        = ((+ 10%nat_fast) \mul &q) \mul ((+ 10%nat_fast) \mul &q)
            \add (((+ 10%nat_fast) \mul &q \add (+ 10%nat_fast) \mul &q) \add (+ Nat.Fast.Unity))
            per addition.associativity
                  ((+ 10%nat_fast) \mul &q) ((+ 10%nat_fast) \mul &q) (+ Nat.Fast.Unity)
        = (+ 100%nat_fast) \mul (&q \mul &q)
            \add (((+ 10%nat_fast) \mul &q \add (+ 10%nat_fast) \mul &q) \add (+ Nat.Fast.Unity))
            per &square
        = (+ 100%nat_fast) \mul (&q \mul &q) \add ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
            per &four.
    }
    divide et impera.
    + leibniz
        -> &squared,
        -> (addition.associativity
          ((+ 100%nat_fast) \mul (&q \mul &q)) ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
          (sub.saturating
            ((+ 100%nat_fast) \mul &rho \add &b)
              ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity)))),
        -> &rest
        in |- *.
      ipso &total.
    + lemma bound
        : (+ 100%nat_fast) \mul &rho \add &b
          <= ((+ 100%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
            \add (((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))
              \add ((+ 10%nat_fast) \mul &q \add (+ Nat.Fast.Unity))).
      {
        match (multiplication.distributivity.over.addition (+ 100%nat_fast) &q &q)
          with | spread _ end.
        leibniz (&addition_interchange
            ((+ 10%nat_fast) \mul &q) (+ Nat.Fast.Unity) ((+ 10%nat_fast) \mul &q)
              (+ Nat.Fast.Unity)) in |- *.
        leibniz (symm &four) in |- *.
        leibniz (&addition_interchange
            ((+ 100%nat_fast) \mul &q) (+ Nat.Fast.Unity)
            ((+ 100%nat_fast) \mul &q) ((+ Nat.Fast.Unity) \add (+ Nat.Fast.Unity))) in |- *.
        leibniz (symm &spread) in |- *.
        let proof wide
          := radication.square.multiplication_left_order_monotonicity (+ 100%nat_fast) _ _ &hr.
        ipso (&addition_order_accumulation _ _ _ _ &wide &hb).
      }
      leibniz (symm &rest) in &bound.
      ipso (&addition_order_cancellation _ _ _ &bound).
Qed.

Module nat. (* Nat0.Fast.Law.radication.square.nat *)

Module fast. (* Nat0.Fast.Law.radication.square.nat.fast *)

(* [root.square.nat.fast n] is [q] with [q \mul q \add rho = n] and [rho <= 2 \mul q],
 * so that [q \mul q <= n < (q \add 1) \mul (q \add 1)].
 *)
(* Nat0.Fast.Law.radication.square.nat.fast.specification *)
Theorem specification
  : \forall (n : \Nat.Fast) (q : Fast) (rho : Fast),
      root.square.nat.fast n = (q \product rho)
        -> q \mul q \add rho = (+ n) \Conjunction rho <= q \add q.
Proof.
  lemma lift
    : \forall (c : \Nat.Fast) (b : Fast) (q : Fast) (rho : Fast),
        (\forall (q0 : Fast) (rho0 : Fast),
          root.square.nat.fast c = (q0 \product rho0)
            -> q0 \mul q0 \add rho0 = (+ c) \Conjunction rho0 <= q0 \add q0)
        -> b <= (+ 11%nat_fast)
        -> root.square.step (root.square.nat.fast c) b = (q \product rho)
        -> q \mul q \add rho = (+ 100%nat_fast) \mul (+ c) \add b \Conjunction rho <= q \add q.
  {
    intros c b q rho spec hb e.
    match (root.square.nat.fast &c) with | q0 rho0 end |- r.
    match (&spec &q0 &rho0 (refl _)) with | hn hr end.
    ipso (radication.square.step &q0 &rho0 (+ &c) &b &q &rho &hn &hr &hb &e).
  }
  lemma triple
    : \forall (c : \Nat.Fast),
        (\forall (q : Fast) (rho : Fast),
          root.square.nat.fast c = (q \product rho)
            -> q \mul q \add rho = (+ c) \Conjunction rho <= q \add q)
        \Conjunction (\forall (q : Fast) (rho : Fast),
                        root.square.nat.fast (c :: 0)%nat_fast = (q \product rho)
                        -> q \mul q \add rho = (+ (c :: 0)%nat_fast) \Conjunction rho <= q \add q)
        \Conjunction (\forall (q : Fast) (rho : Fast),
                        root.square.nat.fast (c :: 1)%nat_fast = (q \product rho)
                        -> q \mul q \add rho = (+ (c :: 1)%nat_fast) \Conjunction rho <= q \add q).
  {
    intro c.
    match &c with | | c' by IH | c' by IH end per Nat.Fast.induction.
    - divide et impera.
      + intros q rho e.
        let proof e
          : ((+ Nat.Fast.Unity) \product 0) = (&q \product &rho)
          := &e.
        match (Product.Law.introduction.injectivity &e) with | qe re end.
        leibniz
          <- &qe,
          <- &re
          in |- *.
        ipso ((refl _) \conj (radication.square.order_bottom _)).
      + divide et impera.
        * intros q rho e.
          let proof e
            : ((+ Nat.Fast.Unity) \product (+ Nat.Fast.Unity)) = (&q \product &rho)
            := &e.
          match (Product.Law.introduction.injectivity &e) with | qe re end.
          leibniz
            <- &qe,
            <- &re
            in |- *.
          lemma less : (+ Nat.Fast.Unity) < (+ Nat.Fast.Unity) \add (+ Nat.Fast.Unity).
          {
            unfold LessThan in |- *.
            exists Nat.Fast.Unity.
            quod idem est.
          }
          ipso ((refl _) \conj (Closure.Reflexive.Law.inclusion _ _ &less)).
        * intros q rho e.
          let proof e
            : ((+ Nat.Fast.Unity) \product (+ 10%nat_fast)) = (&q \product &rho)
            := &e.
          match (Product.Law.introduction.injectivity &e) with | qe re end.
          leibniz
            <- &qe,
            <- &re
            in |- *.
          ipso ((refl _) \conj (Closure.Reflexive.Law.reflexivity _)).
    - match &IH with | s rest end.
      match &rest with | s0 _ end.
      divide et impera.
      + ipso &s0.
      + divide et impera.
        * intros q rho e.
          let proof e
            : root.square.step (root.square.nat.fast &c') 0 = (&q \product &rho)
            := &e.
          match (&lift &c' 0 &q &rho &s (radication.square.order_bottom _) &e) with | x y end.
          conj &x, &y.
        * intros q rho e.
          let proof e
            : root.square.step (root.square.nat.fast &c') (+ Nat.Fast.Unity) = (&q \product &rho)
            := &e.
          lemma digit : (+ Nat.Fast.Unity) <= (+ 11%nat_fast).
          {
            lemma less : (+ Nat.Fast.Unity) < (+ 11%nat_fast).
            {
              unfold LessThan in |- *.
              exists 10%nat_fast.
              quod idem est.
            }
            ipso (Closure.Reflexive.Law.inclusion _ _ &less).
          }
          match (&lift &c' (+ Nat.Fast.Unity) &q &rho &s &digit &e) with | x y end.
          conj &x, &y.
    - match &IH with | s rest end.
      match &rest with | _ s1 end.
      divide et impera.
      + ipso &s1.
      + divide et impera.
        * intros q rho e.
          let proof e
            : root.square.step (root.square.nat.fast &c') (+ 10%nat_fast) = (&q \product &rho)
            := &e.
          lemma digit : (+ 10%nat_fast) <= (+ 11%nat_fast).
          {
            lemma less : (+ 10%nat_fast) < (+ 11%nat_fast).
            {
              unfold LessThan in |- *.
              exists Nat.Fast.Unity.
              quod idem est.
            }
            ipso (Closure.Reflexive.Law.inclusion _ _ &less).
          }
          match (&lift &c' (+ 10%nat_fast) &q &rho &s &digit &e) with | x y end.
          conj &x, &y.
        * intros q rho e.
          let proof e
            : root.square.step (root.square.nat.fast &c') (+ 11%nat_fast) = (&q \product &rho)
            := &e.
          match (&lift &c' (+ 11%nat_fast) &q &rho &s (Closure.Reflexive.Law.reflexivity _) &e)
            with | x y end.
          conj &x, &y.
  }
  intros n q rho e.
  match (&triple &n) with | s _ end.
  ipso (&s &q &rho &e).
Qed.

End fast. (* Nat0.Fast.Law.radication.square.nat.fast *)

End nat. (* Nat0.Fast.Law.radication.square.nat *)

(* [u \mul u <= n] holds exactly up to the root [q] of [n]: [q \mul q \add rho = n]
 * with [rho <= 2 \mul q] puts [n] below [(q \add 1) \mul (q \add 1)].
 *)
(* Nat0.Fast.Law.radication.square.characterization *)
Theorem characterization
  : \forall (n : Fast) (q : Fast) (rho : Fast) (u : Fast),
      root.square n = (q \product rho) -> (u \mul u <= n \Biconditional u <= q).
Proof.
  intros n q rho u e.
  lemma addition_order_monotonicity
    : \forall (k : Fast) (x : Fast) (y : Fast), x <= y -> k \add x <= k \add y.
  {
    intros k x y h.
    mutatis mutandis (Fast -> \Nat0) in &h |- *.
    let proof facto := Nat0.Law.addition.order.monotonicity
      (convert.into.nat0 &k) (convert.into.nat0 &x) (convert.into.nat0 &y) &h.
    ipso facto.
  }
  lemma addition_order_strict_monotonicity
    : \forall (a : Fast) (b : Fast) (c : Fast) (d : Fast), a <= c -> b < d -> a \add b < c \add d.
  {
    intros a b c d h k.
    mutatis mutandis (Fast -> \Nat0) in &h, &k |- *.
    let proof right
      := Nat0.Law.addition.order.strict.monotonicity
          (convert.into.nat0 &a) (convert.into.nat0 &b) (convert.into.nat0 &d) &k.
    let proof left
      := Nat0.Law.addition.order.monotonicity
          (convert.into.nat0 &d) (convert.into.nat0 &a) (convert.into.nat0 &c) &h.
    leibniz
      -> (Nat0.Law.addition.commutativity (convert.into.nat0 &d) (convert.into.nat0 &a)),
      -> (Nat0.Law.addition.commutativity (convert.into.nat0 &d) (convert.into.nat0 &c))
      in &left.
    ipso (Closure.Reflexive.Law.right.absorption &right &left).
  }
  lemma addition_right_order_extensivity : \forall (x : Fast) (y : Fast), y <= x \add y.
  {
    intros x y.
    mutatis mutandis (Fast -> \Nat0) in |- *.
    let proof facto
      := Nat0.Law.addition.right.order.extensivity (convert.into.nat0 &x) (convert.into.nat0 &y).
    ipso facto.
  }
  lemma order_strict_irreflexivity : \forall (x : Fast), \neg (x < x).
  {
    intro x.
    mutatis mutandis (Fast -> \Nat0) in |- *.
    ipso (Nat0.Law.order.strict.irreflexivity (convert.into.nat0 &x)).
  }
  lemma specified : &q \mul &q \add &rho = &n \Conjunction &rho <= &q \add &q.
  {
    match &n with | | p end.
    - let proof e
        : (0 \product 0) = (&q \product &rho)
        := &e.
      match (Product.Law.introduction.injectivity &e) with | qe re end.
      leibniz
        <- &qe,
        <- &re
        in |- *.
      ipso ((refl _) \conj (radication.square.order_bottom _)).
    - ipso (radication.square.nat.fast.specification &p &q &rho &e).
  }
  match &specified with | h hr end.
  divide et impera.
  - intro le.
    match (Ordered.trichotomy &u &q) with | below | rest end.
    + ipso (Closure.Reflexive.Law.inclusion _ _ &below).
    + match &rest with | same | above end.
      * leibniz &same in |- *.
        ipso (Closure.Reflexive.Law.reflexivity &q).
      * lemma beyond : &n < &u \mul &u.
        {
          let proof next := radication.square.order_succession _ _ &above.
          let proof a
            := radication.square.multiplication_left_order_monotonicity
                (&q \add (+ Nat.Fast.Unity)) _ _ &next.
          let proof b := radication.square.multiplication_left_order_monotonicity &u _ _ &next.
          leibniz (multiplication.commutativity &u (&q \add (+ Nat.Fast.Unity))) in &b.
          let proof product := Closure.Reflexive.Law.transitivity _ _ _ &a &b.
          lemma expansion
            : (&q \add (+ Nat.Fast.Unity)) \mul (&q \add (+ Nat.Fast.Unity))
              = &q \mul &q \add ((&q \add &q) \add (+ Nat.Fast.Unity)).
          {
            match
              (multiplication.distributivity.over.addition
                (&q \add (+ Nat.Fast.Unity)) &q (+ Nat.Fast.Unity))
              with | left _ end.
            match (multiplication.distributivity.over.addition &q &q (+ Nat.Fast.Unity))
              with | _ right end.
            match (multiplication.identity &q) with | one _ end.
            match (multiplication.identity (&q \add (+ Nat.Fast.Unity))) with | _ unit end.
            euclid (&q \add (+ Nat.Fast.Unity)) \mul (&q \add (+ Nat.Fast.Unity))
              = (&q \add (+ Nat.Fast.Unity)) \mul &q \add (&q \add (+ Nat.Fast.Unity))
                \mul (+ Nat.Fast.Unity)
                  per &left
              = (&q \mul &q \add (+ Nat.Fast.Unity) \mul &q) \add (&q \add (+ Nat.Fast.Unity))
                \mul (+ Nat.Fast.Unity)
                  per &right
              = (&q \mul &q \add &q) \add (&q \add (+ Nat.Fast.Unity))
                \mul (+ Nat.Fast.Unity)   per &one
              = (&q \mul &q \add &q)
                \add (&q \add (+ Nat.Fast.Unity))                        per &unit
              = &q \mul &q \add (&q \add (&q \add (+ Nat.Fast.Unity)))
                  per addition.associativity (&q \mul &q) &q (&q \add (+ Nat.Fast.Unity))
              = &q \mul &q \add ((&q \add &q) \add (+ Nat.Fast.Unity))
                  per addition.associativity &q &q (+ Nat.Fast.Unity).
          }
          leibniz &expansion in &product.
          let proof wide := &addition_order_monotonicity (&q \mul &q) _ _ &hr.
          leibniz &h in &wide.
          lemma gap : (&q \add &q) < (&q \add &q) \add (+ Nat.Fast.Unity).
          {
            unfold LessThan in |- *.
            exists Nat.Fast.Unity.
            quod idem est.
          }
          let proof wider
            := &addition_order_strict_monotonicity
                (&q \mul &q) _ (&q \mul &q) _ (Closure.Reflexive.Law.reflexivity _) &gap.
          euclid &n
            <= &q \mul &q \add (&q \add &q)                          per &wide
            <  &q \mul &q \add ((&q \add &q) \add (+ Nat.Fast.Unity))   per &wider
            <= &u \mul &u                                      per &product.
        }
        euclid &n
          <  &u \mul &u   per &beyond
          <= &n        per &le
          |- loop.
        ex (&order_strict_irreflexivity &n &loop) quodlibet.
  - intro le.
    let proof a := radication.square.multiplication_left_order_monotonicity &u _ _ &le.
    let proof b := radication.square.multiplication_left_order_monotonicity &q _ _ &le.
    leibniz (multiplication.commutativity &q &u) in &b.
    let proof c := &addition_right_order_extensivity &rho (&q \mul &q).
    leibniz
      -> (addition.commutativity &rho (&q \mul &q)),
      -> &h
      in &c.
    euclid &u \mul &u
      <= &u \mul &q   per &a
      <= &q \mul &q   per &b
      <= &n        per &c.
Qed.

End square. (* Nat0.Fast.Law.radication.square *)

End radication. (* Nat0.Fast.Law.radication *)

Module maximum. (* Nat0.Fast.Law.maximum *)

(* Nat0.Fast.Law.maximum.identity *)
Theorem identity
  : \forall (n : Fast), (\max 0 n = n) \Conjunction (\max n 0 = n).
Proof.
  intro n.
  unfold (\max) in |- *.
  divide et impera; match n with | | p end; quod idem est.
Qed.

End maximum. (* Nat0.Fast.Law.maximum *)

Module narrowing. (* Nat0.Fast.Law.narrowing *)

Module nat. (* Nat0.Fast.Law.narrowing.nat *)

Module fast. (* Nat0.Fast.Law.narrowing.nat.fast *)

(* Nat0.Fast.Law.narrowing.nat.fast.retraction *)
Theorem retraction
  : \forall (p : \Nat.Fast), convert.into.nat.fast (+ p) = Some p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Nat0.Fast.Law.narrowing.nat.fast.specification *)
Theorem specification
  : \forall (n : Fast) (p : \Nat.Fast), convert.into.nat.fast n = Some p \Biconditional n = + p.
Proof.
  intros n p.
  divide et impera.
  -
    intro e.
    match n with | | q end; try? [quod est absurdum].
    unfold convert.into.nat.fast in &e.
    let proof f := Option.Law.some.injectivity &e.
    leibniz &f in |- *.
    quod idem est.
  -
    intro e.
    leibniz &e in |- *.
    ipso (narrowing.nat.fast.retraction &p).
Qed.

(* Nat0.Fast.Law.narrowing.nat.fast.failure *)
Theorem failure
  : \forall (n : Fast), convert.into.nat.fast n = None \Biconditional n = 0.
Proof.
  intro n.
  divide et impera.
  -
    intro e.
    match n with | | q end; try [quod idem est | quod est absurdum].
  -
    intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End fast. (* Nat0.Fast.Law.narrowing.nat.fast *)

End nat. (* Nat0.Fast.Law.narrowing.nat *)

End narrowing. (* Nat0.Fast.Law.narrowing *)

Module bitwise. (* Nat0.Fast.Law.bitwise *)

Module and. (* Nat0.Fast.Law.bitwise.and *)

(* Nat0.Fast.Law.bitwise.and.commutativity *)
Theorem commutativity
  : \forall (m : Fast) (n : Fast), m \and n = n \and m.
Proof.
  intros m n.
  lemma facto : Fast.convert.into.nat0 (m \and n) = Fast.convert.into.nat0 (n \and m).
  {
    leibniz
      -> (conversion.and &m &n),
      -> (conversion.and &n &m)
      in |- *.
    ipso (Nat0.Law.bitwise.and.commutativity _ _).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* Nat0.Fast.Law.bitwise.and.associativity *)
Theorem associativity
  : \forall (m : Fast) (n : Fast) (o : Fast),
      (m \and n) \and o = m \and (n \and o).
Proof.
  intros m n o.
  lemma facto : Fast.convert.into.nat0 ((m \and n) \and o)
    = Fast.convert.into.nat0 (m \and (n \and o)).
  {
    leibniz
      -> (conversion.and (&m \and &n) &o),
      -> (conversion.and &m &n),
      -> (conversion.and &m (&n \and &o)),
      -> (conversion.and &n &o)
      in |- *.
    ipso (Nat0.Law.bitwise.and.associativity _ _ _).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* Nat0.Fast.Law.bitwise.and.idempotence *)
Theorem idempotence
  : \forall (n : Fast), n \and n = n.
Proof.
  intro n.
  lemma facto : Fast.convert.into.nat0 (n \and n) = Fast.convert.into.nat0 n.
  {
    leibniz (conversion.and &n &n) in |- *.
    ipso (Nat0.Law.bitwise.and.idempotence _).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* [Nat0.Law.bitwise.and.remainder], moved into [Fast]. *)
(* Nat0.Fast.Law.bitwise.and.remainder *)
Theorem remainder
  : \forall (k : \Nat.Fast) (m : Fast) (n : Fast),
      m \add (+ Nat.Fast.Unity) = + (10%nat_fast \pow k)
      -> n \and m = n \modulo (10%nat_fast \pow k).
Proof.
  intros k m n e.
  mutatis mutandis (Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e |- *.
  ipso (Nat0.Law.bitwise.and.remainder (Nat.Fast.convert.into.nat &k)
          (Fast.convert.into.nat0 &m) (Fast.convert.into.nat0 &n) &e).
Qed.

(* [Nat0.Law.bitwise.and.folding], moved into [Fast]. *)
(* Nat0.Fast.Law.bitwise.and.folding *)
Theorem folding
  : \forall (k : \Nat.Fast) (d : \Nat.Fast) (n : Fast),
      (+ d) \add (+ Nat.Fast.Unity) = + (10%nat_fast \pow k)
      -> n \modulo d = ((n \and (+ d)) \add shift.right n (+ k)) \modulo d.
Proof.
  intros k d n e.
  mutatis mutandis (Fast -> \Nat0), (\Nat.Fast -> \Nat) in &e |- *.
  ipso (Nat0.Law.bitwise.and.folding (Nat.Fast.convert.into.nat &k) (Nat.Fast.convert.into.nat &d)
          (Fast.convert.into.nat0 &n) &e).
Qed.

End and. (* Nat0.Fast.Law.bitwise.and *)

Module or. (* Nat0.Fast.Law.bitwise.or *)

(* Nat0.Fast.Law.bitwise.or.identity *)
Theorem identity
  : \forall (n : Fast), (0 \or n = n) \Conjunction (n \or 0 = n).
Proof.
  intro n.
  divide et impera; try? [quod idem est].
  match n with | | p end; quod idem est.
Qed.

(* Nat0.Fast.Law.bitwise.or.commutativity *)
Theorem commutativity
  : \forall (m : Fast) (n : Fast), m \or n = n \or m.
Proof.
  intros m n.
  lemma facto : Fast.convert.into.nat0 (m \or n) = Fast.convert.into.nat0 (n \or m).
  {
    leibniz
      -> (conversion.or &m &n),
      -> (conversion.or &n &m)
      in |- *.
    ipso (Nat0.Law.bitwise.or.commutativity _ _).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* Nat0.Fast.Law.bitwise.or.associativity *)
Theorem associativity
  : \forall (m : Fast) (n : Fast) (o : Fast),
      (m \or n) \or o = m \or (n \or o).
Proof.
  intros m n o.
  lemma facto : Fast.convert.into.nat0 ((m \or n) \or o) = Fast.convert.into.nat0 (m \or (n \or o)).
  {
    leibniz
      -> (conversion.or (&m \or &n) &o),
      -> (conversion.or &m &n),
      -> (conversion.or &m (&n \or &o)),
      -> (conversion.or &n &o)
      in |- *.
    ipso (Nat0.Law.bitwise.or.associativity _ _ _).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* Nat0.Fast.Law.bitwise.or.idempotence *)
Theorem idempotence
  : \forall (n : Fast), n \or n = n.
Proof.
  intro n.
  lemma facto : Fast.convert.into.nat0 (n \or n) = Fast.convert.into.nat0 n.
  {
    leibniz (conversion.or &n &n) in |- *.
    ipso (Nat0.Law.bitwise.or.idempotence _).
  }
  ipso (conversion.injectivity &facto).
Qed.

End or. (* Nat0.Fast.Law.bitwise.or *)

Module xor. (* Nat0.Fast.Law.bitwise.xor *)

(* Nat0.Fast.Law.bitwise.xor.identity *)
Theorem identity
  : \forall (n : Fast), (0 \xor n = n) \Conjunction (n \xor 0 = n).
Proof.
  intro n.
  divide et impera; try? [quod idem est].
  match n with | | p end; quod idem est.
Qed.

(* Nat0.Fast.Law.bitwise.xor.commutativity *)
Theorem commutativity
  : \forall (m : Fast) (n : Fast), m \xor n = n \xor m.
Proof.
  intros m n.
  lemma facto : Fast.convert.into.nat0 (m \xor n) = Fast.convert.into.nat0 (n \xor m).
  {
    leibniz
      -> (conversion.xor &m &n),
      -> (conversion.xor &n &m)
      in |- *.
    ipso (Nat0.Law.bitwise.xor.commutativity _ _).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* Nat0.Fast.Law.bitwise.xor.associativity *)
Theorem associativity
  : \forall (m : Fast) (n : Fast) (o : Fast),
      (m \xor n) \xor o = m \xor (n \xor o).
Proof.
  intros m n o.
  lemma facto : Fast.convert.into.nat0 ((m \xor n) \xor o)
    = Fast.convert.into.nat0 (m \xor (n \xor o)).
  {
    leibniz
      -> (conversion.xor (&m \xor &n) &o),
      -> (conversion.xor &m &n),
      -> (conversion.xor &m (&n \xor &o)),
      -> (conversion.xor &n &o)
      in |- *.
    ipso (Nat0.Law.bitwise.xor.associativity _ _ _).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* [Group.inverse] for [\xor], whose inverse is the identity: both of its sides
 * are [n \xor n = 0], as in [Bool.Law.xor.inverse].
 *)
(* Nat0.Fast.Law.bitwise.xor.inverse *)
Theorem inverse
  : \forall (n : Fast), (n \xor n = 0) \Conjunction (n \xor n = 0).
Proof.
  intros n.
  lemma facto : Fast.convert.into.nat0 (n \xor n) = Fast.convert.into.nat0 0.
  {
    leibniz (conversion.xor &n &n) in |- *.
    match (Nat0.Law.bitwise.xor.inverse (Fast.convert.into.nat0 &n)) with | zero _ end.
    ipso &zero.
  }
  let proof e := conversion.injectivity &facto.
  divide et impera; ipso &e.
Qed.

End xor. (* Nat0.Fast.Law.bitwise.xor *)

End bitwise. (* Nat0.Fast.Law.bitwise *)

Module dec. (* Nat0.Fast.Law.dec *)

(* The step of [Nat.Fast.double.dec.with'.carry] at one digit, in four shapes, since
 * [convert.from.dec] adds no term for a digit 0: [u] and [o] are the
 * carries out and in, [k] the digit read and [v] the digit written.
 *)
Module step. (* Nat0.Fast.Law.dec.step *)

(* Nat0.Fast.Law.dec.step.both *)
Lemma both
  : \forall (a : Fast) (u : Fast) (v : Fast) (k : Fast) (o : Fast),
      u \mul (+ 1010%nat_fast) \add v = k \mul (+ 10%nat_fast) \add o ->
      (a \mul (+ 10%nat_fast) \add u) \mul (+ 1010%nat_fast) \add v
        = (a \mul (+ 1010%nat_fast) \add k) \mul (+ 10%nat_fast) \add o.
Proof.
  intros a u v k o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a \mul (+ 10%nat_fast)) &u)
  with | _ left end.
  match (multiplication.distributivity.over.addition (+ 10%nat_fast) (a \mul (+ 1010%nat_fast)) &k)
  with | _ right end.
  leibniz
    -> &left,
    -> (addition.associativity ((a \mul (+ 10%nat_fast)) \mul (+ 1010%nat_fast))
      (u \mul (+ 1010%nat_fast)) v),
    -> &h,
    -> &right,
    -> (addition.associativity ((a \mul (+ 1010%nat_fast)) \mul (+ 10%nat_fast))
      (k \mul (+ 10%nat_fast)) o),
    -> (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    -> (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.dec.step.read *)
Lemma read
  : \forall (a : Fast) (u : Fast) (k : Fast) (o : Fast),
      u \mul (+ 1010%nat_fast) = k \mul (+ 10%nat_fast) \add o ->
      (a \mul (+ 10%nat_fast) \add u) \mul (+ 1010%nat_fast)
        = (a \mul (+ 1010%nat_fast) \add k) \mul (+ 10%nat_fast) \add o.
Proof.
  intros a u k o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a \mul (+ 10%nat_fast)) &u)
  with | _ left end.
  match (multiplication.distributivity.over.addition (+ 10%nat_fast) (a \mul (+ 1010%nat_fast)) &k)
  with | _ right end.
  leibniz
    -> &left,
    -> &h,
    -> &right,
    -> (addition.associativity ((a \mul (+ 1010%nat_fast)) \mul (+ 10%nat_fast))
      (k \mul (+ 10%nat_fast)) o),
    -> (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    -> (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.dec.step.written *)
Lemma written
  : \forall (a : Fast) (u : Fast) (v : Fast) (o : Fast),
      u \mul (+ 1010%nat_fast) \add v = o ->
      (a \mul (+ 10%nat_fast) \add u) \mul (+ 1010%nat_fast) \add v
        = (a \mul (+ 1010%nat_fast)) \mul (+ 10%nat_fast) \add o.
Proof.
  intros a u v o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a \mul (+ 10%nat_fast)) &u)
  with | _ left end.
  leibniz
    -> &left,
    -> (addition.associativity ((a \mul (+ 10%nat_fast)) \mul (+ 1010%nat_fast))
      (u \mul (+ 1010%nat_fast)) v),
    -> &h,
    -> (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    -> (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.Law.dec.step.neither *)
Lemma neither
  : \forall (a : Fast) (u : Fast) (o : Fast),
      u \mul (+ 1010%nat_fast) = o ->
      (a \mul (+ 10%nat_fast) \add u) \mul (+ 1010%nat_fast)
        = (a \mul (+ 1010%nat_fast)) \mul (+ 10%nat_fast) \add o.
Proof.
  intros a u o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a \mul (+ 10%nat_fast)) &u)
  with | _ left end.
  leibniz
    -> &left,
    -> &h,
    -> (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    -> (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  quod idem est.
Qed.

End step. (* Nat0.Fast.Law.dec.step *)

(* [Nat.Fast.double.dec.with'.carry c d] read after the digits [a] stands for is twice [d]
 * read after them, plus [c]: the carry it returns goes in front.
 *)
(* Nat0.Fast.Law.dec.doubling *)
Lemma doubling
  : \forall (c : \Bool) (d : Literal.DEC.Unsigned) (a : Fast),
      convert.from.dec
        (a \mul (+ 10%nat_fast)
          \add match \pi_1 (Nat.Fast.double.dec.with'.carry c d) with
            | true  => (+ 1%nat_fast)
            | false => 0
            end)
        (\pi_2 (Nat.Fast.double.dec.with'.carry c d))
      = convert.from.dec a d \mul (+ 10%nat_fast)
        \add match c with | true => (+ 1%nat_fast) | false => 0 end.
Proof.
  intros c d.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Literal.DEC.Unsigned.induction.
  - intro a.
    quod idem est.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.written a 0 (+ 1%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.neither a 0 0 (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 1%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a 0 (+ 11%nat_fast) (+ 1%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 1%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a 0 (+ 10%nat_fast) (+ 1%nat_fast) 0 (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 10%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a 0 (+ 101%nat_fast) (+ 10%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 10%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a 0 (+ 100%nat_fast) (+ 10%nat_fast) 0 (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 11%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a 0 (+ 111%nat_fast) (+ 11%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 11%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a 0 (+ 110%nat_fast) (+ 11%nat_fast) 0 (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 100%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a 0 (+ 1001%nat_fast) (+ 100%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 100%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a 0 (+ 1000%nat_fast) (+ 100%nat_fast) 0 (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 101%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 1%nat_fast) (+ 101%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 101%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.read a (+ 1%nat_fast) (+ 101%nat_fast) 0 (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 110%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 11%nat_fast) (+ 110%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 110%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 10%nat_fast) (+ 110%nat_fast) 0
              (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 111%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 101%nat_fast) (+ 111%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 111%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 100%nat_fast) (+ 111%nat_fast) 0
              (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 1000%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 111%nat_fast) (+ 1000%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 1000%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 110%nat_fast) (+ 1000%nat_fast) 0
              (Identity.reflexivity _)).
      ipso facto.
  - intro a.
    simpl.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl &IH |- *.
    match &o with | | end; simpl.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 1001%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 1001%nat_fast) (+ 1001%nat_fast) (+ 1%nat_fast)
              (Identity.reflexivity _)).
      ipso facto.
    + leibniz (symm (&IH (a \mul (+ 1010%nat_fast) \add (+ 1001%nat_fast)))) in |- *.
      let proof facto
        := congru (\fun (n : Fast) . convert.from.dec n &e),
            (dec.step.both a (+ 1%nat_fast) (+ 1000%nat_fast) (+ 1001%nat_fast) 0
              (Identity.reflexivity _)).
      ipso facto.
Qed.

(* Reading back the digits [convert.into.dec] writes gives the number. *)
(* Nat0.Fast.Law.dec.section *)
Theorem section : \forall (n : Fast), convert.from.dec 0 (convert.into.dec n) = n.
Proof.
  intro n.
  match &n with | | p end; try? [quod idem est].
  match &p with | | p' by IH | p' by IH end per Nat.Fast.induction.
  - quod idem est.
  - simpl &IH |- *.
    let proof twice := dec.doubling false (Nat.Fast.convert.into.dec &p') 0.
    match (Nat.Fast.double.dec.with'.carry false (Nat.Fast.convert.into.dec &p')) with | o e end.
    leibniz &IH in &twice.
    match &o with | | end.
    + let proof twice : convert.from.dec (+ 1%nat_fast) &e = + (&p' \mul 10%nat_fast) := &twice.
      leibniz (Nat.Fast.Law.multiplication.commutativity &p' 10%nat_fast) in &twice.
      ipso &twice.
    + let proof twice : convert.from.dec 0 &e = + (&p' \mul 10%nat_fast) := &twice.
      leibniz (Nat.Fast.Law.multiplication.commutativity &p' 10%nat_fast) in &twice.
      ipso &twice.
  - simpl &IH |- *.
    let proof twice := dec.doubling true (Nat.Fast.convert.into.dec &p') 0.
    match (Nat.Fast.double.dec.with'.carry true (Nat.Fast.convert.into.dec &p')) with | o e end.
    leibniz &IH in &twice.
    match &o with | | end.
    + let proof twice : convert.from.dec (+ 1%nat_fast) &e
        = + (&p' \mul 10%nat_fast \add 1%nat_fast) := &twice.
      leibniz (Nat.Fast.Law.multiplication.commutativity &p' 10%nat_fast) in &twice.
      ipso &twice.
    + let proof twice : convert.from.dec 0 &e = + (&p' \mul 10%nat_fast \add 1%nat_fast) := &twice.
      leibniz (Nat.Fast.Law.multiplication.commutativity &p' 10%nat_fast) in &twice.
      ipso &twice.
Qed.

End dec. (* Nat0.Fast.Law.dec *)

End Law2. (* Nat0.Fast.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Nat0.Fast.Law *)

Module order. (* Nat0.Fast.order *)

Module strict. (* Nat0.Fast.order.strict *)

(* Nat0.Fast.order.strict.wellfoundedness *)
Theorem wellfoundedness : \forall (n : Fast), Accessible (<) n.
Proof.
  intro n.
  lemma descent
    : Induction.Step (Induced Nat0.LessThan convert.into.nat0)
        (\fun (x : Fast) . Accessible (<) x).
  {
    intros x recurse.
    let proof facto := Accessible.introduction
      (\fun (y : Fast) (h : y < &x) .
        &recurse y
          (Induced.Law.introduction (modus aequans (Nat0.Fast.Law.conversion.order y &x), h))).
    ipso facto.
  }
  let proof facto := Accessible.recursion &descent &n
    (@WF.accessibility _ _ (WF.induced.preservation Nat0.LessThan convert.into.nat0
      {| WF.accessibility := Nat0.order.strict.wellfoundedness |}) &n).
  ipso facto.
Defined.

End strict. (* Nat0.Fast.order.strict *)

End order. (* Nat0.Fast.order *)

End Fast. (* Nat0.Fast *)

#[export]
Abbreviation Fast := Fast.T.

End Nat0. (* Nat0 *)

Export (notations) Nat0.Fast.

(* A number of the type is written in binary digits under its scope,
 * [1011%nat0_fast] for eleven, and a closed one prints that way; a literal with any
 * other digit is refused. It is also written in decimal digits under the
 * decimal scope, [11%nat0_fast_decimal] for the same eleven. The binary notation is
 * declared again last, so a closed number prints in binary unless the
 * decimal scope is open.
 *)
#[global]
Number Notation Nat0.Fast Nat0.Fast.convert.from.numeral Nat0.Fast.convert.into.numeral
  : principia_nat0_fast_scope.
#[global]
Number Notation Nat0.Fast Nat0.Fast.convert.from.numeral.dec Nat0.Fast.convert.into.numeral.dec
  : principia_nat0_fast_decimal_scope.
#[global]
Number Notation Nat0.Fast Nat0.Fast.convert.from.numeral Nat0.Fast.convert.into.numeral
  : principia_nat0_fast_scope.

(* A [Nat.Fast] stands wherever a [Nat0.Fast] is expected, read as its
 * [Positive], and the conversion is printed where it happened.
 *)
#[global]
Coercion Nat0.Fast.Positive : Nat.Fast >-> Nat0.Fast.
#[export]
Add Printing Coercion Nat0.Fast.Positive.

#[export]
Existing Instance Nat0.Fast.Nat0_Fast_add.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_and.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_decrement.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_div.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_increment.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_modulo.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_mul.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_or.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_pow.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_sub.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_xor.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_comparable.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_hash.
#[export]
Existing Instance Nat0.Fast.Nat0_Fast_ordered.

#[export]
Instance Nat0_Fast_less_than_well_founded
  : WF (<)%nat0_fast :=
  {| WF.accessibility := Nat0.Fast.order.strict.wellfoundedness |}.

#[export]
Instance Nat0_Fast_add_monoid
  : Monoid (\add) Nat0.Fast.Zero := {|
    Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Nat0.Fast.Law.addition.associativity |} |}
  ; Monoid.identity := Nat0.Fast.Law.addition.identity
  |}.

#[export]
Instance Nat0_Fast_add_cancellative
  : Cancellative (A := \Nat0.Fast) (\add) := {|
    Cancellative.cancellativity := Nat0.Fast.Law.addition.cancellativity
  |}.

#[export]
Instance Nat0_Fast_mul_monoid
  : Monoid (A := \Nat0.Fast) (\mul) Nat.Fast.Unity := {|
    Monoid.semi_group := {|
      Semi.Group.associativity
        := {| Associative.associativity := Nat0.Fast.Law.multiplication.associativity |} |}
  ; Monoid.identity := Nat0.Fast.Law.multiplication.identity |}.

#[export]
Instance Nat0_Fast_add_commutative
  : Commutative (A := \Nat0.Fast) (\add) := {|
      Commutative.commutativity := Nat0.Fast.Law.addition.commutativity
  |}.

#[export]
Instance Nat0_Fast_add_abelian_monoid
  : Monoid.Abelian (\add) Nat0.Fast.Zero :=
  {| Monoid.Abelian.monoid      := Nat0_Fast_add_monoid
   ; Monoid.Abelian.commutativity := Nat0_Fast_add_commutative |}.

#[export]
Instance Nat0_Fast_mul_commutative
  : Commutative (A := \Nat0.Fast) (\mul) := {|
    Commutative.commutativity := Nat0.Fast.Law.multiplication.commutativity
  |}.

#[export]
Instance Nat0_Fast_min_semigroup
  : Semi.Group (A := \Nat0.Fast) (\min) :=
  {| Semi.Group.associativity
    := {| Associative.associativity := Ordered.Law.minimum.associativity |} |}.

#[export]
Instance Nat0_Fast_max_monoid
  : Monoid (\max) Nat0.Fast.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Ordered.Law.maximum.associativity |} |}
   ; Monoid.identity := Nat0.Fast.Law.maximum.identity |}.

#[export]
Instance Nat0_Fast_min_commutative
  : Commutative (A := \Nat0.Fast) (\min) :=
  {| Commutative.commutativity := Ordered.Law.minimum.commutativity |}.

#[export]
Instance Nat0_Fast_max_commutative
  : Commutative (A := \Nat0.Fast) (\max) :=
  {| Commutative.commutativity := Ordered.Law.maximum.commutativity |}.

#[export]
Instance Nat0_Fast_semiring
  : Semi.Ring (\add) Nat0.Fast.Zero (\mul)
      Nat.Fast.Unity :=
  {| Semi.Ring.abelian_monoid := Nat0_Fast_add_abelian_monoid
   ; Semi.Ring.monoid         := Nat0_Fast_mul_monoid
   ; Semi.Ring.distributivity
      := {| Distributive.distributivity
        := Nat0.Fast.Law.multiplication.distributivity.over.addition |}
   ; Semi.Ring.annihilativity
      := {| Annihilative.annihilativity := Nat0.Fast.Law.multiplication.annihilativity |} |}.

#[export]
Instance Nat0_Fast_conical_semiring
  : Semi.Ring.Conical (\add) Nat0.Fast.Zero (\mul)
      Nat.Fast.Unity :=
  {| Semi.Ring.Conical.semi_ring   := Nat0_Fast_semiring
   ; Semi.Ring.Conical.conicality := Nat0.Fast.Law.addition.conicality |}.

#[export]
Instance Nat0_Fast_integral_semiring
  : Semi.Ring.Integral (\add) Nat0.Fast.Zero (\mul)
      Nat.Fast.Unity :=
  {| Semi.Ring.Integral.semi_ring    := Nat0_Fast_semiring
   ; Semi.Ring.Integral.integrality := Nat0.Fast.Law.multiplication.integrality |}.

(* The bitwise operators, as [Bool] declares its own. [\and] is a semigroup and no
 * more: [0] annihilates it, and its identity would need every bit set, which
 * no number of this type has. So there is no [Ring] here as [Bool] has.
 *)
#[export]
Instance Nat0_Fast_and_semigroup
  : Semi.Group (A := \Nat0.Fast) (\and) :=
  {| Semi.Group.associativity
    := {| Associative.associativity := Nat0.Fast.Law.bitwise.and.associativity |} |}.

#[export]
Instance Nat0_Fast_or_monoid
  : Monoid (\or) Nat0.Fast.Zero :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Nat0.Fast.Law.bitwise.or.associativity |} |}
   ; Monoid.identity       := Nat0.Fast.Law.bitwise.or.identity |}.

#[export]
Instance Nat0_Fast_xor_monoid
  : Monoid (\xor) Nat0.Fast.Zero :=
  {| Monoid.semi_group      :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Nat0.Fast.Law.bitwise.xor.associativity |} |}
   ; Monoid.identity       := Nat0.Fast.Law.bitwise.xor.identity |}.

#[export]
Instance Nat0_Fast_and_commutative
  : Commutative (A := \Nat0.Fast) (\and) :=
  {| Commutative.commutativity := Nat0.Fast.Law.bitwise.and.commutativity |}.

#[export]
Instance Nat0_Fast_or_commutative
  : Commutative (A := \Nat0.Fast) (\or) :=
  {| Commutative.commutativity := Nat0.Fast.Law.bitwise.or.commutativity |}.

#[export]
Instance Nat0_Fast_and_idempotent
  : Idempotent (A := \Nat0.Fast) (\and) :=
  {| Idempotent.idempotence := Nat0.Fast.Law.bitwise.and.idempotence |}.

#[export]
Instance Nat0_Fast_or_idempotent
  : Idempotent (A := \Nat0.Fast) (\or) :=
  {| Idempotent.idempotence := Nat0.Fast.Law.bitwise.or.idempotence |}.

#[export]
Instance Nat0_Fast_xor_commutative
  : Commutative (A := \Nat0.Fast) (\xor) :=
  {| Commutative.commutativity := Nat0.Fast.Law.bitwise.xor.commutativity |}.

#[export]
Instance Nat0_Fast_xor_group
  : Group (\xor) Nat0.Fast.Zero (\fun (n : \Nat0.Fast) . n) :=
  {| Group.monoid  := Nat0_Fast_xor_monoid
   ; Group.inverse := Nat0.Fast.Law.bitwise.xor.inverse |}.

#[export]
Instance Nat0_Fast_xor_abelian_group
  : Group.Abelian (\xor) Nat0.Fast.Zero (\fun (n : \Nat0.Fast) . n) :=
  {| Group.Abelian.group       := Nat0_Fast_xor_group
   ; Group.Abelian.commutativity := Nat0_Fast_xor_commutative |}.
