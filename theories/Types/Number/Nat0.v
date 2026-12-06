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
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Tactic.SIMPL.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.Lattice.
From Principia Require Import Relation.Order.
From Principia Require Import Relation.WF.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Nat0. (* Nat0 *)

(* [Positive] wraps a [Nat], so an operation here reduces to the [Nat] one
 * plus the [Zero] cases.
 *)
(* Nat0.T *)
Inductive T : Type :=
  | Zero     : T
  | Positive : Nat -> T.

Abbreviation Nat0 := T.

(* Short spellings for this module only. [+ p] is a prefix, apart from the
 * infix [+].
 *)
Local Notation "0" := Zero (only parsing).
Local Notation "+ p" := (Positive p)
  (at level 35, right associativity, only parsing).

Local Abbreviation two := (Nat.Successor Nat.One) (only parsing).

(* Nat0.add *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition add := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => + (p + q)%n
      end
  end.

(* Nat0.mul *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition mul := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => + (p * q)%n
      end
  end.

Notation "m + n" := (add m n) (only parsing)
  : principia_nat0_scope.
Notation "m * n" := (mul m n) (only parsing)
  : principia_nat0_scope.

Local Open Scope principia_nat0_scope.

(* Nat0.increment *)
(* [Nat0 -> Nat0] *)
Definition increment := fun (n : Nat0) .
  match n with
  | 0   => + Nat.One
  | + p => + (Nat.increment p)
  end.

Notation "++ n" := (increment n) (only parsing)
  : principia_nat0_scope.

(* [n + 1] as a [Nat], which it always is. *)
(* Nat0.successor *)
(* [Nat0 -> Nat] *)
Definition successor := fun (n : Nat0) .
  match n with
  | 0   => Nat.One
  | + p => Nat.Successor p
  end.

(* Nat0.power *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition power := fun (m : Nat0) (n : Nat0) .
  match n with
  | 0   => + Nat.One
  | + q =>
      match m with
      | 0   => 0
      | + p => + (p ^ q)%n
      end
  end.

Notation "m ^ n" := (power m n) (only parsing)
  : principia_nat0_scope.

(* Nat0.LessThan *)
(* [Nat0 -> Nat0 -> Prop] *)
Definition LessThan := fun (m : Nat0) (n : Nat0) .
  forsome (k : Nat), m + (+ k) = n.

Notation "m < n" := (LessThan m n) (only parsing)
  : principia_nat0_scope.

(* Nat0.LessThanOrEqualTo *)
(* [Nat0 -> Nat0 -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "m <= n" := (LessThanOrEqualTo m n) (only parsing)
  : principia_nat0_scope.

(* The reversed spellings name no new relation: [m > n] is [n < m] with the
 * arguments the other way round, so no law is stated for them.
 *)
Notation "m > n" := (LessThan n m) (only parsing)
  : principia_nat0_scope.
Notation "m >= n" := (LessThanOrEqualTo n m) (only parsing)
  : principia_nat0_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_nat0_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_nat0_scope.

(* Nat0.compare *)
(* [Nat0 -> Nat0 -> Comparison] *)
Definition compare := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0 =>
      match n with
      | 0   => Comparison.Equal
      | + _ => Comparison.Less
      end
  | + p =>
      match n with
      | 0   => Comparison.Greater
      | + q => Nat.compare p q
      end
  end.

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Nat0 -> Nat0 -> Nat0] *)
Abbreviation min := (Ordered.min compare).

(* [Nat0 -> Nat0 -> Nat0] *)
Abbreviation max := (Ordered.max compare).

Module sub. (* Nat0.sub *)

(* Nat0.sub.saturating *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition saturating := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => + p
      | + q =>
          match Nat.sub p q with
          | None   => 0
          | Some k => + k
          end
      end
  end.

End sub. (* Nat0.sub *)

(* Nat0.sub *)
(* [Nat0 -> Nat0 -> Option Nat0] *)
Definition sub := fun (m : Nat0) (n : Nat0) .
  match less_than_or_equal_to n m with
  | true  => Some (sub.saturating m n)
  | false => None
  end.

Module convert. (* Nat0.convert *)

Module into. (* Nat0.convert.into *)

(* The conversion down to [Nat], which has no zero: [None] at [0]. *)
(* Nat0.convert.into.nat *)
(* [Nat0 -> Option Nat] *)
Definition nat := fun (n : Nat0) .
  match n with
  | 0   => None
  | + p => Some p
  end.

(* [n] as a literal, in decimal. *)
(* Nat0.convert.into.numeral *)
(* [Nat0 -> Literal.Unsigned] *)
Definition numeral := fun (n : Nat0) .
  match n with
  | 0   => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | + p => Nat.convert.into.numeral p
  end.

End into. (* Nat0.convert.into *)

Module from. (* Nat0.convert.from *)

(* The number a literal spells, in decimal or hexadecimal: what [Nat] reads,
 * and [0] where it reads none.
 *)
(* Nat0.convert.from.numeral *)
(* [Literal.Unsigned -> Nat0] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match Nat.convert.from.numeral u with
  | Some p => + p
  | None   => 0
  end.

End from. (* Nat0.convert.from *)

End convert. (* Nat0.convert *)

(* Euclidean division of a positive by a positive, by walking the dividend
 * down: each step adds one to the remainder, and the quotient goes up when
 * the remainder reaches the divisor. The divisor is a [Nat], so it is never
 * zero. The result is the pair of quotient and remainder.
 *)
Local Open Scope principia_product_scope.

Module div. (* Nat0.div *)

(* [Nat -> Nat -> Product Nat0 Nat0] *)
(* Nat0.div.nat *)
Fixpoint nat (dividend : Nat) (divisor : Nat) : Product Nat0 Nat0 :=
  match dividend with
  | Nat.One =>
      match divisor with
      | Nat.One         => ((+ Nat.One), 0)
      | Nat.Successor _ => (0, (+ Nat.One))
      end
  | Nat.Successor dividend' =>
      match nat dividend' divisor with
      | (quotient, remainder) =>
          match equal_to (++ remainder) (+ divisor) with
          | true  => ((++ quotient), 0)
          | false => (quotient, (++ remainder))
          end
      end
  end.

End div. (* Nat0.div *)

(* Zero is the one dividend [div.nat] cannot take, and it is handled here so
 * that [divide] and [modulo] are projections and nothing else.
 *)
(* Nat0.div *)
(* [Nat0 -> Nat -> Product Nat0 Nat0] *)
Definition div := fun (n : Nat0) (divisor : Nat) .
  match n with
  | 0          => (0, 0)
  | + dividend => div.nat dividend divisor
  end.

(* Nat0.divide *)
(* [Nat0 -> Nat -> Nat0] *)
Definition divide := fun (n : Nat0) (divisor : Nat) . pi_1 (div n divisor).

(* Nat0.modulo *)
(* [Nat0 -> Nat -> Nat0] *)
Definition modulo := fun (n : Nat0) (divisor : Nat) . pi_2 (div n divisor).

(* Both are always written in parentheses, so the dot that ends the token is
 * never next to the one that ends a command or separates a binder.
 *)
Notation "m /. n" := (divide m n) (only parsing)
  : principia_nat0_scope.
Notation "m %. n" := (modulo m n) (only parsing)
  : principia_nat0_scope.

Local Close Scope principia_product_scope.

Module append. (* Nat0.append *)

(* [n] with [bit] written after its lowest bit: [2n], or [2n + 1] when [bit]
 * is [true].
 *)
(* Nat0.append.bit *)
(* [Bool -> Nat0 -> Nat0] *)
Definition bit := fun (bit : Bool) (n : Nat0) .
  match bit with
  | true  => ++ (n + n)
  | false => n + n
  end.

End append. (* Nat0.append *)

(* [n] with its lowest bit dropped. *)
(* Nat0.halve *)
(* [Nat0 -> Nat0] *)
Definition halve := fun (n : Nat0) . n /. two.

Module shift. (* Nat0.shift *)

(* [n] with [k] 0s appended, [n * 2 ^ k]. *)
(* Nat0.shift.left *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition left := fun (n : Nat0) (k : Nat0) . n * (+ two) ^ k.

(* [n] with its [k] lowest bits dropped. *)
(* Nat0.shift.right *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition right := fun (n : Nat0) (k : Nat0) .
  match k with
  | 0    => n
  | + k' => n /. (two ^ k')%n
  end.

End shift. (* Nat0.shift *)

(* [d] divides [n] when some multiple of [d] is [n]. It is a partial order:
 * reflexive with [Positive Nat.One], transitive by multiplying the witnesses,
 * antisymmetric since [Nat.One] is the only unit.
 *)
(* Nat0.Divides *)
(* [Nat0 -> Nat0 -> Prop] *)
Definition Divides := fun (d : Nat0) (n : Nat0) .
  forsome (k : Nat0), d * k = n.

(* Nat0.Even *)
(* [Nat0 -> Prop] *)
Definition Even := fun (n : Nat0) . Divides (+ two) n.

(* Nat0.Odd *)
(* [Nat0 -> Prop] *)
Definition Odd := fun (n : Nat0) .
  forsome (k : Nat0), ((+ two) * k) + (+ Nat.One) = n.

(* [divides d n] decides [Divides d n]: zero divides zero alone, and a
 * positive [d] divides [n] when it leaves no remainder.
 *)
(* Nat0.divides *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition divides := fun (d : Nat0) (n : Nat0) .
  match d with
  | 0   => equal_to n 0
  | + p => equal_to (n %. p) 0
  end.

Module Euclid. (* Nat0.Euclid *)

Module with'. (* Nat0.Euclid.with' *)

(* Euclid's algorithm with fuel, so that it is structural and evaluates: each
 * call strips a [Successor]. From [gcd] the second argument never exceeds the
 * fuel, so at fuel [One] it is [+ One], and [+ q] is the right answer there.
 *)
(* Nat0.Euclid.with'.fuel *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Fixpoint fuel (bound : Nat) (a : Nat0) (b : Nat0) : Nat0 :=
  match b with
  | 0   => a
  | + q =>
      match bound with
      | Nat.One          => + q
      | Nat.Successor f' => fuel f' (+ q) (a %. q)
      end
  end.

End with'. (* Nat0.Euclid.with' *)

End Euclid. (* Nat0.Euclid *)

(* Greatest Common Divisor, [b]'s own magnitude serving as the fuel. *)
(* Nat0.gcd *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition gcd := fun (a : Nat0) (b : Nat0) .
  match b with
  | 0   => a
  | + q => Euclid.with'.fuel q a (+ q)
  end.

(* Least Common Multiple, [a] times [b] divided by their [gcd], and [0] when both are [0]. *)
(* Nat0.lcm *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition lcm := fun (a : Nat0) (b : Nat0) .
  match gcd a b with
  | 0   => 0
  | + g => a * (b /. g)
  end.

(* [a] and [b] share no divisor but one. *)
(* Nat0.Coprime *)
(* [Nat0 -> Nat0 -> Prop] *)
Definition Coprime := fun (a : Nat0) (b : Nat0) . gcd a b = + Nat.One.

(* Nat0.coprime *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition coprime := fun (a : Nat0) (b : Nat0) . equal_to (gcd a b) (+ Nat.One).

(* [p] is above one and divisible by one and itself alone. *)
(* Nat0.Prime *)
(* [Nat0 -> Prop] *)
Definition Prime := fun (p : Nat0) .
  (+ Nat.One) < p /\ forall (d : Nat0), Divides d p -> d = + Nat.One \/ d = p.

(* Trial division: whether one of the divisors [2] to [d + 1] divides [n]. *)
(* Nat0.trial *)
(* [Nat0 -> Nat -> Bool] *)
Fixpoint trial (n : Nat0) (d : Nat) : Bool :=
  match d with
  | Nat.One          => divides (+ two) n
  | Nat.Successor d' => Bool.or (divides (+ (Nat.Successor d)) n) (trial n d')
  end.

(* [n] has a divisor strictly between one and itself, which it names. *)
(* Nat0.Composite *)
(* [Nat0 -> Prop] *)
Definition Composite := fun (n : Nat0) .
  forsome (d : Nat0), (+ Nat.One) < d /\ d < n /\ Divides d n.

Module test. (* Nat0.test *)

(* Nat0.test.even *)
(* [Nat0 -> Bool] *)
Definition even := fun (n : Nat0) . divides (+ two) n.

(* Nat0.test.odd *)
(* [Nat0 -> Bool] *)
Definition odd := fun (n : Nat0) . equal_to (n %. two) (+ Nat.One).

(* Bit [i] of [n], [true] for 1, counted from 0 at the lowest bit. *)
(* Nat0.test.bit *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition bit := fun (n : Nat0) (i : Nat0) . test.odd (shift.right n i).

(* [d + 2] is prime when none of [2] to [d + 1] divides it. *)
(* Nat0.test.prime *)
(* [Nat0 -> Bool] *)
Definition prime := fun (n : Nat0) .
  match n with
  | 0                                   => false
  | + Nat.One                           => false
  | + (Nat.Successor Nat.One)           => true
  | + (Nat.Successor (Nat.Successor d)) => Bool.negate (trial n d)
  end.

(* Nat0.test.composite *)
(* [Nat0 -> Bool] *)
Definition composite := fun (n : Nat0) .
  match n with
  | 0                                   => false
  | + Nat.One                           => false
  | + (Nat.Successor Nat.One)           => false
  | + (Nat.Successor (Nat.Successor d)) => trial n d
  end.

End test. (* Nat0.test *)

(* What stands for the bits of [n] above the highest bit of [m]: [n] itself
 * where [keep] holds, and [0] where it does not.
 *)
(* Nat0.bitwise_rest *)
(* [Bool -> Nat0 -> Nat0] *)
Local Definition bitwise_rest := fun (keep : Bool) (n : Nat0) .
  match keep with
  | true  => n
  | false => 0
  end.

(* [op] on the bits of [m] and [n], from the lowest, one step for each unit
 * of [bound]; the last step takes [m] to have no bit above its lowest, so
 * the answer is right once [m] is at most [bound]. [and], [or] and [xor] are
 * this one function at three operations of [Bool].
 *)
(* Nat0.bitwise_with_fuel *)
(* [(Bool -> Bool -> Bool) -> Bool -> Nat -> Nat0 -> Nat0 -> Nat0] *)
Local Fixpoint bitwise_with_fuel (op : Bool -> Bool -> Bool) (keep : Bool) (bound : Nat)
  (m : Nat0) (n : Nat0) : Nat0 :=
  match m with
  | 0   => bitwise_rest keep n
  | + _ =>
      match bound with
      | Nat.One =>
          append.bit (op (test.bit m 0) (test.bit n 0)) (bitwise_rest keep (halve n))
      | Nat.Successor bound' =>
          append.bit (op (test.bit m 0) (test.bit n 0))
            (bitwise_with_fuel op keep bound' (halve m) (halve n))
      end
  end.

(* [op] on the bits of [m] and [n], [m + 1] serving as the fuel. *)
(* Nat0.bitwise *)
(* [(Bool -> Bool -> Bool) -> Bool -> Nat0 -> Nat0 -> Nat0] *)
Local Definition bitwise
  := fun (op : Bool -> Bool -> Bool) (keep : Bool) (m : Nat0) (n : Nat0) .
  bitwise_with_fuel op keep (successor m) m n.

Module and. (* Nat0.and *)

Module with'. (* Nat0.and.with' *)

(* Each bit the conjunction of the two; no bit of [n] stays above the highest
 * bit of [m].
 *)
(* Nat0.and.with'.fuel *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Definition fuel := bitwise_with_fuel Bool.and false.

End with'. (* Nat0.and.with' *)

End and. (* Nat0.and *)

(* [m] and [n] bit by bit, [m + 1] serving as the fuel. *)
(* Nat0.and *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition and := fun (m : Nat0) (n : Nat0) . and.with'.fuel (successor m) m n.

Notation "m && n" := (and m n) (only parsing)
  : principia_nat0_scope.

Module or. (* Nat0.or *)

Module with'. (* Nat0.or.with' *)

(* As [and.with'.fuel], each bit the disjunction of the two. *)
(* Nat0.or.with'.fuel *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Definition fuel := bitwise_with_fuel Bool.or true.

End with'. (* Nat0.or.with' *)

End or. (* Nat0.or *)

(* Nat0.or *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition or := fun (m : Nat0) (n : Nat0) . or.with'.fuel (successor m) m n.

Notation "m || n" := (or m n) (only parsing)
  : principia_nat0_scope.

Module xor. (* Nat0.xor *)

Module with'. (* Nat0.xor.with' *)

(* As [and.with'.fuel], each bit the exclusive disjunction of the two. *)
(* Nat0.xor.with'.fuel *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Definition fuel := bitwise_with_fuel Bool.xor true.

End with'. (* Nat0.xor.with' *)

End xor. (* Nat0.xor *)

(* Nat0.xor *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition xor := fun (m : Nat0) (n : Nat0) . xor.with'.fuel (successor m) m n.

Notation "m ^^ n" := (xor m n) (only parsing)
  : principia_nat0_scope.

(* The pair of Fibonacci numbers [p] and [p + 1], each step from the one
 * before, so that [p] steps compute both where the recurrence written out
 * would branch twice at every step.
 *)
(* Nat0.fibonacci_pair *)
(* [Nat -> Product Nat0 Nat0] *)
Fixpoint fibonacci_pair (p : Nat) : Product Nat0 Nat0 :=
  match p with
  | Nat.One          => (+ Nat.One, + Nat.One)%prod
  | Nat.Successor p' =>
      let r := fibonacci_pair p' in
      (Product.second r, Product.first r + Product.second r)%prod
  end.

(* The Fibonacci numbers, from [fibonacci 0 = 0] and [fibonacci 1 = 1]. *)
(* Nat0.fibonacci *)
(* [Nat0 -> Nat0] *)
Definition fibonacci := fun (n : Nat0) .
  match n with
  | 0   => 0
  | + p => Product.first (fibonacci_pair p)
  end.

Module positive. (* Nat0.positive *)

(* Nat0.positive.injectivity *)
Theorem injectivity
  : forall {m : Nat} {n : Nat}, (+ m) = + n -> m = n.
Proof.
  intros m n e.
  congru (fun (x : Nat0) . match x with | 0 => m | + y => y end), e |- e'.
  simpl in e'.
  ipso e'.
Qed.

Module order. (* Nat0.positive.order *)

(* Nat0.positive.order.embedding *)
Lemma embedding
  : forall (m : Nat) (n : Nat),
      LessThan (+ m) (+ n) <-> Nat.LessThan m n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    simpl ( _ < _ ) in h.
    match h with | k e end.
    simpl in e.
    let proof e' := positive.injectivity e.
    simpl ( _ < _ )%n in |- *.
    exists &k.
    ipso &e'.
  - intro h.
    simpl ( _ < _ )%n in h.
    match h with | k e end.
    simpl ( _ < _ ) in |- *.
    exists k.
    simpl in |- *.
    leibniz e in |- *.
    quod idem est.
Qed.

(* Nat0.positive.order.positivity *)
Theorem positivity : forall (n : Nat), 0 < (+ n).
Proof.
  intro n.
  simpl LessThan in |- *.
  exists &n.
  quod idem est.
Qed.

End order. (* Nat0.positive.order *)

End positive. (* Nat0.positive *)

Module incrementation. (* Nat0.incrementation *)

(* Nat0.incrementation.specification *)
Lemma specification : forall (n : Nat0), (++ n) = (+ Nat.One) + n.
Proof.
  intros n.
  match n with | | p end; simpl in |- *.
  - quod idem est.
  - quod idem est.
Qed.

(* Nat0.incrementation.injectivity *)
Theorem injectivity : forall {m : Nat0} {n : Nat0}, (++ m) = ++ n -> m = n.
Proof.
  intros m n e.
  match &m with | | p end; match &n with | | q end; simpl in &e.
  - quod idem est.
  - simpl Nat.increment in &e.
    let proof e' := positive.injectivity &e.
    ex &e' quodlibet.
  - simpl Nat.increment in &e.
    let proof e' := positive.injectivity &e.
    ex &e' quodlibet.
  - simpl Nat.increment in &e.
    let proof e' := Nat.successor.injectivity (positive.injectivity &e).
    leibniz &e' in |- *.
    quod idem est.
Qed.

Module order. (* Nat0.incrementation.order *)

(* Nat0.incrementation.order.extensivity *)
Theorem extensivity : forall (n : Nat0), n < ++ n.
Proof.
  intros n.
  simpl ( _ < _ ) in |- *.
  exists Nat.One.
  match &n with | | p end; simpl in |- *.
  - quod idem est.
  - leibniz (Nat.addition.commutativity &p Nat.One) in |- *.
    quod idem est.
Qed.

(* Nat0.incrementation.order.positivity *)
Theorem positivity : forall (n : Nat0), 0 < ++ n.
Proof.
  intros n.
  simpl ( _ < _ ) in |- *.
  match &n with | | p end.
  - exists Nat.One.
    quod idem est.
  - exists (Nat.increment &p).
    quod idem est.
Qed.

End order. (* Nat0.incrementation.order *)

End incrementation. (* Nat0.incrementation *)

Module addition. (* Nat0.addition *)

(* Nat0.addition.associativity *)
Theorem associativity
  : forall (l : Nat0) (m : Nat0) (n : Nat0),
    (l + m) + n = l + (m + n).
Proof.
  intros l m n.
  match l with
  |
  | l'
  end.
  - quod idem est.
  - match m with
    |
    | m'
    end.
    + quod idem est.
    + match n with
      |
      | n'
      end.
      * quod idem est.
      * simpl in |- *.
        leibniz (Nat.addition.associativity l' m' n') in |- *.
        quod idem est.
Qed.

(* Nat0.addition.commutativity *)
Theorem commutativity
  : forall (m : Nat0) (n : Nat0), m + n = n + m.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - simpl in |- *.
    leibniz (Nat.addition.commutativity m' n') in |- *.
    quod idem est.
Qed.

Module left. (* Nat0.addition.left *)

(* Nat0.addition.left.identity *)
Theorem identity : forall (n : Nat0), 0 + n = n.
Proof.
  intro n.
  quod idem est.
Qed.

(* Nat0.addition.left.cancellation *)
Theorem cancellation
  : forall {n : Nat0} {m : Nat0} {k : Nat0},
      n + m = n + k -> m = k.
Proof.
  intros n m k.
  match n with | | n' end.
  - simpl in |- *.
    intro e.
    ipso e.
  - match m with | | m' end; match k with | | k' end.
    + intro e.
      quod idem est.
    + simpl in |- *.
      intro e.
      let proof e
        := symm (positive.injectivity e).
      leibniz
        (Nat.addition.commutativity n' k') in e.
      let proof h
        := Nat.addition.identity.absence k' n'.
      simpl (~ _) in h.
      modus ponens h, e |- falso.
      ex falso quodlibet.
    + simpl in |- *.
      intro e.
      let proof e
        := positive.injectivity e.
      leibniz
        (Nat.addition.commutativity n' m') in e.
      let proof h
        := Nat.addition.identity.absence m' n'.
      simpl (~ _) in h.
      modus ponens h, e |- falso.
      ex falso quodlibet.
    + simpl in |- *.
      intro e.
      let proof e
        := positive.injectivity e.
      let proof e
        := Nat.addition.left.cancellation e.
      leibniz e in |- *.
      quod idem est.
Qed.

(* Nat0.addition.left.commutativity *)
Lemma commutativity
  : forall (l : Nat0) (m : Nat0) (n : Nat0),
      l + (m + n) = m + (l + n).
Proof.
  intros l m n.
  leibniz (addition.commutativity l (m + n)) in |- *.
  leibniz (addition.associativity m n l)     in |- *.
  leibniz (addition.commutativity n l)       in |- *.
  quod idem est.
Qed.

End left. (* Nat0.addition.left *)

Module right. (* Nat0.addition.right *)

(* Nat0.addition.right.identity *)
Theorem identity : forall (n : Nat0), n + 0 = n.
Proof.
  intro n.
  leibniz (addition.commutativity &n 0) in |- *.
  ipso (addition.left.identity &n).
Qed.

(* Nat0.addition.right.cancellation *)
Theorem cancellation
  : forall {m : Nat0} {k : Nat0} {n : Nat0},
      m + n = k + n -> m = k.
Proof.
  intros m k n e.
  leibniz (addition.commutativity m n) in e.
  leibniz (addition.commutativity k n) in e.
  ipso (addition.left.cancellation e).
Qed.

Module identity. (* Nat0.addition.right.identity *)

(* Nat0.addition.right.identity.absence *)
Lemma absence
  : forall (m : Nat0) (n : Nat), ~ (m + (+ n) = 0).
Proof.
  intros m n.
  simpl (~ _) in |- *.
  match m with | | m' end.
  - simpl in |- *.
    intro e.
    ex e quodlibet.
  - simpl in |- *.
    intro e.
    ex e quodlibet.
Qed.

End identity. (* Nat0.addition.right.identity *)

Module order. (* Nat0.addition.right.order *)

(* Nat0.addition.right.order.extensivity *)
Theorem extensivity
  : forall (m : Nat0) (n : Nat0), n <= m + n.
Proof.
  intros m n.
  simpl ( _ <= _ ) in |- *.
  match m with
  |
  | m'
  end.
  - simpl in |- *.
    ipso (disjoin (refl n), _).
  - lemma facto : &n < (+ &m') + &n.
    {
      simpl ( _ < _ ) in |- *.
      exists m'.
      ipso (addition.commutativity n (+ m')).
    }
    ipso (disjoin _, facto).
Qed.

(* Nat0.addition.right.order.positivity *)
Theorem positivity
  : forall (n : Nat0) (k : Nat), 0 < n + (+ k).
Proof.
  intros n k.
  simpl ( _ < _ ) in |- *.
  match n with
  |
  | n'
  end.
  - simpl in |- *.
    exists k.
    quod idem est.
  - simpl in |- *.
    exists (n' + k)%n.
    quod idem est.
Qed.

End order. (* Nat0.addition.right.order *)

End right. (* Nat0.addition.right *)

(* Nat0.addition.identity *)
Theorem identity
  : forall (n : Nat0), (0 + n = n) /\ (n + 0 = n).
Proof.
  intro n.
  divide et impera.
  - ipso (addition.left.identity &n).
  - ipso (addition.right.identity &n).
Qed.

(* Nat0.addition.cancellativity *)
Theorem cancellativity
  : forall (m : Nat0) (n : Nat0) (k : Nat0),
    (m + n = m + k -> n = k) /\ (m + n = k + n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m k n).
Qed.

(* Nat0.addition.interchange *)
Theorem interchange
  : forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
      (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  intros a b c d.
  leibniz (addition.associativity a b (c + d)) in |- *.
  leibniz (addition.left.commutativity b c d)  in |- *.
  leibniz (addition.associativity a c (b + d)) in |- *.
  quod idem est.
Qed.

(* Nat0.addition.conicality *)
Theorem conicality
  : forall (m : Nat0) (n : Nat0), m + n = 0 -> m = 0 /\ n = 0.
Proof.
  intros m n e.
  match m with | | m' end; match n with | | n' end; simpl in e.
  - divide et impera.
    + quod idem est.
    + quod idem est.
  - ex e quodlibet.
  - ex e quodlibet.
  - ex e quodlibet.
Qed.

Module order. (* Nat0.addition.order *)

Module strict. (* Nat0.addition.order.strict *)

(* "Strict" names the order preserved, not a direction: a strictly monotone
 * function carries [<] to [<] (equality excluded), a monotone one [<=] to
 * [<=].
 *)
(* Nat0.addition.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Nat0) (m : Nat0) (n : Nat0), m < n -> k + m < k + n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  simpl ( _ < _ ) in |- *.
  exists d.
  leibniz (addition.associativity k m (+ d)) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

(* Nat0.addition.order.strict.cancellation *)
Theorem cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0), k + m < k + n -> m < n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  leibniz (addition.associativity k m (+ d)) in e.
  simpl ( _ < _ ) in |- *.
  exists d.
  ipso (addition.left.cancellation e).
Qed.

End strict. (* Nat0.addition.order.strict *)

(* Nat0.addition.order.monotonicity *)
Theorem monotonicity
  : forall (k : Nat0) (m : Nat0) (n : Nat0), m <= n -> k + m <= k + n.
Proof.
  intros k m n h.
  simpl ( _ <= _ ) in h.
  match h with | e | lt end.
  - leibniz e in |- *.
    simpl ( _ <= _ ) in |- *.
    ipso (disjoin (refl (k + n)), _).
  - simpl ( _ <= _ ) in |- *.
    ipso (disjoin _, (addition.order.strict.monotonicity k m n &lt)).
Qed.

(* Nat0.addition.order.cancellation *)
Theorem cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0), k + m <= k + n -> m <= n.
Proof.
  intros k m n h.
  simpl ( _ <= _ ) in &h |- *.
  match &h with | same | smaller end.
  - ipso (disjoin (addition.left.cancellation &same), _).
  - ipso (disjoin _, (addition.order.strict.cancellation &k &m &n &smaller)).
Qed.

(* Both sums move up by the two gaps, the gap of [a + b] below [c + d] being their sum. *)
(* Nat0.addition.order.accumulation *)
Theorem accumulation
  : forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0), a <= c -> b <= d -> a + b <= c + d.
Proof.
  intros a b c d hac hbd.
  simpl ( _ <= _ ) in &hac, &hbd |- *.
  match &hac with | ac | ac end.
  - match &hbd with | bd | bd end.
    + leibniz &ac, &bd in |- *.
      ipso (disjoin (refl (&c + &d)), _).
    + leibniz &ac in |- *.
      ipso (disjoin _, (addition.order.strict.monotonicity &c &b &d &bd)).
  - match &hbd with | bd | bd end.
    + leibniz &bd, (addition.commutativity &a &d), (addition.commutativity &c &d) in |- *.
      ipso (disjoin _, (addition.order.strict.monotonicity &d &a &c &ac)).
    + lemma strict : &a + &b < &c + &d.
      {
        simpl ( _ < _ ) in &ac, &bd |- *.
        match &ac with | p ep end.
        match &bd with | q eq end.
        exists (Nat.add &q &p).
        lemma sum : Positive (Nat.add &q &p) = Positive &q + Positive &p.
        {
          quod idem est.
        }
        euclid &a + &b + Positive (Nat.add &q &p)
          = &a + &b + (Positive &q + Positive &p)   per &sum
          = &a + &b + Positive &q + Positive &p
              per addition.associativity (&a + &b) (Positive &q) (Positive &p)
          = &a + (&b + Positive &q) + Positive &p   per addition.associativity &a &b (Positive &q)
          = &a + &d + Positive &p                   per &eq
          = &d + &a + Positive &p                   per addition.commutativity &a &d
          = &d + (&a + Positive &p)                 per addition.associativity &d &a (Positive &p)
          = &d + &c                                 per &ep
          = &c + &d                                 per addition.commutativity &d &c.
      }
      ipso (disjoin _, &strict).
Qed.

End order. (* Nat0.addition.order *)

End addition. (* Nat0.addition *)

Module multiplication. (* Nat0.multiplication *)

(* Nat0.multiplication.commutativity *)
Theorem commutativity
  : forall (m : Nat0) (n : Nat0), m * n = n * m.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - simpl in |- *.
    leibniz (Nat.multiplication.commutativity m' n') in |- *.
    quod idem est.
Qed.

(* Nat0.multiplication.associativity *)
Theorem associativity
  : forall (l : Nat0) (m : Nat0) (n : Nat0), (l * m) * n = l * (m * n).
Proof.
  intros l m n.
  match l with | | l' end.
  - quod idem est.
  - match m with | | m' end.
    + quod idem est.
    + match n with | | n' end.
      * quod idem est.
      * simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
Qed.

(* Nat0.multiplication.annihilation *)
Theorem annihilation
  : forall (n : Nat0), (0 * n = 0) /\ (n * 0 = 0).
Proof.
  intros n.
  divide et impera.
  - quod idem est.
  - leibniz (multiplication.commutativity n 0) in |- *.
    quod idem est.
Qed.

(* Nat0.multiplication.integrality *)
Theorem integrality
  : forall (m : Nat0) (n : Nat0), m * n = 0 -> m = 0 \/ n = 0.
Proof.
  intros m n e.
  match m with | | m' end.
  - ipso (disjoin (refl 0), _).
  - match n with | | n' end.
    + ipso (disjoin _, (refl 0)).
    + ex e quodlibet.
Qed.

(* Nat0.multiplication.interchange *)
Theorem interchange
  : forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0), (a * b) * (c * d) = (a * c) * (b * d).
Proof.
  intros a b c d.
  euclid (&a * &b) * (&c * &d)
    = &a * (&b * (&c * &d))   per multiplication.associativity &a &b (&c * &d)
    = &a * ((&b * &c) * &d)   per multiplication.associativity &b &c &d
    = &a * ((&c * &b) * &d)   per multiplication.commutativity &b &c
    = &a * (&c * (&b * &d))   per multiplication.associativity &c &b &d
    = (&a * &c) * (&b * &d)   per multiplication.associativity &a &c (&b * &d).
Qed.

Module left. (* Nat0.multiplication.left *)

(* Nat0.multiplication.left.identity *)
Lemma identity : forall (n : Nat0), (+ Nat.One) * n = n.
Proof.
  intros n.
  match n with | | n' end.
  - quod idem est.
  - quod idem est.
Qed.

(* Nat0.multiplication.left.commutativity *)
Theorem commutativity : forall (a : Nat0) (b : Nat0) (c : Nat0), a * (b * c) = b * (a * c).
Proof.
  intros a b c.
  euclid &a * (&b * &c)
    = (&a * &b) * &c   per multiplication.associativity &a &b &c
    = (&b * &a) * &c   per multiplication.commutativity &a &b
    = &b * (&a * &c)   per multiplication.associativity &b &a &c.
Qed.

(* A positive factor is [+ c], and [c * p = c * q] in [Nat] gives [p = q]. *)
(* Nat0.multiplication.left.cancellation *)
Theorem cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0), 0 < k -> k * m = k * n -> m = n.
Proof.
  intros k m n h e.
  match &k with | | c end.
  - match &h with | d f end.
    ex &f quodlibet.
  - match &m with | | p end; match &n with | | q end.
    + quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + simpl in &e.
      let proof g := positive.injectivity &e.
      leibniz (Nat.multiplication.left.cancellation &g) in |- *.
      quod idem est.
Qed.

(* Nat0.multiplication.left.doubling *)
Theorem doubling : forall (n : Nat0), (+ two) * n = n + n.
Proof.
  intro n.
  match &n with | | q end.
  - quod idem est.
  - quod idem est.
Qed.

Module distributivity. (* Nat0.multiplication.left.distributivity *)

Module over. (* Nat0.multiplication.left.distributivity.over *)

(* Nat0.multiplication.left.distributivity.over.addition *)
Theorem addition
  : forall (l : Nat0) (m : Nat0) (n : Nat0),
      l * (m + n) = (l * m) + (l * n).
Proof.
  intros l m n.
  match l with
  |
  | l'
  end.
  - quod idem est.
  - match m with
    |
    | m'
    end.
    + quod idem est.
    + match n with
      |
      | n'
      end.
      * quod idem est.
      * simpl in |- *.
        leibniz (Nat
          .multiplication
          .left
          .distributivity.over.addition l' m' n') in |- *.
        quod idem est.
Qed.

End over. (* Nat0.multiplication.left.distributivity.over *)

End distributivity. (* Nat0.multiplication.left.distributivity *)

Module order. (* Nat0.multiplication.left.order *)

Module strict. (* Nat0.multiplication.left.order.strict *)

(* Nat0.multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Nat) (m : Nat0) (n : Nat0),
      m < n -> (+ k) * m < (+ k) * n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  symm in e.
  simpl ( _ < _ ) in |- *.
  exists (k * d)%n.
  match m with
  |
  | m'
  end.
  - simpl in e.
    leibniz e in |- *.
    quod idem est.
  - simpl in e.
    leibniz e in |- *.
    simpl in |- *.
    leibniz (Nat
      .multiplication
      .left
      .distributivity.over.addition k m' d) in |- *.
    quod idem est.
Qed.

(* A zero factor or a zero [n] leaves nothing below [k * n]; for positive
 * [m] and [n] the order of [c * p] and [c * q] in [Nat] is that of [p] and [q].
 *)
(* Nat0.multiplication.left.order.strict.cancellation *)
Theorem cancellation : forall (k : Nat0) (m : Nat0) (n : Nat0), k * m < k * n -> m < n.
Proof.
  intros k m n l.
  match &k with | | c end.
  - match &l with | d e end.
    ex &e quodlibet.
  - match &m with | | p end; match &n with | | q end.
    + match &l with | d e end.
      ex &e quodlibet.
    + ipso (positive.order.positivity &q).
    + match &l with | d e end.
      ex &e quodlibet.
    + simpl mul in &l.
      let proof u := modus aequans (positive.order.embedding (&c * &p)%n (&c * &q)%n), &l.
      lemma below : (&p < &q)%n.
      {
        match (Nat.order.strict.trichotomy &p &q) with | less | rest end.
        - ipso &less.
        - match &rest with | same | greater end.
          + leibniz &same in &u.
            ex (Nat.order.strict.irreflexivity _ &u) quodlibet.
          + let proof up := Nat.multiplication.left.order.monotonicity &c &q &p &greater.
            ex (Nat.order.strict.irreflexivity _ (Nat.order.strict.transitivity &u &up))
              quodlibet.
      }
      ipso (modus aequans (positive.order.embedding &p &q), &below).
Qed.

End strict. (* Nat0.multiplication.left.order.strict *)

(* Nat0.multiplication.left.order.monotonicity *)
Theorem monotonicity
  : forall (k : Nat0) (m : Nat0) (n : Nat0), m <= n -> k * m <= k * n.
Proof.
  intros k m n h.
  simpl ( _ <= _ ) in &h |- *.
  match &h with | same | smaller end.
  - leibniz &same in |- *.
    ipso (disjoin (refl (&k * &n)), _).
  - match &k with | | c end.
    + match (multiplication.annihilation &m) with | zm _ end.
      match (multiplication.annihilation &n) with | zn _ end.
      leibniz &zm, &zn in |- *.
      ipso (disjoin (refl 0), _).
    + ipso (disjoin _, (multiplication.left.order.strict.monotonicity &c &m &n &smaller)).
Qed.

(* Nat0.multiplication.left.order.cancellation *)
Theorem cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0), 0 < k -> k * m <= k * n -> m <= n.
Proof.
  intros k m n h l.
  simpl ( _ <= _ ) in &l |- *.
  match &l with | same | less end.
  - ipso (disjoin (multiplication.left.cancellation &k &m &n &h &same), _).
  - ipso (disjoin _, (multiplication.left.order.strict.cancellation &k &m &n &less)).
Qed.

End order. (* Nat0.multiplication.left.order *)

End left. (* Nat0.multiplication.left *)

Module right. (* Nat0.multiplication.right *)

(* Nat0.multiplication.right.identity *)
Lemma identity : forall (m : Nat0), m * (+ Nat.One) = m.
Proof.
  intros m.
  match m with | | m' end.
  - quod idem est.
  - simpl in |- *.
    leibniz (Nat.multiplication.commutativity m' Nat.One) in |- *.
    quod idem est.
Qed.

(* Nat0.multiplication.right.doubling *)
Theorem doubling : forall (n : Nat0), n * (+ two) = n + n.
Proof.
  intro n.
  leibniz (multiplication.commutativity &n (+ two)) in |- *.
  ipso (multiplication.left.doubling &n).
Qed.

Module distributivity. (* Nat0.multiplication.right.distributivity *)

Module over. (* Nat0.multiplication.right.distributivity.over *)

(* Nat0.multiplication.right.distributivity.over.addition *)
Theorem addition
  : forall (l : Nat0) (m : Nat0) (n : Nat0),
      (m + n) * l = (m * l) + (n * l).
Proof.
  intros l m n.
  leibniz (multiplication.commutativity (m + n) l) in |- *.
  leibniz (multiplication.left.distributivity.over.addition l m n) in |- *.
  leibniz (multiplication.commutativity l m) in |- *.
  leibniz (multiplication.commutativity l n) in |- *.
  quod idem est.
Qed.

End over. (* Nat0.multiplication.right.distributivity.over *)

End distributivity. (* Nat0.multiplication.right.distributivity *)

Module order. (* Nat0.multiplication.right.order *)

(* Nat0.multiplication.right.order.extensivity *)
Theorem extensivity
  : forall (k : Nat) (n : Nat0), n <= (+ k) * n.
Proof.
  intros k n.
  simpl ( _ <= _ ) in |- *.
  match n with
  |
  | p
  end.
  - simpl in |- *.
    ipso (disjoin (refl 0), _).
  - match k with
    |
    | k'
    end.
    + simpl in |- *.
      ipso (disjoin (refl (+ p)), _).
    + lemma facto
      : (+ &p) < (+ Nat.Successor &k') * (+ &p).
      {
        simpl ( _ < _ ) in |- *.
        exists (k' * p)%n.
        quod idem est.
      }
      ipso (disjoin _, facto).
Qed.

End order. (* Nat0.multiplication.right.order *)

End right. (* Nat0.multiplication.right *)

(* Nat0.multiplication.identity *)
Theorem identity
  : forall (n : Nat0), ((+ Nat.One) * n = n) /\ (n * (+ Nat.One) = n).
Proof.
  intros n.
  divide et impera.
  - ipso (multiplication.left.identity  n).
  - ipso (multiplication.right.identity n).
Qed.

Module distributivity. (* Nat0.multiplication.distributivity *)

Module over. (* Nat0.multiplication.distributivity.over *)

(* Nat0.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Nat0) (y : Nat0) (z : Nat0),
      (x * (y + z) = (x * y) + (x * z)) /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - let proof facto := multiplication
      .left
      .distributivity.over.addition x y z.
    ipso facto.
  - let proof facto := multiplication
      .right
      .distributivity.over.addition x y z.
    ipso facto.
Qed.

End over. (* Nat0.multiplication.distributivity.over *)

End distributivity. (* Nat0.multiplication.distributivity *)

End multiplication. (* Nat0.multiplication *)

Module exponentiation. (* Nat0.exponentiation *)

Module addition. (* Nat0.exponentiation.addition *)

(* Nat0.exponentiation.addition.homomorphism *)
Theorem homomorphism
  : forall (m : Nat0) (a : Nat0) (b : Nat0), m ^ (a + b) = m ^ a * m ^ b.
Proof.
  lemma split
    : forall (x : Nat) (i : Nat) (j : Nat), (x ^ (i + j) = x ^ i * x ^ j)%n.
  {
    intros x i j.
    match i with | | i' by IH end per Nat.induction.
    -
      quod idem est.
    -
      simpl in |- *.
      leibniz &IH, <- (Nat.multiplication.associativity &x (&x ^ &i')%n (&x ^ &j)%n) in |- *.
      quod idem est.
  }
  intros m a b.
  match &m with | | x end; match &a with | | p end; match &b with | | q end.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.multiplication.right.identity (&x ^ &p)%n) in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (&split &x &p &q) in |- *.
    quod idem est.
Qed.

End addition. (* Nat0.exponentiation.addition *)

End exponentiation. (* Nat0.exponentiation *)

Module order. (* Nat0.order *)

Module strict. (* Nat0.order.strict *)

(* Nat0.order.strict.irreflexivity *)
Theorem irreflexivity : forall (n : Nat0), ~ (n < n).
Proof.
  intros n.
  simpl (~ _) in |- *.
  intro h.
  simpl ( _ < _ ) in h.
  match h with | k e end.
  match n with | | n' end; simpl in e.
  - ex e quodlibet.
  - let proof e
      := positive.injectivity e.
    leibniz
      (Nat.addition.commutativity n' k) in e.
    let proof i
      := Nat.addition.identity.absence k n'.
    simpl (~ _) in i.
    modus ponens i, e |- falso.
    ex falso quodlibet.
Qed.

(* Nat0.order.strict.transitivity *)
Theorem transitivity
  : forall {l : Nat0} {m : Nat0} {n : Nat0}, l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  simpl ( _ < _ ) in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl ( _ < _ ) in |- *.
  exists (k1 + k2)%n.
  symm in e1, e2.
  leibniz e2, e1 in |- *.
  leibniz (addition.associativity l (+ k1) (+ k2)) in |- *.
  quod idem est.
Qed.

(* Nat0.order.strict.distinction *)
Theorem distinction : forall {m : Nat0} {n : Nat0}, m < n -> ~ (m = n).
Proof.
  intros m n s.
  simpl (~ _) in |- *.
  intro e.
  leibniz &e in &s.
  ex (order.strict.irreflexivity &n &s) quodlibet.
Qed.

Module zero. (* Nat0.order.strict.zero *)

(* Nat0.order.strict.zero.accessibility *)
Lemma accessibility : Accessible (<) 0.
Proof.
  lemma below
  : forall (y : Nat0), (y < 0) -> Accessible (<) y.
  {
    intros y h.
    match h with | k e end.
    match y with
    |
    | q
    end; ex e quodlibet.
  }
  ipso (Accessible.introduction &below).
Defined.

End zero. (* Nat0.order.strict.zero *)

(* Every [Accessible.introduction] below is built outright, never carried
 * along an equation that a lemma proves, and the proof ends in [Defined]:
 * a descent on [<] then reduces in Rocq, the facts about [<] it passes on
 * being only ever handed along, never taken apart.
 *)
(* Nat0.order.strict.wellfoundedness *)
Theorem wellfoundedness : forall (n : Nat0), Accessible (<) n.
Proof.
  lemma empty : forall (z : Nat0) (y : Nat0), z < y -> y < (+ Nat.One) -> Falsum.
  {
    intros z y s h.
    simpl ( _ < _ ) in &s, &h.
    match &s with | k1 e1 end.
    match &h with | k2 e2 end.
    match &y with | | q end.
    - match &z with | | z' end; ex &e1 quodlibet.
    - simpl in &e2.
      let proof falso := positive.injectivity &e2.
      match &q with | | q' end; ex &falso quodlibet.
  }
  lemma narrowing
    : forall (z : Nat0) (y : Nat0) (p : Nat), z < y -> y < (+ Nat.Successor p) -> z < (+ p).
  {
    intros z y p s h.
    simpl ( _ < _ ) in &h.
    match &h with | k e end.
    match &y with | | q end.
    - simpl ( _ < _ ) in &s.
      match &s with | k' e' end.
      match &z with | | z' end; ex &e' quodlibet.
    - simpl in &e.
      let proof e := positive.injectivity &e.
      leibniz (Nat.addition.commutativity &q &k) in &e.
      match &k with | | k' end.
      + simpl in &e.
        let proof e := Nat.successor.injectivity &e.
        leibniz &e in &s.
        ipso &s.
      + simpl in &e.
        let proof e := Nat.successor.injectivity &e.
        lemma smaller : (+ &q) < (+ &p).
        {
          simpl ( _ < _ ) in |- *.
          exists &k'.
          simpl in |- *.
          leibniz (Nat.addition.commutativity &q &k') in |- *.
          leibniz &e in |- *.
          quod idem est.
        }
        ipso (order.strict.transitivity &s &smaller).
  }
  lemma below : forall (p : Nat) (y : Nat0), y < (+ p) -> Accessible (<) y.
  {
    intro p.
    match &p with | | p' by IH end per Nat.induction.
    - intros y h.
      ipso
        (Accessible.introduction
          (fun (z : Nat0) (s : z < &y) .
            match &empty z &y s &h return Accessible (<) z with end)).
    - intros y h.
      ipso
        (Accessible.introduction
          (fun (z : Nat0) (s : z < &y) . &IH z (&narrowing z &y &p' s &h))).
  }
  intros n.
  match &n with | | p end.
  - ipso order.strict.zero.accessibility.
  - ipso (Accessible.introduction (fun (z : Nat0) (s : z < (+ &p)) . &below &p z s)).
Defined.

End strict. (* Nat0.order.strict *)

(* Nat0.order.discreteness *)
Theorem discreteness
  : forall (m : Nat0) (n : Nat0),
      m < n + (+ Nat.One) <-> m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    simpl ( _ < _ )  in h.
    simpl ( _ <= _ ) in |- *.
    match h with | k e end.
    match k with | | k' end.
    + ipso (disjoin (addition.right.cancellation e), _).
    + lemma facto : &m < &n.
      {
        simpl ( _ < _ ) in |- *.
        exists k'.
        let proof e : m + ((+ Nat.One) + (+ k')) = n + (+ Nat.One) := &e.
        leibniz
          -> (addition.commutativity (+ Nat.One) (+ k'))
          in e.
        leibniz
          <- (addition.associativity m (+ k') (+ Nat.One))
          in e.
        ipso (addition.right.cancellation e).
      }
      ipso (disjoin _, facto).
  - intro h.
    simpl ( _ <= _ ) in h.
    simpl ( _ < _ )  in |- *.
    match h with | e | lt end.
    + exists Nat.One.
      leibniz e in |- *.
      quod idem est.
    + simpl ( _ < _ ) in lt.
      match &lt with
      | k e
      end.
      exists (Nat.Successor k).
      lemma facto
      : &m + ((+ Nat.One) + (+ &k)) = &n + (+ Nat.One).
      {
        leibniz
          -> (addition.commutativity (+ Nat.One) (+ k))
          in |- *.
        leibniz
          <- (addition.associativity m (+ k) (+ Nat.One))
          in |- *.
        leibniz
          -> e
          in |- *.
        quod idem est.
      }
      ipso facto.
Qed.

(* Doubling keeps a strict order with one to spare: below [n + n] there is
 * room for the successor of [m + m].
 *)
(* Nat0.order.doubling *)
Theorem doubling : forall (m : Nat0) (n : Nat0), m < n -> ++ (m + m) < n + n.
Proof.
  intros m n h.
  lemma raised : (++ &m) < &n + (+ Nat.One).
  {
    leibniz (incrementation.specification &m), (addition.commutativity &n (+ Nat.One)) in |- *.
    ipso (addition.order.strict.monotonicity (+ Nat.One) &m &n &h).
  }
  let proof step := modus aequans (order.discreteness (++ &m) &n), &raised.
  lemma split : ++ (&m + &m) = &m + (++ &m).
  {
    leibniz
      (incrementation.specification (&m + &m)),
      (incrementation.specification &m),
      <- (addition.associativity (+ Nat.One) &m &m)
      in |- *.
    ipso (addition.commutativity ((+ Nat.One) + &m) &m).
  }
  leibniz &split in |- *.
  let proof upper := addition.order.strict.monotonicity &n &m &n &h.
  leibniz (addition.commutativity &n &m) in &upper.
  simpl ( _ <= _ ) in &step.
  match &step with | same | smaller end.
  - leibniz &same in |- *.
    ipso &upper.
  - ipso
      (order.strict.transitivity
        (addition.order.strict.monotonicity &m (++ &m) &n &smaller)
        &upper).
Qed.

(* Nat0.order.bottom *)
Theorem bottom : forall (n : Nat0), 0 <= n.
Proof.
  intros n.
  match &n with | | p end.
  - ipso (disjoin (refl 0), _).
  - lemma facto : 0 < (+ &p).
    {
      simpl LessThan in |- *.
      exists &p.
      quod idem est.
    }
    ipso (disjoin _, &facto).
Qed.

(* A gap of one closes the order, a wider gap leaves [m + 1] below [n]. *)
(* Nat0.order.succession *)
Theorem succession
  : forall (m : Nat0) (n : Nat0), m < n -> m + (+ Nat.One) <= n.
Proof.
  intros m n h.
  simpl LessThan in &h.
  match &h with | k e end.
  simpl ( _ <= _ ) in |- *.
  match &k with | One | Successor k' end.
  - ipso (disjoin &e, _).
  - lemma facto : &m + (+ Nat.One) < &n.
    {
      simpl LessThan in |- *.
      exists &k'.
      lemma successor : (+ Nat.One) + (+ &k') = + (Nat.Successor &k').
      {
        quod idem est.
      }
      leibniz (addition.associativity &m (+ Nat.One) (+ &k')), &successor in |- *.
      ipso &e.
    }
    ipso (disjoin _, &facto).
Qed.

Module positional. (* Nat0.order.positional *)

(* [k * q + r] stays below [k * (q + 1)], which is at most [k * b]. *)
(* Nat0.order.positional.boundedness *)
Theorem boundedness
  : forall (k : Nat0) (q : Nat0) (b : Nat0) (r : Nat0), q < b -> r < k -> k * q + r < k * b.
Proof.
  intros k q b r hq hr.
  let proof step := addition.order.strict.monotonicity (&k * &q) &r &k &hr.
  match (multiplication.distributivity.over.addition &k &q (+ Nat.One)) with | spread _ end.
  leibniz (multiplication.right.identity &k) in &spread.
  leibniz <- &spread in &step.
  let proof next :=
    multiplication.left.order.monotonicity &k (&q + (+ Nat.One)) &b (order.succession &q &b &hq).
  match &next with | same | smaller end.
  - leibniz &same in &step.
    ipso &step.
  - ipso (order.strict.transitivity &step &smaller).
Qed.

(* Nat0.order.positional.monotonicity *)
Theorem monotonicity
  : forall (k : Nat0) (q1 : Nat0) (r1 : Nat0) (q2 : Nat0) (r2 : Nat0),
      q1 < q2 -> r1 < k -> k * q1 + r1 < k * q2 + r2.
Proof.
  intros k q1 r1 q2 r2 hq hr.
  let proof below := order.positional.boundedness &k &q1 &q2 &r1 &hq &hr.
  let proof wider := addition.right.order.extensivity &r2 (&k * &q2).
  leibniz (addition.commutativity &r2 (&k * &q2)) in &wider.
  match &wider with | same | larger end.
  - leibniz &same in &below.
    ipso &below.
  - ipso (order.strict.transitivity &below &larger).
Qed.

End positional. (* Nat0.order.positional *)

End order. (* Nat0.order *)

Module comparison. (* Nat0.comparison *)

(* Nat0.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (m : Nat0) (n : Nat0),
      compare m n = Comparison.transpose (compare n m).
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - simpl in |- *.
    ipso (Nat.comparison.antisymmetry m' n').
Qed.

Module strict. (* Nat0.comparison.strict *)

(* Nat0.comparison.strict.specification *)
Lemma specification
  : forall (m : Nat0) (n : Nat0), compare m n = Comparison.Less <-> m < n.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end; divide et impera.

  - simpl in |- *.
    intro e.
    ex e quodlibet.

  - intro h.
    let proof i := order.strict.irreflexivity 0.
    simpl (~ _) in i.
    modus ponens i, h |- f.
    ex f quodlibet.

  - intro e.
    simpl ( _ < _ ) in |- *.
    exists n'.
    quod idem est.

  - intro h.
    quod idem est.

  - simpl in |- *.
    intro e.
    ex e quodlibet.

  - intro h.
    simpl ( _ < _ ) in h.
    match h with | k e end.
    ex e quodlibet.

  - simpl in |- *.
    intro e.
    let proof facto := modus aequans
      (positive.order.embedding m' n'),
      (Nat.comparison.strict.forward.specification e).
    ipso facto.

  - intro h.
    simpl in |- *.
    modus aequans (positive.order.embedding m' n'), h |- lt.
    let proof facto
      := Nat.comparison.strict.backward.specification &lt.
    ipso facto.
Qed.

End strict. (* Nat0.comparison.strict *)

Module equality. (* Nat0.comparison.equality *)

(* Nat0.comparison.equality.specification *)
Lemma specification
  : forall (m : Nat0) (n : Nat0), (compare m n = Comparison.Equal) <-> m = n.
Proof.
  intros m n.
  divide et impera.
  - intro e.
    match m with | | m' end ; match n with | | n' end.
    + quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + simpl in e.
      leibniz
        -> (Nat.comparison.equality.forward.specification e)
        in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    match n with
    |
    | n' end.
    + quod idem est.
    + simpl in |- *.
      ipso (Ordered.comparison.reflexivity n').
Qed.

End equality. (* Nat0.comparison.equality *)

(* Nat0.comparison.specification *)
Theorem specification
  : forall (m : Nat0) (n : Nat0),
      (compare m n = Comparison.Less <-> m < n) /\ (compare m n = Comparison.Equal <-> m = n).
Proof.
  intros m n.
  divide et impera.
  - let proof facto := comparison.strict.specification
      m n.
    ipso facto.
  - let proof facto := comparison.equality.specification
      m n.
    ipso facto.
Qed.

Module right. (* Nat0.comparison.right *)

(* A positive factor on the right of both sides leaves a comparison as it is:
 * [<] by [multiplication.left.order.strict.monotonicity], [=] by rewriting,
 * [>] by the first read backwards.
 *)
(* Nat0.comparison.right.scaling *)
Theorem scaling
  : forall (a : Nat0) (b : Nat0) (c : Nat), compare (a * (+ c)) (b * (+ c)) = compare a b.
Proof.
  intros a b c.
  lemma scaled : forall (x : Nat0) (y : Nat0), x < y -> x * (+ &c) < y * (+ &c).
  {
    intros x y h.
    let proof g := multiplication.left.order.strict.monotonicity &c &x &y &h.
    leibniz
      (multiplication.commutativity (+ &c) &x), (multiplication.commutativity (+ &c) &y)
      in &g.
    ipso &g.
  }
  match (compare &a &b) with | | | end |- k.
  - match (comparison.specification &a &b) with | strict _ end.
    match (comparison.specification (&a * (+ &c)) (&b * (+ &c))) with | strict' _ end.
    ipso (modus aequans &strict', (&scaled &a &b (modus aequans &strict, &k))).
  - match (comparison.specification &a &b) with | _ equality end.
    leibniz (modus aequans &equality, &k) in |- *.
    match (comparison.specification (&b * (+ &c)) (&b * (+ &c))) with | _ same end.
    ipso (modus aequans &same, (refl (&b * (+ &c)))).
  - lemma reversed : compare &b &a = Comparison.Less.
    {
      leibniz (comparison.antisymmetry &b &a), &k in |- *.
      quod idem est.
    }
    match (comparison.specification &b &a) with | strict _ end.
    match (comparison.specification (&b * (+ &c)) (&a * (+ &c))) with | strict' _ end.
    let proof below := modus aequans &strict', (&scaled &b &a (modus aequans &strict, &reversed)).
    leibniz (comparison.antisymmetry (&a * (+ &c)) (&b * (+ &c))), &below in |- *.
    quod idem est.
Qed.

End right. (* Nat0.comparison.right *)

End comparison. (* Nat0.comparison *)

Instance Nat0_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry  := comparison.antisymmetry |}.

Module maximum. (* Nat0.maximum *)

Module left. (* Nat0.maximum.left *)

(* Nat0.maximum.left.identity *)
Lemma identity : forall (n : Nat0), max 0 n = n.
Proof.
  intros n.
  simpl Ordered.max in |- *.
  match n with | | n' end; quod idem est.
Qed.

End left. (* Nat0.maximum.left *)

Module right. (* Nat0.maximum.right *)

(* Nat0.maximum.right.identity *)
Lemma identity : forall (n : Nat0), max n 0 = n.
Proof.
  intros n.
  leibniz
    -> (Ordered.maximum.commutativity n 0)
    in |- *.
  ipso (maximum.left.identity n).
Qed.

End right. (* Nat0.maximum.right *)

(* Nat0.maximum.identity *)
Theorem identity
  : forall (n : Nat0), (max 0 n = n) /\ (max n 0 = n).
Proof.
  intros n.
  divide et impera.
  - ipso (maximum.left.identity  n).
  - ipso (maximum.right.identity n).
Qed.

End maximum. (* Nat0.maximum *)

Module minimum. (* Nat0.minimum *)

Module left. (* Nat0.minimum.left *)

(* Nat0.minimum.left.annihilation *)
Lemma annihilation : forall (n : Nat0), min 0 n = 0.
Proof.
  intros n.
  simpl Ordered.min in |- *.
  match n with | | n' end; quod idem est.
Qed.

Module distributivity. (* Nat0.minimum.left.distributivity *)

(* Nat0.minimum.left.distributivity.addition *)
Theorem addition
  : forall (k : Nat0) (m : Nat0) (n : Nat0),
      k + min m n = min (k + m) (k + n).
Proof.
  intros k m n.
  let proof spec
    := Ordered.minimum.specification.
  let proof totality
    := Closure.Reflexive.totality m n.
  match &totality with
  | h
  | h
  end.
  -
    let proof s := spec m n.
    modus aequans s, h |- e1.
    leibniz e1 in |- *.

    modus aequans
      (Ordered.minimum.specification (k + m) (k + n)),
      (addition.order.monotonicity k m n h)
    |- e2.
    leibniz e2 in |- *.

    quod idem est.
  -
    let proof comm := Ordered.minimum.commutativity.
    leibniz (comm m n) in |- *.
    leibniz (comm (k + m) (k + n)) in |- *.

    modus aequans (spec n m), h |- e1.
    leibniz e1 in |- *.

    modus aequans
      (Ordered.minimum.specification (k + n) (k + m)),
      (addition.order.monotonicity k n m h)
    |- e2.
    leibniz e2 in |- *.

    quod idem est.
Qed.

End distributivity. (* Nat0.minimum.left.distributivity *)

End left. (* Nat0.minimum.left *)

Module right. (* Nat0.minimum.right *)

(* Nat0.minimum.right.annihilation *)
Lemma annihilation : forall (n : Nat0), min n 0 = 0.
Proof.
  intros n.
  leibniz (Ordered.minimum.commutativity n 0) in |- *.
  ipso (minimum.left.annihilation n).
Qed.

End right. (* Nat0.minimum.right *)

(* Nat0.minimum.annihilation *)
Theorem annihilation
  : forall (n : Nat0), (min 0 n = 0) /\ (min n 0 = 0).
Proof.
  intros n.
  divide et impera.
  - ipso (minimum.left.annihilation  n).
  - ipso (minimum.right.annihilation n).
Qed.

End minimum. (* Nat0.minimum *)

Module subtraction. (* Nat0.subtraction *)

Module saturating. (* Nat0.subtraction.saturating *)

Module inversion. (* Nat0.subtraction.saturating.inversion *)

(* Nat0.subtraction.saturating.inversion.addition *)
Theorem addition
  : forall (m : Nat0) (n : Nat0), sub.saturating (m + n) n = m.
Proof.
  intros m n.
  match n with
  |
  | n'
  end
  ; match m with
  |
  | m'
  end.

  - quod idem est.

  - quod idem est.

  - simpl in |- *.
    leibniz (Nat
              .subtraction
              .truncation (Closure.Reflexive.reflexivity n')) in |- *.
    quod idem est.

  - simpl in |- *.
    leibniz (Nat
              .subtraction
              .inversion.addition m' n') in |- *.
    quod idem est.
Qed.

End inversion. (* Nat0.subtraction.saturating.inversion *)

(* Nat0.subtraction.saturating.truncation *)
Theorem truncation
  : forall {m : Nat0} {n : Nat0}, m <= n -> sub.saturating m n = 0.
Proof.
  intros m n h.
  simpl ( _ <= _ ) in h.
  match h with
  | e
  | lt
  end.

  -
    leibniz e in |- *.
    match n with
    |
    | n'
    end.
    + quod idem est.
    + simpl in |- *.
      leibniz (Nat.subtraction.truncation (Closure.Reflexive.reflexivity n')) in |- *.
      quod idem est.

  -
    simpl ( _ < _ ) in lt.
    match &lt with
    | k e
    end.
    leibniz (symm e) in |- *.
    match m with
    |
    | m'
    end.
    + quod idem est.
    + simpl in |- *.
      leibniz (Nat
                .subtraction
                .truncation (disjoin
                              _,
                              (Nat.addition.order.extensivity m' k))) in |- *.
      quod idem est.
Qed.

(* Nat0.subtraction.saturating.specification *)
Theorem specification
  : forall {m : Nat0} {n : Nat0},
      n <= m -> n + sub.saturating m n = m.
Proof.
  intros m n h.
  simpl ( _ <= _ ) in h.
  match h with
  | e
  | lt
  end.
  -
    leibniz e in |- *.
    leibniz (subtraction
              .saturating
              .truncation (Closure.Reflexive.reflexivity m)) in |- *.
    match m with | | m' end; quod idem est.
  -
    simpl ( _ < _ ) in lt.
    match &lt with
    | k e
    end.
    leibniz (symm e) in |- *.
    leibniz (addition.commutativity n (+ k)) in |- *.
    leibniz (subtraction.saturating.inversion.addition (+ k) n) in |- *.
    leibniz (addition.commutativity n (+ k)) in |- *.
    quod idem est.
Qed.

Module right. (* Nat0.subtraction.saturating.right *)

(* Nat0.subtraction.saturating.right.identity *)
Theorem identity : forall (n : Nat0), sub.saturating n 0 = n.
Proof.
  intros n.
  match n with | | n' end; quod idem est.
Qed.

End right. (* Nat0.subtraction.saturating.right *)

(* Nat0.subtraction.saturating.cancellation *)
Theorem cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0),
      sub.saturating (k + m) (k + n) = sub.saturating m n.
Proof.
  intros k m n.
  match k with | | k' end.
  - quod idem est.
  - match m with | | m' end; match n with | | n' end.
    + simpl in |- *.
      leibniz (Nat
                .subtraction
                .truncation
                  (Closure.Reflexive.reflexivity k')) in |- *.
      quod idem est.
    + simpl in |- *.
      leibniz (Nat
                .subtraction
                .truncation
                  (disjoin _, (Nat.addition.order.extensivity k' n'))) in |- *.
      quod idem est.
    + simpl in |- *.
      leibniz (Nat
                .addition.commutativity k' m') in |- *.
      leibniz (Nat
                .subtraction
                .inversion.addition m' k') in |- *.
      quod idem est.
    + simpl in |- *.
      leibniz (Nat
                .subtraction
                .cancellation k' m' n') in |- *.
      quod idem est.
Qed.

Module zero. (* Nat0.subtraction.saturating.zero *)

(* Nat0.subtraction.saturating.zero.specification *)
Theorem specification
  : forall (m : Nat0) (n : Nat0), sub.saturating m n = 0 <-> m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro z.
    match (compare &m &n) with | | | end |- c.
    + modus aequans (comparison.strict.specification &m &n), &c |- l.
      ipso (disjoin _, &l).
    + modus aequans (comparison.equality.specification &m &n), &c |- e.
      ipso (disjoin &e, _).
    + let proof t := comparison.antisymmetry &n &m.
      leibniz &c in &t.
      simpl in &t.
      modus aequans (comparison.strict.specification &n &m), &t |- l.
      let proof s := @subtraction.saturating.specification &m &n (disjoin _, &l).
      leibniz &z in &s.
      leibniz (addition.right.identity &n) in &s.
      ex (order.strict.distinction &l &s) quodlibet.
  - intro h.
    ipso (subtraction.saturating.truncation &h).
Qed.

End zero. (* Nat0.subtraction.saturating.zero *)

End saturating. (* Nat0.subtraction.saturating *)

(* Nat0.subtraction.truncation *)
Theorem truncation
  : forall {m : Nat0} {n : Nat0}, m < n -> sub m n = None.
Proof.
  intros m n h.
  simpl sub in |- *.
  match (less_than_or_equal_to n m) with | | end |- c.
  - modus aequans
      (Ordered.order.reflection n m),
      c
    |- order.
    simpl Closure.Reflexive in order.
    match order with
    | e
    | lt
    end.
    + leibniz e in h.
      let proof i := order.strict.irreflexivity m.
      simpl (~ _) in i.
      modus ponens i, h |- falso.
      ex falso quodlibet.
    + let proof a := Order.Partial.Strict.asymmetry m n h.
      simpl (~ _) in a.
      modus ponens a, &lt |- falso.
      ex falso quodlibet.
  - quod idem est.
Qed.

Module inversion. (* Nat0.subtraction.inversion *)

(* Nat0.subtraction.inversion.addition *)
Theorem addition
  : forall (m : Nat0) (n : Nat0), sub (m + n) n = Some m.
Proof.
  intros m n.
  simpl sub in |- *.
  leibniz (subtraction.saturating
            .inversion.addition m n) in |- *.
  modus aequans
    (Ordered.order.reflection n (m + n)),
    (addition.right.order.extensivity m n)
  |- e.
  leibniz e in |- *.
  quod idem est.
Qed.

End inversion. (* Nat0.subtraction.inversion *)

(* Nat0.subtraction.specification *)
Theorem specification
  : forall (m : Nat0) (n : Nat0) (k : Nat0),
      sub m n = Some k <-> n + k = m.
Proof.
  intros m n k.
  divide et impera.

  - intro e.
    symm in e.
    simpl sub in e.
    match (less_than_or_equal_to n m) with | | end |- c.
    + let proof e' := Option.some.injectivity e.
      modus aequans
        (Ordered.order.reflection n m),
        c
      |- order.
      leibniz e' in |- *.
      ipso (subtraction.saturating.specification order).
    + ex e quodlibet.

  - intro e.
    symm in e.
    leibniz e in |- *.
    leibniz (addition.commutativity n k) in |- *.
    ipso (subtraction.inversion.addition k n).
Qed.

End subtraction. (* Nat0.subtraction *)

Module division. (* Nat0.division *)

Local Open Scope principia_product_scope.

Module nat. (* Nat0.division.nat *)

(* Nat0.division.nat.specification *)
Lemma specification
  : forall (p : Nat) (d : Nat),
      ((((+ p) /. d) * (+ d)) + ((+ p) %. d) = + p)
      /\ ((+ p) %. d) < + d.
Proof.
  intros p d.
  simpl divide, modulo, div in |- *.
  match p with | | p' by IH end per Nat.induction.
  - match d with | | d' end; divide et impera; simpl in |- *.
    * quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists Nat.One.
      quod idem est.
    * quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists d'.
      quod idem est.
  - match IH with | e lt end.
    simpl in |- *.
    match (div.nat p' d) with | q r end |- D.
    simpl in e.
    simpl in lt.
    match (equal_to (++ r) (+ d)) with | | end |- E; divide et impera; simpl in |- *.
    * modus aequans
        (Ordered.comparison.equality.reflection (++ r) (+ d)),
        E
      |- full.
      leibniz (incrementation.specification r) in full.
      leibniz (incrementation.specification q) in |- *.
      leibniz (multiplication
                  .right
                  .distributivity.over.addition (+ d) (+ Nat.One) q) in |- *.
      leibniz (multiplication
                  .left
                  .identity (+ d)) in |- *.
      leibniz (addition.commutativity
                (+ d)
                (q * (+ d)))
      in |- *.
      leibniz (addition.commutativity
                ((q * (+ d)) + (+ d))
                0)
      in |- *.
      simpl in |- *.
      leibniz (symm full) in e |- *.
      leibniz (addition.left.commutativity
                (q * ((+ Nat.One) + r))
                (+ Nat.One)
                r)
      in |- *.
      leibniz e in |- *.
      quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists d.
      quod idem est.
    * leibniz (incrementation.specification r) in |- *.
      leibniz (addition.left.commutativity (q * (+ d)) (+ Nat.One) r) in |- *.
      leibniz e in |- *.
      quod idem est.
    * simpl ( _ < _ ) in lt.
      match &lt with | k ek end.
      leibniz (incrementation.specification r) in E.
      leibniz (addition.commutativity (+ Nat.One) r) in E.
      leibniz (incrementation.specification r) in |- *.
      leibniz (addition.commutativity (+ Nat.One) r) in |- *.
      match k with | | k' end.
      {
        modus aequans
          (Ordered.comparison.equality.reflection (r + (+ Nat.One)) (+ d)),
          ek
        |- full.
        leibniz full in E.
        ex E quodlibet.
      }
      {
        simpl ( _ < _ ) in |- *.
        exists k'.
        leibniz (addition.associativity r (+ Nat.One) (+ k')) in |- *.
        simpl in |- *.
        ipso ek.
      }
Qed.

Module dividend. (* Nat0.division.nat.dividend *)

(* Nat0.division.nat.dividend.reconstruction *)
Theorem reconstruction
  : forall (p : Nat) (d : Nat), (((+ p) /. d) * (+ d)) + ((+ p) %. d) = + p.
Proof.
  intros p d.
  match (division.nat.specification p d) with | h1 h2 end.
  ipso h1.
Qed.

End dividend. (* Nat0.division.nat.dividend *)

Module remainder. (* Nat0.division.nat.remainder *)

(* Nat0.division.nat.remainder.boundedness *)
Theorem boundedness
  : forall (p : Nat) (d : Nat), ((+ p) %. d) < + d.
Proof.
  intros p d.
  match (division.nat.specification p d) with | h1 h2 end.
  ipso h2.
Qed.

End remainder. (* Nat0.division.nat.remainder *)

Module quotient. (* Nat0.division.nat.quotient *)

(* Nat0.division.nat.quotient.positivity *)
Theorem positivity
  : forall (d : Nat) (g : Nat), Divides (+ g) (+ d) -> ~ ((+ d) /. g = 0).
Proof.
  intros d g h.
  simpl (~ _) in |- *.
  intro e.
  let proof reconstruction := division.nat.dividend.reconstruction d g.
  leibniz e in reconstruction.
  match (multiplication.annihilation (+ g)) with | annihilation _ end.
  leibniz &annihilation in reconstruction.
  leibniz (addition.left.identity ((+ d) %. g)) in reconstruction.
  let proof bound := division.nat.remainder.boundedness d g.
  leibniz reconstruction in bound.
  match h with | k hk end.
  match k with
  |
  | k'
  end.
  - match (multiplication.annihilation (+ g)) with | _ annihilation' end.
    leibniz annihilation' in hk.
    ex hk quodlibet.
  - match k' with
    |
    | k''
    end.
    +
      leibniz (multiplication.right.identity (+ g)) in hk.
      leibniz hk in bound.
      let proof irreflexivity
        := order.strict.irreflexivity (+ d).
      simpl (~ _) in irreflexivity.
      modus ponens irreflexivity, bound |- falso.
      ex falso quodlibet.
    +
      let proof hk
        : (+ &g) * ((+ Nat.One) + (+ &k'')) = (+ &d)
        := &hk.
      leibniz (multiplication
                  .left
                  .distributivity.over.addition (+ g) (+ Nat.One) (+ k'')) in hk.
      leibniz (multiplication
                  .right
                  .identity (+ g)) in hk.
      leibniz (addition
                  .commutativity
                  (+ g)
                  ((+ g) * (+ k''))) in hk.
      let proof extensivity
        := addition.right.order.extensivity ((+ g) * (+ k'')) (+ g).
      leibniz hk in extensivity.
      simpl ( _ <= _ ) in extensivity.
      match extensivity with
      | equal
      | less
      end.
      *
        leibniz &equal in bound.
        let proof irreflexivity
          := order.strict.irreflexivity (+ d).
        simpl (~ _) in irreflexivity.
        modus ponens irreflexivity, bound |- falso.
        ex falso quodlibet.
      *
        let proof circular
          := order.strict.transitivity bound less.
        let proof irreflexivity
          := order.strict.irreflexivity (+ d).
        simpl (~ _) in irreflexivity.
        modus ponens irreflexivity, circular |- falso.
        ex falso quodlibet.
Qed.

End quotient. (* Nat0.division.nat.quotient *)

End nat. (* Nat0.division.nat *)

Local Close Scope principia_product_scope.

Module dividend. (* Nat0.division.dividend *)

(* Nat0.division.dividend.reconstruction *)
Theorem reconstruction
  : forall (n : Nat0) (d : Nat), ((n /. d) * (+ d)) + (n %. d) = n.
Proof.
  intros n d.
  match n with | | p end.
  - quod idem est.
  - ipso (division.nat.dividend.reconstruction p d).
Qed.

End dividend. (* Nat0.division.dividend *)

Module quotient. (* Nat0.division.quotient *)

(* Nat0.division.quotient.boundedness *)
Theorem boundedness : forall (n : Nat0) (d : Nat), (n /. d) <= n.
Proof.
  intros n d.
  lemma scaled : (&n /. &d) <= (&n /. &d) * (+ &d).
  {
    leibniz (multiplication.commutativity (&n /. &d) (+ &d)) in |- *.
    ipso (multiplication.right.order.extensivity &d (&n /. &d)).
  }
  lemma padded : (&n /. &d) * (+ &d) <= ((&n /. &d) * (+ &d)) + (&n %. &d).
  {
    leibniz (addition.commutativity ((&n /. &d) * (+ &d)) (&n %. &d)) in |- *.
    ipso (addition.right.order.extensivity (&n %. &d) ((&n /. &d) * (+ &d))).
  }
  leibniz (division.dividend.reconstruction &n &d) in &padded.
  simpl ( _ <= _ ) in |- *.
  match &scaled with | same | below end.
  - leibniz &same in |- *.
    simpl ( _ <= _ ) in &padded.
    ipso &padded.
  - match &padded with | same | below' end.
    + leibniz &same in &below.
      ipso (disjoin _, &below).
    + ipso (disjoin _, (order.strict.transitivity &below &below')).
Qed.

Module strict. (* Nat0.division.quotient.strict *)

(* A divisor above one takes the quotient strictly below a positive dividend. *)
(* Nat0.division.quotient.strict.boundedness *)
Theorem boundedness
  : forall (p : Nat) (d : Nat), ~ (d = Nat.One) -> ((+ p) /. d) < + p.
Proof.
  intros p d h.
  lemma beyond : (1 < &d)%n.
  {
    match &d with | One | Successor m end.
    - ex (&h (refl Nat.One)) quodlibet.
    - simpl Nat.LessThan in |- *.
      exists &m.
      quod idem est.
  }
  let proof one := modus aequans (positive.order.embedding Nat.One &d), &beyond.
  lemma shrinks : forall (n : Nat0), 0 < n -> (n /. &d) < n.
  {
    intros n hn.
    let proof r := division.dividend.reconstruction &n &d.
    match (&n /. &d) with | Zero | Positive q end |- f.
    - ipso &hn.
    - lemma grows : Positive &q < Positive &q * Positive &d.
      {
        let proof m
          := multiplication.left.order.strict.monotonicity &q (Positive Nat.One) (Positive &d) &one.
        leibniz (multiplication.right.identity (Positive &q)) in &m.
        ipso &m.
      }
      lemma padded : Positive &q * Positive &d <= &n.
      {
        leibniz <- &r in |- *.
        leibniz (addition.commutativity (Positive &q * Positive &d) (&n %. &d)) in |- *.
        ipso (addition.right.order.extensivity (&n %. &d) (Positive &q * Positive &d)).
      }
      match &padded with | same | smaller end.
      + leibniz <- &same in |- *.
        ipso &grows.
      + ipso (order.strict.transitivity &grows &smaller).
  }
  lemma positive : 0 < + p.
  {
    simpl LessThan in |- *.
    exists &p.
    quod idem est.
  }
  ipso (&shrinks (+ &p) &positive).
Qed.

End strict. (* Nat0.division.quotient.strict *)

End quotient. (* Nat0.division.quotient *)

Module remainder. (* Nat0.division.remainder *)

(* Nat0.division.remainder.boundedness *)
Theorem boundedness : forall (n : Nat0) (d : Nat), (n %. d) < + d.
Proof.
  intros n d.
  match n with | | p end.
  - simpl ( _ < _ ) in |- *.
    exists d.
    quod idem est.
  - ipso (division.nat.remainder.boundedness p d).
Qed.

End remainder. (* Nat0.division.remainder *)

(* Nat0.division.specification *)
Theorem specification
  : forall (n : Nat0) (d : Nat),
      (((n /. d) * (+ d)) + (n %. d) = n)
      /\ (n %. d) < + d.
Proof.
  intros n d.
  divide et impera.
  - ipso (division.dividend.reconstruction n d).
  - ipso (division.remainder.boundedness n d).
Qed.

(* Nat0.division.uniqueness *)
Theorem uniqueness
  : forall (n : Nat0) (d : Nat) (m : Nat0) (r : Nat0),
      ((m * (+ d)) + r = n /\ r < (+ d)) -> ((n /. d) = m) /\ ((n %. d) = r).
Proof.
  intros n d m r h.
  match h with | e b end.
  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.
  lemma quotient : (n /. d) = m.
  {
    let proof t
      := Ordered.order.strict.trichotomy (n /. d) m.
    match t with
    | below
    | rest
    end.
    - simpl ( _ < _ ) in below.
      match below with | k hk end.
      symm in hk.
      leibniz hk in e.
      leibniz (multiplication.right.distributivity.over.addition
                  (+ d) (n /. d) (+ k)) in e.
      leibniz (addition.associativity
                  ((n /. d) * (+ d)) ((+ k) * (+ d)) r) in e.
      symm in recon.
      let proof chain
        := trans e, recon.
      let proof excess
        := addition.left.cancellation chain.
      symm in excess.
      leibniz excess in bound.
      leibniz (addition.commutativity ((+ k) * (+ d)) r) in bound.
      let proof reach
        := multiplication.right.order.extensivity k (+ d).
      let proof grow
        := addition.right.order.extensivity r ((+ k) * (+ d)).
      euclid + d
        <= (+ k) * (+ d)         per reach
        <= r + ((+ k) * (+ d))   per grow
        <  + d                   per bound
        |- loop.
      ex (order.strict.irreflexivity (+ d) loop) quodlibet.
    - match rest with
      | equal
      | above
      end.
      + ipso &equal.
      + simpl ( _ < _ ) in above.
        match above with | k hk end.
        leibniz (symm hk) in recon.
        leibniz (multiplication.right.distributivity.over.addition
                    (+ d)
                    m
                    (+ k)) in recon.
        leibniz (addition.associativity
                    (m * (+ d))
                    ((+ k) * (+ d))
                    (n %. d)) in recon.
        let proof chain
          := trans recon, (symm e).
        let proof excess
          := addition.left.cancellation chain.
        leibniz (symm excess) in b.
        leibniz (addition.commutativity
                    ((+ k) * (+ d))
                    (n %. d)) in b.
        let proof reach
          := multiplication.right.order.extensivity k (+ d).
        let proof grow
          := addition.right.order.extensivity
                (n %. d)
                ((+ k) * (+ d)).
        euclid + d
          <= (+ k) * (+ d)                per reach
          <= (n %. d) + ((+ k) * (+ d))   per grow
          <  + d                          per b
          |- loop.
        ex (order.strict.irreflexivity (+ d) loop) quodlibet.
  }
  divide et impera.
  -
    ipso quotient.
  -
    leibniz quotient in recon.
    let proof chain := trans recon, (symm e).
    ipso (addition.left.cancellation chain).
Qed.

(* Nat0.division.invariance *)
Theorem invariance
  : forall (n : Nat0) (d : Nat) (k : Nat),
      (((+ k) * n) /. (k * d)%n) = n /. d.
Proof.
  intros n d k.

  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.

  lemma witness
  : (((n /. d) * (+ (k * d)%n)) + ((+ k) * (n %. d)) = (+ k) * n)
  /\ ((+ k) * (n %. d)) < (+ (k * d)%n).
  {
    divide et impera.
    -
      lemma facto
      : ((n /. d) * ((+ k) * (+ d))) + ((+ k) * (n %. d)) = (+ k) * n.
      {
        leibniz (multiplication.commutativity (n /. d) ((+ k) * (+ d))) in |- *.
        leibniz (multiplication.associativity (+ k) (+ d) (n /. d))     in |- *.
        leibniz (multiplication.commutativity (+ d) (n /. d))           in |- *.
        let proof dist
          := symm
                (multiplication.left.distributivity.over.addition
                    (+ k)
                    ((n /. d) * (+ d))
                    (n %. d)).
        leibniz dist, recon  in |- *.
        quod idem est.
      }
      ipso facto.
    -
      lemma facto
      : ((+ &k) * (&n %. &d)) < (+ &k) * (+ &d).
      {
        let proof facto := multiplication.left.order.strict.monotonicity
          k
          (n %. d)
          (+ d)
          bound.
        ipso facto.
      }
      ipso facto.
  }

  match (division.uniqueness
          ((+ k) * n)
          (k * d)%n
          (n /. d)
          ((+ k) * (n %. d))
          witness)
  with | facto _ end.
  ipso facto.
Qed.

(* Nat0.division.exactness *)
Theorem exactness
  : forall (n : Nat0) (d : Nat), Divides (+ d) n -> (n /. d) * (+ d) = n.
Proof.
  intros n d h.
  simpl Divides in h.
  match h with | k hk end.

  lemma witness
  : ((k * (+ d)) + 0 = n) /\ 0 < (+ d).
  {
    divide et impera.
    - leibniz (addition.right.identity (k * (+ d))) in |- *.
      leibniz (multiplication.commutativity k (+ d)) in |- *.
      ipso hk.
    - simpl ( _ < _ ) in |- *.
      exists d.
      quod idem est.
  }

  match (division.uniqueness n d k 0 witness) with | quotient _ end.
  leibniz quotient in |- *.
  leibniz (multiplication.commutativity k (+ d)) in |- *.
  ipso hk.
Qed.

(* Nat0.division.iteration *)
Theorem iteration
  : forall (n : Nat0) (a : Nat) (b : Nat),
      ((n /. a) /. b) = (n /. (a * b)%n).
Proof.
  intros n a b.
  match (division.specification &n &a) with | e1 bound1 end.
  match (division.specification (&n /. &a) &b) with | e2 bound2 end.
  lemma product : (+ (&b * &a)%n) = (+ &b) * (+ &a).
  {
    quod idem est.
  }
  lemma reconstruction
    : (((&n /. &a) /. &b) * (+ (&a * &b)%n))
      + ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a))
      = &n.
  {
    leibniz (Nat.multiplication.commutativity &a &b), &product in |- *.
    leibniz <- (multiplication.associativity ((&n /. &a) /. &b) (+ &b) (+ &a)) in |- *.
    leibniz <- (addition.associativity
      ((((&n /. &a) /. &b) * (+ &b)) * (+ &a))
      (((&n /. &a) %. &b) * (+ &a))
      (&n %. &a)) in |- *.
    leibniz <- (multiplication.right.distributivity.over.addition
      (+ &a) (((&n /. &a) /. &b) * (+ &b)) ((&n /. &a) %. &b)) in |- *.
    leibniz &e2 in |- *.
    ipso &e1.
  }
  lemma bound
    : ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a)) < (+ (&a * &b)%n).
  {
    simpl ( _ < _ ) in &bound2.
    match &bound2 with | k ek end.
    lemma small : (&n %. &a) < (+ &k) * (+ &a).
    {
      let proof extension := multiplication.right.order.extensivity &k (+ &a).
      simpl ( _ <= _ ) in &extension.
      match &extension with | same | larger end.
      -
        leibniz <- &same in |- *.
        ipso &bound1.
      -
        ipso (order.strict.transitivity &bound1 &larger).
    }
    leibniz (Nat.multiplication.commutativity &a &b), &product in |- *.
    leibniz <- &ek in |- *.
    leibniz (multiplication.right.distributivity.over.addition
      (+ &a) ((&n /. &a) %. &b) (+ &k)) in |- *.
    let proof facto := addition.order.strict.monotonicity
      (((&n /. &a) %. &b) * (+ &a)) (&n %. &a) ((+ &k) * (+ &a)) &small.
    ipso facto.
  }
  match (division.uniqueness &n (&a * &b)%n ((&n /. &a) /. &b)
      ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a))
      (conjoin &reconstruction, &bound))
    with | quotient _ end.
  ipso &quotient.
Qed.

(* [m * d] fits in [n] exactly when [m] is at most the quotient [n /. d]. *)
(* Nat0.division.characterization *)
Theorem characterization
  : forall (m : Nat0) (n : Nat0) (d : Nat), m * (+ d) <= n <-> m <= n /. d.
Proof.
  intros m n d.
  match (division.specification &n &d) with | e below end.
  let q := n /. d in &e |- *.
  let r := n %. d in &e, &below.
  lemma raised : forall (a : Nat0) (b : Nat0), a <= b -> a * (+ d) <= b * (+ d).
  {
    intros a b h.
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso (disjoin (Identity.reflexivity (&b * (+ &d))), _).
    - leibniz (multiplication.commutativity &a (+ &d)), (multiplication.commutativity &b (+ &d))
        in |- *.
      ipso (disjoin _, (multiplication.left.order.strict.monotonicity &d &a &b &smaller)).
  }
  lemma lowered : forall (a : Nat0) (b : Nat0), a * (+ d) < b * (+ d) -> a < b.
  {
    intros a b h.
    match (Ordered.order.strict.trichotomy &a &b) with | smaller | rest end.
    - ipso &smaller.
    - lemma reversed : b * (+ d) <= a * (+ d).
      {
        match &rest with | same | greater end.
        - ipso (&raised &b &a (disjoin (symm &same), _)).
        - ipso (&raised &b &a (disjoin _, &greater)).
      }
      ex (order.strict.irreflexivity (&a * (+ &d))
            (Closure.Reflexive.right.absorption &h &reversed)) quodlibet.
  }
  divide et impera.
  - intro h.
    leibniz <- &e in &h.
    lemma next : &q * (+ d) + &r < (&q + (+ Nat.One)) * (+ d).
    {
      match (multiplication.distributivity.over.addition (+ &d) &q (+ Nat.One))
        with | _ distributed end.
      leibniz &distributed, (multiplication.left.identity (+ &d)) in |- *.
      ipso (addition.order.strict.monotonicity (&q * (+ &d)) &r (+ &d) &below).
    }
    let proof f := Closure.Reflexive.left.absorption &h &next.
    let proof g := &lowered &m (&q + (+ Nat.One)) &f.
    match (Ordered.order.strict.trichotomy &m &q) with | smaller | rest end.
    + ipso (disjoin _, &smaller).
    + match &rest with | same | greater end.
      * ipso (disjoin &same, _).
      * let proof s := order.succession &q &m &greater.
        ex (order.strict.irreflexivity &m (Closure.Reflexive.right.absorption &g &s))
          quodlibet.
  - intro h.
    leibniz <- &e in |- *.
    lemma whole : &q * (+ d) <= &q * (+ d) + &r.
    {
      leibniz (addition.commutativity (&q * (+ &d)) &r) in |- *.
      ipso (addition.right.order.extensivity &r (&q * (+ &d))).
    }
    euclid &m * (+ &d)
      <= &q * (+ &d)        per &raised &m &q &h
      <= &q * (+ &d) + &r   per &whole.
Qed.

(* Adding the divisor adds one to the quotient: [((n /. d) + 1) * d] plus
 * the old remainder is [n + d], and [division.uniqueness] takes it from there.
 *)
(* Nat0.division.translation *)
Theorem translation
  : forall (n : Nat0) (d : Nat), (n + (+ d)) /. d = (n /. d) + (+ Nat.One).
Proof.
  intros n d.
  match (division.specification &n &d) with | e lt end.
  lemma sum : (((n /. d) + (+ Nat.One)) * (+ d)) + (n %. d) = n + (+ d).
  {
    match (multiplication.distributivity.over.addition (+ &d) (&n /. &d) (+ Nat.One))
      with | _ right end.
    leibniz &right in |- *.
    leibniz (multiplication.left.identity (+ &d)) in |- *.
    euclid ((&n /. &d) * (+ &d) + (+ &d)) + (&n %. &d)
      = (&n /. &d) * (+ &d) + ((+ &d) + (&n %. &d))
          per addition.associativity ((&n /. &d) * (+ &d)) (+ &d) (&n %. &d)
      = (&n /. &d) * (+ &d) + ((&n %. &d) + (+ &d))
          per addition.commutativity (+ &d) (&n %. &d)
      = ((&n /. &d) * (+ &d) + (&n %. &d)) + (+ &d)
          per addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ &d)
      = &n + (+ &d)   per &e.
  }
  match (division.uniqueness (&n + (+ &d)) &d ((&n /. &d) + (+ Nat.One)) (&n %. &d)
          (conjoin &sum, &lt))
    with | quotient _ end.
  ipso &quotient.
Qed.

Module succession. (* Nat0.division.succession *)

(* Below the divisor, one more is one more remainder. *)
(* Nat0.division.succession.interior *)
Theorem interior
  : forall (n : Nat0) (d : Nat),
      (n %. d) + (+ Nat.One) < + d
      -> ((n + (+ Nat.One)) /. d = n /. d) /\ ((n + (+ Nat.One)) %. d = (n %. d) + (+ Nat.One)).
Proof.
  intros n d h.
  match (division.specification &n &d) with | e _ end.
  lemma sum : ((n /. d) * (+ d)) + ((n %. d) + (+ Nat.One)) = n + (+ Nat.One).
  {
    leibniz <- (addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ Nat.One)), &e in |- *.
    quod idem est.
  }
  let proof facto := division.uniqueness (&n + (+ Nat.One)) &d (&n /. &d) ((&n %. &d) + (+ Nat.One))
    (conjoin &sum, &h).
  ipso facto.
Qed.

(* Reaching the divisor carries one into the quotient and leaves no
 * remainder.
 *)
(* Nat0.division.succession.carry *)
Theorem carry
  : forall (n : Nat0) (d : Nat),
      (n %. d) + (+ Nat.One) = + d
      -> ((n + (+ Nat.One)) /. d = (n /. d) + (+ Nat.One)) /\ ((n + (+ Nat.One)) %. d = 0).
Proof.
  intros n d h.
  match (division.specification &n &d) with | e _ end.
  lemma sum : (((n /. d) + (+ Nat.One)) * (+ d)) + 0 = n + (+ Nat.One).
  {
    leibniz (addition.right.identity (((&n /. &d) + (+ Nat.One)) * (+ &d))) in |- *.
    match (multiplication.distributivity.over.addition (+ &d) (&n /. &d) (+ Nat.One))
      with | _ distributed end.
    leibniz &distributed in |- *.
    leibniz (multiplication.left.identity (+ &d)) in |- *.
    lemma stepped : ((n /. d) * (+ d)) + ((n %. d) + (+ Nat.One)) = n + (+ Nat.One).
    {
      leibniz <- (addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ Nat.One)), &e in |- *.
      quod idem est.
    }
    leibniz &h in &stepped.
    ipso &stepped.
  }
  lemma positive : 0 < + d.
  {
    simpl LessThan in |- *.
    exists &d.
    quod idem est.
  }
  let proof facto := division.uniqueness (&n + (+ Nat.One)) &d ((&n /. &d) + (+ Nat.One)) 0
    (conjoin &sum, &positive).
  ipso facto.
Qed.

End succession. (* Nat0.division.succession *)

End division. (* Nat0.division *)

Module divide. (* Nat0.divide *)

Module nat. (* Nat0.divide.nat *)

(* [forall (d : Nat) (g : Nat), Divides (+ g) (+ d) -> Nat] *)
(* Nat0.divide.nat.exact *)
Definition exact :=
  fun (d : Nat) (g : Nat) (h : Divides (+ g) (+ d)) .
    match (+ d) /. g as q
    with (* the Zero branch is never reachable *)
    | 0    => fun (n : ~ (0 = 0)) . match n (refl 0) return Nat with end
    | + q' => fun (_ : ~ ((+ q') = 0)) . q'
    end (division.nat.quotient.positivity d g h).

Module exact. (* Nat0.divide.nat.exact *)

(* Nat0.divide.nat.exact.specification *)
Theorem specification
  : forall (d : Nat) (g : Nat) (h : Divides (+ g) (+ d)),
      (+ (divide.nat.exact d g h)) = (+ d) /. g.
Proof.
  intros d g h.
  simpl divide.nat.exact in |- *.
  let n
    := division.nat.quotient.positivity d g h in |- *.
  let proof n
    := &n.
  extro &n.
  match ((+ d) /. g) with | | q' end.
  - intro n.
    modus ponens n, (refl 0) |- f.
    ex f quodlibet.
  - intro n.
    quod idem est.
Qed.

(* Nat0.divide.nat.exact.congruence *)
Theorem congruence
  : forall (d1 : Nat) (g1 : Nat) (h1 : Divides (+ g1) (+ d1))
      (d2 : Nat) (g2 : Nat) (h2 : Divides (+ g2) (+ d2)),
      (+ d1) /. g1 = (+ d2) /. g2
      -> divide.nat.exact d1 g1 h1 = divide.nat.exact d2 g2 h2.
Proof.
  intros d1 g1 h1 d2 g2 h2 e.
  let proof s1 := divide.nat.exact.specification d1 g1 h1.
  let proof s2 := divide.nat.exact.specification d2 g2 h2.
  leibniz e in s1.
  symm in s2.
  let proof full := trans s1, s2.
  ipso (positive.injectivity full).
Qed.

End exact. (* Nat0.divide.nat.exact *)

End nat. (* Nat0.divide.nat *)

End divide. (* Nat0.divide *)

Module modulo. (* Nat0.modulo *)

(* Nat0.modulo.homogeneity *)
Theorem homogeneity
  : forall (n : Nat0) (d : Nat) (k : Nat),
      (((+ k) * n) %. (k * d)%n) = (+ k) * (n %. d).
Proof.
  intros n d k.

  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.

  lemma witness
  : (((n /. d) * (+ (k * d)%n)) + ((+ k) * (n %. d)) = (+ k) * n)
  /\ ((+ k) * (n %. d)) < (+ (k * d)%n).
  {
    divide et impera.
    - lemma facto
      : ((&n /. &d) * ((+ &k) * (+ &d))) + ((+ &k) * (&n %. &d)) = (+ &k) * &n.
      {
        leibniz (multiplication.commutativity (n /. d) ((+ k) * (+ d))) in |- *.
        leibniz (multiplication.associativity (+ k) (+ d) (n /. d))     in |- *.
        leibniz (multiplication.commutativity (+ d) (n /. d))           in |- *.
        let proof dist := symm (multiplication
                                  .left
                                  .distributivity.over.addition
                                    (+ k)
                                    ((n /. d) * (+ d))
                                    (n %. d)).
        leibniz dist  in |- *.
        leibniz recon in |- *.
        quod idem est.
      }
      ipso facto.
    - lemma facto
      : ((+ &k) * (&n %. &d)) < (+ &k) * (+ &d).
      {
        ipso (multiplication.left.order.strict.monotonicity k (n %. d) (+ d) bound).
      }
      ipso facto.
  }

  match (division.uniqueness
          ((+ k) * n)
          (k * d)%n
          (n /. d)
          ((+ k) * (n %. d))
          witness)
  with | _ facto end.
  ipso facto.
Qed.

(* Nat0.modulo.identity *)
Theorem identity : forall (n : Nat0) (d : Nat), n < + d -> n %. d = n.
Proof.
  intros n d h.
  lemma witness : (0 * (+ &d)) + &n = &n /\ &n < + &d.
  {
    divide et impera.
    - quod idem est.
    - ipso &h.
  }
  match (division.uniqueness &n &d 0 &n &witness) with | _ facto end.
  ipso facto.
Qed.

Module sum. (* Nat0.modulo.sum *)

Module left. (* Nat0.modulo.sum.left *)

(* Nat0.modulo.sum.left.absorption *)
Theorem absorption
  : forall (a : Nat0) (b : Nat0) (d : Nat), ((a %. d) + b) %. d = (a + b) %. d.
Proof.
  intros a b d.
  lemma witness
    : ((&a /. &d + (&a %. &d + &b) /. &d) * (+ &d)) + (&a %. &d + &b) %. &d = &a + &b
      /\ (&a %. &d + &b) %. &d < + &d.
  {
    divide et impera.
    - euclid ((&a /. &d + (&a %. &d + &b) /. &d) * (+ &d)) + (&a %. &d + &b) %. &d
        = (&a /. &d) * (+ &d) + ((&a %. &d + &b) /. &d) * (+ &d) + (&a %. &d + &b) %. &d
            per multiplication.right.distributivity.over.addition
                  (+ &d) (&a /. &d) ((&a %. &d + &b) /. &d)
        = (&a /. &d) * (+ &d) + (((&a %. &d + &b) /. &d) * (+ &d) + (&a %. &d + &b) %. &d)
            per addition.associativity
                  ((&a /. &d) * (+ &d)) (((&a %. &d + &b) /. &d) * (+ &d)) ((&a %. &d + &b) %. &d)
        = (&a /. &d) * (+ &d) + (&a %. &d + &b)
            per division.dividend.reconstruction (&a %. &d + &b) &d
        = ((&a /. &d) * (+ &d) + &a %. &d) + &b
            per addition.associativity ((&a /. &d) * (+ &d)) (&a %. &d) &b
        = &a + &b   per division.dividend.reconstruction &a &d.
    - ipso (division.remainder.boundedness (&a %. &d + &b) &d).
  }
  match (division.uniqueness
          (&a + &b) &d (&a /. &d + (&a %. &d + &b) /. &d) ((&a %. &d + &b) %. &d)
          &witness)
  with | _ facto end.
  ipso &facto.
Qed.

End left. (* Nat0.modulo.sum.left *)

Module right. (* Nat0.modulo.sum.right *)

(* Nat0.modulo.sum.right.absorption *)
Theorem absorption
  : forall (a : Nat0) (b : Nat0) (d : Nat), (a + (b %. d)) %. d = (a + b) %. d.
Proof.
  intros a b d.
  euclid (&a + (&b %. &d)) %. &d
    = ((&b %. &d) + &a) %. &d   per addition.commutativity &a (&b %. &d)
    = (&b + &a) %. &d           per modulo.sum.left.absorption &b &a &d
    = (&a + &b) %. &d           per addition.commutativity &b &a.
Qed.

(* Nat0.modulo.sum.right.invariance *)
Theorem invariance
  : forall (a : Nat0) (b : Nat0) (d : Nat), b %. d = 0 -> (a + b) %. d = a %. d.
Proof.
  intros a b d h.
  leibniz <- (modulo.sum.right.absorption &a &b &d), &h in |- *.
  leibniz (addition.right.identity &a) in |- *.
  quod idem est.
Qed.

End right. (* Nat0.modulo.sum.right *)

End sum. (* Nat0.modulo.sum *)

Module product. (* Nat0.modulo.product *)

Module left. (* Nat0.modulo.product.left *)

(* Nat0.modulo.product.left.absorption *)
Theorem absorption
  : forall (a : Nat0) (b : Nat0) (d : Nat), ((a %. d) * b) %. d = (a * b) %. d.
Proof.
  intros a b d.
  lemma witness
    : ((&a /. &d * &b + (&a %. &d * &b) /. &d) * (+ &d)) + (&a %. &d * &b) %. &d = &a * &b
      /\ (&a %. &d * &b) %. &d < + &d.
  {
    divide et impera.
    - euclid ((&a /. &d * &b + (&a %. &d * &b) /. &d) * (+ &d)) + (&a %. &d * &b) %. &d
        = (&a /. &d * &b) * (+ &d) + ((&a %. &d * &b) /. &d) * (+ &d) + (&a %. &d * &b) %. &d
            per multiplication.right.distributivity.over.addition
                  (+ &d) (&a /. &d * &b) ((&a %. &d * &b) /. &d)
        = (&a /. &d * &b) * (+ &d) + (((&a %. &d * &b) /. &d) * (+ &d) + (&a %. &d * &b) %. &d)
            per addition.associativity
                  ((&a /. &d * &b) * (+ &d)) (((&a %. &d * &b) /. &d) * (+ &d))
                  ((&a %. &d * &b) %. &d)
        = (&a /. &d * &b) * (+ &d) + (&a %. &d) * &b
            per division.dividend.reconstruction (&a %. &d * &b) &d
        = (&a /. &d) * (&b * (+ &d)) + (&a %. &d) * &b
            per multiplication.associativity (&a /. &d) &b (+ &d)
        = (&a /. &d) * ((+ &d) * &b) + (&a %. &d) * &b   per multiplication.commutativity &b (+ &d)
        = ((&a /. &d) * (+ &d)) * &b + (&a %. &d) * &b
            per multiplication.associativity (&a /. &d) (+ &d) &b
        = ((&a /. &d) * (+ &d) + (&a %. &d)) * &b
            per multiplication.right.distributivity.over.addition
                  &b ((&a /. &d) * (+ &d)) (&a %. &d)
        = &a * &b                                        per division.dividend.reconstruction &a &d.
    - ipso (division.remainder.boundedness (&a %. &d * &b) &d).
  }
  match (division.uniqueness
          (&a * &b) &d (&a /. &d * &b + (&a %. &d * &b) /. &d) ((&a %. &d * &b) %. &d)
          &witness)
  with | _ facto end.
  ipso &facto.
Qed.

End left. (* Nat0.modulo.product.left *)

Module right. (* Nat0.modulo.product.right *)

(* Nat0.modulo.product.right.absorption *)
Theorem absorption
  : forall (a : Nat0) (b : Nat0) (d : Nat), (a * (b %. d)) %. d = (a * b) %. d.
Proof.
  intros a b d.
  euclid (&a * (&b %. &d)) %. &d
    = ((&b %. &d) * &a) %. &d   per multiplication.commutativity &a (&b %. &d)
    = (&b * &a) %. &d           per modulo.product.left.absorption &b &a &d
    = (&a * &b) %. &d           per multiplication.commutativity &b &a.
Qed.

End right. (* Nat0.modulo.product.right *)

End product. (* Nat0.modulo.product *)

(* [n] is a multiple of [d * k] plus [n %. (d * k)], and the multiple is
 * also one of [d], so it leaves the remainder by [d] as it was.
 *)
(* Nat0.modulo.nesting *)
Theorem nesting
  : forall (n : Nat0) (d : Nat) (k : Nat), (n %. (d * k)%n) %. d = n %. d.
Proof.
  intros n d k.
  match (division.specification &n (&d * &k)%n) with | e _ end.
  lemma self : (+ d) %. d = 0.
  {
    lemma positive : 0 < + d.
    {
      simpl LessThan in |- *.
      exists &d.
      quod idem est.
    }
    lemma sum : ((+ Nat.One) * (+ d)) + 0 = + d.
    {
      leibniz
        (addition.right.identity ((+ Nat.One) * (+ &d))), (multiplication.left.identity (+ &d))
        in |- *.
      quod idem est.
    }
    match (division.uniqueness (+ &d) &d (+ Nat.One) 0 (conjoin &sum, &positive))
      with | _ remainder end.
    ipso &remainder.
  }
  lemma multiple : ((n /. (d * k)%n) * (+ (d * k)%n)) %. d = 0.
  {
    lemma reordered
      : (n /. (d * k)%n) * ((+ d) * (+ k)) = (+ d) * ((n /. (d * k)%n) * (+ k)).
    {
      euclid (&n /. (&d * &k)%n) * ((+ &d) * (+ &k))
        = ((&n /. (&d * &k)%n) * (+ &d)) * (+ &k)
            per multiplication.associativity (&n /. (&d * &k)%n) (+ &d) (+ &k)
        = ((+ &d) * (&n /. (&d * &k)%n)) * (+ &k)
            per multiplication.commutativity (&n /. (&d * &k)%n) (+ &d)
        = (+ &d) * ((&n /. (&d * &k)%n) * (+ &k))
            per multiplication.associativity (+ &d) (&n /. (&d * &k)%n) (+ &k).
    }
    lemma facto : ((n /. (d * k)%n) * ((+ d) * (+ k))) %. d = 0.
    {
      leibniz &reordered in |- *.
      leibniz <- (modulo.product.left.absorption (+ &d) ((&n /. (&d * &k)%n) * (+ &k)) &d) in |- *.
      leibniz &self in |- *.
      match (multiplication.annihilation ((&n /. (&d * &k)%n) * (+ &k))) with | left _ end.
      leibniz &left in |- *.
      quod idem est.
    }
    ipso &facto.
  }
  lemma facto
    : (((n /. (d * k)%n) * (+ (d * k)%n)) + (n %. (d * k)%n)) %. d = (n %. (d * k)%n) %. d.
  {
    leibniz
      (addition.commutativity ((&n /. (&d * &k)%n) * (+ (&d * &k)%n)) (&n %. (&d * &k)%n))
      in |- *.
    let proof facto := modulo.sum.right.invariance (&n %. (&d * &k)%n)
      ((&n /. (&d * &k)%n) * (+ (&d * &k)%n)) &d &multiple.
    ipso facto.
  }
  leibniz &e in &facto.
  ipso &facto.
Qed.

End modulo. (* Nat0.modulo *)

Module divisibility. (* Nat0.divisibility *)

(* Nat0.divisibility.reflexivity *)
Theorem reflexivity : forall (n : Nat0), Divides n n.
Proof.
  intros n.
  simpl Divides in |- *.
  exists (+ Nat.One).
  ipso (multiplication.right.identity n).
Qed.

(* Nat0.divisibility.transitivity *)
Theorem transitivity
  : forall {l : Nat0} {m : Nat0} {n : Nat0},
      Divides l m -> Divides m n -> Divides l n.
Proof.
  intros l m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Divides in |- *.
  exists (k1 * k2).
  leibniz <- (multiplication.associativity l k1 k2) in |- *.
  leibniz -> e1 in |- *.
  ipso e2.
Qed.

(* Nat0.divisibility.antisymmetry *)
Theorem antisymmetry
  : forall {m : Nat0} {n : Nat0}, Divides m n -> Divides n m -> m = n.
Proof.
  intros m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k e1 end.
  match h2 with | j e2 end.
  match m with | | p end.
  - simpl in e1.
    ipso e1.
  - let proof e1' := symm e1.
    leibniz e1' in e2.
    match k with
    |
    | k'
    end.
    + ex e2 quodlibet.
    + match j with
      |
      | j'
      end.
      * ex e2 quodlibet.
      * simpl in e2.

        let proof e3
          := positive.injectivity e2.
        leibniz (Nat.multiplication.associativity p k' j') in e3.

        let proof c
          := Nat.multiplication.commutativity Nat.One p.
        simpl in c.

        let proof e4
          := trans e3, c.

        let proof e5
          := Nat.multiplication.left.cancellation e4.

        let proof f
          := Nat.multiplication.identity.factorization e5.
        match f with
        | ek ej
        end.

        leibniz ek in e1.
        leibniz (multiplication.right.identity (+ p)) in e1.

        ipso e1.
Qed.

(* Nat0.divisibility.bottom *)
Theorem bottom : forall (n : Nat0), Divides (+ Nat.One) n.
Proof.
  intros n.
  simpl Divides in |- *.
  exists n.
  ipso (multiplication.left.identity n).
Qed.

(* Nat0.divisibility.top *)
Theorem top : forall (n : Nat0), Divides n 0.
Proof.
  intros n.
  simpl Divides in |- *.
  exists 0.
  leibniz (multiplication.commutativity n 0) in |- *.
  quod idem est.
Qed.

Module addition. (* Nat0.divisibility.addition *)

(* Nat0.divisibility.addition.closure *)
Theorem closure
  : forall {d : Nat0} {m : Nat0} {n : Nat0},
      Divides d m -> Divides d n -> Divides d (m + n).
Proof.
  intros d m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Divides in |- *.
  exists (k1 + k2).
  leibniz (multiplication.left.distributivity.over.addition d k1 k2) in |- *.
  leibniz e1 in |- *.
  leibniz e2 in |- *.
  quod idem est.
Qed.

(* The quotients are what the subtraction happens on, so the witness is
 * [k2 - k1] and the work is showing that [k1] is not the larger.
 *)
(* Nat0.divisibility.addition.cancellation *)
Theorem cancellation
  : forall {d : Nat0} {m : Nat0} {n : Nat0},
      Divides d m -> Divides d (m + n) -> Divides d n.
Proof.
  intros d m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  match d with
  |
  | c
  end.
  - match (multiplication.annihilation k1) with | z1 z2 end.
    leibniz z1 in e1.
    match (multiplication.annihilation k2) with | w1 w2 end.
    leibniz w1 in e2.
    leibniz <- e1 in e2.
    leibniz (addition.left.identity n) in e2.
    leibniz <- e2 in |- *.
    ipso (divisibility.top 0).
  - match (Closure.Reflexive.totality k1 k2) with
    | le
    | ge
    end.
    + simpl Divides in |- *.
      exists (sub.saturating k2 k1).
      let proof s
        := subtraction.saturating.specification &le.
      let proof dist
        := multiplication
            .left
            .distributivity.over.addition
                (+ c) k1 (sub.saturating k2 k1).
      leibniz s, e1, e2 in dist.
      symm in dist.
      ipso (addition.left.cancellation dist).
    + simpl Closure.Reflexive in ge.
      match &ge with
      | eq
      | lt
      end.
      * leibniz &eq in e2.
        leibniz &e1 in e2.
        let proof e3
          := trans (addition.right.identity m), e2.
        let proof e4
          := addition.left.cancellation e3.
        leibniz <- e4 in |- *.
        ipso (divisibility.top (+ c)).
      * let proof mono
          := multiplication
              .left
              .order.strict.monotonicity c k2 k1 &lt.
        leibniz e1, e2 in mono.
        simpl ( _ < _ ) in mono.
        match mono with | j ej end.
        leibniz (addition.associativity m n (+ j)) in ej.
        let proof e3
          := trans ej, (symm (addition.right.identity m)).
        let proof e4
          := addition.left.cancellation e3.
        let proof pos
          := addition.right.order.positivity n j.
        leibniz e4 in pos.
        let proof facto := Falsum.elimination
          (Divides (+ c) n)
          (order.strict.irreflexivity 0 pos).
        ipso facto.
Qed.

End addition. (* Nat0.divisibility.addition *)

Module multiplication. (* Nat0.divisibility.multiplication *)

(* Nat0.divisibility.multiplication.closure *)
Theorem closure
  : forall (d : Nat0) (m : Nat0) (n : Nat0),
      Divides d m -> Divides d (m * n).
Proof.
  intros d m n h.
  simpl Divides in h.
  match h with | k e end.
  simpl Divides in |- *.
  exists (k * n).
  leibniz <- (multiplication.associativity d k n) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

(* The witness of the product is the product of the two witnesses. *)
(* Nat0.divisibility.multiplication.monotonicity *)
Local Lemma monotonicity
  : forall {x : Nat0} {y : Nat0} {u : Nat0} {v : Nat0},
      Divides x y -> Divides u v -> Divides (x * u) (y * v).
Proof.
  intros x y u v h1 h2.
  simpl Divides in &h1, &h2 |- *.
  match &h1 with | k e1 end.
  match &h2 with | j e2 end.
  exists (&k * &j).
  leibniz <- &e1, <- &e2 in |- *.
  euclid (&x * &u) * (&k * &j)
    = &x * (&u * (&k * &j))   per multiplication.associativity &x &u (&k * &j)
    = &x * ((&u * &k) * &j)   per multiplication.associativity &u &k &j
    = &x * ((&k * &u) * &j)   per multiplication.commutativity &u &k
    = &x * (&k * (&u * &j))   per multiplication.associativity &k &u &j
    = (&x * &k) * (&u * &j)   per multiplication.associativity &x &k (&u * &j).
Qed.

(* A positive factor shared by both sides cancels, as it does from an equation. *)
(* Nat0.divisibility.multiplication.cancellation *)
Local Lemma cancellation
  : forall (k : Nat) {x : Nat0} {y : Nat0}, Divides ((+ k) * x) ((+ k) * y) -> Divides x y.
Proof.
  intros k x y h.
  simpl Divides in &h |- *.
  match &h with | w e end.
  exists &w.
  leibniz (multiplication.associativity (+ &k) &x &w) in &e.
  match (&x * &w) with | | q end; match &y with | | r end; simpl in &e.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - let proof qr := Nat.multiplication.left.cancellation (positive.injectivity &e).
    leibniz &qr in |- *.
    quod idem est.
Qed.

End multiplication. (* Nat0.divisibility.multiplication *)

(* Nat0.divisibility.remainder *)
Theorem remainder
  : forall (n : Nat0) (d : Nat), Divides (+ d) n <-> n %. d = 0.
Proof.
  intros n d.
  divide et impera.
  - intro h.
    simpl Divides in h.
    match h with | k hk end.
    lemma witness
    : ((k * (+ d)) + 0 = n) /\ 0 < (+ d).
    {
      divide et impera.
      - leibniz (addition.right.identity (k * (+ d))) in |- *.
        leibniz (multiplication.commutativity k (+ d)) in |- *.
        ipso hk.
      - simpl ( _ < _ ) in |- *.
        exists d.
        quod idem est.
    }
    match (division.uniqueness n d k 0 witness) with | _ rest end.
    ipso rest.
  - intro e.
    simpl Divides in |- *.
    exists (n /. d).
    let proof r := division.dividend.reconstruction n d.
    leibniz e in r.
    leibniz (addition.right.identity ((n /. d) * (+ d))) in r.
    leibniz (multiplication.commutativity (+ d) (n /. d)) in |- *.
    ipso r.
Qed.

(* Nat0.divisibility.reflection *)
Theorem reflection
  : forall (d : Nat0) (n : Nat0), divides d n = true <-> Divides d n.
Proof.
  intros d n.
  match d with | | p end; simpl divides in |- *.
  - divide et impera.
    + intro e.
      modus aequans (Ordered.comparison.equality.reflection n 0), e |- z.
      simpl Divides in |- *.
      exists 0.
      leibniz z in |- *.
      quod idem est.
    + intro h.
      simpl Divides in h.
      match h with | k hk end.
      simpl in hk.
      match (Ordered.comparison.equality.reflection n 0) with | _ back end.
      ipso (back (Identity.symmetry hk)).
  - let proof facto := Biconditional.transitivity
      (Ordered.comparison.equality.reflection (n %. p) 0)
      (Biconditional.symmetry (divisibility.remainder n p)).
    ipso facto.
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.divisibility.reflection) :: known ().

(* Nat0.divisibility.bound *)
Theorem bound
  : forall (d : Nat0) (n : Nat), Divides d (+ n) -> d <= + n.
Proof.
  intros d n h.
  simpl Divides in h.
  match h with | k e end.
  match k with | | k' end.
  - match d with | | p end; ex e quodlibet.
  - leibniz <- e in |- *.
    leibniz (multiplication.commutativity d (+ k')) in |- *.
    ipso (multiplication.right.order.extensivity k' d).
Qed.

End divisibility. (* Nat0.divisibility *)


Module gcd. (* Nat0.gcd *)

Local Open Scope principia_product_scope.

(* Nat0.gcd.zero *)
Theorem zero : forall (a : Nat0), gcd a 0 = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* The two sides of [recurrence] run on different fuels, so it rests on
 * [sufficiency]: any fuel at least [b] gives the same answer.
 *)
Module fuel. (* Nat0.gcd.fuel *)

(* Nat0.gcd.fuel.zero *)
Lemma zero : forall (f : Nat) (a : Nat0), Euclid.with'.fuel f a 0 = a.
Proof.
  intros f a.
  match f with | | f' end; quod idem est.
Qed.

(* Fuel [One] is only ever reached with nothing left to divide. *)
(* Nat0.gcd.fuel.exhaustion *)
Lemma exhaustion
  : forall (x : Nat0) (q : Nat), x < + q -> + q <= + Nat.One -> x = 0.
Proof.
  intros x q hx hq.
  lemma below : x < + Nat.One.
  {
    simpl LessThanOrEqualTo in &hq.
    match &hq with | e | l end.
    - leibniz <- &e in |- *.
      ipso &hx.
    - ipso (order.strict.transitivity &hx &l).
  }
  let proof d := modus aequans (order.discreteness &x 0), &below.
  simpl LessThanOrEqualTo in &d.
  match &d with | e | l end.
  - ipso &e.
  - simpl LessThan in &l.
    match &l with | k e end.
    match &x with | | x' end.
    + quod idem est.
    + ex &e quodlibet.
Qed.

(* One step of Euclid keeps the second argument within the remaining fuel. *)
(* Nat0.gcd.fuel.bound *)
Lemma bound
  : forall (x : Nat0) (q : Nat) (f : Nat),
      x < + q -> + q <= + (Nat.Successor f) -> x <= + f.
Proof.
  intros x q f hx hq.
  lemma below : x < + (Nat.Successor f).
  {
    simpl LessThanOrEqualTo in &hq.
    match &hq with | e | l end.
    - leibniz <- &e in |- *.
      ipso &hx.
    - ipso (order.strict.transitivity &hx &l).
  }
  lemma sum : (+ f) + (+ Nat.One) = + (Nat.Successor f).
  {
    leibniz (addition.commutativity (+ &f) (+ Nat.One)) in |- *.
    quod idem est.
  }
  leibniz <- &sum in &below.
  ipso (modus aequans (order.discreteness &x (+ &f)), &below).
Qed.

(* Nat0.gcd.fuel.sufficiency *)
Lemma sufficiency
  : forall (f : Nat) (g : Nat) (a : Nat0) (b : Nat0),
      b <= + f -> b <= + g -> Euclid.with'.fuel f a b = Euclid.with'.fuel g a b.
Proof.
  intros f.
  match f with | | f' by IH end per Nat.induction.
  -
    intros g a b hf hg.
    match b with | | q end.
    +
      leibniz (fuel.zero Nat.One &a), (fuel.zero &g &a) in |- *.
      quod idem est.
    +
      lemma r : (&a %. &q) = 0.
      {
        ipso (fuel.exhaustion (&a %. &q) &q (division.remainder.boundedness &a &q) &hf).
      }
      match g with | | g' end.
      * quod idem est.
      * simpl in |- *.
        leibniz &r, (fuel.zero &g' (+ &q)) in |- *.
        quod idem est.
  -
    intros g a b hf hg.
    match b with | | q end.
    +
      leibniz (fuel.zero (Nat.Successor &f') &a), (fuel.zero &g &a) in |- *.
      quod idem est.
    +
      match g with | | g' end.
      *
        lemma r : (&a %. &q) = 0.
        {
          ipso (fuel.exhaustion (&a %. &q) &q (division.remainder.boundedness &a &q) &hg).
        }
        simpl in |- *.
        leibniz &r, (fuel.zero &f' (+ &q)) in |- *.
        quod idem est.
      *
        simpl in |- *.
        let proof facto := &IH &g' (+ &q) (&a %. &q)
          (fuel.bound (&a %. &q) &q &f' (division.remainder.boundedness &a &q) &hf)
          (fuel.bound (&a %. &q) &q &g' (division.remainder.boundedness &a &q) &hg).
        ipso facto.
Qed.

End fuel. (* Nat0.gcd.fuel *)

(* Nat0.gcd.recurrence *)
Theorem recurrence
  : forall (a : Nat0) (q : Nat), gcd a (+ q) = gcd (+ q) ((a %. q)).
Proof.
  intros a q.
  match q with | | q' end.
  -
    lemma r : (&a %. Nat.One) = 0.
    {
      let proof facto := fuel.exhaustion (&a %. Nat.One) Nat.One
        (division.remainder.boundedness &a Nat.One)
        (disjoin (refl _), _).
      ipso facto.
    }
    leibniz &r in |- *.
    quod idem est.
  -
    simpl in |- *.
    match (&a %. Nat.Successor &q') with | | r end |- E.
    +
      leibniz (fuel.zero &q' (+ Nat.Successor &q')), (zero (+ Nat.Successor &q')) in |- *.
      quod idem est.
    +
      simpl in |- *.
      let proof B := division.remainder.boundedness &a (Nat.Successor &q').
      leibniz &E in &B.
      let proof facto := fuel.sufficiency &q' &r (+ Nat.Successor &q') (+ &r)
        (fuel.bound (+ &r) (Nat.Successor &q') &q' &B
          (disjoin (refl _), _))
        (disjoin (refl _), _).
      ipso facto.
Qed.

(* Nat0.gcd.divisibility *)
Theorem divisibility
  : forall (b : Nat0) (a : Nat0),
      Divides (gcd a b) a /\ Divides (gcd a b) b.
Proof.
  intros b.
  lemma descent
  : Induction.Step
      (<)
      (fun (c : Nat0) . forall (a : Nat0), Divides (gcd a c) a /\ Divides (gcd a c) c).
  {
    intros c recurse a.
    match c with
    |
    | q
    end.
    + leibniz (gcd.zero a) in |- *.
      divide et impera.
      * ipso (divisibility.reflexivity a).
      * ipso (divisibility.top a).
    + leibniz (gcd.recurrence a q) in |- *.
      match (recurse
              ((a %. q))
              (division.remainder.boundedness a q) (+ q))
      with
      | d1 d2
      end.
      divide et impera.
      * match (division.specification a q)
        with
        | s1 s2
        end.
        let proof hm
          := divisibility.multiplication.closure
                (gcd (+ q) ((a %. q)))
                (+ q)
                ((a /. q))
                d1.
        leibniz (multiplication.commutativity (+ q) ((a /. q))) in hm.
        let proof ha
          := divisibility.addition.closure hm d2.
        leibniz s1 in ha.
        ipso ha.
      * ipso d1.
  }
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b)).
Qed.

Module left. (* Nat0.gcd.left *)

(* Nat0.gcd.left.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (b : Nat0), Divides (gcd a b) a.
Proof.
  intros a b.
  match (gcd.divisibility b a) with | h1 h2 end.
  ipso h1.
Qed.

Module distributivity. (* Nat0.gcd.left.distributivity *)

(* Nat0.gcd.left.distributivity.multiplication *)
Theorem multiplication
  : forall (k : Nat) (b : Nat0) (a : Nat0),
      (+ k) * gcd a b = gcd ((+ k) * a) ((+ k) * b).
Proof.
  intros k b.
  lemma descent
    : Induction.Step
        (<)
        (fun (c : Nat0) . forall (a : Nat0), (+ &k) * gcd a c = gcd ((+ &k) * a) ((+ &k) * c)).
  {
    intros c recurse a.
    match c with
    |
    | q
    end.
    + leibniz (gcd.zero a) in |- *.
      lemma facto
      : (+ &k) * &a = gcd ((+ &k) * &a) 0.
      {
        leibniz (gcd.zero ((+ k) * a)) in |- *.
        quod idem est.
      }
      ipso facto.
    + leibniz (gcd.recurrence a q) in |- *.
      lemma facto
      : (+ &k) * gcd (+ &q) (&a %. &q) = gcd ((+ &k) * &a) (+ (&k * &q)%n).
      {
        leibniz (gcd.recurrence ((+ k) * a) (k * q)%n) in |- *.
        leibniz (modulo.homogeneity a q k) in |- *.
        lemma facto
        : (+ &k) * gcd (+ &q) (&a %. &q)
        = gcd ((+ &k) * (+ &q)) ((+ &k) * (&a %. &q)).
        {
          ipso (recurse ((a %. q)) (division.remainder.boundedness a q) (+ q)).
        }
        ipso facto.
      }
      ipso facto.
  }
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b)).
Qed.

End distributivity. (* Nat0.gcd.left.distributivity *)

End left. (* Nat0.gcd.left *)

Module right. (* Nat0.gcd.right *)

(* Nat0.gcd.right.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (b : Nat0), Divides (gcd a b) b.
Proof.
  intros a b.
  match (gcd.divisibility b a) with | h1 h2 end.
  ipso h2.
Qed.

End right. (* Nat0.gcd.right *)

(* Nat0.gcd.universality *)
Theorem universality
  : forall (a : Nat0) (b : Nat0) (d : Nat0),
      Divides d a -> Divides d b -> Divides d (gcd a b).
Proof.
  lemma descent
    : Induction.Step
        (<)
        (fun (c : Nat0) . forall (a : Nat0) (d : Nat0), Divides d a -> Divides d c -> Divides d (gcd a c)).
  {
    intros c recurse a d h1 h2.
    match c with
    |
    | q
    end.
    + leibniz (gcd.zero a) in |- *.
      ipso h1.
    + leibniz (gcd.recurrence a q) in |- *.
      lemma remainder : Divides d (a %. q).
      {
        match (division.specification a q) with | s1 s2 end.
        leibniz (symm s1) in h1.
        let proof hm
          := divisibility.multiplication.closure
                d
                (+ q)
                ((a /. q))
                h2.
        leibniz (multiplication.commutativity (+ q) ((a /. q))) in hm.
        ipso (divisibility.addition.cancellation hm h1).
      }
      let proof below
        := recurse
            ((a %. q))
            (division.remainder.boundedness a q)
            (+ q)
            d
            h2.
      ipso (modus ponens below, remainder).
  }
  intros a b.
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b) &a).
Qed.

(* Nat0.gcd.commutativity *)
Theorem commutativity
  : forall (a : Nat0) (b : Nat0), gcd a b = gcd b a.
Proof.
  intros a b.
  let proof facto := divisibility.antisymmetry
    (gcd.universality
      b a
      (gcd a b)
      (gcd
        .right.divisibility a b)
      (gcd
        .left.divisibility  a b))
    (gcd.universality
      a b
      (gcd b a)
      (gcd
        .right.divisibility b a)
      (gcd
        .left.divisibility  b a)).
  ipso facto.
Qed.

(* [c] divides [gcd a b] exactly when it divides both. *)
(* Nat0.gcd.infimum *)
Local Lemma infimum
  : forall (a : Nat0) (b : Nat0) (c : Nat0),
      Divides c (gcd a b) <-> (Divides c a /\ Divides c b).
Proof.
  intros a b c.
  divide et impera.
  - intro h.
    ipso
      (conjoin
        (divisibility.transitivity &h (gcd.left.divisibility &a &b)),
        (divisibility.transitivity &h (gcd.right.divisibility &a &b))).
  - intro h.
    match &h with | ca cb end.
    ipso (gcd.universality &a &b &c &ca &cb).
Qed.

Module multiplication. (* Nat0.gcd.multiplication *)

(* Nat0.gcd.multiplication.cancellation *)
Theorem cancellation
  : forall (p : Nat0) (q : Nat0) (r : Nat0),
      Divides p (q * r) -> gcd p q = (+ Nat.One) -> Divides p r.
Proof.
  intros p q r h unity.
  match r with
  |
  | s
  end.
  - ipso (divisibility.top p).
  - lemma scaled
    : gcd ((+ s) * p) ((+ s) * q) = (+ s).
    {
      let proof dist
        := gcd.left.distributivity.multiplication s q p.
      leibniz unity in dist.
      leibniz (multiplication.right.identity (+ s)) in dist.
      symm in dist.
      ipso dist.
    }
    let proof hp
      := divisibility.multiplication.closure
            p p (+ s)
            (divisibility.reflexivity p).
    leibniz (multiplication.commutativity p (+ s)) in hp.
    leibniz (multiplication.commutativity q (+ s)) in h.
    let proof u
      := gcd.universality
            ((+ s) * p)
            ((+ s) * q)
            p hp h.
    leibniz scaled in u.
    ipso u.
Qed.

End multiplication. (* Nat0.gcd.multiplication *)

(* [gcd] with its [+] taken off. [gcd a (+ q)] is never [0], so the [0] arm
 * is never taken; it answers [Nat.One], not [q], so that the arm reads the
 * same whatever the arguments, which [recurrence] needs.
 *)
(* [Nat0 -> Nat -> Nat] *)
(* Nat0.gcd.nat *)
Definition nat := fun (a : Nat0) (q : Nat) .
  match gcd a (+ q) with
  | 0   => Nat.One
  | + g => g
  end.

Module nat. (* Nat0.gcd.nat *)

(* Nat0.gcd.nat.zero *)
Theorem zero
  : forall (a : Nat0) (q : Nat), (a %. q) = 0 -> gcd.nat a q = q.
Proof.
  intros a q e.
  simpl gcd.nat in |- *.
  leibniz (gcd.recurrence a q), e, (gcd.zero (+ q)) in |- *.
  quod idem est.
Qed.

(* Nat0.gcd.nat.recurrence *)
Theorem recurrence
  : forall (a : Nat0) (q : Nat) (r : Nat),
      (a %. q) = + r -> gcd.nat a q = gcd.nat (+ q) r.
Proof.
  intros a q r e.
  simpl gcd.nat in |- *.
  leibniz (gcd.recurrence a q), e in |- *.
  quod idem est.
Qed.

(* Nat0.gcd.nat.specification *)
Theorem specification
  : forall (q : Nat) (a : Nat0), gcd a (+ q) = + (gcd.nat a q).
Proof.
  intros q.
  lemma descent
  : Induction.Step
    (<)%n
    (fun (c : Nat) . forall (a : Nat0), gcd a (+ c) = + (gcd.nat a c)).
  {
    intros c recurse a.
    leibniz (gcd.recurrence a c) in |- *.
    match (a %. c) with
    |
    | r
    end |- e.
    + leibniz (gcd.zero (+ c)) in |- *.
      leibniz (gcd.nat.zero a c e) in |- *.
      quod idem est.
    + leibniz (gcd.nat.recurrence a c r e) in |- *.
      let proof b
        := division.remainder.boundedness a c.
      leibniz e in b.
      modus aequans
        (positive.order.embedding r c),
        b
      |- lt.
      ipso (recurse r &lt (+ c)).
  }
  ipso (Accessible.recursion &descent &q (WF.accessibility &q)).
Qed.

Module left. (* Nat0.gcd.nat.left *)

(* Nat0.gcd.nat.left.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (q : Nat), Divides (+ (gcd.nat a q)) a.
Proof.
  intros a q.
  let proof h := gcd.left.divisibility a (+ q).
  leibniz (gcd.nat.specification q a) in h.
  ipso h.
Qed.

Module distributivity. (* Nat0.gcd.nat.left.distributivity *)

(* Nat0.gcd.nat.left.distributivity.multiplication *)
Theorem multiplication
  : forall (k : Nat) (q : Nat) (a : Nat0),
      (k * gcd.nat a q)%n = gcd.nat ((+ k) * a) (k * q)%n.
Proof.
  intros k q a.
  let proof h
    := gcd.left.distributivity.multiplication k (+ q) a.
  leibniz (gcd.nat.specification q a) in h.
  let proof h
    : (+ k) * (+ (gcd.nat a q)) = gcd ((+ k) * a) (+ (k * q)%n)
    := &h.
  leibniz (gcd.nat.specification (k * q)%n ((+ k) * a)) in h.
  let proof h
    : (+ (k * gcd.nat a q)%n) = (+ (gcd.nat ((+ k) * a) (k * q)%n))
    := &h.
  ipso (positive.injectivity h).
Qed.

End distributivity. (* Nat0.gcd.nat.left.distributivity *)

End left. (* Nat0.gcd.nat.left *)

Module right. (* Nat0.gcd.nat.right *)

(* Nat0.gcd.nat.right.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (q : Nat), Divides (+ (gcd.nat a q)) (+ q).
Proof.
  intros a q.
  let proof h := gcd.right.divisibility a (+ q).
  leibniz (gcd.nat.specification q a) in h.
  ipso h.
Qed.

(* Nat0.gcd.nat.right.annihilation *)
Theorem annihilation
  : forall (a : Nat0), gcd.nat a Nat.One = Nat.One.
Proof.
  intro a.
  let proof down := gcd.nat.right.divisibility a Nat.One.
  let proof up := divisibility.bottom (+ (gcd.nat a Nat.One)).
  let proof e := divisibility.antisymmetry down up.
  ipso (positive.injectivity e).
Qed.

End right. (* Nat0.gcd.nat.right *)

(* Nat0.gcd.nat.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (q : Nat),
      Divides (+ (gcd.nat a q)) a /\ Divides (+ (gcd.nat a q)) (+ q).
Proof.
  intros a q.
  divide et impera.
  - ipso (gcd.nat.left.divisibility  a q).
  - ipso (gcd.nat.right.divisibility a q).
Qed.

(* Nat0.gcd.nat.exhaustiveness *)
Theorem exhaustiveness
  : forall (a : Nat0) (q : Nat),
      gcd.nat
        (a /. (gcd.nat a q))
        (divide.nat.exact
          q (gcd.nat a q)
          (gcd.nat.right.divisibility a q))
      = Nat.One.
Proof.
  intros a q.
  lemma top
  : (+ (gcd.nat a q)) * (a /. (gcd.nat a q)) = a.
  {
    let proof e
      := division.exactness
            a (gcd.nat a q)
            (gcd.nat.left.divisibility a q).
    leibniz (multiplication.commutativity
                (+ (gcd.nat a q))
                (a /. (gcd.nat a q))) in |- *.
    ipso e.
  }
  lemma bottom
  : (gcd.nat a q * divide.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))%n
  = q.
  {
    let proof s
      := divide.nat.exact.specification
            q (gcd.nat a q)
            (gcd.nat.right.divisibility a q).
    let proof e
      := division.exactness
            (+ q) (gcd.nat a q)
            (gcd.nat.right.divisibility a q).
    leibniz (symm s) in e.
    let proof e
      := positive.injectivity e.
    leibniz
      (Nat.multiplication.commutativity
          (gcd.nat a q)
          (divide.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))) in |- *.
    ipso e.
  }
  let proof dist
    := gcd.nat.left.distributivity.multiplication
          (gcd.nat a q)
          (divide.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))
          (a /. (gcd.nat a q)).
  leibniz top, bottom    in dist.
  match (Nat
    .multiplication
    .identity (gcd.nat a q))
  with
  | _ unit
  end.
  let proof chain := trans dist, (symm unit).
  match (Nat
    .multiplication.cancellativity
        (gcd.nat a q)
        (gcd.nat
            (a /. (gcd.nat a q))
            (divide.nat.exact
                q (gcd.nat a q)
                (gcd.nat.right.divisibility a q)))
        Nat.One)
  with
  | cancel _
  end.
  ipso (cancel chain).
Qed.

End nat. (* Nat0.gcd.nat *)

Local Close Scope principia_product_scope.

End gcd. (* Nat0.gcd *)

Module lcm. (* Nat0.lcm *)

Module right. (* Nat0.lcm.right *)

(* Nat0.lcm.right.annihilation *)
Theorem annihilation : forall (a : Nat0), lcm a 0 = 0.
Proof.
  intros a.
  simpl lcm in |- *.
  match &a with | | p end; quod idem est.
Qed.

(* Nat0.lcm.right.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (b : Nat0), Divides b (lcm a b).
Proof.
  intros a b.
  simpl lcm in |- *.
  match (gcd &a &b) with | | g end |- e.
  - ipso (divisibility.top &b).
  - let proof ga := gcd.left.divisibility &a &b.
    let proof gb := gcd.right.divisibility &a &b.
    leibniz &e in &ga, &gb.
    let proof ea := division.exactness &a &g &ga.
    let proof eb := division.exactness &b &g &gb.
    lemma facto : Divides &b (&a * (&b /. &g)).
    {
      simpl Divides in |- *.
      exists (&a /. &g).
      lemma shuffle
        : ((&b /. &g) * (+ &g)) * (&a /. &g) = ((&a /. &g) * (+ &g)) * (&b /. &g).
      {
        leibniz (multiplication.associativity (&b /. &g) (+ &g) (&a /. &g)) in |- *.
        leibniz (multiplication.associativity (&a /. &g) (+ &g) (&b /. &g)) in |- *.
        leibniz (multiplication.commutativity (+ &g) (&a /. &g)) in |- *.
        leibniz (multiplication.commutativity (+ &g) (&b /. &g)) in |- *.
        leibniz <- (multiplication.associativity (&b /. &g) (&a /. &g) (+ &g)) in |- *.
        leibniz <- (multiplication.associativity (&a /. &g) (&b /. &g) (+ &g)) in |- *.
        leibniz (multiplication.commutativity (&b /. &g) (&a /. &g)) in |- *.
        quod idem est.
      }
      leibniz &eb, &ea in &shuffle.
      ipso &shuffle.
    }
    ipso facto.
Qed.

End right. (* Nat0.lcm.right *)

(* Nat0.lcm.product *)
Theorem product : forall (a : Nat0) (b : Nat0), gcd a b * lcm a b = a * b.
Proof.
  intros a b.
  simpl lcm in |- *.
  match (gcd &a &b) with | | g end |- e.
  - let proof ga := gcd.left.divisibility &a &b.
    leibniz &e in &ga.
    simpl Divides in &ga.
    match &ga with | w ew end.
    simpl in &ew.
    leibniz <- &ew in |- *.
    quod idem est.
  - let proof gb := gcd.right.divisibility &a &b.
    leibniz &e in &gb.
    let proof eb := division.exactness &b &g &gb.
    lemma facto : (+ &g) * (&a * (&b /. &g)) = &a * &b.
    {
      leibniz <- (multiplication.associativity (+ &g) &a (&b /. &g)) in |- *.
      leibniz (multiplication.commutativity (+ &g) &a) in |- *.
      leibniz (multiplication.associativity &a (+ &g) (&b /. &g)) in |- *.
      leibniz (multiplication.commutativity (+ &g) (&b /. &g)) in |- *.
      leibniz &eb in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

(* [a * b] divides [c * a] and [c * b], so it divides their [gcd], [c * gcd a b];
 * cancelling [gcd a b] leaves [lcm a b] dividing [c].
 *)
(* Nat0.lcm.universality *)
Theorem universality
  : forall (a : Nat0) (b : Nat0) (c : Nat0),
      Divides a c -> Divides b c -> Divides (lcm a b) c.
Proof.
  intros a b c ha hb.
  match &c with | | k end.
  - ipso (divisibility.top (lcm &a &b)).
  - simpl lcm in |- *.
    match (gcd &a &b) with | | g end |- e.
    + let proof ga := gcd.left.divisibility &a &b.
      leibniz &e in &ga.
      simpl Divides in &ga.
      match &ga with | w ew end.
      simpl in &ew.
      leibniz <- &ew in &ha.
      ipso &ha.
    + let proof p := lcm.product &a &b.
      simpl lcm in &p.
      leibniz &e in &p.
      let proof p : (+ &g) * (&a * (&b /. &g)) = &a * &b := &p.
      simpl Divides in &ha, &hb.
      match &ha with | s es end.
      match &hb with | t et end.
      lemma ka : Divides (&a * &b) ((+ &k) * &a).
      {
        simpl Divides in |- *.
        exists &t.
        leibniz <- &et in |- *.
        leibniz (multiplication.associativity &a &b &t) in |- *.
        leibniz (multiplication.commutativity (&b * &t) &a) in |- *.
        quod idem est.
      }
      lemma kb : Divides (&a * &b) ((+ &k) * &b).
      {
        simpl Divides in |- *.
        exists &s.
        leibniz <- &es in |- *.
        leibniz (multiplication.associativity &a &b &s) in |- *.
        leibniz (multiplication.associativity &a &s &b) in |- *.
        leibniz (multiplication.commutativity &s &b) in |- *.
        quod idem est.
      }
      let proof u := gcd.universality ((+ &k) * &a) ((+ &k) * &b) (&a * &b) &ka &kb.
      leibniz <- (gcd.left.distributivity.multiplication &k &b &a) in &u.
      leibniz &e, <- &p in &u.
      leibniz (multiplication.commutativity (+ &k) (+ &g)) in &u.
      simpl Divides in &u.
      match &u with | w ew end.
      leibniz (multiplication.associativity (+ &g) (&a * (&b /. &g)) &w) in &ew.
      lemma facto : Divides (&a * (&b /. &g)) (+ &k).
      {
        simpl Divides in |- *.
        exists &w.
        match (&a * (&b /. &g) * &w) with | | q end.
        - ex &ew quodlibet.
        - simpl in &ew.
          let proof qk := Nat.multiplication.left.cancellation (positive.injectivity &ew).
          leibniz &qk in |- *.
          quod idem est.
      }
      ipso facto.
Qed.

Module left. (* Nat0.lcm.left *)

(* Nat0.lcm.left.annihilation *)
Theorem annihilation : forall (a : Nat0), lcm 0 a = 0.
Proof.
  intros a.
  simpl lcm in |- *.
  match (gcd 0 &a) with | | g end.
  - quod idem est.
  - quod idem est.
Qed.

(* Nat0.lcm.left.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (b : Nat0), Divides a (lcm a b).
Proof.
  intros a b.
  simpl lcm in |- *.
  match (gcd &a &b) with | | g end.
  - ipso (divisibility.top &a).
  - ipso (divisibility.multiplication.closure &a &a (&b /. &g) (divisibility.reflexivity &a)).
Qed.

Module distributivity. (* Nat0.lcm.left.distributivity *)

(* The right side divides the left, as [gcd a b] and [gcd a c] both do. Back: with
 * [e] the [gcd] of those two, the left side times [e] divides [gcd a b * gcd a c],
 * which is [e] times the right side, and [e] cancels.
 *)
(* Nat0.lcm.left.distributivity.gcd *)
Theorem gcd
  : forall (a : Nat0) (b : Nat0) (c : Nat0), gcd a (lcm b c) = lcm (gcd a b) (gcd a c).
Proof.
  intros a b c.
  lemma scale : forall (k : Nat0) (u : Nat0) (v : Nat0), k * gcd u v = gcd (k * u) (k * v).
  {
    intros k u v.
    match &k with | | p end.
    - quod idem est.
    - ipso (gcd.left.distributivity.multiplication &p &v &u).
  }
  lemma below : Divides (lcm (gcd &a &b) (gcd &a &c)) (gcd &a (lcm &b &c)).
  {
    ipso
      (lcm.universality (gcd &a &b) (gcd &a &c) (gcd &a (lcm &b &c))
        (gcd.universality &a (lcm &b &c) (gcd &a &b)
          (gcd.left.divisibility &a &b)
          (divisibility.transitivity (gcd.right.divisibility &a &b) (lcm.left.divisibility &b &c)))
        (gcd.universality &a (lcm &b &c) (gcd &a &c)
          (gcd.left.divisibility &a &c)
          (divisibility.transitivity
            (gcd.right.divisibility &a &c) (lcm.right.divisibility &b &c)))).
  }
  lemma above : Divides (gcd &a (lcm &b &c)) (lcm (gcd &a &b) (gcd &a &c)).
  {
    let proof ed1 := gcd.left.divisibility (gcd &a &b) (gcd &a &c).
    let proof ed2 := gcd.right.divisibility (gcd &a &b) (gcd &a &c).
    let proof product := lcm.product (gcd &a &b) (gcd &a &c).
    match (gcd (gcd &a &b) (gcd &a &c)) with | | k end.
    - simpl Divides in &ed1.
      match &ed1 with | w ew end.
      simpl in &ew.
      leibniz <- &ew in |- *.
      leibniz (lcm.left.annihilation (gcd &a &c)) in |- *.
      ipso (divisibility.top (gcd &a (lcm &b &c))).
    - let proof ea : Divides (+ &k) &a :=
        divisibility.transitivity &ed1 (gcd.left.divisibility &a &b).
      let proof eb : Divides (+ &k) &b :=
        divisibility.transitivity &ed1 (gcd.right.divisibility &a &b).
      let proof ec : Divides (+ &k) &c :=
        divisibility.transitivity &ed2 (gcd.right.divisibility &a &c).
      let proof ebc : Divides (+ &k) (gcd &b &c) := gcd.universality &b &c (+ &k) &eb &ec.
      let proof ga := gcd.left.divisibility &a (lcm &b &c).
      let proof gl := gcd.right.divisibility &a (lcm &b &c).
      let proof aa := divisibility.multiplication.monotonicity &ga &ea.
      let proof ac := divisibility.multiplication.monotonicity &ga &ec.
      let proof ba := divisibility.multiplication.monotonicity &ga &eb.
      leibniz (multiplication.commutativity &a &b) in &ba.
      let proof bc := divisibility.multiplication.monotonicity &gl &ebc.
      leibniz (multiplication.commutativity (lcm &b &c) (gcd &b &c)), (lcm.product &b &c) in &bc.
      let proof q1 := gcd.universality (&a * &a) (&a * &c) _ &aa &ac.
      leibniz <- (&scale &a &a &c), (multiplication.commutativity &a (gcd &a &c)) in &q1.
      let proof q2 := gcd.universality (&b * &a) (&b * &c) _ &ba &bc.
      leibniz <- (&scale &b &a &c), (multiplication.commutativity &b (gcd &a &c)) in &q2.
      let proof q3 := gcd.universality (gcd &a &c * &a) (gcd &a &c * &b) _ &q1 &q2.
      leibniz
        <- (&scale (gcd &a &c) &a &b),
        (multiplication.commutativity (gcd &a &c) (gcd &a &b)),
        <- &product,
        (multiplication.commutativity (gcd &a (lcm &b &c)) (+ &k))
        in &q3.
      ipso (divisibility.multiplication.cancellation &k &q3).
  }
  ipso (divisibility.antisymmetry &above &below).
Qed.

End distributivity. (* Nat0.lcm.left.distributivity *)

End left. (* Nat0.lcm.left *)

(* Nat0.lcm.commutativity *)
Theorem commutativity : forall (a : Nat0) (b : Nat0), lcm a b = lcm b a.
Proof.
  intros a b.
  let proof facto := divisibility.antisymmetry
    (lcm.universality &a &b (lcm &b &a)
      (lcm.right.divisibility &b &a) (lcm.left.divisibility &b &a))
    (lcm.universality &b &a (lcm &a &b)
      (lcm.right.divisibility &a &b) (lcm.left.divisibility &a &b)).
  ipso facto.
Qed.

(* [lcm a b] divides [c] exactly when both do. *)
(* Nat0.lcm.supremum *)
Local Lemma supremum
  : forall (a : Nat0) (b : Nat0) (c : Nat0),
      Divides (lcm a b) c <-> (Divides a c /\ Divides b c).
Proof.
  intros a b c.
  divide et impera.
  - intro h.
    ipso
      (conjoin
        (divisibility.transitivity (lcm.left.divisibility &a &b) &h),
        (divisibility.transitivity (lcm.right.divisibility &a &b) &h)).
  - intro h.
    match &h with | ac bc end.
    ipso (lcm.universality &a &b &c &ac &bc).
Qed.

End lcm. (* Nat0.lcm *)

Module lattice. (* Nat0.lattice *)

(* Divisibility is a lattice on [Nat0], with [gcd] as meet and [lcm] as join. It is
 * not an instance, so the lattice found for [Nat0] stays the one of [<=].
 *)
(* Nat0.lattice.divisibility *)
Theorem divisibility : Lattice Divides gcd lcm.
Proof.
  ipso
    ({| Lattice.pre :=
          {| Order.Pre.reflexivity :=
              {| Reflexive.reflexivity := divisibility.reflexivity |}
          ; Order.Pre.transitivity :=
              {| Transitive.transitivity := @divisibility.transitivity |} |}
      ; Lattice.infimum := gcd.infimum
      ; Lattice.supremum := lcm.supremum |}).
Qed.

(* The bounds and the distributivity of the divisibility lattice, not instances either. *)
Module divisibility. (* Nat0.lattice.divisibility *)

(* [1] divides every number, and every number divides [0]. *)
(* Nat0.lattice.divisibility.bounded *)
Theorem bounded : Lattice.Bounded Divides gcd lcm (+ Nat.One) 0.
Proof.
  ipso
    ({| Lattice.Bounded.below :=
          {| Lattice.Bounded.Below.lattice := lattice.divisibility
          ; Lattice.Bounded.Below.bottom := divisibility.bottom |}
      ; Lattice.Bounded.above :=
          {| Lattice.Bounded.Above.lattice := lattice.divisibility
          ; Lattice.Bounded.Above.top := divisibility.top |} |}).
Qed.

(* [gcd] distributes over [lcm]. *)
(* Nat0.lattice.divisibility.distributive *)
Theorem distributive : Lattice.Distributive Divides gcd lcm.
Proof.
  lemma distributivity
    : forall (a : Nat0) (b : Nat0) (c : Nat0),
        Lattice.Equivalent (L := lattice.divisibility)
          (gcd a (lcm b c)) (lcm (gcd a b) (gcd a c)).
  {
    intros a b c.
    leibniz (lcm.left.distributivity.gcd &a &b &c) in |- *.
    ipso
      (Lattice.equivalence.reflexivity (L := lattice.divisibility)
        (lcm (gcd &a &b) (gcd &a &c))).
  }
  ipso
    ({| Lattice.Distributive.lattice := lattice.divisibility
      ; Lattice.Distributive.distributivity := &distributivity |}).
Qed.

End divisibility. (* Nat0.lattice.divisibility *)

End lattice. (* Nat0.lattice *)

Module coprimality. (* Nat0.coprimality *)

(* Nat0.coprimality.reflection *)
Theorem reflection
  : forall (a : Nat0) (b : Nat0), coprime a b = true <-> Coprime a b.
Proof.
  intros a b.
  simpl coprime, Coprime in |- *.
  ipso (Ordered.comparison.equality.reflection (gcd a b) (+ Nat.One)).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.coprimality.reflection) :: known ().

End coprimality. (* Nat0.coprimality *)

Module trial. (* Nat0.trial *)

(* Nat0.trial.specification *)
Theorem specification
  : forall (n : Nat0) (d : Nat),
      trial n d = true
      <-> forsome (e : Nat), (e <= d)%n /\ Divides (+ (Nat.Successor e)) n.
Proof.
  intros n d.
  match d with | | d' by IH end per Nat.induction.
  - simpl trial in |- *.
    divide et impera.
    + intro h.
      modus aequans (divisibility.reflection (+ two) n), h |- dv.
      exists Nat.One.
      divide et impera.
      * ipso (disjoin (refl Nat.One), _).
      * ipso dv.
    + intro h.
      match h with | e he end.
      match he with | bounded dv end.
      simpl ( _ <= _ )%n in bounded.
      match bounded with | same | below end.
      * leibniz same in dv.
        match (divisibility.reflection (+ two) n) with | _ back end.
        ipso (back dv).
      * simpl ( _ < _ )%n in below.
        match below with | k ek end.
        match e with | | e' end; ex ek quodlibet.
  - simpl trial in |- *.
    divide et impera.
    + intro h.
      match (divides (+ (Nat.Successor (Nat.Successor d'))) n) with | | end |- D.
      * modus aequans
          (divisibility.reflection (+ (Nat.Successor (Nat.Successor d'))) n), D
        |- dv.
        exists (Nat.Successor d').
        divide et impera.
        -- ipso (disjoin (refl (Nat.Successor d')), _).
        -- ipso dv.
      * simpl in h.
        modus aequans IH, h |- w.
        match w with | e he end.
        match he with | bounded dv end.
        match (Nat.order.discreteness e d') with | _ back end.
        exists e.
        divide et impera.
        -- ipso (disjoin _, (back bounded)).
        -- ipso dv.
    + intro h.
      match h with | e he end.
      match he with | bounded dv end.
      simpl ( _ <= _ )%n in bounded.
      match bounded with | same | below end.
      * leibniz same in dv.
        match (divisibility.reflection (+ (Nat.Successor (Nat.Successor d'))) n) with
        | _ back
        end.
        leibniz (back dv) in |- *.
        quod idem est.
      * match (Nat.order.discreteness e d') with | forth _ end.
        match IH with | _ back end.
        lemma rest : trial n d' = true.
        {
          ipso (back (Exists.introduction e (conjoin (forth below), dv))).
        }
        match (divides (+ (Nat.Successor (Nat.Successor d'))) n) with | | end;
          simpl in |- *.
        -- quod idem est.
        -- ipso &rest.
Qed.

End trial. (* Nat0.trial *)

Module compositeness. (* Nat0.compositeness *)

(* Nat0.compositeness.reflection *)
Theorem reflection : forall (n : Nat0), test.composite n = true <-> Composite n.
Proof.
  intros n.
  match n with | | p end.
  - simpl test.composite in |- *.
    divide et impera.
    + intro h.
      ex h quodlibet.
    + intro h.
      simpl Composite in h.
      match h with | k hk end.
      match hk with | _ rest end.
      match rest with | below _ end.
      simpl ( _ < _ ) in below.
      match below with | j ej end.
      match k with | | q end; ex ej quodlibet.
  - match p with | | p' end.
    + simpl test.composite in |- *.
      divide et impera.
      * intro h.
        ex h quodlibet.
      * intro h.
        simpl Composite in h.
        match h with | k hk end.
        match hk with | above rest end.
        match rest with | below _ end.
        ex (order.strict.irreflexivity (+ Nat.One) (order.strict.transitivity above below))
          quodlibet.
    + match p' with | | d end.
      * simpl test.composite in |- *.
        divide et impera.
        -- intro h.
           ex h quodlibet.
        -- intro h.
           simpl Composite in h.
           match h with | k hk end.
           match hk with | above rest end.
           match rest with | below _ end.
           match k with | | q end.
           ++ simpl ( _ < _ ) in above.
              match above with | j ej end.
              ex ej quodlibet.
           ++ match q with | | e end.
              ** ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
              ** match (positive.order.embedding (Nat.Successor e) two) with
                 | forth _
                 end.
                 let proof small := Nat.successor.order.monotonicity.inversion (forth below).
                 simpl ( _ < _ )%n in small.
                 match small with | j ej end.
                 match e with | | e' end; ex ej quodlibet.
      * simpl test.composite in |- *.
        divide et impera.
        -- intro h.
           match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
           | forth _
           end.
           match (forth h) with | e he end.
           match he with | bounded dv end.
           simpl Composite in |- *.
           exists (+ (Nat.Successor e)).
           match (positive.order.embedding Nat.One (Nat.Successor e)) with | _ up end.
           match (positive.order.embedding
                    (Nat.Successor e)
                    (Nat.Successor (Nat.Successor d))) with
           | _ up'
           end.
           match (Nat.order.discreteness e d) with | _ back end.
           lemma above : (Nat.One < Nat.Successor e)%n.
           {
             simpl ( _ < _ )%n in |- *.
             exists e.
             quod idem est.
           }
           divide et impera.
           ++ ipso (up &above).
           ++ divide et impera.
              ** ipso (up' (Nat.successor.order.monotonicity (back bounded))).
              ** ipso dv.
        -- intro h.
           simpl Composite in h.
           match h with | k hk end.
           match hk with | above rest end.
           match rest with | below dv end.
           match k with | | q end.
           ++ simpl ( _ < _ ) in above.
              match above with | j ej end.
              ex ej quodlibet.
           ++ match q with | | e end.
              ** ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
              ** match (positive.order.embedding
                          (Nat.Successor e)
                          (Nat.Successor (Nat.Successor d))) with
                 | forth _
                 end.
                 let proof small := Nat.successor.order.monotonicity.inversion (forth below).
                 match (Nat.order.discreteness e d) with | down _ end.
                 match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
                 | _ back
                 end.
                 ipso (back (Exists.introduction e (conjoin (down small), dv))).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.compositeness.reflection) :: known ().

Module divisor. (* Nat0.compositeness.divisor *)

(* A composite [n] is [d * k]: when [d * d] passes [n], the cofactor [k] lies
 * below [d], so [k * k] does not pass [n].
 *)
(* Nat0.compositeness.divisor.boundedness *)
Theorem boundedness
  : forall (n : Nat0),
      Composite n -> forsome (d : Nat0), (+ Nat.One) < d /\ d * d <= n /\ Divides d n.
Proof.
  intros n h.
  match &h with | d rest end.
  match &rest with | above rest' end.
  match &rest' with | below dv end.
  match &dv with | k e end.
  match (Ordered.order.strict.trichotomy (&d * &d) &n) with | small | rest'' end.
  - exists &d.
    ipso (conjoin &above, (conjoin (disjoin _, &small), (Exists.introduction &k &e))).
  - match &rest'' with | same | big end.
    + exists &d.
      ipso (conjoin &above, (conjoin (disjoin &same, _), (Exists.introduction &k &e))).
    + lemma smaller : k < d.
      {
        match (Ordered.order.strict.trichotomy &k &d) with | less | rest3 end.
        - ipso &less.
        - lemma lower : d <= k.
          {
            match &rest3 with | same' | greater end.
            - ipso (disjoin (symm &same'), _).
            - ipso (disjoin _, &greater).
          }
          lemma reached : d * d <= n.
          {
            leibniz <- &e in |- *.
            ipso (multiplication.left.order.monotonicity &d &d &k &lower).
          }
          ex (order.strict.irreflexivity &n (Closure.Reflexive.right.absorption &big &reached))
            quodlibet.
      }
      exists &k.
      divide et impera.
      * match &k with | | p end.
        { match (multiplication.annihilation &d) with | _ zero end.
          leibniz &zero in &e.
          leibniz <- &e in &below.
          ex (order.strict.irreflexivity 0
                (Closure.Reflexive.left.absorption (order.bottom &d) &below))
            quodlibet.
        }
        match &p with | One | Successor p' end.
        { leibniz (multiplication.right.identity &d) in &e.
          leibniz &e in &below.
          ex (order.strict.irreflexivity &n &below) quodlibet.
        }
        simpl LessThan in |- *.
        exists &p'.
        quod idem est.
      * divide et impera.
        { leibniz <- &e, (multiplication.commutativity &d &k) in |- *.
          ipso (multiplication.left.order.monotonicity &k &k &d (disjoin _, &smaller)).
        }
        ipso (Exists.introduction &d (trans (multiplication.commutativity &k &d), &e)).
Qed.

End divisor. (* Nat0.compositeness.divisor *)

End compositeness. (* Nat0.compositeness *)

Module primality. (* Nat0.primality *)

(* Nat0.primality.reflection *)
Theorem reflection : forall (n : Nat0), test.prime n = true <-> Prime n.
Proof.
  intros n.
  match n with | | p end.
  - simpl test.prime in |- *.
    divide et impera.
    + intro h.
      ex h quodlibet.
    + intro h.
      simpl Prime in h.
      match h with | above _ end.
      simpl ( _ < _ ) in above.
      match above with | k e end.
      ex e quodlibet.
  - match p with | | p' end.
    + simpl test.prime in |- *.
      divide et impera.
      * intro h.
        ex h quodlibet.
      * intro h.
        simpl Prime in h.
        match h with | above _ end.
        ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
    + match p' with | | d end.
      * simpl test.prime in |- *.
        divide et impera.
        -- intro h.
           simpl Prime in |- *.
           divide et impera.
           ++ simpl ( _ < _ ) in |- *.
              exists Nat.One.
              quod idem est.
           ++ intros k hk.
              match (divisibility.bound k two hk) with | same | below end.
              ** ipso (disjoin _, same).
              ** match k with | | q end.
                 --- simpl Divides in hk.
                     match hk with | j ej end.
                     ex ej quodlibet.
                 --- match q with | | e end.
                     +++ ipso (disjoin (refl (+ Nat.One)), _).
                     +++ match (positive.order.embedding
                                  (Nat.Successor e)
                                  two) with
                         | forth _
                         end.
                         let proof small := Nat.successor.order.monotonicity.inversion (forth below).
                         simpl ( _ < _ )%n in small.
                         match small with | j ej end.
                         match e with | | e' end; ex ej quodlibet.
        -- intro h.
           quod idem est.
      * simpl test.prime in |- *.
        divide et impera.
        -- intro h.
           match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried.
           ++ ex h quodlibet.
           ++ simpl Prime in |- *.
              divide et impera.
              ** simpl ( _ < _ ) in |- *.
                 exists (Nat.Successor d).
                 quod idem est.
              ** intros k hk.
                 match (divisibility.bound k (Nat.Successor (Nat.Successor d)) hk) with
                 | same | below
                 end.
                 --- ipso (disjoin _, same).
                 --- match k with | | q end.
                     +++ simpl Divides in hk.
                         match hk with | j ej end.
                         ex ej quodlibet.
                     +++ match q with | | e end.
                         *** ipso (disjoin (refl (+ Nat.One)), _).
                         *** match (positive.order.embedding
                                      (Nat.Successor e)
                                      (Nat.Successor (Nat.Successor d))) with
                             | forth _
                             end.
                             let proof small :=
                               Nat.successor.order.monotonicity.inversion (forth below).
                             match (Nat.order.discreteness e d) with | down _ end.
                             match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d)
                             with
                             | _ back
                             end.
                             let proof hit := back (Exists.introduction e (conjoin (down small), hk)).
                             leibniz tried in hit.
                             ex hit quodlibet.
        -- intro h.
           match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried.
           ++ match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
              | forth _
              end.
              match (forth tried) with | e he end.
              match he with | bounded dv end.
              simpl Prime in h.
              match h with | _ only end.
              match (only (+ (Nat.Successor e)) dv) with | one | whole end.
              ** let proof one' := positive.injectivity one.
                 ex one' quodlibet.
              ** let proof whole' := Nat.successor.injectivity (positive.injectivity whole).
                 match (Nat.order.discreteness e d) with | _ up end.
                 let proof strict := up bounded.
                 leibniz whole' in strict.
                 ex (Nat.order.strict.irreflexivity (Nat.Successor d) strict) quodlibet.
           ++ quod idem est.
Qed.

(* Nat0.primality.parity *)
Theorem parity
  : forall (p : Nat0), Prime p -> Even p -> p = + two.
Proof.
  intros p h ev.
  simpl Prime in h.
  match h with | _ only end.
  simpl Even in ev.
  match (only (+ two) ev) with | one | whole end.
  - let proof one' := positive.injectivity one.
    ex one' quodlibet.
  - ipso whole.
Qed.

(* Nat0.primality.coprimality *)
Theorem coprimality
  : forall (p : Nat0) (n : Nat0), Prime p -> ~ (Divides p n) -> Coprime p n.
Proof.
  intros p n h free.
  simpl Prime in h.
  match h with | _ only end.
  simpl Coprime in |- *.
  match (only (gcd p n) (gcd.left.divisibility p n)) with | one | whole end.
  - ipso one.
  - let proof shared := gcd.right.divisibility p n.
    leibniz whole in shared.
    ex (free shared) quodlibet.
Qed.

(* Nat0.primality.dichotomy *)
Theorem dichotomy
  : forall (n : Nat0), (+ Nat.One) < n -> Prime n \/ Composite n.
Proof.
  intros n above.
  match n with | | p end.
  - simpl ( _ < _ ) in above.
    match above with | j ej end.
    ex ej quodlibet.
  - match p with | | p' end.
    + ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
    + match p' with | | d end.
      * lemma side : Prime (+ two).
        {
          per reflexionem primality.reflection.
        }
        ipso (disjoin &side, _).
      * match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried.
        -- match (compositeness.reflection (+ (Nat.Successor (Nat.Successor d)))) with
           | forth _
           end.
           ipso (disjoin _, (forth tried)).
        -- lemma prime : test.prime (+ (Nat.Successor (Nat.Successor d))) = true.
           {
             simpl test.prime in |- *.
             leibniz tried in |- *.
             quod idem est.
           }
           match (primality.reflection (+ (Nat.Successor (Nat.Successor d)))) with
           | forth _
           end.
           ipso (disjoin (forth &prime), _).
Qed.

End primality. (* Nat0.primality *)


Module parity. (* Nat0.parity *)

(* Nat0.parity.totality *)
Theorem totality : forall (n : Nat0), Even n \/ Odd n.
Proof.
  intros n.
  match n with | | p end.
  - lemma side : Even 0.
    {
      per reflexionem divisibility.reflection.
    }
    ipso (disjoin &side, _).
  - match p with | | p' by IH end per Nat.induction.
    + lemma side : Odd (+ Nat.One).
      {
        simpl Odd in |- *.
        exists 0.
        quod idem est.
      }
      ipso (disjoin _, &side).
    + match IH with | even | odd end.
      * lemma side : Odd (+ Nat.Successor &p').
        {
          simpl Even, Divides in even.
          match even with | k e end.
          simpl Odd in |- *.
          exists k.
          leibniz e, (addition.commutativity (+ &p') (+ Nat.One)) in |- *.
          quod idem est.
        }
        ipso (disjoin _, &side).
      * lemma side : Even (+ Nat.Successor &p').
        {
          simpl Odd in odd.
          match odd with | k e end.
          leibniz (addition.commutativity ((+ two) * &k) (+ Nat.One)) in &e.
          simpl Even in |- *.
          simpl Divides in |- *.
          exists ((+ Nat.One) + k).
          leibniz
            (multiplication.left.distributivity.over.addition
                (+ two)
                (+ Nat.One)
                k) in |- *.
          lemma facto
          : ((+ Nat.One) + (+ Nat.One)) + ((+ two) * &k)
          = (+ (Nat.Successor &p')).
          {
            leibniz (addition.associativity
                        (+ Nat.One)
                        (+ Nat.One)
                        ((+ two) * k)) in |- *.
            leibniz e in |- *.
            quod idem est.
          }
          ipso facto.
        }
        ipso (disjoin &side, _).
Qed.

Module even. (* Nat0.parity.even *)

Module addition. (* Nat0.parity.even.addition *)

(* Nat0.parity.even.addition.closure *)
Theorem closure
  : forall {m : Nat0} {n : Nat0}, Even m -> Even n -> Even (m + n).
Proof.
  intros m n h1 h2.
  simpl Even in h1, h2 |- *.
  ipso (divisibility.addition.closure h1 h2).
Qed.

End addition. (* Nat0.parity.even.addition *)

(* Nat0.parity.even.reflection *)
Theorem reflection : forall (n : Nat0), test.even n = true <-> Even n.
Proof.
  intros n.
  simpl test.even, Even in |- *.
  ipso (divisibility.reflection (+ two) n).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.parity.even.reflection) :: known ().

End even. (* Nat0.parity.even *)

Module odd. (* Nat0.parity.odd *)

Module addition. (* Nat0.parity.odd.addition *)

(* Nat0.parity.odd.addition.evenness *)
Theorem evenness
  : forall {m : Nat0} {n : Nat0}, Odd m -> Odd n -> Even (m + n).
Proof.
  intros m n h1 h2.
  simpl Odd in h1, h2.
  simpl Even in |- *.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  leibniz (addition.commutativity ((+ two) * &k1) (+ Nat.One)) in &e1.
  leibniz (addition.commutativity ((+ two) * &k2) (+ Nat.One)) in &e2.
  simpl Divides in |- *.
  exists ((+ Nat.One) + (k1 + k2)).
  symm in e1, e2.
  leibniz e1, e2 in |- *.
  leibniz (multiplication.left.distributivity.over.addition
              (+ two)
              (+ Nat.One)
              (k1 + k2)) in |- *.
  leibniz (multiplication.left.distributivity.over.addition
              (+ two)
              k1
              k2) in |- *.
  lemma facto
  : ((+ Nat.One) + (+ Nat.One)) + (((+ two) * &k1) + ((+ two) * &k2))
  = ((+ Nat.One) + ((+ two) * &k1)) + ((+ Nat.One) + ((+ two) * &k2)).
  {
    leibniz (addition.interchange
                (+ Nat.One) ((+ two) * k1)
                (+ Nat.One) ((+ two) * k2)) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End addition. (* Nat0.parity.odd.addition *)

(* Nat0.parity.odd.reflection *)
Theorem reflection : forall (n : Nat0), test.odd n = true <-> Odd n.
Proof.
  intros n.
  simpl test.odd in |- *.
  divide et impera.
  - intro e.
    modus aequans
      (Ordered.comparison.equality.reflection (n %. two) (+ Nat.One)),
      e
    |- r1.
    simpl Odd in |- *.
    exists (n /. two).
    let proof r := division.dividend.reconstruction n two.
    leibniz r1 in r.
    leibniz (multiplication.commutativity
               (+ two)
               (n /. two)) in |- *.
    ipso r.
  - intro h.
    simpl Odd in h.
    match h with | k hk end.
    lemma witness
    : ((k * (+ two)) + (+ Nat.One) = n)
      /\ (+ Nat.One) < (+ two).
    {
      divide et impera.
      - leibniz (multiplication.commutativity k (+ two)) in |- *.
        ipso hk.
      - simpl ( _ < _ ) in |- *.
        exists Nat.One.
        quod idem est.
    }
    match (division.uniqueness n two k (+ Nat.One) witness) with
    | _ rest
    end.
    match (Ordered.comparison.equality.reflection
             (n %. two)
             (+ Nat.One)) with
    | _ back
    end.
    ipso (back rest).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.parity.odd.reflection) :: known ().

End odd. (* Nat0.parity.odd *)

(* Nat0.parity.exclusion *)
Theorem exclusion : forall (n : Nat0), ~ (Even n /\ Odd n).
Proof.
  intros n.
  simpl (~ _) in |- *.
  intro h.
  match h with | he ho end.
  simpl Even in he.
  modus aequans (divisibility.remainder n two), he |- zero.
  match (parity.odd.reflection n) with | _ back end.
  let proof o := back ho.
  simpl test.odd in o.
  modus aequans
    (Ordered.comparison.equality.reflection (n %. two) (+ Nat.One)),
    o
  |- one.
  leibniz zero in one.
  ex one quodlibet.
Qed.

End parity. (* Nat0.parity *)

Module fibonacci. (* Nat0.fibonacci *)

(* Nat0.fibonacci.zero *)
Theorem zero : fibonacci 0 = 0.
Proof.
  quod idem est.
Qed.

(* Nat0.fibonacci.one *)
Theorem one : fibonacci (+ Nat.One) = + Nat.One.
Proof.
  quod idem est.
Qed.

(* Nat0.fibonacci.recurrence *)
Theorem recurrence
  : forall (n : Nat0), fibonacci (++ (++ n)) = fibonacci (++ n) + fibonacci n.
Proof.
  intros n.
  match n with | | p end.
  - quod idem est.
  - simpl in |- *.
    leibniz (addition.commutativity
               (Product.first (fibonacci_pair p))
               (Product.second (fibonacci_pair p))) in |- *.
    quod idem est.
Qed.

(* Nat0.fibonacci.monotonicity *)
Theorem monotonicity : forall (n : Nat0), fibonacci n <= fibonacci (++ n).
Proof.
  intros n.
  match n with | | p end.
  - simpl in |- *.
    simpl ( _ <= _ ) in |- *.
    lemma below : 0 < + Nat.One.
    {
      simpl ( _ < _ ) in |- *.
      exists Nat.One.
      quod idem est.
    }
    ipso (disjoin _, &below).
  - simpl in |- *.
    match p with | | q end.
    + simpl in |- *.
      simpl ( _ <= _ ) in |- *.
      ipso (disjoin (refl (+ Nat.One)), _).
    + simpl in |- *.
      let proof facto := addition.right.order.extensivity
        (Product.first (fibonacci_pair q))
        (Product.second (fibonacci_pair q)).
      ipso facto.
Qed.

(* Nat0.fibonacci.coprimality *)
Theorem coprimality : forall (n : Nat0), Coprime (fibonacci n) (fibonacci (++ n)).
Proof.
  intros n.
  simpl Coprime in |- *.
  lemma core
  : forall (p : Nat) (d : Nat0),
      Divides d (Product.first (fibonacci_pair p))
      -> Divides d (Product.second (fibonacci_pair p))
      -> Divides d (+ Nat.One).
  {
    intros p.
    match p with | | q by IH end per Nat.induction.
    - intros d h1 h2.
      ipso h1.
    - intros d h1 h2.
      simpl in h1, h2.
      leibniz (addition.commutativity
                 (Product.first (fibonacci_pair q))
                 (Product.second (fibonacci_pair q))) in h2.
      ipso (IH d (divisibility.addition.cancellation h1 h2) h1).
  }
  match n with | | p end.
  - quod idem est.
  - let proof g1 := gcd.left.divisibility (fibonacci (+ p)) (fibonacci (++ (+ p))).
    let proof g2 := gcd.right.divisibility (fibonacci (+ p)) (fibonacci (++ (+ p))).
    let proof unit := &core p (gcd (fibonacci (+ p)) (fibonacci (++ (+ p)))) g1 g2.
    let proof facto := divisibility.antisymmetry
      unit
      (divisibility.bottom (gcd (fibonacci (+ p)) (fibonacci (++ (+ p))))).
    ipso facto.
Qed.

(* Nat0.fibonacci.addition *)
Theorem addition
  : forall (m : Nat0) (n : Nat0),
      fibonacci (++ (m + n))
      = (fibonacci (++ m) * fibonacci (++ n)) + (fibonacci m * fibonacci n).
Proof.
  intros m n.
  match n with | | p end.
  - leibniz (addition.right.identity m) in |- *.
    let proof f1 : fibonacci (++ 0) = + Nat.One := refl (+ Nat.One).
    leibniz f1 in |- *.
    leibniz fibonacci.zero in |- *.
    leibniz (multiplication.right.identity (fibonacci (++ m))) in |- *.
    match (multiplication.annihilation (fibonacci m)) with | _ none end.
    leibniz none in |- *.
    leibniz (addition.right.identity (fibonacci (++ m))) in |- *.
    quod idem est.
  - lemma core
    : forall (q : Nat) (a : Nat0),
        fibonacci (++ (a + (+ q)))
        = (fibonacci (++ a) * fibonacci (++ (+ q))) + (fibonacci a * fibonacci (+ q)).
    {
      intros q.
      match q with | | q' by IH end per Nat.induction.
      - intro a.
        lemma shift : a + (+ Nat.One) = ++ a.
        {
          leibniz (addition.commutativity a (+ Nat.One)) in |- *.
          leibniz <- (incrementation.specification a) in |- *.
          quod idem est.
        }
        leibniz &shift in |- *.
        leibniz (fibonacci.recurrence a) in |- *.
        let proof f2 : fibonacci (++ (+ Nat.One)) = + Nat.One := refl (+ Nat.One).
        leibniz f2 in |- *.
        leibniz fibonacci.one in |- *.
        leibniz (multiplication.right.identity (fibonacci (++ a))) in |- *.
        leibniz (multiplication.right.identity (fibonacci a)) in |- *.
        quod idem est.
      - intro a.
        lemma shift : a + (+ (Nat.Successor q')) = (++ a) + (+ q').
        {
          let proof s : (+ (Nat.Successor q')) = (+ Nat.One) + (+ q')
            := incrementation.specification (+ q').
          leibniz s in |- *.
          leibniz <- (addition.associativity a (+ Nat.One) (+ q')) in |- *.
          leibniz (addition.commutativity a (+ Nat.One)) in |- *.
          leibniz <- (incrementation.specification a) in |- *.
          quod idem est.
        }
        leibniz &shift in |- *.
        leibniz (IH (++ a)) in |- *.
        leibniz (fibonacci.recurrence a) in |- *.
        let proof ea
          : fibonacci (++ (+ (Nat.Successor q')))
            = fibonacci (++ (+ q')) + fibonacci (+ q')
          := fibonacci.recurrence (+ q').
        let proof eb : fibonacci (+ (Nat.Successor q')) = fibonacci (++ (+ q'))
          := refl (fibonacci (++ (+ q'))).
        leibniz ea in |- *.
        leibniz eb in |- *.
        leibniz (multiplication.right.distributivity.over.addition
                   (fibonacci (++ (+ q'))) (fibonacci (++ a)) (fibonacci a)) in |- *.
        leibniz (multiplication.left.distributivity.over.addition
                   (fibonacci (++ a)) (fibonacci (++ (+ q'))) (fibonacci (+ q'))) in |- *.
        leibniz (addition.associativity
                   (fibonacci (++ a) * fibonacci (++ (+ q')))
                   (fibonacci a * fibonacci (++ (+ q')))
                   (fibonacci (++ a) * fibonacci (+ q'))) in |- *.
        leibniz (addition.associativity
                   (fibonacci (++ a) * fibonacci (++ (+ q')))
                   (fibonacci (++ a) * fibonacci (+ q'))
                   (fibonacci a * fibonacci (++ (+ q')))) in |- *.
        leibniz (addition.commutativity
                   (fibonacci a * fibonacci (++ (+ q')))
                   (fibonacci (++ a) * fibonacci (+ q'))) in |- *.
        quod idem est.
    }
    ipso (&core p m).
Qed.

(* Nat0.fibonacci.divisibility *)
Theorem divisibility
  : forall (m : Nat0) (n : Nat0), Divides m n -> Divides (fibonacci m) (fibonacci n).
Proof.
  intros m n h.
  simpl Divides in h.
  match h with | k e end.
  leibniz <- e in |- *.
  lemma core : forall (c : Nat0) (j : Nat0), Divides (fibonacci (++ c)) (fibonacci ((++ c) * j)).
  {
    intros c j.
    match j with | | q end.
    - match (multiplication.annihilation (++ c)) with | _ none end.
      leibniz none in |- *.
      leibniz fibonacci.zero in |- *.
      ipso (divisibility.top (fibonacci (++ c))).
    - match q with | | q' by IH end per Nat.induction.
      + leibniz (multiplication.right.identity (++ c)) in |- *.
        ipso (divisibility.reflexivity (fibonacci (++ c))).
      + lemma index : (++ c) * (+ (Nat.Successor q')) = ++ (((++ c) * (+ q')) + c).
        {
          let proof s : (+ (Nat.Successor q')) = (+ Nat.One) + (+ q')
            := incrementation.specification (+ q').
          leibniz s in |- *.
          leibniz (addition.commutativity (+ Nat.One) (+ q')) in |- *.
          leibniz (multiplication.left.distributivity.over.addition (++ c) (+ q') (+ Nat.One))
            in |- *.
          leibniz (multiplication.right.identity (++ c)) in |- *.
          leibniz (incrementation.specification (((++ c) * (+ q')) + c)) in |- *.
          leibniz (incrementation.specification c) in |- *.
          leibniz (addition.left.commutativity (((+ Nat.One) + c) * (+ q')) (+ Nat.One) c)
            in |- *.
          quod idem est.
        }
        leibniz &index in |- *.
        leibniz (fibonacci.addition ((++ c) * (+ q')) c) in |- *.
        let proof d1
          := divisibility.multiplication.closure
               (fibonacci (++ c))
               (fibonacci (++ c))
               (fibonacci (++ ((++ c) * (+ q'))))
               (divisibility.reflexivity (fibonacci (++ c))).
        leibniz (multiplication.commutativity
                   (fibonacci (++ c))
                   (fibonacci (++ ((++ c) * (+ q'))))) in d1.
        let proof d2
          := divisibility.multiplication.closure
               (fibonacci (++ c))
               (fibonacci ((++ c) * (+ q')))
               (fibonacci c)
               IH.
        ipso (divisibility.addition.closure d1 d2).
  }
  match m with | | r end.
  - simpl in |- *.
    ipso (divisibility.reflexivity 0).
  - match r with | | r' end.
    + ipso (&core 0 k).
    + ipso (&core (+ r') k).
Qed.

Module distributivity. (* Nat0.fibonacci.distributivity *)

Module over. (* Nat0.fibonacci.distributivity.over *)

(* Nat0.fibonacci.distributivity.over.gcd *)
Theorem gcd
  : forall (m : Nat0) (n : Nat0), fibonacci (gcd m n) = gcd (fibonacci m) (fibonacci n).
Proof.
  intros m n.
  lemma descent
  : Induction.Step
      (<)
      (fun (c : Nat0) .
         forall (a : Nat0) (d : Nat0),
           Divides d (fibonacci a)
           -> Divides d (fibonacci c)
           -> Divides d (fibonacci (gcd a c))).
  {
    intros c recurse a d da dc.
    match c with
    |
    | q
    end.
    - leibniz (gcd.zero a) in |- *.
      ipso da.
    - leibniz (gcd.recurrence a q) in |- *.
      lemma fb : Divides d (fibonacci ((a /. q) * (+ q))).
      {
        lemma multiple : Divides (+ q) ((a /. q) * (+ q)).
        {
          simpl Divides in |- *.
          exists (a /. q).
          leibniz (multiplication.commutativity (+ q) (a /. q)) in |- *.
          quod idem est.
        }
        ipso (divisibility.transitivity dc (fibonacci.divisibility (+ q) ((a /. q) * (+ q)) &multiple)).
      }
      lemma last
      : forall (r : Nat0),
          ((a /. q) * (+ q)) + (++ r) = a -> Divides d (fibonacci (++ r)).
      {
        intros r whole.
        lemma shift : ((a /. q) * (+ q)) + (++ r) = ++ (((a /. q) * (+ q)) + r).
        {
          leibniz (incrementation.specification r) in |- *.
          leibniz (incrementation.specification (((a /. q) * (+ q)) + r)) in |- *.
          leibniz (addition.left.commutativity ((a /. q) * (+ q)) (+ Nat.One) r) in |- *.
          quod idem est.
        }
        leibniz &shift in whole.
        leibniz <- whole in da.
        leibniz (fibonacci.addition ((a /. q) * (+ q)) r) in da.
        leibniz (addition.commutativity
                   (fibonacci (++ ((a /. q) * (+ q))) * fibonacci (++ r))
                   (fibonacci ((a /. q) * (+ q)) * fibonacci r)) in da.
        let proof dp
          := divisibility.multiplication.closure
               d (fibonacci ((a /. q) * (+ q))) (fibonacci r) &fb.
        let proof dq := divisibility.addition.cancellation dp da.
        lemma unity : gcd d (fibonacci (++ ((a /. q) * (+ q)))) = + Nat.One.
        {
          let proof g1
            := gcd.left.divisibility d (fibonacci (++ ((a /. q) * (+ q)))).
          let proof g2
            := gcd.right.divisibility d (fibonacci (++ ((a /. q) * (+ q)))).
          let proof g3 := divisibility.transitivity g1 &fb.
          let proof g4
            := gcd.universality
                 (fibonacci ((a /. q) * (+ q)))
                 (fibonacci (++ ((a /. q) * (+ q))))
                 (gcd d (fibonacci (++ ((a /. q) * (+ q)))))
                 g3 g2.
          let proof c1 := fibonacci.coprimality ((a /. q) * (+ q)).
          simpl Coprime in c1.
          leibniz c1 in g4.
          let proof facto := divisibility.antisymmetry
            g4
            (divisibility.bottom (gcd d (fibonacci (++ ((a /. q) * (+ q)))))).
          ipso facto.
        }
        let proof facto := gcd.multiplication.cancellation
          d (fibonacci (++ ((a /. q) * (+ q)))) (fibonacci (++ r)) dq &unity.
        ipso facto.
      }
      lemma dr : Divides d (fibonacci (a %. q)).
      {
        let proof whole := division.dividend.reconstruction a q.
        match (a %. q) with | | s end |- rest.
        - leibniz fibonacci.zero in |- *.
          ipso (divisibility.top d).
        - match s with | | s' end.
          + ipso (&last 0 whole).
          + ipso (&last (+ s') whole).
      }
      ipso (recurse (a %. q) (division.remainder.boundedness a q) (+ q) d dc &dr).
  }
  let proof below
    := Accessible.recursion &descent n (order.strict.wellfoundedness n)
         m
         (gcd (fibonacci m) (fibonacci n))
         (gcd.left.divisibility (fibonacci m) (fibonacci n))
         (gcd.right.divisibility (fibonacci m) (fibonacci n)).
  let proof above
    := gcd.universality
         (fibonacci m) (fibonacci n) (fibonacci (gcd m n))
         (fibonacci.divisibility (gcd m n) m (gcd.left.divisibility m n))
         (fibonacci.divisibility (gcd m n) n (gcd.right.divisibility m n)).
  ipso (divisibility.antisymmetry above below).
Qed.

End over. (* Nat0.fibonacci.distributivity.over *)

End distributivity. (* Nat0.fibonacci.distributivity *)

End fibonacci. (* Nat0.fibonacci *)

Module narrowing. (* Nat0.narrowing *)

Module nat. (* Nat0.narrowing.nat *)

(* Nat0.narrowing.nat.retraction *)
Theorem retraction
  : forall (p : Nat), convert.into.nat (+ p) = Some p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Nat0.narrowing.nat.specification *)
Theorem specification
  : forall (n : Nat0) (p : Nat), convert.into.nat n = Some p <-> n = + p.
Proof.
  intros n p.
  divide et impera.
  - intro e.
    match n with | Zero | Positive q end.
    + ex e quodlibet.
    + simpl convert.into.nat in e.
      let proof f := Option.some.injectivity e.
      leibniz f in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat.retraction p).
Qed.

(* Nat0.narrowing.nat.failure *)
Theorem failure
  : forall (n : Nat0), convert.into.nat n = None <-> n = 0.
Proof.
  intro n.
  divide et impera.
  - intro e.
    match n with | Zero | Positive q end.
    + quod idem est.
    + ex e quodlibet.
  - intro e.
    leibniz e in |- *.
    quod idem est.
Qed.

End nat. (* Nat0.narrowing.nat *)

End narrowing. (* Nat0.narrowing *)

Module successor. (* Nat0.successor *)

(* Nat0.successor.specification *)
Theorem specification : forall (n : Nat0), (+ (successor n)) = n + (+ Nat.One).
Proof.
  intro n.
  match &n with | | p end.
  -
    quod idem est.
  -
    simpl successor in |- *.
    simpl in |- *.
    leibniz (Nat.addition.commutativity &p Nat.One) in |- *.
    quod idem est.
Qed.

End successor. (* Nat0.successor *)

Module halving. (* Nat0.halving *)

(* Nat0.halving.retraction *)
Theorem retraction
  : forall (bit : Bool) (n : Nat0), halve (append.bit bit n) = n.
Proof.
  intros bit n.
  let proof twice := multiplication.right.doubling &n.
  simpl halve in |- *.
  match &bit with | true | false end.
  -
    lemma sum : &n * (+ two) + (+ Nat.One) = append.bit true &n.
    {
      leibniz &twice, (addition.commutativity (&n + &n) (+ Nat.One)) in |- *.
      simpl append.bit in |- *.
      ipso (incrementation.specification (&n + &n)).
    }
    lemma below : (+ Nat.One) < + two.
    {
      simpl LessThan in |- *.
      exists Nat.One.
      quod idem est.
    }
    match (division.uniqueness (append.bit true &n) two &n (+ Nat.One)
      (conjoin &sum, &below))
    with | quotient _ end.
    ipso &quotient.
  -
    lemma sum : &n * (+ two) + 0 = append.bit false &n.
    {
      leibniz (addition.right.identity (&n * (+ two))), &twice in |- *.
      quod idem est.
    }
    match (division.uniqueness (append.bit false &n) two &n 0
      (conjoin &sum, (addition.right.order.positivity 0 two)))
    with | quotient _ end.
    ipso &quotient.
Qed.

Module strict. (* Nat0.halving.strict *)

(* Nat0.halving.strict.boundedness *)
Theorem boundedness : forall (p : Nat), halve (+ p) < + p.
Proof.
  intro p.
  let proof r := division.dividend.reconstruction (+ &p) two.
  simpl halve in |- *.
  match ((+ &p) /. two) with | Zero | Positive q end |- e.
  -
    ipso (addition.right.order.positivity 0 &p).
  -
    let proof twice := multiplication.right.doubling (+ &q).
    leibniz &twice in &r.
    simpl LessThan in |- *.
    match ((+ &p) %. two) with | Zero | Positive s end |- f.
    +
      leibniz (addition.right.identity ((+ &q) + (+ &q))) in &r.
      exists &q.
      ipso &r.
    +
      leibniz (addition.associativity (+ &q) (+ &q) (+ &s)) in &r.
      exists (&q + &s)%n.
      ipso &r.
Qed.

End strict. (* Nat0.halving.strict *)

End halving. (* Nat0.halving *)

(* The laws of [shift.left] and [shift.right]. *)
Module shifting. (* Nat0.shifting *)

(* Nat0.shifting.retraction *)
Theorem retraction
  : forall (n : Nat0) (k : Nat0), shift.right (shift.left n k) k = n.
Proof.
  intros n k.
  match &k with | | k' end.
  -
    simpl shift.left, shift.right in |- *.
    simpl in |- *.
    ipso (multiplication.right.identity &n).
  -
    simpl shift.left, shift.right in |- *.
    simpl power in |- *.
    lemma sum
      : &n * (+ (two ^ &k')%n) + 0 = &n * (+ (two ^ &k')%n).
    {
      let proof right := addition.right.identity (&n * (+ (two ^ &k')%n)).
      ipso &right.
    }
    match (division.uniqueness (&n * (+ (two ^ &k')%n))
      (two ^ &k')%n &n 0
      (conjoin &sum, (addition.right.order.positivity 0 (two ^ &k')%n)))
    with | quotient _ end.
    ipso &quotient.
Qed.

Module left. (* Nat0.shifting.left *)

(* Nat0.shifting.left.doubling *)
Theorem doubling
  : forall (n : Nat0), shift.left n (+ Nat.One) = (+ two) * n.
Proof.
  intro n.
  simpl shift.left in |- *.
  simpl in |- *.
  ipso (multiplication.commutativity &n (+ two)).
Qed.

(* Nat0.shifting.left.successor *)
Theorem successor
  : forall (n : Nat0) (k : Nat),
      shift.left n (+ (Nat.Successor k))
      = shift.left ((+ two) * n) (+ k).
Proof.
  intros n k.
  lemma facto
    : &n * ((+ two) * (+ (two ^ &k)%n))
      = ((+ two) * &n) * (+ (two ^ &k)%n).
  {
    leibniz
      <- (multiplication.associativity
            &n (+ two) (+ (two ^ &k)%n)),
      (multiplication.commutativity &n (+ two))
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Nat0.shifting.left.multiplication *)
Theorem multiplication
  : forall (n : Nat0) (k : Nat0), shift.left n k = n * shift.left (+ Nat.One) k.
Proof.
  intros n k.
  simpl shift.left in |- *.
  leibniz (multiplication.left.identity ((+ two) ^ &k)) in |- *.
  quod idem est.
Qed.

(* Nat0.shifting.left.additivity *)
Theorem additivity
  : forall (n : Nat0) (a : Nat0) (b : Nat0), shift.left n (a + b) = shift.left (shift.left n a) b.
Proof.
  intros n a b.
  simpl shift.left in |- *.
  leibniz
    (exponentiation.addition.homomorphism (+ two) &a &b),
    <- (multiplication.associativity
         &n ((+ two) ^ &a) ((+ two) ^ &b))
    in |- *.
  quod idem est.
Qed.

End left. (* Nat0.shifting.left *)

Module right. (* Nat0.shifting.right *)

(* Nat0.shifting.right.successor *)
Theorem successor
  : forall (n : Nat0) (i : Nat0), shift.right n (++ i) = shift.right (halve n) i.
Proof.
  intros n i.
  match &i with | | k end.
  -
    quod idem est.
  -
    simpl shift.right, halve, increment, Nat.increment in |- *.
    leibniz (division.iteration &n two (two ^ &k)%n) in |- *.
    quod idem est.
Qed.

(* Nat0.shifting.right.quotient *)
Theorem quotient
  : forall (n : Nat0) (k : Nat), shift.right n (+ k) = n /. (two ^ k)%n.
Proof.
  intros n k.
  quod idem est.
Qed.

(* Nat0.shifting.right.additivity *)
Theorem additivity
  : forall (n : Nat0) (a : Nat0) (b : Nat0),
      shift.right n (a + b) = shift.right (shift.right n a) b.
Proof.
  intros n a b.
  match &a with | | p end; match &b with | | q end.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    simpl in |- *.
    leibniz
      (division.iteration &n (two ^ &p)%n (two ^ &q)%n),
      <- (positive.injectivity
           (simpl (exponentiation.addition.homomorphism (+ two) (+ &p) (+ &q))))
      in |- *.
    quod idem est.
Qed.

End right. (* Nat0.shifting.right *)

End shifting. (* Nat0.shifting *)

Module bit. (* Nat0.bit *)

(* Nat0.bit.absence *)
Theorem absence
  : forall (i : Nat0), test.bit 0 i = false.
Proof.
  intro i.
  simpl test.bit, shift.right in |- *.
  match &i with | | k end.
  -
    quod idem est.
  -
    quod idem est.
Qed.

(* Nat0.bit.parity *)
Theorem parity
  : forall (bit : Bool) (n : Nat0), test.bit (append.bit bit n) 0 = bit.
Proof.
  intros bit n.
  let proof twice := multiplication.right.doubling &n.
  simpl test.bit, shift.right, test.odd in |- *.
  match &bit with | true | false end.
  -
    lemma sum : &n * (+ two) + (+ Nat.One) = append.bit true &n.
    {
      leibniz &twice, (addition.commutativity (&n + &n) (+ Nat.One)) in |- *.
      simpl append.bit in |- *.
      ipso (incrementation.specification (&n + &n)).
    }
    lemma below : (+ Nat.One) < + two.
    {
      simpl LessThan in |- *.
      exists Nat.One.
      quod idem est.
    }
    match (division.uniqueness (append.bit true &n) two &n (+ Nat.One)
      (conjoin &sum, &below))
    with | _ remainder end.
    leibniz &remainder in |- *.
    quod idem est.
  -
    lemma sum : &n * (+ two) + 0 = append.bit false &n.
    {
      leibniz (addition.right.identity (&n * (+ two))), &twice in |- *.
      quod idem est.
    }
    match (division.uniqueness (append.bit false &n) two &n 0
      (conjoin &sum, (addition.right.order.positivity 0 two)))
    with | _ remainder end.
    leibniz &remainder in |- *.
    quod idem est.
Qed.

(* Nat0.bit.successor *)
Theorem successor
  : forall (bit : Bool) (n : Nat0) (i : Nat0),
      test.bit (append.bit bit n) (++ i) = test.bit n i.
Proof.
  intros bit n i.
  simpl test.bit in |- *.
  leibniz (shifting.right.successor (append.bit &bit &n) &i), (halving.retraction &bit &n) in |- *.
  quod idem est.
Qed.

End bit. (* Nat0.bit *)

(* What [false] does on each side of the three operations of [Bool]: it
 * absorbs under [&&], where no bit is kept, and is neutral under [||] and
 * [^^], where every bit is.
 *)
(* Nat0.bitwise_and_left *)
Local Lemma bitwise_and_left : forall (c : Bool), (false && c)%bool = (false && c)%bool.
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.bitwise_and_right *)
Local Lemma bitwise_and_right : forall (b : Bool), (b && false)%bool = (false && b)%bool.
Proof.
  intro b.
  match &b with | | end; quod idem est.
Qed.

(* Nat0.bitwise_or_left *)
Local Lemma bitwise_or_left : forall (c : Bool), (false || c)%bool = (true && c)%bool.
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.bitwise_or_right *)
Local Lemma bitwise_or_right : forall (b : Bool), (b || false)%bool = (true && b)%bool.
Proof.
  intro b.
  match &b with | | end; quod idem est.
Qed.

(* Nat0.bitwise_xor_left *)
Local Lemma bitwise_xor_left : forall (c : Bool), (false ^^ c)%bool = (true && c)%bool.
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.bitwise_xor_right *)
Local Lemma bitwise_xor_right : forall (b : Bool), (b ^^ false)%bool = (true && b)%bool.
Proof.
  intro b.
  match &b with | | end; quod idem est.
Qed.

Module appending. (* Nat0.appending *)

(* Nat0.appending.decomposition *)
Lemma decomposition : forall (n : Nat0), append.bit (test.bit n 0) (halve n) = n.
Proof.
  intro n.
  let proof r := division.dividend.reconstruction &n two.
  let proof b := division.remainder.boundedness &n two.
  let proof twice := multiplication.right.doubling (&n /. two).
  leibniz &twice in &r.
  simpl test.bit, shift.right, test.odd, halve in |- *.
  match (&n %. two) with | Zero | Positive p end |- e.
  -
    simpl Ordered.equal_to, compare in |- *.
    simpl append.bit in |- *.
    leibniz (addition.right.identity ((&n /. two) + (&n /. two))) in &r.
    ipso &r.
  -
    lemma one : &p = Nat.One.
    {
      let proof c := modus aequans (positive.order.embedding &p two), &b.
      simpl Nat.LessThan in &c.
      match &c with | k f end.
      match &p with | One | Successor p' end.
      - quod idem est.
      - simpl in &f.
        let proof g := Nat.successor.injectivity &f.
        match &p' with | One | Successor p'' end; ex &g quodlibet.
    }
    leibniz &one in &r |- *.
    simpl Ordered.equal_to, compare in |- *.
    simpl in |- *.
    leibniz
      (incrementation.specification
        ((&n /. two) + (&n /. two))),
      (addition.commutativity
        (+ Nat.One) ((&n /. two) + (&n /. two)))
      in |- *.
    ipso &r.
Qed.

(* Every number is [0] or a number with a bit appended, the halved number
 * being the smaller.
 *)
(* Nat0.appending.induction *)
Theorem induction
  : forall (P : Nat0 -> Prop),
      P 0 ->
      (forall (bit : Bool) (n : Nat0), P n -> P (append.bit bit n)) ->
      forall (n : Nat0), P n.
Proof.
  intros P zero step n.
  lemma descent : Induction.Step (<) &P.
  {
    intros x below.
    match &x with | | p end.
    - ipso &zero.
    - let proof h
        := &step (test.bit (+ &p) 0) (halve (+ &p))
          (&below (halve (+ &p)) (halving.strict.boundedness &p)).
      leibniz (appending.decomposition (+ &p)) in &h.
      ipso &h.
  }
  ipso (Accessible.recursion &descent &n (order.strict.wellfoundedness &n)).
Qed.

(* [and], [or] and [xor] run on fuel, and any fuel that covers the first
 * argument gives the same answer.
 *)
Module fuel. (* Nat0.appending.fuel *)

(* Fuel [One] covers only the number one among the positives. *)
(* Nat0.appending.fuel.exhaustion *)
Lemma exhaustion : forall (p : Nat), + p <= + Nat.One -> p = Nat.One.
Proof.
  intros p h.
  simpl LessThanOrEqualTo in &h.
  match &h with | e | l end.
  - ipso (positive.injectivity &e).
  - simpl LessThan in &l.
    match &l with | k e end.
    simpl in &e.
    let proof f := positive.injectivity &e.
    match &p with | One | Successor p' end; ex &f quodlibet.
Qed.

(* One step keeps the halved argument within the remaining fuel. *)
(* Nat0.appending.fuel.bound *)
Lemma bound
  : forall (p : Nat) (f : Nat), + p <= + (Nat.Successor f) -> halve (+ p) <= + f.
Proof.
  intros p f h.
  let proof below := Closure.Reflexive.right.absorption (halving.strict.boundedness &p) &h.
  lemma shifted : halve (+ &p) < (+ &f) + (+ Nat.One).
  {
    lemma facto : (+ &f) + (+ Nat.One) = + (Nat.Successor &f).
    {
      simpl in |- *.
      leibniz (Nat.addition.commutativity &f Nat.One) in |- *.
      quod idem est.
    }
    leibniz &facto in |- *.
    ipso &below.
  }
  ipso (modus aequans (order.discreteness (halve (+ &p)) (+ &f)), &shifted).
Qed.

(* [halve] of one is zero. *)
(* Nat0.appending.fuel.halving *)
Lemma halving : halve (+ Nat.One) = 0.
Proof.
  quod idem est.
Qed.

(* Any fuel that covers [m] gives the same answer, whatever [op] is. *)
(* Nat0.appending.fuel.every_operation *)
Local Lemma every_operation
  : forall (op : Bool -> Bool -> Bool) (keep : Bool) (f : Nat) (g : Nat) (m : Nat0) (n : Nat0),
      m <= + f -> m <= + g -> bitwise_with_fuel op keep f m n = bitwise_with_fuel op keep g m n.
Proof.
  intros op keep f.
  match &f with | One | Successor (f' by IH) end per Nat.induction.
  -
    intros g m n hf hg.
    match &m with | | p end.
    + match &g with | | g' end; quod idem est.
    + leibniz (appending.fuel.exhaustion &p &hf) in |- *.
      match &g with | | g' end.
      * quod idem est.
      * simpl in |- *.
        leibniz appending.fuel.halving in |- *.
        match &g' with | | g'' end; quod idem est.
  -
    intros g m n hf hg.
    match &m with | | p end.
    + match &g with | | g' end; quod idem est.
    + match &g with | | g' end.
      * leibniz (appending.fuel.exhaustion &p &hg) in |- *.
        simpl in |- *.
        leibniz appending.fuel.halving in |- *.
        match &f' with | | f'' end; quod idem est.
      * simpl in |- *.
        leibniz
          (&IH &g' (halve (+ &p)) (halve &n)
            (appending.fuel.bound &p &f' &hf) (appending.fuel.bound &p &g' &hg))
          in |- *.
        quod idem est.
Qed.

(* Nat0.appending.fuel.conjunction *)
Lemma conjunction
  : forall (f : Nat) (g : Nat) (m : Nat0) (n : Nat0),
      m <= + f -> m <= + g -> and.with'.fuel f m n = and.with'.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation Bool.and false).
Qed.

(* Nat0.appending.fuel.disjunction *)
Lemma disjunction
  : forall (f : Nat) (g : Nat) (m : Nat0) (n : Nat0),
      m <= + f -> m <= + g -> or.with'.fuel f m n = or.with'.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation Bool.or true).
Qed.

(* Nat0.appending.fuel.sejunction *)
Lemma sejunction
  : forall (f : Nat) (g : Nat) (m : Nat0) (n : Nat0),
      m <= + f -> m <= + g -> xor.with'.fuel f m n = xor.with'.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation Bool.xor true).
Qed.

(* The fuel [successor m] covers [m]. *)
(* Nat0.appending.fuel.sufficiency *)
Lemma sufficiency : forall (m : Nat0), m <= + (successor m).
Proof.
  intro m.
  leibniz (successor.specification &m), (addition.commutativity &m (+ Nat.One)) in |- *.
  ipso (addition.right.order.extensivity (+ Nat.One) &m).
Qed.

(* A bit appended to [m] gives a number that still covers [m]. *)
(* Nat0.appending.fuel.extent *)
Lemma extent : forall (bit : Bool) (m : Nat0), m <= append.bit bit m.
Proof.
  intros bit m.
  match &bit with | true | false end.
  - simpl append.bit in |- *.
    leibniz
      (incrementation.specification (&m + &m)),
      <- (addition.associativity (+ Nat.One) &m &m)
      in |- *.
    ipso (addition.right.order.extensivity ((+ Nat.One) + &m) &m).
  - simpl append.bit in |- *.
    ipso (addition.right.order.extensivity &m &m).
Qed.

(* Only [false] appended to [0] gives [0]. *)
(* Nat0.appending.fuel.zero *)
Lemma zero
  : forall (bit : Bool) (m : Nat0), append.bit bit m = 0 -> bit = false /\ m = 0.
Proof.
  intros bit m e.
  match &bit with | true | false end.
  - simpl append.bit in &e.
    leibniz
      (incrementation.specification (&m + &m)),
      (addition.commutativity (+ Nat.One) (&m + &m))
      in &e.
    ex (addition.right.identity.absence (&m + &m) Nat.One &e) quodlibet.
  - simpl append.bit in &e.
    match (addition.conicality &m &m &e) with | z _ end.
    ipso (conjoin (Identity.reflexivity false), &z).
Qed.

End fuel. (* Nat0.appending.fuel *)

Module distributivity. (* Nat0.appending.distributivity *)

Module over. (* Nat0.appending.distributivity.over *)

(* A bit on each argument comes out as [op] of the two bits, for every [op]
 * whose value at [false] on the left is the one [keep] names.
 *)
(* Nat0.appending.distributivity.over.every_operation *)
Local Lemma every_operation
  : forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (forall (c : Bool), op false c = Bool.and keep c) ->
      forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
        append.bit (op b c) (bitwise op keep m n)
        = bitwise op keep (append.bit b m) (append.bit c n).
Proof.
  intros op keep left b c m n.
  simpl bitwise in |- *.
  match (append.bit &b &m) with | Zero | Positive p end |- e.
  -
    match (appending.fuel.zero &b &m &e) with | first second end.
    leibniz &first, &second in |- *.
    simpl in |- *.
    leibniz (&left &c) in |- *.
    match &keep with | | end.
    + quod idem est.
    + quod idem est.
  -
    lemma step
      : bitwise_with_fuel &op &keep (successor (+ &p)) (+ &p) (append.bit &c &n)
        = append.bit (&op (test.bit (+ &p) 0) (test.bit (append.bit &c &n) 0))
            (bitwise_with_fuel &op &keep &p (halve (+ &p)) (halve (append.bit &c &n))).
    {
      quod idem est.
    }
    lemma reach : &m <= + &p.
    {
      leibniz <- &e in |- *.
      ipso (appending.fuel.extent &b &m).
    }
    leibniz &step, <- &e in |- *.
    leibniz
      (bit.parity &b &m), (bit.parity &c &n),
      (halving.retraction &b &m), (halving.retraction &c &n),
      (appending.fuel.every_operation &op &keep (successor &m) &p &m &n
        (appending.fuel.sufficiency &m) &reach)
      in |- *.
    quod idem est.
Qed.

(* Nat0.appending.distributivity.over.conjunction *)
Theorem conjunction
  : forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      append.bit (b && c)%bool (m && n) = append.bit b m && append.bit c n.
Proof.
  ipso (appending.distributivity.over.every_operation Bool.and false bitwise_and_left).
Qed.

(* Nat0.appending.distributivity.over.disjunction *)
Theorem disjunction
  : forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      append.bit (b || c)%bool (m || n) = append.bit b m || append.bit c n.
Proof.
  ipso (appending.distributivity.over.every_operation Bool.or true bitwise_or_left).
Qed.

(* Nat0.appending.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b : Bool) (c : Bool) (m : Nat0) (n : Nat0),
      append.bit (b ^^ c)%bool (m ^^ n) = append.bit b m ^^ append.bit c n.
Proof.
  ipso (appending.distributivity.over.every_operation Bool.xor true bitwise_xor_left).
Qed.

End over. (* Nat0.appending.distributivity.over *)

End distributivity. (* Nat0.appending.distributivity *)

End appending. (* Nat0.appending *)

(* A law of [op] on [Bool] is a law of [bitwise op]: the laws below carry the
 * zero, the commutativity, the associativity and the diagonal over.
 *)
(* Nat0.bitwise_left_zero *)
Local Lemma bitwise_left_zero
  : forall (op : Bool -> Bool -> Bool) (keep : Bool) (n : Nat0),
      bitwise op keep 0 n = bitwise_rest keep n.
Proof.
  intros op keep n.
  quod idem est.
Qed.

(* Nat0.bitwise_right_zero *)
Local Lemma bitwise_right_zero
  : forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (forall (c : Bool), op false c = Bool.and keep c) ->
      (forall (b : Bool), op b false = Bool.and keep b) ->
      forall (n : Nat0), bitwise op keep n 0 = bitwise_rest keep n.
Proof.
  intros op keep left right n.
  match &n with | | b n' by IH end per appending.induction.
  - ipso (bitwise_left_zero &op &keep 0).
  -
    lemma zero : append.bit false 0 = 0.
    {
      quod idem est.
    }
    lemma split
      : bitwise &op &keep (append.bit &b &n') 0
        = append.bit (&op &b false) (bitwise &op &keep &n' 0).
    {
      leibniz
        (appending.distributivity.over.every_operation &op &keep &left &b false &n' 0), &zero
        in |- *.
      quod idem est.
    }
    leibniz &split, &IH, (&right &b) in |- *.
    match &keep with | | end.
    + quod idem est.
    + quod idem est.
Qed.

(* Nat0.bitwise_commutativity *)
Local Lemma bitwise_commutativity
  : forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (forall (c : Bool), op false c = Bool.and keep c) ->
      (forall (b : Bool), op b false = Bool.and keep b) ->
      (forall (b : Bool) (c : Bool), op b c = op c b) ->
      forall (m : Nat0) (n : Nat0), bitwise op keep m n = bitwise op keep n m.
Proof.
  intros op keep left right commutes m.
  match &m with | | b m' by IH end per appending.induction.
  -
    intro n.
    leibniz (bitwise_left_zero &op &keep &n), (bitwise_right_zero &op &keep &left &right &n)
      in |- *.
    quod idem est.
  -
    intro n.
    match &n with | | c n' by _ end per appending.induction.
    +
      leibniz
        (bitwise_left_zero &op &keep (append.bit &b &m')),
        (bitwise_right_zero &op &keep &left &right (append.bit &b &m'))
        in |- *.
      quod idem est.
    +
      leibniz
        <- (appending.distributivity.over.every_operation &op &keep &left &b &c &m' &n'),
        <- (appending.distributivity.over.every_operation &op &keep &left &c &b &n' &m')
        in |- *.
      leibniz (&IH &n'), (&commutes &b &c) in |- *.
      quod idem est.
Qed.

(* Nat0.bitwise_associativity *)
Local Lemma bitwise_associativity
  : forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (forall (c : Bool), op false c = Bool.and keep c) ->
      (forall (b : Bool), op b false = Bool.and keep b) ->
      (forall (b : Bool) (c : Bool) (d : Bool), op (op b c) d = op b (op c d)) ->
      forall (m : Nat0) (n : Nat0) (o : Nat0),
        bitwise op keep (bitwise op keep m n) o = bitwise op keep m (bitwise op keep n o).
Proof.
  intros op keep left right associates m.
  match &m with | | b m' by IH end per appending.induction.
  -
    intros n o.
    leibniz
      (bitwise_left_zero &op &keep &n), (bitwise_left_zero &op &keep (bitwise &op &keep &n &o))
      in |- *.
    match &keep with | | end.
    + quod idem est.
    + simpl bitwise_rest in |- *.
      ipso (bitwise_left_zero &op false &o).
  -
    intros n o.
    match &n with | | c n' by _ end per appending.induction.
    +
      leibniz
        (bitwise_right_zero &op &keep &left &right (append.bit &b &m')),
        (bitwise_left_zero &op &keep &o)
        in |- *.
      match &keep with | | end.
      * quod idem est.
      * simpl bitwise_rest in |- *.
        leibniz
          (bitwise_left_zero &op false &o),
          (bitwise_right_zero &op false &left &right (append.bit &b &m'))
          in |- *.
        quod idem est.
    +
      match &o with | | d o' by _ end per appending.induction.
      *
        leibniz
          (bitwise_right_zero &op &keep &left &right
            (bitwise &op &keep (append.bit &b &m') (append.bit &c &n'))),
          (bitwise_right_zero &op &keep &left &right (append.bit &c &n'))
          in |- *.
        match &keep with | | end.
        -- quod idem est.
        -- simpl bitwise_rest in |- *.
           leibniz (bitwise_right_zero &op false &left &right (append.bit &b &m')) in |- *.
           quod idem est.
      *
        leibniz
          <- (appending.distributivity.over.every_operation &op &keep &left &b &c &m' &n'),
          <- (appending.distributivity.over.every_operation &op &keep &left (&op &b &c) &d
              (bitwise &op &keep &m' &n') &o'),
          <- (appending.distributivity.over.every_operation &op &keep &left &c &d &n' &o'),
          <- (appending.distributivity.over.every_operation &op &keep &left &b (&op &c &d) &m'
              (bitwise &op &keep &n' &o'))
          in |- *.
        leibniz (&IH &n' &o'), (&associates &b &c &d) in |- *.
        quod idem est.
Qed.

(* Nat0.bitwise_idempotence *)
Local Lemma bitwise_idempotence
  : forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (forall (c : Bool), op false c = Bool.and keep c) ->
      (forall (b : Bool), op b b = b) ->
      forall (n : Nat0), bitwise op keep n n = n.
Proof.
  intros op keep left idempotent n.
  match &n with | | b n' by IH end per appending.induction.
  -
    leibniz (bitwise_left_zero &op &keep 0) in |- *.
    match &keep with | | end; quod idem est.
  -
    leibniz
      <- (appending.distributivity.over.every_operation &op &keep &left &b &b &n' &n')
      in |- *.
    leibniz &IH, (&idempotent &b) in |- *.
    quod idem est.
Qed.

(* Nat0.bitwise_nilpotence *)
Local Lemma bitwise_nilpotence
  : forall (op : Bool -> Bool -> Bool) (keep : Bool),
      (forall (c : Bool), op false c = Bool.and keep c) ->
      (forall (b : Bool), op b b = false) ->
      forall (n : Nat0), bitwise op keep n n = 0.
Proof.
  intros op keep left nilpotent n.
  match &n with | | b n' by IH end per appending.induction.
  -
    leibniz (bitwise_left_zero &op &keep 0) in |- *.
    match &keep with | | end; quod idem est.
  -
    leibniz
      <- (appending.distributivity.over.every_operation &op &keep &left &b &b &n' &n')
      in |- *.
    leibniz &IH, (&nilpotent &b) in |- *.
    quod idem est.
Qed.

Module conjunction. (* Nat0.conjunction *)

(* Nat0.conjunction.annihilation *)
Theorem annihilation
  : forall (n : Nat0), (0 && n = 0) /\ (n && 0 = 0).
Proof.
  intro n.
  ipso
    (conjoin (bitwise_left_zero Bool.and false &n),
      (bitwise_right_zero Bool.and false bitwise_and_left bitwise_and_right &n)).
Qed.

(* Nat0.conjunction.commutativity *)
Theorem commutativity
  : forall (m : Nat0) (n : Nat0), m && n = n && m.
Proof.
  ipso
    (bitwise_commutativity Bool.and false bitwise_and_left bitwise_and_right
      Bool.conjunction.commutativity).
Qed.

(* Nat0.conjunction.associativity *)
Theorem associativity
  : forall (m : Nat0) (n : Nat0) (o : Nat0),
      (m && n) && o = m && (n && o).
Proof.
  ipso
    (bitwise_associativity Bool.and false bitwise_and_left bitwise_and_right
      Bool.conjunction.associativity).
Qed.

(* Nat0.conjunction.idempotence *)
Theorem idempotence
  : forall (n : Nat0), n && n = n.
Proof.
  ipso (bitwise_idempotence Bool.and false bitwise_and_left Bool.conjunction.idempotence).
Qed.

End conjunction. (* Nat0.conjunction *)

Module disjunction. (* Nat0.disjunction *)

(* Nat0.disjunction.identity *)
Theorem identity
  : forall (n : Nat0), (0 || n = n) /\ (n || 0 = n).
Proof.
  intro n.
  ipso
    (conjoin (bitwise_left_zero Bool.or true &n),
      (bitwise_right_zero Bool.or true bitwise_or_left bitwise_or_right &n)).
Qed.

(* Nat0.disjunction.commutativity *)
Theorem commutativity
  : forall (m : Nat0) (n : Nat0), m || n = n || m.
Proof.
  ipso
    (bitwise_commutativity Bool.or true bitwise_or_left bitwise_or_right
      Bool.disjunction.commutativity).
Qed.

(* Nat0.disjunction.associativity *)
Theorem associativity
  : forall (m : Nat0) (n : Nat0) (o : Nat0),
      (m || n) || o = m || (n || o).
Proof.
  ipso
    (bitwise_associativity Bool.or true bitwise_or_left bitwise_or_right
      Bool.disjunction.associativity).
Qed.

(* Nat0.disjunction.idempotence *)
Theorem idempotence
  : forall (n : Nat0), n || n = n.
Proof.
  ipso (bitwise_idempotence Bool.or true bitwise_or_left Bool.disjunction.idempotence).
Qed.

End disjunction. (* Nat0.disjunction *)

Module sejunction. (* Nat0.sejunction *)

(* Nat0.sejunction.identity *)
Theorem identity
  : forall (n : Nat0), (0 ^^ n = n) /\ (n ^^ 0 = n).
Proof.
  intro n.
  ipso
    (conjoin (bitwise_left_zero Bool.xor true &n),
      (bitwise_right_zero Bool.xor true bitwise_xor_left bitwise_xor_right &n)).
Qed.

(* Nat0.sejunction.commutativity *)
Theorem commutativity
  : forall (m : Nat0) (n : Nat0), m ^^ n = n ^^ m.
Proof.
  ipso
    (bitwise_commutativity Bool.xor true bitwise_xor_left bitwise_xor_right
      Bool.sejunction.commutativity).
Qed.

(* Nat0.sejunction.associativity *)
Theorem associativity
  : forall (m : Nat0) (n : Nat0) (o : Nat0),
      (m ^^ n) ^^ o = m ^^ (n ^^ o).
Proof.
  ipso
    (bitwise_associativity Bool.xor true bitwise_xor_left bitwise_xor_right
      Bool.sejunction.associativity).
Qed.

(* Nat0.sejunction.irreflexivity *)
Theorem irreflexivity
  : forall (n : Nat0), n ^^ n = 0.
Proof.
  ipso (bitwise_nilpotence Bool.xor true bitwise_xor_left Bool.sejunction.irreflexivity).
Qed.

(* [Group.inverse] for [^^], whose inverse is the identity: both of its sides
 * are [irreflexivity], as in [Bool.sejunction.inverse].
 *)
(* Nat0.sejunction.inverse *)
Theorem inverse
  : forall (n : Nat0), (n ^^ n = 0) /\ (n ^^ n = 0).
Proof.
  intros n.
  divide et impera; ipso (sejunction.irreflexivity &n).
Qed.

End sejunction. (* Nat0.sejunction *)

Module Fast. (* Nat0.Fast *)

Import Nat.Fast.Bits.

(* [Nat0]'s coercion from [Nat] is declared after [End Nat0], too late for [Fast]. *)
Local Coercion Nat0.Positive : Nat >-> Nat0.

(* [Positive] wraps a [Nat.Fast], so addition, multiplication, powers, comparison
 * and subtraction here reduce to the [Nat.Fast] operation plus the [Zero] cases,
 * as [Nat0] does over [Nat].
 *)
(* Nat0.Fast.T *)
Inductive T : Type :=
  | Zero     : T
  | Positive : Nat.Fast -> T.

Abbreviation Fast := T.

(* Short spellings for this module only. [+ p] is a prefix, apart from the
 * infix [+].
 *)
#[warnings="-notation-overridden"]
Local Notation "0" := Zero (only parsing).
#[warnings="-notation-overridden"]
Local Notation "+ p" := (Positive p)
  (at level 35, right associativity, only parsing).

(* Nat0.Fast.add *)
(* [Fast -> Fast -> Fast] *)
Definition add := fun (m : Fast) (n : Fast) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => + (p + q)%nat_fast
      end
  end.

(* Nat0.Fast.mul *)
(* [Fast -> Fast -> Fast] *)
Definition mul := fun (m : Fast) (n : Fast) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => + (p * q)%nat_fast
      end
  end.

Notation "m + n" := (add m n) (only parsing)
  : principia_nat0_fast_scope.
Notation "m * n" := (mul m n) (only parsing)
  : principia_nat0_fast_scope.

Local Open Scope principia_nat0_fast_scope.

(* Nat0.Fast.increment *)
(* [Fast -> Fast] *)
Definition increment := fun (n : Fast) .
  match n with
  | 0   => + Nat.Fast.Unity
  | + p => + (Nat.Fast.increment p)
  end.

Notation "++ n" := (increment n) (only parsing)
  : principia_nat0_fast_scope.

(* [n + 1] as a [Nat.Fast], which it always is. *)
(* Nat0.Fast.successor *)
(* [Fast -> Nat.Fast] *)
Definition successor := fun (n : Fast) .
  match n with
  | 0   => Nat.Fast.Unity
  | + p => Nat.Fast.increment p
  end.

(* Nat0.Fast.power *)
(* [Fast -> Fast -> Fast] *)
Definition power := fun (m : Fast) (n : Fast) .
  match n with
  | 0   => + Nat.Fast.Unity
  | + q =>
      match m with
      | 0   => 0
      | + p => + (p ^ q)%nat_fast
      end
  end.

Notation "m ^ n" := (power m n) (only parsing)
  : principia_nat0_fast_scope.

(* Nat0.Fast.LessThan *)
(* [Fast -> Fast -> Prop] *)
Definition LessThan := fun (m : Fast) (n : Fast) .
  forsome (k : Nat.Fast), m + (+ k) = n.

Notation "m < n" := (LessThan m n) (only parsing)
  : principia_nat0_fast_scope.

(* Nat0.Fast.LessThanOrEqualTo *)
(* [Fast -> Fast -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "m <= n" := (LessThanOrEqualTo m n) (only parsing)
  : principia_nat0_fast_scope.

Notation "m > n" := (LessThan n m) (only parsing)
  : principia_nat0_fast_scope.
Notation "m >= n" := (LessThanOrEqualTo n m) (only parsing)
  : principia_nat0_fast_scope.

Notation "'(<)'" := LessThan (only parsing)
  : principia_nat0_fast_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_nat0_fast_scope.

(* Nat0.Fast.compare *)
(* [Fast -> Fast -> Comparison] *)
Definition compare := fun (m : Fast) (n : Fast) .
  match m with
  | 0 =>
      match n with
      | 0   => Comparison.Equal
      | + _ => Comparison.Less
      end
  | + p =>
      match n with
      | 0   => Comparison.Greater
      | + q => Nat.Fast.compare p q
      end
  end.

(* [Fast -> Fast -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Fast -> Fast -> Fast] *)
Abbreviation min := (Ordered.min compare).

(* [Fast -> Fast -> Fast] *)
Abbreviation max := (Ordered.max compare).

(* [m - n], [None] when [n] is the greater, as [Nat0.sub] is. *)
(* Nat0.Fast.sub *)
(* [Fast -> Fast -> Option Fast] *)
Definition sub := fun (m : Fast) (n : Fast) .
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

Module sub. (* Nat0.Fast.sub *)

(* [m - n], and [0] where [sub] has nothing. *)
(* Nat0.Fast.sub.saturating *)
(* [Fast -> Fast -> Fast] *)
Definition saturating := fun (m : Fast) (n : Fast) .
  match sub m n with
  | Some k => k
  | None   => 0
  end.

End sub. (* Nat0.Fast.sub *)

Module append. (* Nat0.Fast.append *)

(* [n] with [bit] written after its lowest bit: [2n], or [2n + 1] when [bit]
 * is [true].
 *)
(* Nat0.Fast.append.bit *)
(* [Bool -> Fast -> Fast] *)
Definition bit := fun (bit : Bool) (n : Fast) .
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
  : forall (P : Fast -> Prop),
      P 0 ->
      (forall (bit : Bool) (n : Fast), P n -> P (append.bit bit n)) ->
      forall (n : Fast), P n
  := fun (P : Fast -> Prop)
      (zero : P 0)
      (step : forall (bit : Bool) (n : Fast), P n -> P (append.bit bit n))
      (n : Fast) .
      match n with
      | 0   => zero
      | + p =>
          Nat.Fast.induction (fun (q : Nat.Fast) . P (+ q))
            (step true 0 zero)
            (fun (q : Nat.Fast) (h : P (+ q)) . step false (+ q) h)
            (fun (q : Nat.Fast) (h : P (+ q)) . step true (+ q) h)
            p
      end.

(* [n] with its lowest bit dropped. *)
(* Nat0.Fast.halve *)
(* [Fast -> Fast] *)
Definition halve := fun (n : Fast) .
  match n with
  | 0              => 0
  | + Nat.Fast.Unity  => 0
  | + (p :: 0)%nat_fast => + p
  | + (p :: 1)%nat_fast => + p
  end.

Local Open Scope principia_product_scope.

Module div. (* Nat0.Fast.div *)

(* One step of long division: [bit] is written after the remainder, and the
 * divisor [d] is taken away from the result when it fits, the quotient
 * gaining a 1 in that case and a 0 otherwise.
 *)
(* Nat0.Fast.div.step *)
(* [Bool -> Product Fast Fast -> Nat.Fast -> Product Fast Fast] *)
Definition step := fun (bit : Bool) (x : Product Fast Fast) (d : Nat.Fast) .
  match x with
  | (quotient, remainder) =>
      match sub (append.bit bit remainder) (+ d) with
      | Some remainder' => (append.bit true quotient, remainder')
      | None            => (append.bit false quotient, append.bit bit remainder)
      end
  end.

Module nat. (* Nat0.Fast.div.nat *)

(* Long division of [p] by [d], the bits of [p] brought down from the
 * leading one.
 *)
(* Nat0.Fast.div.nat.fast *)
(* [Nat.Fast -> Nat.Fast -> Product Fast Fast] *)
Fixpoint fast (p : Nat.Fast) (d : Nat.Fast) : Product Fast Fast :=
  match p with
  | Nat.Fast.Unity   => div.step true (0, 0) d
  | (p' :: 0)%nat_fast => div.step false (fast p' d) d
  | (p' :: 1)%nat_fast => div.step true (fast p' d) d
  end.

End nat. (* Nat0.Fast.div.nat *)

End div. (* Nat0.Fast.div *)

(* The quotient and the remainder of [n] by [d]. The divisor is a [Nat.Fast], so
 * it is never zero.
 *)
(* Nat0.Fast.div *)
(* [Fast -> Nat.Fast -> Product Fast Fast] *)
Definition div := fun (n : Fast) (d : Nat.Fast) .
  match n with
  | 0   => (0, 0)
  | + p => div.nat.fast p d
  end.

(* Nat0.Fast.divide *)
(* [Fast -> Nat.Fast -> Fast] *)
Definition divide := fun (n : Fast) (d : Nat.Fast) . pi_1 (div n d).

(* Nat0.Fast.modulo *)
(* [Fast -> Nat.Fast -> Fast] *)
Definition modulo := fun (n : Fast) (d : Nat.Fast) . pi_2 (div n d).

Notation "m /. n" := (divide m n) (only parsing)
  : principia_nat0_fast_scope.
Notation "m %. n" := (modulo m n) (only parsing)
  : principia_nat0_fast_scope.

Module root. (* Nat0.Fast.root *)

Module square. (* Nat0.Fast.root.square *)

(* From the root [q] and the remainder [rho] of [c], those of [4 * c + b]:
 * twice [q], plus one when [4 * q + 1] fits in [4 * rho + b].
 *)
(* Nat0.Fast.root.square.step *)
(* [Product Fast Fast -> Fast -> Product Fast Fast] *)
Definition step := fun (x : Product Fast Fast) (b : Fast) .
  match x with
  | (q, rho) =>
      let remainder := (+ 100%nat_fast) * rho + b in
      let trial := (+ 100%nat_fast) * q + (+ Nat.Fast.Unity) in
      match less_than remainder trial with
      | true  => ((+ 10%nat_fast) * q, remainder)
      | false => ((+ 10%nat_fast) * q + (+ Nat.Fast.Unity), sub.saturating remainder trial)
      end
  end.

Module nat. (* Nat0.Fast.root.square.nat *)

(* The integer square root [q] of [n] and the remainder [n - q * q], two bits
 * of [n] at a time from its leading ones.
 *)
(* Nat0.Fast.root.square.nat.fast *)
(* [Nat.Fast -> Product Fast Fast] *)
Fixpoint fast (n : Nat.Fast) : Product Fast Fast :=
  match n with
  | Nat.Fast.Unity                 => (+ Nat.Fast.Unity, 0)
  | (Nat.Fast.Unity :: 0)%nat_fast => (+ Nat.Fast.Unity, + Nat.Fast.Unity)
  | (Nat.Fast.Unity :: 1)%nat_fast => (+ Nat.Fast.Unity, + 10%nat_fast)
  | (c :: 0 :: 0)%nat_fast         => root.square.step (fast c) 0
  | (c :: 0 :: 1)%nat_fast         => root.square.step (fast c) (+ Nat.Fast.Unity)
  | (c :: 1 :: 0)%nat_fast         => root.square.step (fast c) (+ 10%nat_fast)
  | (c :: 1 :: 1)%nat_fast         => root.square.step (fast c) (+ 11%nat_fast)
  end.

End nat. (* Nat0.Fast.root.square.nat *)

End square. (* Nat0.Fast.root.square *)

(* The integer square root [q] of [n] and the remainder [n - q * q]. *)
(* Nat0.Fast.root.square *)
(* [Fast -> Product Fast Fast] *)
Definition square := fun (n : Fast) .
  match n with
  | 0   => (0, 0)
  | + p => root.square.nat.fast p
  end.

End root. (* Nat0.Fast.root *)

Local Close Scope principia_product_scope.

(* [d] divides [n] when some multiple of [d] is [n]. *)
(* Nat0.Fast.Divides *)
(* [Fast -> Fast -> Prop] *)
Definition Divides := fun (d : Fast) (n : Fast) .
  forsome (k : Fast), d * k = n.

Module Euclid. (* Nat0.Fast.Euclid *)

Module with'. (* Nat0.Fast.Euclid.with' *)

(* Euclid's algorithm on [a] and [b], two steps for each bit of [bound] below
 * its leading one. Two steps at least halve [b], so while [b] is at most
 * [bound] the steps never run out: at [Nat.Fast.Unity], [b] is [0] or [1], and [1]
 * divides [a].
 *)
(* Nat0.Fast.Euclid.with'.fuel *)
(* [Nat.Fast -> Fast -> Fast -> Fast] *)
Fixpoint fuel (bound : Nat.Fast) (a : Fast) (b : Fast) : Fast :=
  match b with
  | 0   => a
  | + q =>
      match bound with
      | Nat.Fast.Unity                 => + q
      | (f :: 0)%nat_fast | (f :: 1)%nat_fast =>
          match a %. q with
          | 0   => + q
          | + r => fuel f (+ r) ((+ q) %. r)
          end
      end
  end.

End with'. (* Nat0.Fast.Euclid.with' *)

End Euclid. (* Nat0.Fast.Euclid *)

(* The greatest common divisor, [b] itself serving as the fuel. *)
(* Nat0.Fast.gcd *)
(* [Fast -> Fast -> Fast] *)
Definition gcd := fun (a : Fast) (b : Fast) .
  match b with
  | 0   => a
  | + q => Euclid.with'.fuel q a (+ q)
  end.

(* Whether [a] and [b] share no divisor but one. *)
(* Nat0.Fast.coprime *)
(* [Fast -> Fast -> Bool] *)
Definition coprime := fun (a : Fast) (b : Fast) . equal_to (gcd a b) (+ Nat.Fast.Unity).

Module and. (* Nat0.Fast.and *)

Module nat. (* Nat0.Fast.and.nat *)

(* Bit by bit from the least significant end, a number reading as 0s past
 * its leading 1; the bits of the result may all be 0.
 *)
(* Nat0.Fast.and.nat.fast *)
(* [Nat.Fast -> Nat.Fast -> Fast] *)
Fixpoint fast (p : Nat.Fast) (q : Nat.Fast) : Fast :=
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
Definition and := fun (m : Fast) (n : Fast) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => and.nat.fast p q
      end
  end.

Notation "m && n" := (and m n) (only parsing)
  : principia_nat0_fast_scope.

Module or. (* Nat0.Fast.or *)

Module nat. (* Nat0.Fast.or.nat *)

(* As [and.nat.fast], each bit the disjunction of the two. *)
(* Nat0.Fast.or.nat.fast *)
(* [Nat.Fast -> Nat.Fast -> Fast] *)
Fixpoint fast (p : Nat.Fast) (q : Nat.Fast) : Fast :=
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
Definition or := fun (m : Fast) (n : Fast) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => or.nat.fast p q
      end
  end.

Notation "m || n" := (or m n) (only parsing)
  : principia_nat0_fast_scope.

Module xor. (* Nat0.Fast.xor *)

Module nat. (* Nat0.Fast.xor.nat *)

(* As [and.nat.fast], each bit the exclusive disjunction of the two. *)
(* Nat0.Fast.xor.nat.fast *)
(* [Nat.Fast -> Nat.Fast -> Fast] *)
Fixpoint fast (p : Nat.Fast) (q : Nat.Fast) : Fast :=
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
Definition xor := fun (m : Fast) (n : Fast) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => xor.nat.fast p q
      end
  end.

Notation "m ^^ n" := (xor m n) (only parsing)
  : principia_nat0_fast_scope.

Module shift. (* Nat0.Fast.shift *)

Module left. (* Nat0.Fast.shift.left *)

Module nat. (* Nat0.Fast.shift.left.nat *)

(* [n] with [k] 0s appended, read off the bits of [k]: [k :: 0] appends [k]
 * twice, [k :: 1] twice and one more.
 *)
(* Nat0.Fast.shift.left.nat.fast *)
(* [Fast -> Nat.Fast -> Fast] *)
Fixpoint fast (n : Fast) (k : Nat.Fast) : Fast :=
  match k with
  | Nat.Fast.Unity     => append.bit false n
  | (k' :: 0)%nat_fast => fast (fast n k') k'
  | (k' :: 1)%nat_fast => append.bit false (fast (fast n k') k')
  end.

End nat. (* Nat0.Fast.shift.left.nat *)

End left. (* Nat0.Fast.shift.left *)

(* [n] with [k] 0s appended, [n * 2 ^ k]. *)
(* Nat0.Fast.shift.left *)
(* [Fast -> Fast -> Fast] *)
Definition left := fun (n : Fast) (k : Fast) .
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
(* [Fast -> Nat.Fast -> Fast] *)
Fixpoint fast (n : Fast) (k : Nat.Fast) : Fast :=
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
Definition right := fun (n : Fast) (k : Fast) .
  match k with
  | 0    => n
  | + k' => shift.right.nat.fast n k'
  end.

End shift. (* Nat0.Fast.shift *)

(* Whether some [d] with [lo <= d < lo + w] and [d * d <= n] divides [n]. The
 * range is halved down to single candidates, and once [lo * lo] passes [n] no
 * candidate from [lo] on qualifies, so the search stops there.
 *)
(* Nat0.Fast.trial *)
(* [Fast -> Fast -> Nat.Fast -> Bool] *)
Fixpoint trial (n : Fast) (lo : Fast) (w : Nat.Fast) : Bool :=
  match compare n (lo * lo) with
  | Comparison.Less => false
  | _ =>
      match w with
      | Nat.Fast.Unity =>
          match lo with
          | 0   => false
          | + q =>
              match n %. q with
              | 0   => true
              | + _ => false
              end
          end
      | (w' :: 0)%nat_fast => Bool.or (trial n lo w') (trial n (lo + (+ w')) w')
      | (w' :: 1)%nat_fast =>
          Bool.or (trial n lo w')
            (Bool.or (trial n (lo + (+ w')) w')
              match compare n ((lo + (+ (w' :: 0)%nat_fast)) * (lo + (+ (w' :: 0)%nat_fast))) with
              | Comparison.Less => false
              | _ =>
                  match n %. (match lo with
                              | 0   => (w' :: 0)%nat_fast
                              | + q => (q + (w' :: 0))%nat_fast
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
(* [Fast -> Fast -> Bool] *)
Definition bit := fun (n : Fast) (i : Fast) .
  match shift.right n i with
  | 0              => false
  | + Nat.Fast.Unity  => true
  | + (_ :: 0)%nat_fast => false
  | + (_ :: 1)%nat_fast => true
  end.

(* [n] above one is prime when no [d] from [2] with [d * d <= n] divides it;
 * the range [2, 2 + n) holds every such [d].
 *)
(* Nat0.Fast.test.prime *)
(* [Fast -> Bool] *)
Definition prime := fun (n : Fast) .
  match n with
  | 0                => false
  | + Nat.Fast.Unity => false
  | + p              => Bool.negate (trial n (+ 10%nat_fast) p)
  end.

End test. (* Nat0.Fast.test *)

Module convert. (* Nat0.Fast.convert *)

Module into. (* Nat0.Fast.convert.into *)

Module nat. (* Nat0.Fast.convert.into.nat *)

(* Nat0.Fast.convert.into.nat.fast *)
(* [Fast -> Option Nat.Fast] *)
Definition fast := fun (n : Fast) .
  match n with
  | 0   => None
  | + p => Some p
  end.

End nat. (* Nat0.Fast.convert.into.nat *)

(* Nat0.Fast.convert.into.numeral *)
(* [Fast -> Literal.Unsigned] *)
Definition numeral := fun (n : Fast) .
  match n with
  | 0   => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | + p => Nat.Fast.convert.into.numeral p
  end.

(* [n] in decimal digits, the most significant first. *)
(* Nat0.Fast.convert.into.dec *)
(* [Fast -> Literal.DEC.Unsigned] *)
Definition dec := fun (n : Fast) .
  match n with
  | 0   => Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End
  | + p => Nat.Fast.convert.into.dec p
  end.

Module numeral. (* Nat0.Fast.convert.into.numeral *)

(* Nat0.Fast.convert.into.numeral.dec *)
(* [Fast -> Literal.Unsigned] *)
Definition dec := fun (n : Fast) .
  Literal.Unsigned.DEC (convert.into.dec n).

End numeral. (* Nat0.Fast.convert.into.numeral *)

(* The conversions to and from [Nat0], used to state the laws: they
 * go through [Nat], which is unary, so they are for proofs, not for
 * computing.
 *)
(* Nat0.Fast.convert.into.nat0 *)
(* [Fast -> Nat0] *)
Definition nat0 := fun (n : Fast) .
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
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => convert.from.digits 0 d
  | Literal.Unsigned.HEX _ => None
  end.

(* [acc] with the decimal digits [d] appended, the most significant first,
 * each step [acc * 1010 + d] in binary digits:
 * [convert.from.dec 0 (One (Two (Three End)))] is [1111011], the
 * decimal 123.
 *)
(* Nat0.Fast.convert.from.dec *)
(* [Fast -> Literal.DEC.Unsigned -> Fast] *)
Fixpoint dec (acc : Fast) (d : Literal.DEC.Unsigned) : Fast :=
  match d with
  | Literal.DEC.Unsigned.End      => acc
  | Literal.DEC.Unsigned.Zero d'  => dec (acc * (+ 1010%nat_fast)) d'
  | Literal.DEC.Unsigned.One d'   => dec (acc * (+ 1010%nat_fast) + (+ 1%nat_fast)) d'
  | Literal.DEC.Unsigned.Two d'   => dec (acc * (+ 1010%nat_fast) + (+ 10%nat_fast)) d'
  | Literal.DEC.Unsigned.Three d' => dec (acc * (+ 1010%nat_fast) + (+ 11%nat_fast)) d'
  | Literal.DEC.Unsigned.Four d'  =>
      dec (acc * (+ 1010%nat_fast) + (+ 100%nat_fast)) d'
  | Literal.DEC.Unsigned.Five d'  =>
      dec (acc * (+ 1010%nat_fast) + (+ 101%nat_fast)) d'
  | Literal.DEC.Unsigned.Six d'   =>
      dec (acc * (+ 1010%nat_fast) + (+ 110%nat_fast)) d'
  | Literal.DEC.Unsigned.Seven d' =>
      dec (acc * (+ 1010%nat_fast) + (+ 111%nat_fast)) d'
  | Literal.DEC.Unsigned.Eight d' =>
      dec (acc * (+ 1010%nat_fast) + (+ 1000%nat_fast)) d'
  | Literal.DEC.Unsigned.Nine d'  =>
      dec (acc * (+ 1010%nat_fast) + (+ 1001%nat_fast)) d'
  end.

(* [n] with the hexadecimal digits [h] appended, the most significant first,
 * each step [n * 10000 + h] in binary digits.
 *)
(* Nat0.Fast.convert.from.hex *)
(* [Fast -> Literal.HEX.Unsigned -> Fast] *)
Fixpoint hex (n : Fast) (h : Literal.HEX.Unsigned) : Fast :=
  match h with
  | Literal.HEX.Unsigned.End         => n
  | Literal.HEX.Unsigned.Zero h'     =>
      hex (n * (+ 10000%nat_fast)) h'
  | Literal.HEX.Unsigned.One h'      =>
      hex (n * (+ 10000%nat_fast) + (+ 1%nat_fast)) h'
  | Literal.HEX.Unsigned.Two h'      =>
      hex (n * (+ 10000%nat_fast) + (+ 10%nat_fast)) h'
  | Literal.HEX.Unsigned.Three h'    =>
      hex (n * (+ 10000%nat_fast) + (+ 11%nat_fast)) h'
  | Literal.HEX.Unsigned.Four h'     =>
      hex (n * (+ 10000%nat_fast) + (+ 100%nat_fast)) h'
  | Literal.HEX.Unsigned.Five h'     =>
      hex (n * (+ 10000%nat_fast) + (+ 101%nat_fast)) h'
  | Literal.HEX.Unsigned.Six h'      =>
      hex (n * (+ 10000%nat_fast) + (+ 110%nat_fast)) h'
  | Literal.HEX.Unsigned.Seven h'    =>
      hex (n * (+ 10000%nat_fast) + (+ 111%nat_fast)) h'
  | Literal.HEX.Unsigned.Eight h'    =>
      hex (n * (+ 10000%nat_fast) + (+ 1000%nat_fast)) h'
  | Literal.HEX.Unsigned.Nine h'     =>
      hex (n * (+ 10000%nat_fast) + (+ 1001%nat_fast)) h'
  | Literal.HEX.Unsigned.Ten h'      =>
      hex (n * (+ 10000%nat_fast) + (+ 1010%nat_fast)) h'
  | Literal.HEX.Unsigned.Eleven h'   =>
      hex (n * (+ 10000%nat_fast) + (+ 1011%nat_fast)) h'
  | Literal.HEX.Unsigned.Twelve h'   =>
      hex (n * (+ 10000%nat_fast) + (+ 1100%nat_fast)) h'
  | Literal.HEX.Unsigned.Thirteen h' =>
      hex (n * (+ 10000%nat_fast) + (+ 1101%nat_fast)) h'
  | Literal.HEX.Unsigned.Fourteen h' =>
      hex (n * (+ 10000%nat_fast) + (+ 1110%nat_fast)) h'
  | Literal.HEX.Unsigned.Fifteen h'  =>
      hex (n * (+ 10000%nat_fast) + (+ 1111%nat_fast)) h'
  end.

Module numeral. (* Nat0.Fast.convert.from.numeral *)

(* The number a literal's digits spell in decimal. *)
(* Nat0.Fast.convert.from.numeral.dec *)
(* [Literal.Unsigned -> Option Fast] *)
Definition dec := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => Some (convert.from.dec 0 d)
  | Literal.Unsigned.HEX _ => None
  end.

End numeral. (* Nat0.Fast.convert.from.numeral *)

(* Nat0.Fast.convert.from.nat0 *)
(* [Nat0 -> Fast] *)
Definition nat0 := fun (n : Nat0) .
  match n with
  | Nat0.Zero       => 0
  | Nat0.Positive p => + Nat.Fast.convert.from.nat p
  end.

End from. (* Nat0.Fast.convert.from *)

End convert. (* Nat0.Fast.convert *)

Module conversion. (* Nat0.Fast.conversion *)

(* Nat0.Fast.conversion.incrementation *)
Theorem incrementation
  : forall (n : Fast),
      convert.into.nat0 (++ n) = Nat0.increment (convert.into.nat0 n).
Proof.
  intro n.
  match n with | | p end.
  -
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.incrementation &p) in |- *.
    quod idem est.
Qed.

(* Nat0.Fast.conversion.successor *)
Theorem successor
  : forall (n : Fast),
      Nat.Fast.convert.into.nat (Fast.successor n) = Nat0.successor (Fast.convert.into.nat0 n).
Proof.
  intro n.
  match n with | | p end.
  -
    quod idem est.
  -
    simpl Fast.successor, Fast.convert.into.nat0 in |- *.
    simpl Nat0.successor in |- *.
    ipso (Nat.Fast.conversion.incrementation &p).
Qed.

(* Nat0.Fast.conversion.retraction *)
Theorem retraction
  : forall (n : Nat0), convert.into.nat0 (convert.from.nat0 n) = n.
Proof.
  intro n.
  match n with | | p end.
  -
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.retraction &p) in |- *.
    quod idem est.
Qed.

(* Nat0.Fast.conversion.section *)
Theorem section
  : forall (n : Fast), convert.from.nat0 (convert.into.nat0 n) = n.
Proof.
  intro n.
  match n with | | p end.
  -
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.section &p) in |- *.
    quod idem est.
Qed.

(* Nat0.Fast.conversion.addition *)
Theorem addition
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (m + n)
      = (convert.into.nat0 m + convert.into.nat0 n)%n0.
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    let proof e := Nat.Fast.conversion.addition &p &q.
    simpl in |- *.
    leibniz &e in |- *.
    quod idem est.
Qed.

(* Nat0.Fast.conversion.multiplication *)
Theorem multiplication
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (m * n)
      = (convert.into.nat0 m * convert.into.nat0 n)%n0.
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.multiplication &p &q) in |- *.
    quod idem est.
Qed.

(* Nat0.Fast.conversion.exponentiation *)
Theorem exponentiation
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (m ^ n)
      = (convert.into.nat0 m ^ convert.into.nat0 n)%n0.
Proof.
  intros m n.
  match n with | | q end; match m with | | p end.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.exponentiation &p &q) in |- *.
    quod idem est.
Qed.

(* Nat0.Fast.conversion.comparison *)
Theorem comparison
  : forall (m : Fast) (n : Fast),
      compare m n = Nat0.compare (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    simpl in |- *.
    ipso (Nat.Fast.conversion.comparison &p &q).
Qed.

Module comparison. (* Nat0.Fast.conversion.comparison *)

(* Nat0.Fast.conversion.comparison.equality *)
Theorem equality
  : forall (m : Fast) (n : Fast),
      equal_to m n = Nat0.equal_to (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  simpl Ordered.equal_to in |- *.
  leibniz (conversion.comparison &m &n) in |- *.
  quod idem est.
Qed.

End comparison. (* Nat0.Fast.conversion.comparison *)

(* Nat0.Fast.conversion.minimum *)
Theorem minimum
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (min m n) = Nat0.min (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  simpl Ordered.min in |- *.
  leibniz (conversion.comparison &m &n) in |- *.
  match (Nat0.compare (convert.into.nat0 &m) (convert.into.nat0 &n)) with | | | end;
    quod idem est.
Qed.

(* Nat0.Fast.conversion.maximum *)
Theorem maximum
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (max m n) = Nat0.max (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  simpl Ordered.max in |- *.
  leibniz (conversion.comparison &m &n) in |- *.
  match (Nat0.compare (convert.into.nat0 &m) (convert.into.nat0 &n)) with | | | end;
    quod idem est.
Qed.

(* Nat0.Fast.conversion.subtraction *)
Theorem subtraction
  : forall (m : Fast) (n : Fast),
      Option.map convert.into.nat0 (sub m n)
      = Nat0.sub (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    simpl in |- *.
    lemma sum
      : (Nat0.Zero + Nat0.Zero)%n0 = Nat0.Zero.
    {
      quod idem est.
    }
    modus aequans
      (Nat0.subtraction.specification
        Nat0.Zero Nat0.Zero Nat0.Zero),
      &sum
    |- e.
    leibniz &e in |- *.
    quod idem est.
  -
    simpl in |- *.
    lemma below
      : (Nat0.Zero < Nat0.Positive (Nat.Fast.convert.into.nat &q))%n0.
    {
      simpl Nat0.LessThan in |- *.
      exists (Nat.Fast.convert.into.nat &q).
      quod idem est.
    }
    leibniz (Nat0.subtraction.truncation &below) in |- *.
    quod idem est.
  -
    simpl in |- *.
    lemma sum
      : (Nat0.Zero + Nat0.Positive (Nat.Fast.convert.into.nat &p))%n0
        = Nat0.Positive (Nat.Fast.convert.into.nat &p).
    {
      quod idem est.
    }
    modus aequans
      (Nat0.subtraction.specification
        (Nat0.Positive (Nat.Fast.convert.into.nat &p)) Nat0.Zero
        (Nat0.Positive (Nat.Fast.convert.into.nat &p))),
      &sum
    |- e.
    leibniz &e in |- *.
    quod idem est.
  -
    simpl in |- *.
    let proof h := Nat.Fast.conversion.difference &p &q.
    extro &h.
    match (Nat.Fast.difference &p &q) with | | | d end.
    +
      intro h.
      simpl in |- *.
      lemma below
        : (Nat0.Positive (Nat.Fast.convert.into.nat &p)
          < Nat0.Positive (Nat.Fast.convert.into.nat &q))%n0.
      {
        simpl Nat0.LessThan in |- *.
        simpl Nat.LessThan in &h.
        match &h with | k e end.
        exists &k.
        simpl in |- *.
        leibniz &e in |- *.
        quod idem est.
      }
      leibniz (Nat0.subtraction.truncation &below) in |- *.
      quod idem est.
    +
      intro h.
      simpl in |- *.
      lemma sum
        : (Nat0.Positive (Nat.Fast.convert.into.nat &q) + Nat0.Zero)%n0
          = Nat0.Positive (Nat.Fast.convert.into.nat &p).
      {
        simpl in |- *.
        leibniz &h in |- *.
        quod idem est.
      }
      modus aequans
        (Nat0.subtraction.specification
          (Nat0.Positive (Nat.Fast.convert.into.nat &p))
          (Nat0.Positive (Nat.Fast.convert.into.nat &q)) Nat0.Zero),
        &sum
      |- e.
      leibniz &e in |- *.
      quod idem est.
    +
      intro h.
      simpl in |- *.
      lemma sum
        : (Nat0.Positive (Nat.Fast.convert.into.nat &q)
          + Nat0.Positive (Nat.Fast.convert.into.nat &d))%n0
          = Nat0.Positive (Nat.Fast.convert.into.nat &p).
      {
        simpl in |- *.
        leibniz &h in |- *.
        quod idem est.
      }
      modus aequans
        (Nat0.subtraction.specification
          (Nat0.Positive (Nat.Fast.convert.into.nat &p))
          (Nat0.Positive (Nat.Fast.convert.into.nat &q))
          (Nat0.Positive (Nat.Fast.convert.into.nat &d))),
        &sum
      |- e.
      leibniz &e in |- *.
      quod idem est.
Qed.

Module subtraction. (* Nat0.Fast.conversion.subtraction *)

(* Nat0.Fast.conversion.subtraction.saturating *)
Theorem saturating
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (sub.saturating m n)
      = Nat0.sub.saturating (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    simpl in |- *.
    simpl sub.saturating, sub in |- *.
    let proof h := Nat.Fast.conversion.difference &p &q.
    extro &h.
    match (Nat.Fast.difference &p &q) with | | | d end.
    +
      intro h.
      simpl in |- *.
      let proof le : (Nat.Fast.convert.into.nat &p <= Nat.Fast.convert.into.nat &q)%n := disjoin _, &h.
      leibniz (Nat.subtraction.truncation &le) in |- *.
      quod idem est.
    +
      intro h.
      simpl in |- *.
      let proof le : (Nat.Fast.convert.into.nat &p <= Nat.Fast.convert.into.nat &q)%n := disjoin &h, _.
      leibniz (Nat.subtraction.truncation &le) in |- *.
      quod idem est.
    +
      intro h.
      simpl in |- *.
      leibniz <- &h in |- *.
      leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &q) (Nat.Fast.convert.into.nat &d)) in |- *.
      leibniz (Nat.subtraction.inversion.addition (Nat.Fast.convert.into.nat &d) (Nat.Fast.convert.into.nat &q))
        in |- *.
      quod idem est.
Qed.

End subtraction. (* Nat0.Fast.conversion.subtraction *)

(* Nat0.Fast.conversion.injectivity *)
Theorem injectivity
  : forall {m : Fast} {n : Fast},
      convert.into.nat0 m = convert.into.nat0 n -> m = n.
Proof.
  intros m n e.
  leibniz <- (conversion.section &m), <- (conversion.section &n) in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.conversion.order *)
Theorem order
  : forall (m : Fast) (n : Fast),
      LessThan m n <-> Nat0.LessThan (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  divide et impera.
  -
    intro h.
    simpl LessThan in &h.
    match &h with | k e end.
    simpl Nat0.LessThan in |- *.
    exists (Nat.Fast.convert.into.nat &k).
    leibniz <- &e in |- *.
    leibniz (conversion.addition &m (+ &k)) in |- *.
    quod idem est.
  -
    intro h.
    simpl Nat0.LessThan in &h.
    match &h with | j e end.
    simpl LessThan in |- *.
    exists (Nat.Fast.convert.from.nat &j).
    lemma f : convert.into.nat0 (&m + (+ Nat.Fast.convert.from.nat &j)) = convert.into.nat0 &n.
    {
      leibniz (conversion.addition &m (+ Nat.Fast.convert.from.nat &j)) in |- *.
      simpl in |- *.
      leibniz (Nat.Fast.conversion.retraction &j) in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

Module reflexive. (* Nat0.Fast.conversion.reflexive *)

(* Nat0.Fast.conversion.reflexive.order *)
Theorem order
  : forall (m : Fast) (n : Fast),
      LessThanOrEqualTo m n
      <-> Nat0.LessThanOrEqualTo (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  simpl LessThanOrEqualTo, Nat0.LessThanOrEqualTo in |- *.
  divide et impera.
  -
    intro h.
    match &h with | e | l end.
    + ipso (disjoin (congru convert.into.nat0, &e), _).
    + ipso (disjoin _, (modus aequans (conversion.order &m &n), &l)).
  -
    intro h.
    match &h with | e | l end.
    + ipso (disjoin (conversion.injectivity &e), _).
    + ipso (disjoin _, (modus aequans (conversion.order &m &n), &l)).
Qed.

End reflexive. (* Nat0.Fast.conversion.reflexive *)

(* Nat0.Fast.conversion.appending *)
Theorem appending
  : forall (bit : Bool) (n : Fast),
      convert.into.nat0 (append.bit bit n)
      = match bit with
        | true  => Nat0.increment (convert.into.nat0 n + convert.into.nat0 n)%n0
        | false => (convert.into.nat0 n + convert.into.nat0 n)%n0
        end.
Proof.
  intros bit n.
  match n with | | p end.
  -
    match bit with | | end.
    +
      quod idem est.
    +
      quod idem est.
  -
    match bit with | | end.
    +
      quod idem est.
    +
      quod idem est.
Qed.

(* Nat0.Fast.conversion.halving *)
Theorem halving
  : forall (n : Fast),
      convert.into.nat0 (halve n) = (convert.into.nat0 n /. two)%n0.
Proof.
  intro n.
  match n with | | p end.
  -
    quod idem est.
  -
    match p with | | p' | p' end.
    +
      quod idem est.
    +
      lemma witness
        : ((convert.into.nat0 (+ &p') * two) + Nat0.Zero
            = convert.into.nat0 (+ (&p' :: 0)%nat_fast))%n0
          /\ (Nat0.Zero < two)%n0.
      {
        divide et impera.
        -
          simpl in |- *.
          leibniz (Nat.multiplication.commutativity (Nat.Fast.convert.into.nat &p') two)
            in |- *.
          quod idem est.
        -
          simpl Nat0.LessThan in |- *.
          exists two.
          quod idem est.
      }
      match (Nat0.division.uniqueness
          (convert.into.nat0 (+ (&p' :: 0)%nat_fast)) two
          (convert.into.nat0 (+ &p')) Nat0.Zero &witness)
        with | quotient _ end.
      simpl halve in |- *.
      ipso &quotient.
    +
      lemma witness
        : ((convert.into.nat0 (+ &p') * two) + Nat.One
            = convert.into.nat0 (+ (&p' :: 1)%nat_fast))%n0
          /\ (Nat.One < two)%n0.
      {
        divide et impera.
        -
          simpl in |- *.
          leibniz (Nat.multiplication.commutativity (Nat.Fast.convert.into.nat &p') two),
            (Nat.addition.commutativity (two * Nat.Fast.convert.into.nat &p')%n Nat.One)
            in |- *.
          quod idem est.
        -
          simpl Nat0.LessThan in |- *.
          exists Nat.One.
          quod idem est.
      }
      match (Nat0.division.uniqueness
          (convert.into.nat0 (+ (&p' :: 1)%nat_fast)) two
          (convert.into.nat0 (+ &p')) Nat.One &witness)
        with | quotient _ end.
      simpl halve in |- *.
      ipso &quotient.
Qed.

Module left. (* Nat0.Fast.conversion.left *)

(* Nat0.Fast.conversion.left.shifting *)
Theorem shifting
  : forall (n : Fast) (k : Fast),
      convert.into.nat0 (shift.left n k)
      = Nat0.shift.left (convert.into.nat0 n) (convert.into.nat0 k).
Proof.
  let proof doubling := Nat0.multiplication.right.doubling.
  lemma appended
    : forall (p : Nat.Fast) (m : Fast),
        convert.into.nat0 (shift.left.nat.fast m p)
        = (convert.into.nat0 m
          * Nat0.Positive (two ^ Nat.Fast.convert.into.nat p)%n)%n0.
  {
    intro p.
    match p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    -
      intro m.
      simpl in |- *.
      leibniz (conversion.appending false &m) in |- *.
      simpl in |- *.
      ipso (&doubling (convert.into.nat0 &m)).
    -
      intro m.
      simpl in |- *.
      leibniz
        (&IH (shift.left.nat.fast &m &p')),
        (&IH &m),
        (Nat0.multiplication.associativity
          (convert.into.nat0 &m)
          (Nat0.Positive (two ^ Nat.Fast.convert.into.nat &p')%n)
          (Nat0.Positive (two ^ Nat.Fast.convert.into.nat &p')%n))
        in |- *.
      simpl Nat0.mul at 2 in |- *.
      leibniz
        <- (simpl
             (Nat0.exponentiation.addition.homomorphism
               (Nat0.Positive two)
               (Nat0.Positive (Nat.Fast.convert.into.nat &p'))
               (Nat0.Positive (Nat.Fast.convert.into.nat &p'))))
        in |- *.
      quod idem est.
    -
      intro m.
      simpl in |- *.
      leibniz (conversion.appending false (shift.left.nat.fast (shift.left.nat.fast &m &p') &p'))
        in |- *.
      simpl in |- *.
      leibniz
        (&IH (shift.left.nat.fast &m &p')),
        (&IH &m),
        (Nat0.multiplication.associativity
          (convert.into.nat0 &m)
          (Nat0.Positive (two ^ Nat.Fast.convert.into.nat &p')%n)
          (Nat0.Positive (two ^ Nat.Fast.convert.into.nat &p')%n))
        in |- *.
      simpl in |- *.
      leibniz
        <- (simpl
             (Nat0.exponentiation.addition.homomorphism
               (Nat0.Positive two)
               (Nat0.Positive (Nat.Fast.convert.into.nat &p'))
               (Nat0.Positive (Nat.Fast.convert.into.nat &p')))),
        <- (Nat0.multiplication.left.distributivity.over.addition
              (convert.into.nat0 &m)
              (Nat0.Positive
                (two
                  ^ (Nat.Fast.convert.into.nat &p' + Nat.Fast.convert.into.nat &p'))%n)
              (Nat0.Positive
                (two
                  ^ (Nat.Fast.convert.into.nat &p' + Nat.Fast.convert.into.nat &p'))%n))
        in |- *.
      quod idem est.
  }
  intros n k.
  simpl Nat0.shift.left in |- *.
  match k with | | p end.
  -
    simpl shift.left in |- *.
    simpl in |- *.
    leibniz (Nat0.multiplication.right.identity (convert.into.nat0 &n)) in |- *.
    quod idem est.
  -
    simpl shift.left in |- *.
    simpl in |- *.
    ipso (&appended &p &n).
Qed.

End left. (* Nat0.Fast.conversion.left *)

Module right. (* Nat0.Fast.conversion.right *)

(* Nat0.Fast.conversion.right.shifting *)
Theorem shifting
  : forall (n : Fast) (k : Fast),
      convert.into.nat0 (shift.right n k)
      = Nat0.shift.right (convert.into.nat0 n) (convert.into.nat0 k).
Proof.
  lemma dropped
    : forall (p : Nat.Fast) (m : Fast),
        convert.into.nat0 (shift.right.nat.fast m p)
        = (convert.into.nat0 m /. (two ^ Nat.Fast.convert.into.nat p)%n)%n0.
  {
    intro p.
    match p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    -
      intro m.
      simpl in |- *.
      ipso (conversion.halving &m).
    -
      intro m.
      simpl in |- *.
      euclid convert.into.nat0 (shift.right.nat.fast (shift.right.nat.fast &m &p') &p')
        = (convert.into.nat0 (shift.right.nat.fast &m &p')
            /. (two ^ Nat.Fast.convert.into.nat &p')%n)%n0
            per &IH (shift.right.nat.fast &m &p')
        = ((convert.into.nat0 &m /. (two ^ Nat.Fast.convert.into.nat &p')%n)
            /. (two ^ Nat.Fast.convert.into.nat &p')%n)%n0
            per &IH &m
        = (convert.into.nat0 &m
            /. (two ^ Nat.Fast.convert.into.nat &p' * two ^ Nat.Fast.convert.into.nat &p')%n)%n0
            per Nat0.division.iteration (convert.into.nat0 &m)
                  (two ^ Nat.Fast.convert.into.nat &p')%n (two ^ Nat.Fast.convert.into.nat &p')%n
        = (convert.into.nat0 &m
            /. (two ^ (Nat.Fast.convert.into.nat &p' + Nat.Fast.convert.into.nat &p'))%n)%n0
            per Nat0.positive.injectivity
                  (simpl
                    (Nat0.exponentiation.addition.homomorphism
                      (Nat0.Positive two)
                      (Nat0.Positive (Nat.Fast.convert.into.nat &p'))
                      (Nat0.Positive (Nat.Fast.convert.into.nat &p')))).
    -
      intro m.
      simpl in |- *.
      leibniz
        (&IH (shift.right.nat.fast (halve &m) &p')),
        (&IH (halve &m)),
        (conversion.halving &m),
        (Nat0.division.iteration (convert.into.nat0 &m)
          two
          (two ^ Nat.Fast.convert.into.nat &p')%n),
        (Nat0.division.iteration (convert.into.nat0 &m)
          (two * two ^ Nat.Fast.convert.into.nat &p')%n
          (two ^ Nat.Fast.convert.into.nat &p')%n),
        (Nat.multiplication.associativity
          two
          (two ^ Nat.Fast.convert.into.nat &p')%n
          (two ^ Nat.Fast.convert.into.nat &p')%n),
        <- (Nat0.positive.injectivity
             (simpl
               (Nat0.exponentiation.addition.homomorphism
                 (Nat0.Positive two)
                 (Nat0.Positive (Nat.Fast.convert.into.nat &p'))
                 (Nat0.Positive (Nat.Fast.convert.into.nat &p')))))
        in |- *.
      quod idem est.
  }
  intros n k.
  match k with | | p end.
  -
    quod idem est.
  -
    simpl shift.right in |- *.
    simpl in |- *.
    ipso (&dropped &p &n).
Qed.

End right. (* Nat0.Fast.conversion.right *)

Local Open Scope principia_product_scope.

Module division. (* Nat0.Fast.conversion.division *)

(* Nat0.Fast.conversion.division.step *)
Lemma step
  : forall (bit : Bool) (x : Product Fast Fast) (d : Nat.Fast) (n : Fast),
      ((convert.into.nat0 (pi_1 x) * Nat.Fast.convert.into.nat d) + convert.into.nat0 (pi_2 x)
        = convert.into.nat0 n)%n0
      /\ (convert.into.nat0 (pi_2 x) < Nat.Fast.convert.into.nat d)%n0 ->
      ((convert.into.nat0 (pi_1 (div.step bit x d)) * Nat.Fast.convert.into.nat d)
        + convert.into.nat0 (pi_2 (div.step bit x d))
        = convert.into.nat0 (append.bit bit n))%n0
      /\ (convert.into.nat0 (pi_2 (div.step bit x d)) < Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros bit x d n h.
  match x with | q r end.
  simpl Product.first, Product.second in &h.
  match &h with | e below end.
  lemma doubling
    : (((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)
        + (convert.into.nat0 &r + convert.into.nat0 &r)
        = convert.into.nat0 &n + convert.into.nat0 &n)%n0.
  {
    leibniz (Nat0.multiplication.right.distributivity.over.addition
      (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &q) (convert.into.nat0 &q)) in |- *.
    leibniz (Nat0.addition.interchange
      (convert.into.nat0 &q * Nat.Fast.convert.into.nat &d)%n0 (convert.into.nat0 &q * Nat.Fast.convert.into.nat &d)%n0
      (convert.into.nat0 &r) (convert.into.nat0 &r)) in |- *.
    leibniz &e in |- *.
    quod idem est.
  }
  lemma sum
    : (((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)
        + convert.into.nat0 (append.bit &bit &r)
        = convert.into.nat0 (append.bit &bit &n))%n0.
  {
    leibniz (conversion.appending &bit &r), (conversion.appending &bit &n) in |- *.
    match bit with | | end.
    -
      leibniz (Nat0.incrementation.specification
          (convert.into.nat0 &r + convert.into.nat0 &r)%n0),
        (Nat0.incrementation.specification
          (convert.into.nat0 &n + convert.into.nat0 &n)%n0) in |- *.
      leibniz (Nat0.addition.left.commutativity
        ((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)%n0 Nat.One
        (convert.into.nat0 &r + convert.into.nat0 &r)%n0) in |- *.
      leibniz &doubling in |- *.
      quod idem est.
    -
      ipso &doubling.
  }
  lemma bound
    : (convert.into.nat0 (append.bit &bit &r) < Nat.Fast.convert.into.nat &d + Nat.Fast.convert.into.nat &d)%n0.
  {
    simpl Nat0.LessThan in &below.
    match &below with | k ek end.
    leibniz <- &ek in |- *.
    leibniz (Nat0.addition.interchange (convert.into.nat0 &r) k (convert.into.nat0 &r) k)
      in |- *.
    leibniz (conversion.appending &bit &r) in |- *.
    match bit with | | end.
    -
      leibniz (Nat0.incrementation.specification
          (convert.into.nat0 &r + convert.into.nat0 &r)%n0),
        (Nat0.addition.commutativity Nat.One
          (convert.into.nat0 &r + convert.into.nat0 &r)%n0) in |- *.
      lemma one : (Nat.One < k + k)%n0.
      {
        simpl Nat0.LessThan in |- *.
        match k with | | k' end.
        +
          exists Nat.One.
          quod idem est.
        +
          exists (&k' + Nat.Successor &k')%n.
          quod idem est.
      }
      let proof facto := Nat0.addition.order.strict.monotonicity
        (convert.into.nat0 &r + convert.into.nat0 &r)%n0 Nat.One (k + k)%n0 &one.
      ipso facto.
    -
      simpl Nat0.LessThan in |- *.
      exists (&k + &k)%n.
      quod idem est.
  }
  simpl div.step in |- *.
  let proof s := conversion.subtraction (append.bit &bit &r) (+ &d).
  extro &s.
  match (sub (append.bit &bit &r) (+ &d)) with | | r' end.
  -
    intro s.
    let proof s
      : None = Nat0.sub (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d)
      := &s.
    simpl Product.first, Product.second in |- *.
    let proof a
      : convert.into.nat0 (append.bit false &q) = (convert.into.nat0 &q + convert.into.nat0 &q)%n0
      := conversion.appending false &q.
    leibniz &a in |- *.
    divide et impera.
    +
      ipso &sum.
    +
      match (Ordered.order.strict.trichotomy
          (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d))
        with | less | rest end.
      *
        ipso &less.
      *
        match &rest with | same | greater end.
        {
          lemma plus
            : (Nat.Fast.convert.into.nat &d + Nat0.Zero = convert.into.nat0 (append.bit &bit &r))%n0.
          {
            leibniz &same in |- *.
            quod idem est.
          }
          modus aequans
            (Nat0.subtraction.specification
              (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d) Nat0.Zero),
            &plus
          |- f.
          leibniz &f in &s.
          ex &s quodlibet.
        }
        {
          simpl Nat0.LessThan in &greater.
          match &greater with | k ek end.
          modus aequans
            (Nat0.subtraction.specification
              (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d) k),
            &ek
          |- f.
          leibniz &f in &s.
          ex &s quodlibet.
        }
  -
    intro s.
    let proof s
      : Nat0.sub (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d)
        = Some (convert.into.nat0 &r')
      := symm &s.
    modus aequans
      (Nat0.subtraction.specification
        (convert.into.nat0 (append.bit &bit &r)) (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &r')),
      &s
    |- f.
    simpl Product.first, Product.second in |- *.
    let proof a
      : convert.into.nat0 (append.bit true &q)
        = Nat0.increment (convert.into.nat0 &q + convert.into.nat0 &q)%n0
      := conversion.appending true &q.
    leibniz &a in |- *.
    divide et impera.
    +
      leibniz (Nat0.incrementation.specification
        (convert.into.nat0 &q + convert.into.nat0 &q)%n0) in |- *.
      leibniz (Nat0.multiplication.right.distributivity.over.addition
        (Nat.Fast.convert.into.nat &d) Nat.One (convert.into.nat0 &q + convert.into.nat0 &q)%n0) in |- *.
      leibniz (Nat0.multiplication.left.identity (Nat.Fast.convert.into.nat &d)) in |- *.
      leibniz (Nat0.addition.commutativity
        (Nat.Fast.convert.into.nat &d) ((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)%n0)
        in |- *.
      leibniz (Nat0.addition.associativity
        ((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)%n0
        (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &r')) in |- *.
      leibniz &f in |- *.
      ipso &sum.
    +
      leibniz <- &f in &bound.
      let proof facto := Nat0.addition.order.strict.cancellation
        (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &r') (Nat.Fast.convert.into.nat &d) &bound.
      ipso facto.
Qed.

(* Nat0.Fast.conversion.division.specification *)
Lemma specification
  : forall (n : Fast) (d : Nat.Fast),
      ((convert.into.nat0 (n /. d)%nat0_fast * Nat.Fast.convert.into.nat d)
        + convert.into.nat0 (n %. d)%nat0_fast
        = convert.into.nat0 n)%n0
      /\ (convert.into.nat0 (n %. d)%nat0_fast < Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros n d.
  lemma base
    : ((convert.into.nat0 (pi_1 (Zero, Zero)) * Nat.Fast.convert.into.nat &d) + convert.into.nat0 (pi_2 (Zero, Zero))
        = convert.into.nat0 Zero)%n0
      /\ (convert.into.nat0 (pi_2 (Zero, Zero)) < Nat.Fast.convert.into.nat &d)%n0.
  {
    simpl in |- *.
    divide et impera.
    -
      quod idem est.
    -
      simpl Nat0.LessThan in |- *.
      exists (Nat.Fast.convert.into.nat &d).
      quod idem est.
  }
  match n with | | p end.
  -
    simpl divide, modulo, div in |- *.
    ipso &base.
  -
    simpl divide, modulo, div in |- *.
    match p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    +
      lemma unfolding : div.nat.fast Nat.Fast.Unity &d = div.step true (0, 0) &d.
      {
        quod idem est.
      }
      lemma appended : + Nat.Fast.Unity = append.bit true 0.
      {
        quod idem est.
      }
      leibniz &unfolding, &appended in |- *.
      ipso (conversion.division.step true (0, 0) &d 0 &base).
    +
      lemma unfolding
        : div.nat.fast (&p' :: 0)%nat_fast &d = div.step false (div.nat.fast &p' &d) &d.
      {
        quod idem est.
      }
      lemma appended : + (&p' :: 0)%nat_fast = append.bit false (+ &p').
      {
        quod idem est.
      }
      leibniz &unfolding, &appended in |- *.
      ipso (conversion.division.step false (div.nat.fast &p' &d) &d (+ &p') &IH).
    +
      lemma unfolding
        : div.nat.fast (&p' :: 1)%nat_fast &d = div.step true (div.nat.fast &p' &d) &d.
      {
        quod idem est.
      }
      lemma appended : + (&p' :: 1)%nat_fast = append.bit true (+ &p').
      {
        quod idem est.
      }
      leibniz &unfolding, &appended in |- *.
      ipso (conversion.division.step true (div.nat.fast &p' &d) &d (+ &p') &IH).
Qed.

End division. (* Nat0.Fast.conversion.division *)

Local Close Scope principia_product_scope.

(* Nat0.Fast.conversion.division *)
Theorem division
  : forall (n : Fast) (d : Nat.Fast),
      convert.into.nat0 (n /. d) = (convert.into.nat0 n /. Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros n d.
  let proof u := Nat0.division.uniqueness
    (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
    (convert.into.nat0 (&n /. &d)) (convert.into.nat0 (&n %. &d))
    (conversion.division.specification &n &d).
  match &u with | quotient _ end.
  ipso &quotient.
Qed.

(* Nat0.Fast.conversion.modulo *)
Theorem modulo
  : forall (n : Fast) (d : Nat.Fast),
      convert.into.nat0 (n %. d) = (convert.into.nat0 n %. Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros n d.
  let proof u := Nat0.division.uniqueness
    (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
    (convert.into.nat0 (&n /. &d)) (convert.into.nat0 (&n %. &d))
    (conversion.division.specification &n &d).
  match &u with | _ remainder end.
  ipso &remainder.
Qed.

(* Nat0.Fast.conversion.divisibility *)
Theorem divisibility
  : forall (d : Fast) (n : Fast),
      Divides d n <-> Nat0.Divides (convert.into.nat0 d) (convert.into.nat0 n).
Proof.
  intros d n.
  divide et impera.
  -
    intro h.
    simpl Divides in &h.
    match &h with | k e end.
    simpl Nat0.Divides in |- *.
    exists (convert.into.nat0 &k).
    leibniz <- (conversion.multiplication &d &k), &e in |- *.
    quod idem est.
  -
    intro h.
    simpl Nat0.Divides in &h.
    match &h with | k e end.
    simpl Divides in |- *.
    exists (convert.from.nat0 &k).
    lemma f : convert.into.nat0 (&d * convert.from.nat0 &k) = convert.into.nat0 &n.
    {
      leibniz (conversion.multiplication &d (convert.from.nat0 &k)), (conversion.retraction &k)
        in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

Module gcd. (* Nat0.Fast.conversion.gcd *)

(* Nat0.Fast.conversion.gcd.sufficiency *)
Lemma sufficiency
  : forall (fuel : Nat.Fast) (a : Fast) (b : Fast),
      (convert.into.nat0 b <= Nat.Fast.convert.into.nat fuel)%n0 ->
      convert.into.nat0 (Euclid.with'.fuel fuel a b)
      = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
Proof.
  intro fuel.
  lemma nothing : convert.into.nat0 0 = Nat0.Zero.
  {
    quod idem est.
  }
  lemma magnitude : forall (p : Nat.Fast), convert.into.nat0 (+ p) = Nat.Fast.convert.into.nat p.
  {
    intro p.
    quod idem est.
  }
  lemma odd
    : forall (f : Nat.Fast),
        (forall (a : Fast) (b : Fast),
          (convert.into.nat0 b <= Nat.Fast.convert.into.nat f)%n0 ->
          convert.into.nat0 (Euclid.with'.fuel f a b)
          = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b)) ->
        forall (a : Fast) (b : Fast),
          (convert.into.nat0 b <= Nat.Fast.convert.into.nat (f :: 1)%nat_fast)%n0 ->
          convert.into.nat0 (Euclid.with'.fuel (f :: 1)%nat_fast a b)
          = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
  {
    intros f IH a b h.
    match b with | | q end.
    -
      lemma facto : convert.into.nat0 (Euclid.with'.fuel (&f :: 1)%nat_fast &a 0) = convert.into.nat0 &a.
      {
        quod idem est.
      }
      leibniz &facto, &nothing in |- *.
      ipso (Nat0.gcd.zero (convert.into.nat0 &a)).
    -
      leibniz (&magnitude &q) in &h.
      lemma unfolding
        : Euclid.with'.fuel (&f :: 1)%nat_fast &a (+ &q)
          = match &a %. &q with
            | 0   => + &q
            | + r => Euclid.with'.fuel &f (+ r) ((+ &q) %. r)
            end.
      {
        quod idem est.
      }
      leibniz &unfolding in |- *.
      let proof rec
        : Nat0.gcd (convert.into.nat0 &a) (convert.into.nat0 (+ &q))
          = Nat0.gcd (convert.into.nat0 (+ &q)) (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0
        := Nat0.gcd.recurrence (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      leibniz <- (conversion.modulo &a &q) in &rec.
      leibniz &rec in |- *.
      let proof s
        := Nat0.division.remainder.boundedness (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      leibniz <- (conversion.modulo &a &q) in &s.
      extro &s.
      match (&a %. &q) with | | r end.
      +
        intro s.
        leibniz &nothing in |- *.
        ipso (Nat0.gcd.zero (convert.into.nat0 (+ &q))).
      +
        intro s.
        leibniz (&magnitude &r) in &s.
        let proof m
          : convert.into.nat0 ((+ &q) %. &r) = (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0
          := conversion.modulo (+ &q) &r.
        lemma halving
          : ((Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r) + (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)
              < Nat.Fast.convert.into.nat &q)%n0.
        {
          match (Nat0.division.specification (Nat.Fast.convert.into.nat &q) (Nat.Fast.convert.into.nat &r))
            with | e t end.
          extro &e.
          match (Nat.Fast.convert.into.nat &q /. Nat.Fast.convert.into.nat &r)%n0 with | | k end.
          *
            intro e.
            let proof e
              : (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 = Nat0.Positive (Nat.Fast.convert.into.nat &q)
              := &e.
            let proof c := Nat0.order.strict.transitivity &t &s.
            leibniz &e in &c.
            ex (Nat0.order.strict.irreflexivity (Nat.Fast.convert.into.nat &q) &c) quodlibet.
          *
            intro e.
            let proof one := Nat0.addition.order.strict.monotonicity
              (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0
              (Nat.Fast.convert.into.nat &r) &t.
            leibniz (Nat0.addition.commutativity
              (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &r)) in &one.
            let proof extension
              := Nat0.multiplication.right.order.extensivity &k (Nat.Fast.convert.into.nat &r).
            simpl Nat0.LessThanOrEqualTo in &extension.
            match &extension with | same | larger end.
            {
              leibniz <- &same in &e.
              leibniz &e in &one.
              ipso &one.
            }
            {
              let proof two := Nat0.addition.order.strict.monotonicity
                (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &r) (k * Nat.Fast.convert.into.nat &r)%n0
                &larger.
              leibniz (Nat0.addition.commutativity
                  (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &r)),
                (Nat0.addition.commutativity
                  (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (k * Nat.Fast.convert.into.nat &r)%n0) in &two.
              leibniz &e in &two.
              ipso (Nat0.order.strict.transitivity &one &two).
            }
        }
        lemma bound : ((Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r) <= Nat.Fast.convert.into.nat &f)%n0.
        {
          lemma below
            : ((Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r) + (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)
                < Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
          {
            simpl Nat0.LessThanOrEqualTo in &h.
            match &h with | same | less end.
            -
              leibniz <- &same in |- *.
              ipso &halving.
            -
              ipso (Nat0.order.strict.transitivity &halving &less).
          }
          lemma twice
            : Nat0.Positive (Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)
              = ((Nat.Fast.convert.into.nat &f + Nat.Fast.convert.into.nat &f) + Nat.One)%n0.
          {
            simpl in |- *.
            leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &f + Nat.Fast.convert.into.nat &f)%n Nat.One)
              in |- *.
            quod idem est.
          }
          leibniz &twice in &below.
          modus aequans
            (Nat0.order.discreteness
              ((Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r) + (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r))%n0
              (Nat.Fast.convert.into.nat &f + Nat.Fast.convert.into.nat &f)%n0),
            &below
          |- doubled.
          simpl Nat0.LessThanOrEqualTo in |- *.
          match (Ordered.order.strict.trichotomy
              (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &f))
            with | less | rest end.
          -
            ipso (disjoin _, &less).
          -
            match &rest with | same | greater end.
            {
              ipso (disjoin &same, _).
            }
            {
              let proof one := Nat0.addition.order.strict.monotonicity
                (Nat.Fast.convert.into.nat &f) (Nat.Fast.convert.into.nat &f) (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 &greater.
              let proof two := Nat0.addition.order.strict.monotonicity
                (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &f)
                (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 &greater.
              leibniz (Nat0.addition.commutativity
                (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &f)) in &two.
              let proof three := Nat0.order.strict.transitivity &one &two.
              simpl Nat0.LessThanOrEqualTo in &doubled.
              match &doubled with | equal | smaller end.
              -
                leibniz &equal in &three.
                ex (Nat0.order.strict.irreflexivity _ &three) quodlibet.
              -
                ex (Nat0.order.strict.irreflexivity _
                  (Nat0.order.strict.transitivity &three &smaller)) quodlibet.
            }
        }
        leibniz <- &m in &bound.
        leibniz (&IH (+ &r) ((+ &q) %. &r) &bound) in |- *.
        let proof rec
          : Nat0.gcd (convert.into.nat0 (+ &q)) (convert.into.nat0 (+ &r))
            = Nat0.gcd (convert.into.nat0 (+ &r)) (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0
          := Nat0.gcd.recurrence (convert.into.nat0 (+ &q)) (Nat.Fast.convert.into.nat &r).
        leibniz <- &m in &rec.
        ipso &rec.
  }
  match fuel with | | f by IH | f by IH end per Nat.Fast.induction.
  -
    intros a b h.
    match b with | | q end.
    +
      lemma facto : convert.into.nat0 (Euclid.with'.fuel Nat.Fast.Unity &a 0) = convert.into.nat0 &a.
      {
        quod idem est.
      }
      leibniz &facto, &nothing in |- *.
      ipso (Nat0.gcd.zero (convert.into.nat0 &a)).
    +
      lemma unfolding : Euclid.with'.fuel Nat.Fast.Unity &a (+ &q) = + &q.
      {
        quod idem est.
      }
      leibniz &unfolding in |- *.
      let proof s
        := Nat0.division.remainder.boundedness (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      lemma unit : Nat.Fast.convert.into.nat Nat.Fast.Unity = Nat.One.
      {
        quod idem est.
      }
      leibniz (&magnitude &q), &unit in &h.
      lemma one : ((convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q) < Nat.One)%n0.
      {
        simpl Nat0.LessThanOrEqualTo in &h.
        match &h with | same | less end.
        -
          leibniz &same in &s.
          ipso &s.
        -
          ipso (Nat0.order.strict.transitivity &s &less).
      }
      lemma vanishing : (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0 = Nat0.Zero.
      {
        simpl Nat0.LessThan in &one.
        match &one with | k e end.
        extro &e.
        match (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0 with | | x end.
        -
          intro e.
          quod idem est.
        -
          intro e.
          let proof e : Nat0.Positive (&x + &k)%n = Nat0.Positive Nat.One := &e.
          let proof e := Nat0.positive.injectivity &e.
          match x with | | x' end.
          +
            ex &e quodlibet.
          +
            ex &e quodlibet.
      }
      let proof rec
        : Nat0.gcd (convert.into.nat0 &a) (convert.into.nat0 (+ &q))
          = Nat0.gcd (convert.into.nat0 (+ &q)) (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0
        := Nat0.gcd.recurrence (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      leibniz &rec, &vanishing in |- *.
      ipso (Nat0.gcd.zero (convert.into.nat0 (+ &q))).
  -
    intros a b h.
    lemma step : (Nat.Fast.convert.into.nat (&f :: 0)%nat_fast < Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
    {
      simpl Nat0.LessThan in |- *.
      exists Nat.One.
      simpl in |- *.
      leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &f + Nat.Fast.convert.into.nat &f)%n Nat.One) in |- *.
      quod idem est.
    }
    lemma weaker : (convert.into.nat0 &b <= Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
    {
      simpl Nat0.LessThanOrEqualTo in &h |- *.
      match &h with | same | less end.
      -
        leibniz &same in |- *.
        ipso (disjoin _, &step).
      -
        ipso (disjoin _, (Nat0.order.strict.transitivity &less &step)).
    }
    lemma same : Euclid.with'.fuel (&f :: 0)%nat_fast &a &b = Euclid.with'.fuel (&f :: 1)%nat_fast &a &b.
    {
      match b with | | q end.
      -
        quod idem est.
      -
        quod idem est.
    }
    leibniz &same in |- *.
    ipso (&odd &f &IH &a &b &weaker).
  -
    ipso (&odd &f &IH).
Qed.

End gcd. (* Nat0.Fast.conversion.gcd *)

(* Nat0.Fast.conversion.gcd *)
Theorem gcd
  : forall (a : Fast) (b : Fast),
      convert.into.nat0 (gcd a b) = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
Proof.
  intros a b.
  match b with | | q end.
  -
    lemma facto : convert.into.nat0 (gcd &a 0) = convert.into.nat0 &a.
    {
      quod idem est.
    }
    lemma nothing : convert.into.nat0 0 = Nat0.Zero.
    {
      quod idem est.
    }
    leibniz &facto, &nothing in |- *.
    ipso (Nat0.gcd.zero (convert.into.nat0 &a)).
  -
    lemma enough : (convert.into.nat0 (+ &q) <= Nat.Fast.convert.into.nat &q)%n0.
    {
      simpl Nat0.LessThanOrEqualTo in |- *.
      lemma same : convert.into.nat0 (+ &q) = Nat.Fast.convert.into.nat &q.
      {
        quod idem est.
      }
      ipso (disjoin &same, _).
    }
    simpl gcd in |- *.
    ipso (conversion.gcd.sufficiency &q &a (+ &q) &enough).
Qed.

(* Nat0.Fast.conversion.coprime *)
Theorem coprime
  : forall (a : Fast) (b : Fast),
      coprime a b = Nat0.coprime (convert.into.nat0 a) (convert.into.nat0 b).
Proof.
  intros a b.
  simpl coprime, Nat0.coprime in |- *.
  leibniz (conversion.comparison.equality (Fast.gcd &a &b) (+ Nat.Fast.Unity)),
          (conversion.gcd &a &b) in |- *.
  quod idem est.
Qed.

(* A function that takes [0] on each side as [Nat0.bitwise op keep] does, and
 * an appended bit on each argument as [op] of the two bits, converts into
 * [Nat0.bitwise op keep].
 *)
(* Nat0.Fast.conversion.every_operation *)
Local Lemma every_operation
  : forall (op : Bool -> Bool -> Bool) (keep : Bool) (f : Fast -> Fast -> Fast),
      (forall (c : Bool), op false c = Bool.and keep c) ->
      (forall (b : Bool), op b false = Bool.and keep b) ->
      (forall (n : Fast),
        convert.into.nat0 (f 0 n) = Nat0.bitwise_rest keep (convert.into.nat0 n)) ->
      (forall (m : Fast),
        convert.into.nat0 (f m 0) = Nat0.bitwise_rest keep (convert.into.nat0 m)) ->
      (forall (b : Bool) (c : Bool) (m : Fast) (n : Fast),
        append.bit (op b c) (f m n) = f (append.bit b m) (append.bit c n)) ->
      forall (m : Fast) (n : Fast),
        convert.into.nat0 (f m n)
        = Nat0.bitwise op keep (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros op keep f left right former latter appended.
  lemma converted
    : forall (b : Bool) (n : Fast),
        convert.into.nat0 (append.bit b n) = Nat0.append.bit b (convert.into.nat0 n).
  {
    intros b n.
    ipso (conversion.appending &b &n).
  }
  lemma nothing : convert.into.nat0 0 = Nat0.Zero.
  {
    quod idem est.
  }
  intro m.
  match &m with | | b m' by IH end per Nat0.Fast.induction.
  -
    intro n.
    euclid convert.into.nat0 (&f 0 &n)
      = Nat0.bitwise_rest &keep (convert.into.nat0 &n)   per &former &n
      = Nat0.bitwise &op &keep Nat0.Zero (convert.into.nat0 &n)
          per Nat0.bitwise_left_zero &op &keep (convert.into.nat0 &n)
      = Nat0.bitwise &op &keep (convert.into.nat0 0) (convert.into.nat0 &n)   per &nothing.
  -
    intro n.
    match &n with | | c n' by _ end per Nat0.Fast.induction.
    +
      euclid convert.into.nat0 (&f (append.bit &b &m') 0)
        = Nat0.bitwise_rest &keep (convert.into.nat0 (append.bit &b &m'))
            per &latter (append.bit &b &m')
        = Nat0.bitwise &op &keep (convert.into.nat0 (append.bit &b &m')) Nat0.Zero
            per Nat0.bitwise_right_zero &op &keep &left &right
                  (convert.into.nat0 (append.bit &b &m'))
        = Nat0.bitwise &op &keep (convert.into.nat0 (append.bit &b &m')) (convert.into.nat0 0)
            per &nothing.
    +
      euclid convert.into.nat0 (&f (append.bit &b &m') (append.bit &c &n'))
        = convert.into.nat0 (append.bit (&op &b &c) (&f &m' &n'))   per &appended &b &c &m' &n'
        = Nat0.append.bit (&op &b &c) (convert.into.nat0 (&f &m' &n'))
            per &converted (&op &b &c) (&f &m' &n')
        = Nat0.append.bit (&op &b &c)
            (Nat0.bitwise &op &keep (convert.into.nat0 &m') (convert.into.nat0 &n'))
            per &IH &n'
        = Nat0.bitwise &op &keep (Nat0.append.bit &b (convert.into.nat0 &m'))
            (Nat0.append.bit &c (convert.into.nat0 &n'))
            per Nat0.appending.distributivity.over.every_operation
                  &op &keep &left &b &c (convert.into.nat0 &m') (convert.into.nat0 &n')
        = Nat0.bitwise &op &keep (Nat0.append.bit &b (convert.into.nat0 &m'))
            (convert.into.nat0 (append.bit &c &n'))
            per &converted &c &n'
        = Nat0.bitwise &op &keep (convert.into.nat0 (append.bit &b &m'))
            (convert.into.nat0 (append.bit &c &n'))
            per &converted &b &m'.
Qed.

(* Nat0.Fast.conversion.conjunction *)
Theorem conjunction
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (m && n) = Nat0.and (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  lemma former : forall (n : Fast), convert.into.nat0 (0 && n) = Nat0.Zero.
  {
    intro n.
    quod idem est.
  }
  lemma latter : forall (m : Fast), convert.into.nat0 (m && 0) = Nat0.Zero.
  {
    intro m.
    match &m with | | p end; quod idem est.
  }
  lemma appended
    : forall (b : Bool) (c : Bool) (m : Fast) (n : Fast),
        append.bit (b && c)%bool (m && n) = append.bit b m && append.bit c n.
  {
    intros b c m n.
    match &m with | | p end; match &n with | | q end; match &b with | | end;
      match &c with | | end; quod idem est.
  }
  ipso
    (every_operation Bool.and false Fast.and Nat0.bitwise_and_left Nat0.bitwise_and_right
       &former &latter &appended).
Qed.

(* Nat0.Fast.conversion.disjunction *)
Theorem disjunction
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (m || n) = Nat0.or (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  lemma former : forall (n : Fast), convert.into.nat0 (0 || n) = convert.into.nat0 n.
  {
    intro n.
    quod idem est.
  }
  lemma latter : forall (m : Fast), convert.into.nat0 (m || 0) = convert.into.nat0 m.
  {
    intro m.
    match &m with | | p end; quod idem est.
  }
  lemma appended
    : forall (b : Bool) (c : Bool) (m : Fast) (n : Fast),
        append.bit (b || c)%bool (m || n) = append.bit b m || append.bit c n.
  {
    intros b c m n.
    match &m with | | p end; match &n with | | q end; match &b with | | end;
      match &c with | | end; quod idem est.
  }
  ipso
    (every_operation Bool.or true Fast.or Nat0.bitwise_or_left Nat0.bitwise_or_right
       &former &latter &appended).
Qed.

(* Nat0.Fast.conversion.sejunction *)
Theorem sejunction
  : forall (m : Fast) (n : Fast),
      convert.into.nat0 (m ^^ n) = Nat0.xor (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  lemma former : forall (n : Fast), convert.into.nat0 (0 ^^ n) = convert.into.nat0 n.
  {
    intro n.
    quod idem est.
  }
  lemma latter : forall (m : Fast), convert.into.nat0 (m ^^ 0) = convert.into.nat0 m.
  {
    intro m.
    match &m with | | p end; quod idem est.
  }
  lemma appended
    : forall (b : Bool) (c : Bool) (m : Fast) (n : Fast),
        append.bit (b ^^ c)%bool (m ^^ n) = append.bit b m ^^ append.bit c n.
  {
    intros b c m n.
    match &m with | | p end; match &n with | | q end; match &b with | | end;
      match &c with | | end; quod idem est.
  }
  ipso
    (every_operation Bool.xor true Fast.xor Nat0.bitwise_xor_left Nat0.bitwise_xor_right
       &former &latter &appended).
Qed.

(* Nat0.Fast.conversion.bit *)
Theorem bit
  : forall (n : Fast) (i : Fast),
      test.bit n i = Nat0.test.bit (convert.into.nat0 n) (convert.into.nat0 i).
Proof.
  lemma parity
    : forall (s : Fast),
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
      simpl in |- *.
      ipso (Nat0.bit.absence Nat0.Zero).
    -
      match p with | | q | q end.
      +
        lemma appended
          : convert.into.nat0 (+ Nat.Fast.Unity) = Nat0.append.bit true (convert.into.nat0 0).
        {
          ipso (conversion.appending true 0).
        }
        leibniz &appended in |- *.
        ipso (Nat0.bit.parity true (convert.into.nat0 0)).
      +
        lemma appended
          : convert.into.nat0 (+ (&q :: 0)%nat_fast)
            = Nat0.append.bit false (convert.into.nat0 (+ &q)).
        {
          ipso (conversion.appending false (+ &q)).
        }
        leibniz &appended in |- *.
        ipso (Nat0.bit.parity false (convert.into.nat0 (+ &q))).
      +
        lemma appended
          : convert.into.nat0 (+ (&q :: 1)%nat_fast)
            = Nat0.append.bit true (convert.into.nat0 (+ &q)).
        {
          ipso (conversion.appending true (+ &q)).
        }
        leibniz &appended in |- *.
        ipso (Nat0.bit.parity true (convert.into.nat0 (+ &q))).
  }
  intros n i.
  simpl test.bit in |- *.
  leibniz (&parity (shift.right &n &i)), (conversion.right.shifting &n &i) in |- *.
  quod idem est.
Qed.

(* The conversion and the laws with which [mutatis mutandis] moves a statement
 * about [Nat0.Fast] into [Nat0], set inside [conversion], after the laws they
 * name, so that every later proof can use the tactic, [primality] too. The laws of
 * [append.bit] and [halve] state their right side by what the [Nat0] operation
 * computes, so they are read at the statement that names the operation.
 *)
#[global] Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Nat0.Fast.convert.into.nat0), constr:(@Nat0.Fast.conversion.injectivity))
    :: known ().

#[global] Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Nat0.Fast.conversion.incrementation)
    :: constr:(@Nat0.Fast.conversion.successor)
    :: constr:(@Nat0.Fast.conversion.addition)
    :: constr:(@Nat0.Fast.conversion.multiplication)
    :: constr:(@Nat0.Fast.conversion.exponentiation)
    :: constr:(@Nat0.Fast.conversion.comparison)
    :: constr:(@Nat0.Fast.conversion.comparison.equality)
    :: constr:(@Nat0.Fast.conversion.minimum)
    :: constr:(@Nat0.Fast.conversion.maximum)
    :: constr:(@Nat0.Fast.conversion.subtraction)
    :: constr:(@Nat0.Fast.conversion.subtraction.saturating)
    :: constr:(@Nat0.Fast.conversion.division)
    :: constr:(@Nat0.Fast.conversion.modulo)
    :: constr:(@Nat0.Fast.conversion.gcd)
    :: constr:(@Nat0.Fast.conversion.coprime)
    :: constr:(@Nat0.Fast.conversion.conjunction)
    :: constr:(@Nat0.Fast.conversion.disjunction)
    :: constr:(@Nat0.Fast.conversion.sejunction)
    :: constr:(@Nat0.Fast.conversion.bit)
    :: constr:((@Nat0.Fast.conversion.appending
                : forall (bit : Bool) (n : Fast),
                    Nat0.Fast.convert.into.nat0 (Nat0.Fast.append.bit bit n)
                    = Nat0.append.bit bit (Nat0.Fast.convert.into.nat0 n)))
    :: constr:((@Nat0.Fast.conversion.halving
                : forall (n : Fast),
                    Nat0.Fast.convert.into.nat0 (Nat0.Fast.halve n)
                    = Nat0.halve (Nat0.Fast.convert.into.nat0 n)))
    :: constr:(@Nat0.Fast.conversion.left.shifting)
    :: constr:(@Nat0.Fast.conversion.right.shifting)
    :: constr:(@Nat0.Fast.conversion.order)
    :: constr:(@Nat0.Fast.conversion.reflexive.order)
    :: constr:(@Nat0.Fast.conversion.divisibility)
    :: known ().

(* [test.prime] tries the divisors [d] from 2 with [d * d <= n], [Nat0.test.prime] every one
 * from 2 to [n - 1]; both are [true] exactly when [n] is prime.
 *)
(* Nat0.Fast.conversion.primality *)
Theorem primality
  : forall (n : Fast), test.prime n = Nat0.test.prime (Fast.convert.into.nat0 n).
Proof.
  intro n.
  lemma squaring
    : forall (a : Nat0) (b : Nat0), (a <= b)%n0 -> (a * a <= b * b)%n0.
  {
    intros a b h.
    let proof first := Nat0.multiplication.left.order.monotonicity &a &a &b &h.
    let proof second := Nat0.multiplication.left.order.monotonicity &b &a &b &h.
    leibniz (Nat0.multiplication.commutativity &b &a) in &second.
    euclid (&a * &a)%n0
      <= (&a * &b)%n0   per &first
      <= (&b * &b)%n0   per &second.
  }
  lemma magnitude
    : forall (p : Nat.Fast),
        convert.into.nat0 (+ p) = Nat0.Positive (Nat.Fast.convert.into.nat p).
  {
    intro p.
    quod idem est.
  }
  lemma exhaustion
    : forall (a : Nat0) (b : Nat0),
        (convert.into.nat0 &n < a * a)%n0 ->
        (false = true
          <-> forsome (d : Nat0),
                (a <= d)%n0 /\ (d < b)%n0 /\ (d * d <= convert.into.nat0 &n)%n0
                /\ Nat0.Divides d (convert.into.nat0 &n)).
  {
    intros a b h.
    divide et impera.
    -
      intro f.
      ex &f quodlibet.
    -
      intro r.
      match &r with | d hd end.
      match &hd with | low rest end.
      match &rest with | _ rest' end.
      match &rest' with | small _ end.
      euclid convert.into.nat0 &n
        <  (&a * &a)%n0           per &h
        <= (&d * &d)%n0           per &squaring &a &d &low
        <= convert.into.nat0 &n   per &small
        |- loop.
      ex (Nat0.order.strict.irreflexivity (convert.into.nat0 &n) &loop) quodlibet.
  }
  lemma guard
    : forall (q : Nat.Fast) (y : Bool),
        ((convert.into.nat0 &n < convert.into.nat0 (+ q) * convert.into.nat0 (+ q))%n0
          /\ (match compare &n ((+ q) * (+ q)) with
              | Comparison.Less => false
              | _ => y
              end) = false)
        \/ ((convert.into.nat0 (+ q) * convert.into.nat0 (+ q) <= convert.into.nat0 &n)%n0
              /\ (match compare &n ((+ q) * (+ q)) with
                  | Comparison.Less => false
                  | _ => y
                  end) = y).
  {
    intros q y.
    match (compare &n ((+ &q) * (+ &q))) with | | | end |- c;
      mutatis mutandis in &c;
      leibniz <- (&magnitude &q) in &c.
    -
      modus aequans (Nat0.comparison.strict.specification _ _), &c |- below.
      ipso (disjoin (conjoin &below, (refl false)), _).
    -
      modus aequans (Nat0.comparison.equality.specification _ _), &c |- same.
      ipso (disjoin _, (conjoin (disjoin (symm &same), _), (refl &y))).
    -
      modus aequans (Ordered.comparison.strict.transposition.specification _ _), &c |- above.
      ipso (disjoin _, (conjoin (disjoin _, &above), (refl &y))).
  }
  lemma raising
    : forall (a : Nat0) (b : Nat0) (c : Nat0),
        (b <= c)%n0 ->
        (forsome (d : Nat0),
          (a <= d)%n0 /\ (d < b)%n0 /\ (d * d <= convert.into.nat0 &n)%n0
          /\ Nat0.Divides d (convert.into.nat0 &n)) ->
        forsome (d : Nat0),
          (a <= d)%n0 /\ (d < c)%n0 /\ (d * d <= convert.into.nat0 &n)%n0
          /\ Nat0.Divides d (convert.into.nat0 &n).
  {
    intros a b c bc r.
    match &r with | d hd end.
    match &hd with | low rest end.
    match &rest with | high rest' end.
    exists &d.
    ipso (conjoin &low, (conjoin (Closure.Reflexive.right.absorption &high &bc), &rest')).
  }
  lemma lowering
    : forall (a : Nat0) (b : Nat0) (c : Nat0),
        (a <= b)%n0 ->
        (forsome (d : Nat0),
          (b <= d)%n0 /\ (d < c)%n0 /\ (d * d <= convert.into.nat0 &n)%n0
          /\ Nat0.Divides d (convert.into.nat0 &n)) ->
        forsome (d : Nat0),
          (a <= d)%n0 /\ (d < c)%n0 /\ (d * d <= convert.into.nat0 &n)%n0
          /\ Nat0.Divides d (convert.into.nat0 &n).
  {
    intros a b c ab r.
    match &r with | d hd end.
    match &hd with | low rest end.
    exists &d.
    ipso (conjoin (Closure.Reflexive.transitivity &a &b &d &ab &low), &rest).
  }
  lemma splitting
    : forall (a : Nat0) (b : Nat0) (c : Nat0),
        (forsome (d : Nat0),
          (a <= d)%n0 /\ (d < c)%n0 /\ (d * d <= convert.into.nat0 &n)%n0
          /\ Nat0.Divides d (convert.into.nat0 &n)) ->
        (forsome (d : Nat0),
          (a <= d)%n0 /\ (d < b)%n0 /\ (d * d <= convert.into.nat0 &n)%n0
          /\ Nat0.Divides d (convert.into.nat0 &n))
        \/ (forsome (d : Nat0),
              (b <= d)%n0 /\ (d < c)%n0 /\ (d * d <= convert.into.nat0 &n)%n0
              /\ Nat0.Divides d (convert.into.nat0 &n)).
  {
    intros a b c r.
    match &r with | d hd end.
    match &hd with | low rest end.
    match &rest with | high rest' end.
    match (Ordered.order.strict.trichotomy &d &b) with | below | rest'' end.
    -
      ipso (disjoin (Exists.introduction &d (conjoin &low, (conjoin &below, &rest'))), _).
    -
      match &rest'' with | same | above end.
      +
        ipso (disjoin _,
          (Exists.introduction &d (conjoin (disjoin (symm &same), _), (conjoin &high, &rest')))).
      +
        ipso (disjoin _,
          (Exists.introduction &d (conjoin (disjoin _, &above), (conjoin &high, &rest')))).
  }
  lemma extension : forall (a : Nat0) (b : Nat0), (a <= a + b)%n0.
  {
    intros a b.
    let proof facto := Nat0.addition.right.order.extensivity &b &a.
    leibniz (Nat0.addition.commutativity &b &a) in facto.
    ipso facto.
  }
  lemma sum
    : forall (a : Nat.Fast) (b : Nat.Fast),
        convert.into.nat0 (+ (a + b)%nat_fast)
        = (convert.into.nat0 (+ a) + convert.into.nat0 (+ b))%n0.
  {
    intros a b.
    mutatis mutandis in |- *.
    quod idem est.
  }
  lemma doubling
    : forall (a : Nat.Fast),
        convert.into.nat0 (+ (a :: 0)%nat_fast)
        = (convert.into.nat0 (+ a) + convert.into.nat0 (+ a))%n0.
  {
    intro a.
    quod idem est.
  }
  lemma oddness
    : forall (a : Nat.Fast),
        convert.into.nat0 (+ (a :: 1)%nat_fast)
        = ((convert.into.nat0 (+ a) + convert.into.nat0 (+ a))
          + convert.into.nat0 (+ Nat.Fast.Unity))%n0.
  {
    intro a.
    simpl in |- *.
    leibniz (Nat.addition.commutativity
              (Nat.Fast.convert.into.nat &a + Nat.Fast.convert.into.nat &a)%n Nat.One) in |- *.
    quod idem est.
  }
  lemma single
    : forall (q : Nat.Fast),
        trial &n (+ q) Nat.Fast.Unity = true
        <-> forsome (d : Nat0),
              (convert.into.nat0 (+ q) <= d)%n0
              /\ (d < convert.into.nat0 (+ q) + convert.into.nat0 (+ Nat.Fast.Unity))%n0
              /\ (d * d <= convert.into.nat0 &n)%n0
              /\ Nat0.Divides d (convert.into.nat0 &n).
  {
    intro q.
    lemma unfolding
      : trial &n (+ &q) Nat.Fast.Unity
        = match compare &n ((+ &q) * (+ &q)) with
          | Comparison.Less => false
          | _ =>
              match &n %. &q with
              | 0   => true
              | + _ => false
              end
          end.
    {
      quod idem est.
    }
    leibniz &unfolding in |- *.
    match (&guard &q (match &n %. &q with | 0 => true | + _ => false end)) with
    | failed | passed
    end.
    -
      match &failed with | below e end.
      leibniz &e in |- *.
      ipso (&exhaustion _ _ &below).
    -
      match &passed with | reached e end.
      leibniz &e in |- *.
      match (&n %. &q) with | | r end |- m.
      +
        divide et impera.
        *
          intro t.
          exists (convert.into.nat0 (+ &q)).
          lemma step
            : (convert.into.nat0 (+ &q)
              < convert.into.nat0 (+ &q) + convert.into.nat0 (+ Nat.Fast.Unity))%n0.
          {
            simpl Nat0.LessThan in |- *.
            exists Nat.One.
            leibniz (&magnitude Nat.Fast.Unity) in |- *.
            quod idem est.
          }
          mutatis mutandis in &m.
          modus aequans (Nat0.divisibility.remainder _ _), &m |- dv.
          leibniz <- (&magnitude &q) in &dv.
          ipso (conjoin (disjoin (refl (convert.into.nat0 (+ &q))), _),
            (conjoin &step, (conjoin &reached, &dv))).
        *
          intro h.
          quod idem est.
      +
        divide et impera.
        *
          intro t.
          ex &t quodlibet.
        *
          intro h.
          match &h with | d hd end.
          match &hd with | low rest end.
          match &rest with | high rest' end.
          match &rest' with | _ dv end.
          leibniz (&magnitude Nat.Fast.Unity) in &high.
          modus aequans (Nat0.order.discreteness _ _), &high |- up.
          let proof same := Closure.Reflexive.antisymmetry &d (convert.into.nat0 (+ &q)) &up &low.
          leibniz &same, (&magnitude &q) in &dv.
          modus aequans (Nat0.divisibility.remainder _ _), &dv |- z.
          mutatis mutandis in &m.
          leibniz &z in &m.
          ex &m quodlibet.
  }
  lemma specification
    : forall (w : Nat.Fast) (q : Nat.Fast),
        trial &n (+ q) w = true
        <-> forsome (d : Nat0),
              (convert.into.nat0 (+ q) <= d)%n0
              /\ (d < convert.into.nat0 (+ q) + convert.into.nat0 (+ w))%n0
              /\ (d * d <= convert.into.nat0 &n)%n0
              /\ Nat0.Divides d (convert.into.nat0 &n).
  {
    intro w.
    match &w with | | w' by IH | w' by IH end per Nat.Fast.induction.
    -
      ipso &single.
    -
      intro q.
      lemma unfolding
        : trial &n (+ &q) (&w' :: 0)%nat_fast
          = match compare &n ((+ &q) * (+ &q)) with
            | Comparison.Less => false
            | _ => Bool.or (trial &n (+ &q) &w') (trial &n (+ (&q + &w')%nat_fast) &w')
            end.
      {
        quod idem est.
      }
      leibniz &unfolding, (&doubling &w') in |- *.
      let proof first := &IH &q.
      let proof second := &IH (&q + &w')%nat_fast.
      leibniz (&sum &q &w'),
        (Nat0.addition.associativity
          (convert.into.nat0 (+ &q)) (convert.into.nat0 (+ &w')) (convert.into.nat0 (+ &w')))
        in &second.
      match (&guard &q (Bool.or (trial &n (+ &q) &w') (trial &n (+ (&q + &w')%nat_fast) &w')))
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
          : (convert.into.nat0 (+ &q) + convert.into.nat0 (+ &w')
            <= convert.into.nat0 (+ &q)
              + (convert.into.nat0 (+ &w') + convert.into.nat0 (+ &w')))%n0.
        {
          ipso (Nat0.addition.order.monotonicity _ _ _ (&extension _ _)).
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
          simpl Bool.or in |- *.
          divide et impera.
          --
            intro t.
            ipso (&lowering _ _ _ (&extension _ _) (modus aequans &second, &t)).
          --
            intro h.
            match (&splitting _ (convert.into.nat0 (+ &q) + convert.into.nat0 (+ &w'))%n0 _ &h)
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
          = match compare &n ((+ &q) * (+ &q)) with
            | Comparison.Less => false
            | _ =>
                Bool.or (trial &n (+ &q) &w')
                  (Bool.or (trial &n (+ (&q + &w')%nat_fast) &w')
                    (trial &n (+ (&q + (&w' :: 0))%nat_fast) Nat.Fast.Unity))
            end.
      {
        quod idem est.
      }
      leibniz &unfolding, (&oddness &w') in |- *.
      let proof first := &IH &q.
      let proof second := &IH (&q + &w')%nat_fast.
      leibniz (&sum &q &w'),
        (Nat0.addition.associativity
          (convert.into.nat0 (+ &q)) (convert.into.nat0 (+ &w')) (convert.into.nat0 (+ &w')))
        in &second.
      let proof third := &single (&q + (&w' :: 0))%nat_fast.
      leibniz (&sum &q (&w' :: 0)%nat_fast), (&doubling &w'),
        (Nat0.addition.associativity
          (convert.into.nat0 (+ &q))
          (convert.into.nat0 (+ &w') + convert.into.nat0 (+ &w'))%n0
          (convert.into.nat0 (+ Nat.Fast.Unity)))
        in &third.
      match (&guard &q
              (Bool.or (trial &n (+ &q) &w')
                (Bool.or (trial &n (+ (&q + &w')%nat_fast) &w')
                  (trial &n (+ (&q + (&w' :: 0))%nat_fast) Nat.Fast.Unity))))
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
          : (convert.into.nat0 (+ &q) + convert.into.nat0 (+ &w')
            <= convert.into.nat0 (+ &q)
              + ((convert.into.nat0 (+ &w') + convert.into.nat0 (+ &w'))
                + convert.into.nat0 (+ Nat.Fast.Unity)))%n0.
        {
          ipso (Nat0.addition.order.monotonicity _ _ _
                  (Closure.Reflexive.transitivity _ _ _ (&extension _ _) (&extension _ _))).
        }
        lemma last
          : (convert.into.nat0 (+ &q) + (convert.into.nat0 (+ &w') + convert.into.nat0 (+ &w'))
            <= convert.into.nat0 (+ &q)
              + ((convert.into.nat0 (+ &w') + convert.into.nat0 (+ &w'))
                + convert.into.nat0 (+ Nat.Fast.Unity)))%n0.
        {
          ipso (Nat0.addition.order.monotonicity _ _ _ (&extension _ _)).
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
          simpl Bool.or in |- *.
          match (trial &n (+ (&q + &w')%nat_fast) &w') with | | end |- b.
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
              ipso (&lowering _ _ _ (&extension _ _) (modus aequans &third, &t)).
            ++
              intro h.
              match (&splitting _ (convert.into.nat0 (+ &q) + convert.into.nat0 (+ &w'))%n0 _ &h)
              with
              | low | high
              end.
              **
                let proof t := modus aequans &first, &low.
                ex &t quodlibet.
              **
                match (&splitting _
                        (convert.into.nat0 (+ &q)
                          + (convert.into.nat0 (+ &w') + convert.into.nat0 (+ &w')))%n0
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
  lemma positivity : forall (a : Nat.Fast), (Nat0.Zero < convert.into.nat0 (+ a))%n0.
  {
    intro a.
    simpl Nat0.LessThan in |- *.
    exists (Nat.Fast.convert.into.nat &a).
    quod idem est.
  }
  lemma one : Nat0.increment (Nat0.Zero + Nat0.Zero)%n0 = Nat0.Positive Nat.One.
  {
    quod idem est.
  }
  match &n with | | p end.
  -
    quod idem est.
  -
    lemma decision
      : (Nat0.Positive Nat.One < convert.into.nat0 (+ &p))%n0 ->
        Bool.negate (trial (+ &p) (+ 10%nat_fast) &p)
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
          simpl Nat0.LessThan in |- *.
          exists Nat.One.
          quod idem est.
        }
        let proof big := Closure.Reflexive.right.absorption &step &low.
        lemma below : (&d < convert.into.nat0 (+ &p))%n0.
        {
          match &d with | | k end.
          -
            ex (Nat0.order.strict.irreflexivity Nat0.Zero
                  (Closure.Reflexive.left.absorption (Nat0.order.bottom _) &big))
              quodlibet.
          -
            let proof grow := Nat0.multiplication.left.order.strict.monotonicity &k _ _ &big.
            leibniz (Nat0.multiplication.right.identity (Nat0.Positive &k)) in &grow.
            ipso (Closure.Reflexive.right.absorption &grow &small).
        }
        match (Nat0.test.prime (convert.into.nat0 (+ &p))) with | | end |- e.
        *
          modus aequans (Nat0.primality.reflection _), &e |- prime.
          simpl Nat0.Prime in &prime.
          match &prime with | _ only end.
          match (&only &d &dv) with | same | whole end.
          --
            leibniz &same in &big.
            ex (Nat0.order.strict.irreflexivity _ &big) quodlibet.
          --
            leibniz &whole in &below.
            ex (Nat0.order.strict.irreflexivity _ &below) quodlibet.
        *
          quod idem est.
      +
        lemma prime : Nat0.Prime (convert.into.nat0 (+ &p)).
        {
          match (Nat0.primality.dichotomy _ &above) with | prime | composite end.
          -
            ipso &prime.
          -
            match (Nat0.compositeness.divisor.boundedness _ &composite) with | d hd end.
            match &hd with | big rest end.
            match &rest with | small dv end.
            lemma low : (Nat0.Positive two <= &d)%n0.
            {
              let proof facto := Nat0.order.succession _ _ &big.
              lemma next
                : (Nat0.Positive Nat.One + Nat0.Positive Nat.One)%n0
                  = Nat0.Positive two.
              {
                quod idem est.
              }
              leibniz &next in facto.
              ipso facto.
            }
            lemma within : (&d <= convert.into.nat0 (+ &p))%n0.
            {
              let proof scaled :=
                Nat0.multiplication.left.order.monotonicity &d _ _ (disjoin _, &big).
              leibniz (Nat0.multiplication.right.identity &d) in &scaled.
              ipso (Closure.Reflexive.transitivity _ _ _ &scaled &small).
            }
            lemma ahead
              : (convert.into.nat0 (+ &p)
                < Nat0.Positive two + convert.into.nat0 (+ &p))%n0.
            {
              simpl Nat0.LessThan in |- *.
              exists two.
              ipso (Nat0.addition.commutativity _ _).
            }
            let proof hit :=
              modus aequans &s,
                (Exists.introduction &d
                  (conjoin &low,
                    (conjoin (Closure.Reflexive.left.absorption &within &ahead),
                      (conjoin &small, &dv)))).
            ex &hit quodlibet.
        }
        modus aequans (Nat0.primality.reflection _), &prime |- e.
        lemma truth : Bool.negate false = true.
        {
          quod idem est.
        }
        leibniz &truth in |- *.
        ipso &e.
    }
    match &p with | | p' | p' end.
    +
      quod idem est.
    +
      lemma unfolding
        : test.prime (+ (&p' :: 0)%nat_fast)
          = Bool.negate (trial (+ (&p' :: 0)%nat_fast) (+ 10%nat_fast) (&p' :: 0)%nat_fast).
      {
        quod idem est.
      }
      lemma above : (Nat0.Positive Nat.One < convert.into.nat0 (+ (&p' :: 0)%nat_fast))%n0.
      {
        leibniz (&doubling &p') in |- *.
        let proof facto := Nat0.order.doubling _ _ (&positivity &p').
        leibniz &one in facto.
        ipso facto.
      }
      leibniz &unfolding in |- *.
      ipso (&decision &above).
    +
      lemma unfolding
        : test.prime (+ (&p' :: 1)%nat_fast)
          = Bool.negate (trial (+ (&p' :: 1)%nat_fast) (+ 10%nat_fast) (&p' :: 1)%nat_fast).
      {
        quod idem est.
      }
      lemma above : (Nat0.Positive Nat.One < convert.into.nat0 (+ (&p' :: 1)%nat_fast))%n0.
      {
        leibniz (&oddness &p') in |- *.
        let proof doubled := Nat0.order.doubling _ _ (&positivity &p').
        leibniz &one in &doubled.
        ipso (Closure.Reflexive.right.absorption &doubled (&extension _ _)).
      }
      leibniz &unfolding in |- *.
      ipso (&decision &above).
Qed.

Module primality. (* Nat0.Fast.conversion.primality *)

(* The test on binary numbers decides the primality of a unary number, which
 * is converted first.
 *)
(* Nat0.Fast.conversion.primality.reflection *)
Theorem reflection
  : forall (n : Nat0), test.prime (convert.from.nat0 n) = true <-> Nat0.Prime n.
Proof.
  intros n.
  lemma agreement : test.prime (convert.from.nat0 &n) = Nat0.test.prime &n.
  {
    leibniz (conversion.primality (convert.from.nat0 &n)) in |- *.
    leibniz (conversion.retraction &n) in |- *.
    quod idem est.
  }
  leibniz &agreement in |- *.
  ipso (Nat0.primality.reflection &n).
Qed.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Nat0.Fast.conversion.primality.reflection) :: known ().

End primality. (* Nat0.Fast.conversion.primality *)

End conversion. (* Nat0.Fast.conversion *)

Module addition. (* Nat0.Fast.addition *)

(* Nat0.Fast.addition.associativity *)
Theorem associativity
  : forall (l : Fast) (m : Fast) (n : Fast),
      (l + m) + n = l + (m + n).
Proof.
  intros l m n.
  lemma f : convert.into.nat0 ((&l + &m) + &n) = convert.into.nat0 (&l + (&m + &n)).
  {
    leibniz (conversion.addition (&l + &m) &n), (conversion.addition &l &m),
            (conversion.addition &l (&m + &n)), (conversion.addition &m &n) in |- *.
    let proof facto := Nat0.addition.associativity
      (convert.into.nat0 &l) (convert.into.nat0 &m) (convert.into.nat0 &n).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat0.Fast.addition.commutativity *)
Theorem commutativity
  : forall (m : Fast) (n : Fast), m + n = n + m.
Proof.
  intros m n.
  lemma f : convert.into.nat0 (&m + &n) = convert.into.nat0 (&n + &m).
  {
    leibniz (conversion.addition &m &n), (conversion.addition &n &m) in |- *.
    ipso (Nat0.addition.commutativity (convert.into.nat0 &m) (convert.into.nat0 &n)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat0.Fast.addition.identity *)
Theorem identity
  : forall (n : Fast), (0 + n = n) /\ (n + 0 = n).
Proof.
  intro n.
  divide et impera.
  -
    quod idem est.
  -
    match n with | | p end; quod idem est.
Qed.

(* Nat0.Fast.addition.cancellativity *)
Theorem cancellativity
  : forall (m : Fast) (n : Fast) (k : Fast),
    (m + n = m + k -> n = k) /\ (m + n = k + n -> m = k).
Proof.
  intros m n k.
  let proof c := Nat0.addition.cancellativity
                  (convert.into.nat0 &m) (convert.into.nat0 &n) (convert.into.nat0 &k).
  match &c with | l r end.
  divide et impera.
  -
    intro e.
    let proof f := congru convert.into.nat0, &e.
    leibniz (conversion.addition &m &n), (conversion.addition &m &k) in &f.
    ipso (conversion.injectivity (&l &f)).
  -
    intro e.
    let proof f := congru convert.into.nat0, &e.
    leibniz (conversion.addition &m &n), (conversion.addition &k &n) in &f.
    ipso (conversion.injectivity (&r &f)).
Qed.

(* Nat0.Fast.addition.conicality *)
Theorem conicality
  : forall (m : Fast) (n : Fast), m + n = 0 -> m = 0 /\ n = 0.
Proof.
  intros m n e.
  match m with | | p end; match n with | | q end; simpl in e.
  -
    divide et impera.
    +
      quod idem est.
    +
      quod idem est.
  -
    ex e quodlibet.
  -
    ex e quodlibet.
  -
    ex e quodlibet.
Qed.

End addition. (* Nat0.Fast.addition *)

Module multiplication. (* Nat0.Fast.multiplication *)

(* Nat0.Fast.multiplication.associativity *)
Theorem associativity
  : forall (l : Fast) (m : Fast) (n : Fast),
      (l * m) * n = l * (m * n).
Proof.
  intros l m n.
  lemma f : convert.into.nat0 ((&l * &m) * &n) = convert.into.nat0 (&l * (&m * &n)).
  {
    leibniz (conversion.multiplication (&l * &m) &n), (conversion.multiplication &l &m),
            (conversion.multiplication &l (&m * &n)), (conversion.multiplication &m &n)
      in |- *.
    let proof facto := Nat0.multiplication.associativity
      (convert.into.nat0 &l) (convert.into.nat0 &m) (convert.into.nat0 &n).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat0.Fast.multiplication.commutativity *)
Theorem commutativity
  : forall (m : Fast) (n : Fast), m * n = n * m.
Proof.
  intros m n.
  lemma f : convert.into.nat0 (&m * &n) = convert.into.nat0 (&n * &m).
  {
    leibniz (conversion.multiplication &m &n), (conversion.multiplication &n &m) in |- *.
    let proof facto := Nat0.multiplication.commutativity
      (convert.into.nat0 &m) (convert.into.nat0 &n).
    ipso facto.
  }
  ipso (conversion.injectivity &f).
Qed.

(* Nat0.Fast.multiplication.identity *)
Theorem identity
  : forall (n : Fast), ((+ Nat.Fast.Unity) * n = n) /\ (n * (+ Nat.Fast.Unity) = n).
Proof.
  intro n.
  divide et impera.
  -
    match n with | | p end; quod idem est.
  -
    match n with | | p end.
    +
      quod idem est.
    +
      let proof i := Nat.Fast.multiplication.identity &p.
      match &i with | l r end.
      simpl in |- *.
      leibniz &r in |- *.
      quod idem est.
Qed.

(* Nat0.Fast.multiplication.annihilation *)
Theorem annihilation
  : forall (n : Fast), (0 * n = 0) /\ (n * 0 = 0).
Proof.
  intro n.
  divide et impera.
  -
    quod idem est.
  -
    match n with | | p end; quod idem est.
Qed.

(* Nat0.Fast.multiplication.integrality *)
Theorem integrality
  : forall (m : Fast) (n : Fast), m * n = 0 -> m = 0 \/ n = 0.
Proof.
  intros m n e.
  match m with | | p end.
  -
    ipso (disjoin (refl 0), _).
  -
    match n with | | q end.
    +
      ipso (disjoin _, (refl 0)).
    +
      ex e quodlibet.
Qed.

Module distributivity. (* Nat0.Fast.multiplication.distributivity *)

Module over. (* Nat0.Fast.multiplication.distributivity.over *)

(* Nat0.Fast.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Fast) (y : Fast) (z : Fast),
      (x * (y + z) = (x * y) + (x * z)) /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  let proof d := Nat0.multiplication.distributivity.over.addition
                  (convert.into.nat0 &x) (convert.into.nat0 &y) (convert.into.nat0 &z).
  match &d with | l r end.
  divide et impera.
  -
    lemma f : convert.into.nat0 (&x * (&y + &z)) = convert.into.nat0 ((&x * &y) + (&x * &z)).
    {
      leibniz (conversion.multiplication &x (&y + &z)), (conversion.addition &y &z),
              (conversion.addition (&x * &y) (&x * &z)),
              (conversion.multiplication &x &y), (conversion.multiplication &x &z) in |- *.
      ipso &l.
    }
    ipso (conversion.injectivity &f).
  -
    lemma f : convert.into.nat0 ((&y + &z) * &x) = convert.into.nat0 ((&y * &x) + (&z * &x)).
    {
      leibniz (conversion.multiplication (&y + &z) &x), (conversion.addition &y &z),
              (conversion.addition (&y * &x) (&z * &x)),
              (conversion.multiplication &y &x), (conversion.multiplication &z &x) in |- *.
      ipso &r.
    }
    ipso (conversion.injectivity &f).
Qed.

End over. (* Nat0.Fast.multiplication.distributivity.over *)

End distributivity. (* Nat0.Fast.multiplication.distributivity *)

End multiplication. (* Nat0.Fast.multiplication *)

Module order. (* Nat0.Fast.order *)

Module strict. (* Nat0.Fast.order.strict *)

(* Nat0.Fast.order.strict.transitivity *)
Theorem transitivity
  : forall {l : Fast} {m : Fast} {n : Fast},
      l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  let proof k := Nat0.order.strict.transitivity
                  (modus aequans (conversion.order &l &m), &h1)
                  (modus aequans (conversion.order &m &n), &h2).
  ipso (modus aequans (conversion.order &l &n), &k).
Qed.

(* Nat0.Fast.order.strict.wellfoundedness *)
Theorem wellfoundedness : forall (n : Fast), Accessible (<) n.
Proof.
  intro n.
  lemma descent
    : Induction.Step (Induced Nat0.LessThan convert.into.nat0)
        (fun (x : Fast) . Accessible (<) x).
  {
    intros x recurse.
    let proof facto := Accessible.introduction
      (fun (y : Fast) (h : y < &x) .
        &recurse y (Induced.introduction (modus aequans (conversion.order y &x), h))).
    ipso facto.
  }
  let proof facto := Accessible.recursion &descent &n
    (@WF.accessibility _ _ (WF.induced.preservation Nat0.LessThan convert.into.nat0
      {| WF.accessibility := Nat0.order.strict.wellfoundedness |}) &n).
  ipso facto.
Defined.

End strict. (* Nat0.Fast.order.strict *)

End order. (* Nat0.Fast.order *)

Module comparison. (* Nat0.Fast.comparison *)

(* Nat0.Fast.comparison.specification *)
Theorem specification
  : forall (m : Fast) (n : Fast),
      (compare m n = Comparison.Less <-> m < n) /\ (compare m n = Comparison.Equal <-> m = n).
Proof.
  intros m n.
  leibniz (conversion.comparison &m &n) in |- *.
  let proof s := Nat0.comparison.specification
                  (convert.into.nat0 &m) (convert.into.nat0 &n).
  match &s with | strict equality end.
  divide et impera.
  -
    divide et impera.
    +
      intro c.
      ipso (modus aequans (conversion.order &m &n), (modus aequans &strict, &c)).
    +
      intro h.
      ipso (modus aequans &strict, (modus aequans (conversion.order &m &n), &h)).
  -
    divide et impera.
    +
      intro c.
      ipso (conversion.injectivity (modus aequans &equality, &c)).
    +
      intro e.
      ipso (modus aequans &equality, (congru convert.into.nat0, &e)).
Qed.

(* Nat0.Fast.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (m : Fast) (n : Fast),
      compare m n = Comparison.transpose (compare n m).
Proof.
  intros m n.
  leibniz (conversion.comparison &m &n), (conversion.comparison &n &m) in |- *.
  ipso (Nat0.comparison.antisymmetry (convert.into.nat0 &m) (convert.into.nat0 &n)).
Qed.

End comparison. (* Nat0.Fast.comparison *)

Instance Nat0_Fast_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry  := comparison.antisymmetry |}.

Local Open Scope principia_product_scope.

Module radication. (* Nat0.Fast.radication *)

Module square. (* Nat0.Fast.radication.square *)

(* Three laws of [Nat0] stated for [Fast], which the proofs below share. *)
(* Nat0.Fast.radication.square.order_bottom *)
Local Lemma order_bottom : forall (x : Fast), 0 <= x.
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Nat0.order.bottom (convert.into.nat0 &x)).
Qed.

(* Nat0.Fast.radication.square.order_succession *)
Local Lemma order_succession
  : forall (x : Fast) (y : Fast), x < y -> x + (+ Nat.Fast.Unity) <= y.
Proof.
  intros x y h.
  mutatis mutandis in &h |- *.
  ipso (Nat0.order.succession (convert.into.nat0 &x) (convert.into.nat0 &y) &h).
Qed.

(* Nat0.Fast.radication.square.multiplication_left_order_monotonicity *)
Local Lemma multiplication_left_order_monotonicity
  : forall (k : Fast) (x : Fast) (y : Fast), x <= y -> k * x <= k * y.
Proof.
  intros k x y h.
  mutatis mutandis in &h |- *.
  let proof facto := Nat0.multiplication.left.order.monotonicity
    (convert.into.nat0 &k) (convert.into.nat0 &x) (convert.into.nat0 &y) &h.
  ipso facto.
Qed.

(* From a root [q] of [n] with remainder [rho], [root.square.step] gives a
 * root of [4 * n + b] with its remainder, for a digit [b] below 4. The
 * statement names [root.square.step], which has no counterpart in [Nat0], so
 * each law of [Nat0] it needs is stated for [Fast] in a lemma of its own.
 *)
(* Nat0.Fast.radication.square.step *)
Lemma step
  : forall (q : Fast) (rho : Fast) (n : Fast) (b : Fast) (q' : Fast) (rho' : Fast),
      q * q + rho = n
      -> rho <= q + q
      -> b <= (+ 11%nat_fast)
      -> root.square.step (q, rho) b = (q', rho')
      -> q' * q' + rho' = (+ 100%nat_fast) * n + b /\ rho' <= q' + q'.
Proof.
  intros q rho n b q' rho' hn hr hb e.
  lemma multiplication_interchange
    : forall (w : Fast) (x : Fast) (y : Fast) (z : Fast), (w * x) * (y * z) = (w * y) * (x * z).
  {
    intros w x y z.
    mutatis mutandis in |- *.
    let proof facto := Nat0.multiplication.interchange
      (convert.into.nat0 &w) (convert.into.nat0 &x) (convert.into.nat0 &y)
      (convert.into.nat0 &z).
    ipso facto.
  }
  lemma addition_interchange
    : forall (w : Fast) (x : Fast) (y : Fast) (z : Fast), (w + x) + (y + z) = (w + y) + (x + z).
  {
    intros w x y z.
    mutatis mutandis in |- *.
    let proof facto := Nat0.addition.interchange
      (convert.into.nat0 &w) (convert.into.nat0 &x) (convert.into.nat0 &y)
      (convert.into.nat0 &z).
    ipso facto.
  }
  lemma addition_order_cancellation
    : forall (k : Fast) (x : Fast) (y : Fast), k + x <= k + y -> x <= y.
  {
    intros k x y h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.addition.order.cancellation
      (convert.into.nat0 &k) (convert.into.nat0 &x) (convert.into.nat0 &y) &h.
    ipso facto.
  }
  lemma subtraction_saturating_specification
    : forall (x : Fast) (y : Fast), y <= x -> y + sub.saturating x y = x.
  {
    intros x y h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.subtraction.saturating.specification &h).
  }
  lemma addition_order_accumulation
    : forall (w : Fast) (x : Fast) (y : Fast) (z : Fast), w <= y -> x <= z -> w + x <= y + z.
  {
    intros w x y z h k.
    mutatis mutandis in &h, &k |- *.
    let proof facto := Nat0.addition.order.accumulation
      (convert.into.nat0 &w) (convert.into.nat0 &x) (convert.into.nat0 &y)
      (convert.into.nat0 &z) &h &k.
    ipso facto.
  }
  lemma unfolded
    : root.square.step (&q, &rho) &b
      = match
          less_than ((+ 100%nat_fast) * &rho + &b) ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity))
        with
        | true  => ((+ 10%nat_fast) * &q, (+ 100%nat_fast) * &rho + &b)
        | false =>
            ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity),
              sub.saturating
                ((+ 100%nat_fast) * &rho + &b) ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity)))
        end.
  {
    quod idem est.
  }
  leibniz &unfolded in &e.
  lemma square : ((+ 10%nat_fast) * &q) * ((+ 10%nat_fast) * &q) = (+ 100%nat_fast) * (&q * &q).
  {
    leibniz (&multiplication_interchange (+ 10%nat_fast) &q (+ 10%nat_fast) &q) in |- *.
    quod idem est.
  }
  lemma total
    : (+ 100%nat_fast) * (&q * &q) + ((+ 100%nat_fast) * &rho + &b) = (+ 100%nat_fast) * &n + &b.
  {
    match (multiplication.distributivity.over.addition (+ 100%nat_fast) (&q * &q) &rho)
      with | spread _ end.
    euclid (+ 100%nat_fast) * (&q * &q) + ((+ 100%nat_fast) * &rho + &b)
      = ((+ 100%nat_fast) * (&q * &q) + (+ 100%nat_fast) * &rho) + &b
          per addition.associativity ((+ 100%nat_fast) * (&q * &q)) ((+ 100%nat_fast) * &rho) &b
      = (+ 100%nat_fast) * (&q * &q + &rho) + &b   per &spread
      = (+ 100%nat_fast) * &n + &b                 per &hn.
  }
  lemma four : (+ 100%nat_fast) * &q = (+ 10%nat_fast) * &q + (+ 10%nat_fast) * &q.
  {
    match (multiplication.distributivity.over.addition &q (+ 10%nat_fast) (+ 10%nat_fast))
      with | _ spread end.
    ipso &spread.
  }
  match (less_than ((+ 100%nat_fast) * &rho + &b) ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity)))
    with | | end |- c.
  - let proof e
      : ((+ 10%nat_fast) * &q, (+ 100%nat_fast) * &rho + &b) = (&q', &rho')
      := &e.
    match (Product.introduction.injectivity &e) with | qe re end.
    leibniz <- &qe, <- &re in |- *.
    divide et impera.
    + leibniz &square in |- *.
      ipso &total.
    + let proof below
        := modus aequans (Ordered.order.strict.reflection (compare := compare) _ _), &c.
      let proof up := radication.square.order_succession _ _ &below.
      leibniz
        (addition.commutativity ((+ 100%nat_fast) * &rho + &b) (+ Nat.Fast.Unity)),
        (addition.commutativity ((+ 100%nat_fast) * &q) (+ Nat.Fast.Unity))
        in &up.
      let proof cut := &addition_order_cancellation _ _ _ &up.
      leibniz &four in &cut.
      ipso &cut.
  - let proof e
      : ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity),
          sub.saturating
            ((+ 100%nat_fast) * &rho + &b) ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity)))
        = (&q', &rho')
      := &e.
    match (Product.introduction.injectivity &e) with | qe re end.
    leibniz <- &qe, <- &re in |- *.
    let proof fits
      := modus aequans (Ordered.order.strict.refutation (compare := compare) _ _), &c.
    let proof rest := &subtraction_saturating_specification _ _ &fits.
    lemma squared
      : ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity)) * ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity))
        = (+ 100%nat_fast) * (&q * &q) + ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity)).
    {
      match
        (multiplication.distributivity.over.addition
          ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity)) ((+ 10%nat_fast) * &q) (+ Nat.Fast.Unity))
        with | _ outer end.
      match
        (multiplication.distributivity.over.addition
          ((+ 10%nat_fast) * &q) ((+ 10%nat_fast) * &q) (+ Nat.Fast.Unity))
        with | inner _ end.
      match (multiplication.identity ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity))) with | one _ end.
      match (multiplication.identity ((+ 10%nat_fast) * &q)) with | _ unit end.
      euclid ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity))
          * ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity))
        = (((+ 10%nat_fast) * &q) * ((+ 10%nat_fast) * &q) + (+ 10%nat_fast) * &q)
            + ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity))
            per &outer, &inner, &one, &unit
        = ((+ 10%nat_fast) * &q) * ((+ 10%nat_fast) * &q)
            + ((+ 10%nat_fast) * &q + ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity)))
            per addition.associativity
                  (((+ 10%nat_fast) * &q) * ((+ 10%nat_fast) * &q)) ((+ 10%nat_fast) * &q)
                  ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity))
        = ((+ 10%nat_fast) * &q) * ((+ 10%nat_fast) * &q)
            + (((+ 10%nat_fast) * &q + (+ 10%nat_fast) * &q) + (+ Nat.Fast.Unity))
            per addition.associativity
                  ((+ 10%nat_fast) * &q) ((+ 10%nat_fast) * &q) (+ Nat.Fast.Unity)
        = (+ 100%nat_fast) * (&q * &q)
            + (((+ 10%nat_fast) * &q + (+ 10%nat_fast) * &q) + (+ Nat.Fast.Unity))
            per &square
        = (+ 100%nat_fast) * (&q * &q) + ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity))
            per &four.
    }
    divide et impera.
    + leibniz
        &squared,
        (addition.associativity
          ((+ 100%nat_fast) * (&q * &q)) ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity))
          (sub.saturating
            ((+ 100%nat_fast) * &rho + &b) ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity)))),
        &rest
        in |- *.
      ipso &total.
    + lemma bound
        : (+ 100%nat_fast) * &rho + &b
          <= ((+ 100%nat_fast) * &q + (+ Nat.Fast.Unity))
            + (((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity))
              + ((+ 10%nat_fast) * &q + (+ Nat.Fast.Unity))).
      {
        match (multiplication.distributivity.over.addition (+ 100%nat_fast) &q &q)
          with | spread _ end.
        leibniz
          (&addition_interchange
            ((+ 10%nat_fast) * &q) (+ Nat.Fast.Unity) ((+ 10%nat_fast) * &q) (+ Nat.Fast.Unity)),
          <- &four,
          (&addition_interchange
            ((+ 100%nat_fast) * &q) (+ Nat.Fast.Unity)
            ((+ 100%nat_fast) * &q) ((+ Nat.Fast.Unity) + (+ Nat.Fast.Unity))),
          <- &spread
          in |- *.
        let proof wide
          := radication.square.multiplication_left_order_monotonicity (+ 100%nat_fast) _ _ &hr.
        ipso (&addition_order_accumulation _ _ _ _ &wide &hb).
      }
      leibniz <- &rest in &bound.
      ipso (&addition_order_cancellation _ _ _ &bound).
Qed.

Module nat. (* Nat0.Fast.radication.square.nat *)

Module fast. (* Nat0.Fast.radication.square.nat.fast *)

(* [root.square.nat.fast n] is [q] with [q * q + rho = n] and [rho <= 2 * q],
 * so that [q * q <= n < (q + 1) * (q + 1)].
 *)
(* Nat0.Fast.radication.square.nat.fast.specification *)
Theorem specification
  : forall (n : Nat.Fast) (q : Fast) (rho : Fast),
      root.square.nat.fast n = (q, rho) -> q * q + rho = (+ n) /\ rho <= q + q.
Proof.
  lemma lift
    : forall (c : Nat.Fast) (b : Fast) (q : Fast) (rho : Fast),
        (forall (q0 : Fast) (rho0 : Fast),
          root.square.nat.fast c = (q0, rho0) -> q0 * q0 + rho0 = (+ c) /\ rho0 <= q0 + q0)
        -> b <= (+ 11%nat_fast)
        -> root.square.step (root.square.nat.fast c) b = (q, rho)
        -> q * q + rho = (+ 100%nat_fast) * (+ c) + b /\ rho <= q + q.
  {
    intros c b q rho spec hb e.
    match (root.square.nat.fast &c) with | q0 rho0 end |- r.
    match (&spec &q0 &rho0 (refl _)) with | hn hr end.
    ipso (radication.square.step &q0 &rho0 (+ &c) &b &q &rho &hn &hr &hb &e).
  }
  lemma triple
    : forall (c : Nat.Fast),
        (forall (q : Fast) (rho : Fast),
          root.square.nat.fast c = (q, rho) -> q * q + rho = (+ c) /\ rho <= q + q)
        /\ (forall (q : Fast) (rho : Fast),
              root.square.nat.fast (c :: 0)%nat_fast = (q, rho)
              -> q * q + rho = (+ (c :: 0)%nat_fast) /\ rho <= q + q)
        /\ (forall (q : Fast) (rho : Fast),
              root.square.nat.fast (c :: 1)%nat_fast = (q, rho)
              -> q * q + rho = (+ (c :: 1)%nat_fast) /\ rho <= q + q).
  {
    intro c.
    match &c with | | c' by IH | c' by IH end per Nat.Fast.induction.
    - divide et impera.
      + intros q rho e.
        let proof e : (+ Nat.Fast.Unity, 0) = (&q, &rho) := &e.
        match (Product.introduction.injectivity &e) with | qe re end.
        leibniz <- &qe, <- &re in |- *.
        ipso (conjoin (refl _), (radication.square.order_bottom _)).
      + divide et impera.
        * intros q rho e.
          let proof e : (+ Nat.Fast.Unity, + Nat.Fast.Unity) = (&q, &rho) := &e.
          match (Product.introduction.injectivity &e) with | qe re end.
          leibniz <- &qe, <- &re in |- *.
          lemma less : (+ Nat.Fast.Unity) < (+ Nat.Fast.Unity) + (+ Nat.Fast.Unity).
          {
            simpl LessThan in |- *.
            exists Nat.Fast.Unity.
            quod idem est.
          }
          ipso (conjoin (refl _), (Closure.Reflexive.inclusion _ _ &less)).
        * intros q rho e.
          let proof e : (+ Nat.Fast.Unity, + 10%nat_fast) = (&q, &rho) := &e.
          match (Product.introduction.injectivity &e) with | qe re end.
          leibniz <- &qe, <- &re in |- *.
          ipso (conjoin (refl _), (Closure.Reflexive.reflexivity _)).
    - match &IH with | s rest end.
      match &rest with | s0 _ end.
      divide et impera.
      + ipso &s0.
      + divide et impera.
        * intros q rho e.
          let proof e : root.square.step (root.square.nat.fast &c') 0 = (&q, &rho) := &e.
          match (&lift &c' 0 &q &rho &s (radication.square.order_bottom _) &e) with | x y end.
          ipso (conjoin &x, &y).
        * intros q rho e.
          let proof e
            : root.square.step (root.square.nat.fast &c') (+ Nat.Fast.Unity) = (&q, &rho)
            := &e.
          lemma digit : (+ Nat.Fast.Unity) <= (+ 11%nat_fast).
          {
            lemma less : (+ Nat.Fast.Unity) < (+ 11%nat_fast).
            {
              simpl LessThan in |- *.
              exists 10%nat_fast.
              quod idem est.
            }
            ipso (Closure.Reflexive.inclusion _ _ &less).
          }
          match (&lift &c' (+ Nat.Fast.Unity) &q &rho &s &digit &e) with | x y end.
          ipso (conjoin &x, &y).
    - match &IH with | s rest end.
      match &rest with | _ s1 end.
      divide et impera.
      + ipso &s1.
      + divide et impera.
        * intros q rho e.
          let proof e
            : root.square.step (root.square.nat.fast &c') (+ 10%nat_fast) = (&q, &rho)
            := &e.
          lemma digit : (+ 10%nat_fast) <= (+ 11%nat_fast).
          {
            lemma less : (+ 10%nat_fast) < (+ 11%nat_fast).
            {
              simpl LessThan in |- *.
              exists Nat.Fast.Unity.
              quod idem est.
            }
            ipso (Closure.Reflexive.inclusion _ _ &less).
          }
          match (&lift &c' (+ 10%nat_fast) &q &rho &s &digit &e) with | x y end.
          ipso (conjoin &x, &y).
        * intros q rho e.
          let proof e
            : root.square.step (root.square.nat.fast &c') (+ 11%nat_fast) = (&q, &rho)
            := &e.
          match (&lift &c' (+ 11%nat_fast) &q &rho &s (Closure.Reflexive.reflexivity _) &e)
            with | x y end.
          ipso (conjoin &x, &y).
  }
  intros n q rho e.
  match (&triple &n) with | s _ end.
  ipso (&s &q &rho &e).
Qed.

End fast. (* Nat0.Fast.radication.square.nat.fast *)

End nat. (* Nat0.Fast.radication.square.nat *)

(* [u * u <= n] holds exactly up to the root [q] of [n]: [q * q + rho = n]
 * with [rho <= 2 * q] puts [n] below [(q + 1) * (q + 1)].
 *)
(* Nat0.Fast.radication.square.characterization *)
Theorem characterization
  : forall (n : Fast) (q : Fast) (rho : Fast) (u : Fast),
      root.square n = (q, rho) -> (u * u <= n <-> u <= q).
Proof.
  intros n q rho u e.
  lemma addition_order_monotonicity
    : forall (k : Fast) (x : Fast) (y : Fast), x <= y -> k + x <= k + y.
  {
    intros k x y h.
    mutatis mutandis in &h |- *.
    let proof facto := Nat0.addition.order.monotonicity
      (convert.into.nat0 &k) (convert.into.nat0 &x) (convert.into.nat0 &y) &h.
    ipso facto.
  }
  lemma addition_order_strict_monotonicity
    : forall (a : Fast) (b : Fast) (c : Fast) (d : Fast), a <= c -> b < d -> a + b < c + d.
  {
    intros a b c d h k.
    mutatis mutandis in &h, &k |- *.
    let proof right
      := Nat0.addition.order.strict.monotonicity
          (convert.into.nat0 &a) (convert.into.nat0 &b) (convert.into.nat0 &d) &k.
    let proof left
      := Nat0.addition.order.monotonicity
          (convert.into.nat0 &d) (convert.into.nat0 &a) (convert.into.nat0 &c) &h.
    leibniz
      (Nat0.addition.commutativity (convert.into.nat0 &d) (convert.into.nat0 &a)),
      (Nat0.addition.commutativity (convert.into.nat0 &d) (convert.into.nat0 &c))
      in &left.
    ipso (Closure.Reflexive.right.absorption &right &left).
  }
  lemma addition_right_order_extensivity : forall (x : Fast) (y : Fast), y <= x + y.
  {
    intros x y.
    mutatis mutandis in |- *.
    ipso (Nat0.addition.right.order.extensivity (convert.into.nat0 &x) (convert.into.nat0 &y)).
  }
  lemma order_strict_irreflexivity : forall (x : Fast), ~ (x < x).
  {
    intro x.
    mutatis mutandis in |- *.
    ipso (Nat0.order.strict.irreflexivity (convert.into.nat0 &x)).
  }
  lemma specified : &q * &q + &rho = &n /\ &rho <= &q + &q.
  {
    match &n with | | p end.
    - let proof e : (0, 0) = (&q, &rho) := &e.
      match (Product.introduction.injectivity &e) with | qe re end.
      leibniz <- &qe, <- &re in |- *.
      ipso (conjoin (refl _), (radication.square.order_bottom _)).
    - ipso (radication.square.nat.fast.specification &p &q &rho &e).
  }
  match &specified with | h hr end.
  divide et impera.
  - intro le.
    match (Ordered.order.strict.trichotomy &u &q) with | below | rest end.
    + ipso (Closure.Reflexive.inclusion _ _ &below).
    + match &rest with | same | above end.
      * leibniz &same in |- *.
        ipso (Closure.Reflexive.reflexivity &q).
      * lemma beyond : &n < &u * &u.
        {
          let proof next := radication.square.order_succession _ _ &above.
          let proof a
            := radication.square.multiplication_left_order_monotonicity
                (&q + (+ Nat.Fast.Unity)) _ _ &next.
          let proof b := radication.square.multiplication_left_order_monotonicity &u _ _ &next.
          leibniz (multiplication.commutativity &u (&q + (+ Nat.Fast.Unity))) in &b.
          let proof product := Closure.Reflexive.transitivity _ _ _ &a &b.
          lemma expansion
            : (&q + (+ Nat.Fast.Unity)) * (&q + (+ Nat.Fast.Unity))
              = &q * &q + ((&q + &q) + (+ Nat.Fast.Unity)).
          {
            match
              (multiplication.distributivity.over.addition
                (&q + (+ Nat.Fast.Unity)) &q (+ Nat.Fast.Unity))
              with | left _ end.
            match (multiplication.distributivity.over.addition &q &q (+ Nat.Fast.Unity))
              with | _ right end.
            match (multiplication.identity &q) with | one _ end.
            match (multiplication.identity (&q + (+ Nat.Fast.Unity))) with | _ unit end.
            euclid (&q + (+ Nat.Fast.Unity)) * (&q + (+ Nat.Fast.Unity))
              = (&q + (+ Nat.Fast.Unity)) * &q + (&q + (+ Nat.Fast.Unity)) * (+ Nat.Fast.Unity)
                  per &left
              = (&q * &q + (+ Nat.Fast.Unity) * &q) + (&q + (+ Nat.Fast.Unity)) * (+ Nat.Fast.Unity)
                  per &right
              = (&q * &q + &q) + (&q + (+ Nat.Fast.Unity)) * (+ Nat.Fast.Unity)   per &one
              = (&q * &q + &q) + (&q + (+ Nat.Fast.Unity))                        per &unit
              = &q * &q + (&q + (&q + (+ Nat.Fast.Unity)))
                  per addition.associativity (&q * &q) &q (&q + (+ Nat.Fast.Unity))
              = &q * &q + ((&q + &q) + (+ Nat.Fast.Unity))
                  per addition.associativity &q &q (+ Nat.Fast.Unity).
          }
          leibniz &expansion in &product.
          let proof wide := &addition_order_monotonicity (&q * &q) _ _ &hr.
          leibniz &h in &wide.
          lemma gap : (&q + &q) < (&q + &q) + (+ Nat.Fast.Unity).
          {
            simpl LessThan in |- *.
            exists Nat.Fast.Unity.
            quod idem est.
          }
          let proof wider
            := &addition_order_strict_monotonicity
                (&q * &q) _ (&q * &q) _ (Closure.Reflexive.reflexivity _) &gap.
          euclid &n
            <= &q * &q + (&q + &q)                          per &wide
            <  &q * &q + ((&q + &q) + (+ Nat.Fast.Unity))   per &wider
            <= &u * &u                                      per &product.
        }
        euclid &n
          <  &u * &u   per &beyond
          <= &n        per &le
          |- loop.
        ex (&order_strict_irreflexivity &n &loop) quodlibet.
  - intro le.
    let proof a := radication.square.multiplication_left_order_monotonicity &u _ _ &le.
    let proof b := radication.square.multiplication_left_order_monotonicity &q _ _ &le.
    leibniz (multiplication.commutativity &q &u) in &b.
    let proof c := &addition_right_order_extensivity &rho (&q * &q).
    leibniz (addition.commutativity &rho (&q * &q)), &h in &c.
    euclid &u * &u
      <= &u * &q   per &a
      <= &q * &q   per &b
      <= &n        per &c.
Qed.

End square. (* Nat0.Fast.radication.square *)

End radication. (* Nat0.Fast.radication *)

Local Close Scope principia_product_scope.

Module maximum. (* Nat0.Fast.maximum *)

(* Nat0.Fast.maximum.identity *)
Theorem identity
  : forall (n : Fast), (max 0 n = n) /\ (max n 0 = n).
Proof.
  intro n.
  simpl Ordered.max in |- *.
  divide et impera.
  -
    match n with | | p end; quod idem est.
  -
    match n with | | p end; quod idem est.
Qed.

End maximum. (* Nat0.Fast.maximum *)

Module narrowing. (* Nat0.Fast.narrowing *)

Module nat. (* Nat0.Fast.narrowing.nat *)

Module fast. (* Nat0.Fast.narrowing.nat.fast *)

(* Nat0.Fast.narrowing.nat.fast.retraction *)
Theorem retraction
  : forall (p : Nat.Fast), convert.into.nat.fast (+ p) = Some p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Nat0.Fast.narrowing.nat.fast.specification *)
Theorem specification
  : forall (n : Fast) (p : Nat.Fast), convert.into.nat.fast n = Some p <-> n = + p.
Proof.
  intros n p.
  divide et impera.
  -
    intro e.
    match n with | | q end.
    +
      ex &e quodlibet.
    +
      simpl convert.into.nat.fast in &e.
      let proof f := Option.some.injectivity &e.
      leibniz &f in |- *.
      quod idem est.
  -
    intro e.
    leibniz &e in |- *.
    ipso (narrowing.nat.fast.retraction &p).
Qed.

(* Nat0.Fast.narrowing.nat.fast.failure *)
Theorem failure
  : forall (n : Fast), convert.into.nat.fast n = None <-> n = 0.
Proof.
  intro n.
  divide et impera.
  -
    intro e.
    match n with | | q end.
    +
      quod idem est.
    +
      ex &e quodlibet.
  -
    intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End fast. (* Nat0.Fast.narrowing.nat.fast *)

End nat. (* Nat0.Fast.narrowing.nat *)

End narrowing. (* Nat0.Fast.narrowing *)

Module conjunction. (* Nat0.Fast.conjunction *)

(* Nat0.Fast.conjunction.commutativity *)
Theorem commutativity
  : forall (m : Fast) (n : Fast), m && n = n && m.
Proof.
  intros m n.
  lemma facto : Fast.convert.into.nat0 (m && n) = Fast.convert.into.nat0 (n && m).
  {
    leibniz (Fast.conversion.conjunction &m &n), (Fast.conversion.conjunction &n &m) in |- *.
    ipso (Nat0.conjunction.commutativity _ _).
  }
  ipso (Fast.conversion.injectivity &facto).
Qed.

(* Nat0.Fast.conjunction.associativity *)
Theorem associativity
  : forall (m : Fast) (n : Fast) (o : Fast),
      (m && n) && o = m && (n && o).
Proof.
  intros m n o.
  lemma facto : Fast.convert.into.nat0 ((m && n) && o) = Fast.convert.into.nat0 (m && (n && o)).
  {
    leibniz
      (Fast.conversion.conjunction (&m && &n) &o),
      (Fast.conversion.conjunction &m &n),
      (Fast.conversion.conjunction &m (&n && &o)),
      (Fast.conversion.conjunction &n &o)
      in |- *.
    ipso (Nat0.conjunction.associativity _ _ _).
  }
  ipso (Fast.conversion.injectivity &facto).
Qed.

(* Nat0.Fast.conjunction.idempotence *)
Theorem idempotence
  : forall (n : Fast), n && n = n.
Proof.
  intro n.
  lemma facto : Fast.convert.into.nat0 (n && n) = Fast.convert.into.nat0 n.
  {
    leibniz (Fast.conversion.conjunction &n &n) in |- *.
    ipso (Nat0.conjunction.idempotence _).
  }
  ipso (Fast.conversion.injectivity &facto).
Qed.

End conjunction. (* Nat0.Fast.conjunction *)

Module disjunction. (* Nat0.Fast.disjunction *)

(* Nat0.Fast.disjunction.identity *)
Theorem identity
  : forall (n : Fast), (0 || n = n) /\ (n || 0 = n).
Proof.
  intro n.
  divide et impera.
  -
    quod idem est.
  -
    match n with | | p end; quod idem est.
Qed.

(* Nat0.Fast.disjunction.commutativity *)
Theorem commutativity
  : forall (m : Fast) (n : Fast), m || n = n || m.
Proof.
  intros m n.
  lemma facto : Fast.convert.into.nat0 (m || n) = Fast.convert.into.nat0 (n || m).
  {
    leibniz (Fast.conversion.disjunction &m &n), (Fast.conversion.disjunction &n &m) in |- *.
    ipso (Nat0.disjunction.commutativity _ _).
  }
  ipso (Fast.conversion.injectivity &facto).
Qed.

(* Nat0.Fast.disjunction.associativity *)
Theorem associativity
  : forall (m : Fast) (n : Fast) (o : Fast),
      (m || n) || o = m || (n || o).
Proof.
  intros m n o.
  lemma facto : Fast.convert.into.nat0 ((m || n) || o) = Fast.convert.into.nat0 (m || (n || o)).
  {
    leibniz
      (Fast.conversion.disjunction (&m || &n) &o),
      (Fast.conversion.disjunction &m &n),
      (Fast.conversion.disjunction &m (&n || &o)),
      (Fast.conversion.disjunction &n &o)
      in |- *.
    ipso (Nat0.disjunction.associativity _ _ _).
  }
  ipso (Fast.conversion.injectivity &facto).
Qed.

(* Nat0.Fast.disjunction.idempotence *)
Theorem idempotence
  : forall (n : Fast), n || n = n.
Proof.
  intro n.
  lemma facto : Fast.convert.into.nat0 (n || n) = Fast.convert.into.nat0 n.
  {
    leibniz (Fast.conversion.disjunction &n &n) in |- *.
    ipso (Nat0.disjunction.idempotence _).
  }
  ipso (Fast.conversion.injectivity &facto).
Qed.

End disjunction. (* Nat0.Fast.disjunction *)

Module sejunction. (* Nat0.Fast.sejunction *)

(* Nat0.Fast.sejunction.identity *)
Theorem identity
  : forall (n : Fast), (0 ^^ n = n) /\ (n ^^ 0 = n).
Proof.
  intro n.
  divide et impera.
  -
    quod idem est.
  -
    match n with | | p end; quod idem est.
Qed.

(* Nat0.Fast.sejunction.commutativity *)
Theorem commutativity
  : forall (m : Fast) (n : Fast), m ^^ n = n ^^ m.
Proof.
  intros m n.
  lemma facto : Fast.convert.into.nat0 (m ^^ n) = Fast.convert.into.nat0 (n ^^ m).
  {
    leibniz (Fast.conversion.sejunction &m &n), (Fast.conversion.sejunction &n &m) in |- *.
    ipso (Nat0.sejunction.commutativity _ _).
  }
  ipso (Fast.conversion.injectivity &facto).
Qed.

(* Nat0.Fast.sejunction.associativity *)
Theorem associativity
  : forall (m : Fast) (n : Fast) (o : Fast),
      (m ^^ n) ^^ o = m ^^ (n ^^ o).
Proof.
  intros m n o.
  lemma facto : Fast.convert.into.nat0 ((m ^^ n) ^^ o) = Fast.convert.into.nat0 (m ^^ (n ^^ o)).
  {
    leibniz
      (Fast.conversion.sejunction (&m ^^ &n) &o),
      (Fast.conversion.sejunction &m &n),
      (Fast.conversion.sejunction &m (&n ^^ &o)),
      (Fast.conversion.sejunction &n &o)
      in |- *.
    ipso (Nat0.sejunction.associativity _ _ _).
  }
  ipso (Fast.conversion.injectivity &facto).
Qed.

(* [Group.inverse] for [^^], whose inverse is the identity: both of its sides
 * are [n ^^ n = 0], as in [Bool.sejunction.inverse].
 *)
(* Nat0.Fast.sejunction.inverse *)
Theorem inverse
  : forall (n : Fast), (n ^^ n = 0) /\ (n ^^ n = 0).
Proof.
  intros n.
  lemma facto : Fast.convert.into.nat0 (n ^^ n) = Fast.convert.into.nat0 0.
  {
    leibniz (Fast.conversion.sejunction &n &n) in |- *.
    match (Nat0.sejunction.inverse (Fast.convert.into.nat0 &n)) with | zero _ end.
    ipso &zero.
  }
  let proof e := Fast.conversion.injectivity &facto.
  divide et impera; ipso &e.
Qed.

End sejunction. (* Nat0.Fast.sejunction *)

Module dec. (* Nat0.Fast.dec *)

(* The step of [Nat.Fast.double.dec.with'.carry] at one digit, in four shapes, since
 * [convert.from.dec] adds no term for a digit 0: [u] and [o] are the
 * carries out and in, [k] the digit read and [v] the digit written.
 *)
Module step. (* Nat0.Fast.dec.step *)

(* Nat0.Fast.dec.step.both *)
Lemma both
  : forall (a : Fast) (u : Fast) (v : Fast) (k : Fast) (o : Fast),
      u * (+ 1010%nat_fast) + v = k * (+ 10%nat_fast) + o ->
      (a * (+ 10%nat_fast) + u) * (+ 1010%nat_fast) + v = (a * (+ 1010%nat_fast) + k) * (+ 10%nat_fast) + o.
Proof.
  intros a u v k o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a * (+ 10%nat_fast)) &u)
  with | _ left end.
  match (multiplication.distributivity.over.addition (+ 10%nat_fast) (a * (+ 1010%nat_fast)) &k)
  with | _ right end.
  leibniz
    &left,
    (addition.associativity ((a * (+ 10%nat_fast)) * (+ 1010%nat_fast)) (u * (+ 1010%nat_fast)) v),
    &h,
    &right,
    (addition.associativity ((a * (+ 1010%nat_fast)) * (+ 10%nat_fast)) (k * (+ 10%nat_fast)) o),
    (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.dec.step.read *)
Lemma read
  : forall (a : Fast) (u : Fast) (k : Fast) (o : Fast),
      u * (+ 1010%nat_fast) = k * (+ 10%nat_fast) + o ->
      (a * (+ 10%nat_fast) + u) * (+ 1010%nat_fast) = (a * (+ 1010%nat_fast) + k) * (+ 10%nat_fast) + o.
Proof.
  intros a u k o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a * (+ 10%nat_fast)) &u)
  with | _ left end.
  match (multiplication.distributivity.over.addition (+ 10%nat_fast) (a * (+ 1010%nat_fast)) &k)
  with | _ right end.
  leibniz
    &left,
    &h,
    &right,
    (addition.associativity ((a * (+ 1010%nat_fast)) * (+ 10%nat_fast)) (k * (+ 10%nat_fast)) o),
    (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.dec.step.written *)
Lemma written
  : forall (a : Fast) (u : Fast) (v : Fast) (o : Fast),
      u * (+ 1010%nat_fast) + v = o ->
      (a * (+ 10%nat_fast) + u) * (+ 1010%nat_fast) + v = (a * (+ 1010%nat_fast)) * (+ 10%nat_fast) + o.
Proof.
  intros a u v o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a * (+ 10%nat_fast)) &u)
  with | _ left end.
  leibniz
    &left,
    (addition.associativity ((a * (+ 10%nat_fast)) * (+ 1010%nat_fast)) (u * (+ 1010%nat_fast)) v),
    &h,
    (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Fast.dec.step.neither *)
Lemma neither
  : forall (a : Fast) (u : Fast) (o : Fast),
      u * (+ 1010%nat_fast) = o ->
      (a * (+ 10%nat_fast) + u) * (+ 1010%nat_fast) = (a * (+ 1010%nat_fast)) * (+ 10%nat_fast) + o.
Proof.
  intros a u o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a * (+ 10%nat_fast)) &u)
  with | _ left end.
  leibniz
    &left,
    &h,
    (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  quod idem est.
Qed.

End step. (* Nat0.Fast.dec.step *)

(* [Nat.Fast.double.dec.with'.carry c d] read after the digits [a] stands for is twice [d]
 * read after them, plus [c]: the carry it returns goes in front.
 *)
(* Nat0.Fast.dec.doubling *)
Lemma doubling
  : forall (c : Bool) (d : Literal.DEC.Unsigned) (a : Fast),
      convert.from.dec
        (a * (+ 10%nat_fast)
          + match Product.first (Nat.Fast.double.dec.with'.carry c d) with
            | true  => (+ 1%nat_fast)
            | false => 0
            end)
        (Product.second (Nat.Fast.double.dec.with'.carry c d))
      = convert.from.dec a d * (+ 10%nat_fast) + match c with | true => (+ 1%nat_fast) | false => 0 end.
Proof.
  intros c d.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
    | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Literal.DEC.Unsigned.induction.
  - intro a.
    quod idem est.
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.written a 0 (+ 1%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.neither a 0 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 11%nat_fast) (+ 1%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 10%nat_fast) (+ 1%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 10%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 101%nat_fast) (+ 10%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 10%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 100%nat_fast) (+ 10%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 11%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 111%nat_fast) (+ 11%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 11%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 110%nat_fast) (+ 11%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 100%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 1001%nat_fast) (+ 100%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 100%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 1000%nat_fast) (+ 100%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 101%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 1%nat_fast) (+ 101%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 101%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.read a (+ 1%nat_fast) (+ 101%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 110%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 11%nat_fast) (+ 110%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 110%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 10%nat_fast) (+ 110%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 111%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 101%nat_fast) (+ 111%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 111%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 100%nat_fast) (+ 111%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1000%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 111%nat_fast) (+ 1000%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1000%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 110%nat_fast) (+ 1000%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.double.dec.with'.carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1001%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 1001%nat_fast) (+ 1001%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1001%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Fast) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 1000%nat_fast) (+ 1001%nat_fast) 0 (Identity.reflexivity _))).
Qed.

(* Reading back the digits [convert.into.dec] writes gives the number. *)
(* Nat0.Fast.dec.section *)
Theorem section : forall (n : Fast), convert.from.dec 0 (convert.into.dec n) = n.
Proof.
  intro n.
  match &n with | | p end.
  - quod idem est.
  - match &p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    + quod idem est.
    + simpl in &IH |- *.
      let proof twice := dec.doubling false (Nat.Fast.convert.into.dec &p') 0.
      match (Nat.Fast.double.dec.with'.carry false (Nat.Fast.convert.into.dec &p')) with | o e end.
      leibniz &IH in &twice.
      match &o with | | end; simpl in &twice |- *.
      * leibniz &twice, (Nat.Fast.multiplication.commutativity &p' 10%nat_fast) in |- *.
        quod idem est.
      * leibniz &twice, (Nat.Fast.multiplication.commutativity &p' 10%nat_fast) in |- *.
        quod idem est.
    + simpl in &IH |- *.
      let proof twice := dec.doubling true (Nat.Fast.convert.into.dec &p') 0.
      match (Nat.Fast.double.dec.with'.carry true (Nat.Fast.convert.into.dec &p')) with | o e end.
      leibniz &IH in &twice.
      match &o with | | end; simpl in &twice |- *.
      * leibniz &twice, (Nat.Fast.multiplication.commutativity &p' 10%nat_fast) in |- *.
        quod idem est.
      * leibniz &twice, (Nat.Fast.multiplication.commutativity &p' 10%nat_fast) in |- *.
        quod idem est.
Qed.

End dec. (* Nat0.Fast.dec *)

End Fast. (* Nat0.Fast *)

Abbreviation Fast := Fast.T.

End Nat0. (* Nat0 *)

Abbreviation Nat0 := Nat0.T.

Export (notations) Nat0.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [3%n0] or [0x1F%n0], and a closed one prints in decimal. One of
 * 5000 or more stays the call [Nat0.convert.from.numeral] on its digits, not
 * 5000 constructors, until something computes it.
 *)
Number Notation Nat0.T Nat0.convert.from.numeral Nat0.convert.into.numeral (abstract after 5000)
  : principia_nat0_scope.

Bind Scope principia_nat0_scope with Nat0.T.

(* A [Nat] stands wherever a [Nat0] is expected, read as its
 * [Positive], and the conversion is printed where it happened.
 *)
Coercion Nat0.Positive : Nat >-> Nat0.
Add Printing Coercion Nat0.Positive.

Existing Instance Nat0.Nat0_ordered.

Instance Nat0_less_than_well_founded
  : WF (<)%n0 :=
  {| WF.accessibility := Nat0.order.strict.wellfoundedness |}.

Instance Nat0_add_monoid
  : Monoid Nat0.add Nat0.Zero := {|
    Monoid.semigroup :=
      {| Semi.Group.associativity := Nat0.addition.associativity |}
  ; Monoid.identity := Nat0.addition.identity
  |}.

Instance Nat0_add_cancellative
  : Cancellative Nat0.add := {|
    Cancellative.cancellativity := Nat0.addition.cancellativity
  |}.

Instance Nat0_mul_monoid
  : Monoid Nat0.mul Nat.One := {|
    Monoid.semigroup := {|
      Semi.Group.associativity := Nat0.multiplication.associativity |}
  ; Monoid.identity := Nat0.multiplication.identity |}.

Instance Nat0_add_commutative
  : Commutative Nat0.add := {|
      Commutative.commutativity := Nat0.addition.commutativity
  |}.

Instance Nat0_add_abelian_monoid
  : Monoid.Abelian Nat0.add Nat0.Zero :=
  {| Monoid.Abelian.monoid      := Nat0_add_monoid
   ; Monoid.Abelian.commutative := Nat0_add_commutative |}.

Instance Nat0_mul_commutative
  : Commutative Nat0.mul := {|
    Commutative.commutativity := Nat0.multiplication.commutativity
  |}.

Instance Nat0_min_semigroup
  : Semi.Group Nat0.min :=
  {| Semi.Group.associativity := Ordered.minimum.associativity |}.

Instance Nat0_max_monoid
  : Monoid Nat0.max Nat0.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Ordered.maximum.associativity |}
   ; Monoid.identity := Nat0.maximum.identity |}.

Instance Nat0_min_commutative
  : Commutative Nat0.min :=
  {| Commutative.commutativity := Ordered.minimum.commutativity |}.

Instance Nat0_max_commutative
  : Commutative Nat0.max :=
  {| Commutative.commutativity := Ordered.maximum.commutativity |}.

Instance Nat0_semiring
  : Semi.Ring Nat0.add Nat0.Zero Nat0.mul
      Nat.One :=
  {| Semi.Ring.abelian_monoid := Nat0_add_abelian_monoid
   ; Semi.Ring.monoid         := Nat0_mul_monoid
   ; Semi.Ring.distributivity := Nat0.multiplication.distributivity.over.addition
   ; Semi.Ring.annihilation   := Nat0.multiplication.annihilation |}.

Instance Nat0_conical_semiring
  : Semi.Ring.Conical Nat0.add Nat0.Zero Nat0.mul
      Nat.One :=
  {| Semi.Ring.Conical.semiring   := Nat0_semiring
   ; Semi.Ring.Conical.conicality := Nat0.addition.conicality |}.

Instance Nat0_integral_semiring
  : Semi.Ring.Integral Nat0.add Nat0.Zero Nat0.mul
      Nat.One :=
  {| Semi.Ring.Integral.semiring    := Nat0_semiring
   ; Semi.Ring.Integral.integrality := Nat0.multiplication.integrality |}.

(* The tropical semiring on [Nat0]: [min] as its sum, [+] as its product,
 * [Infinity] as its zero and [Finite 0] as its one.
 *)
Instance Nat0_tropical_semiring
  : Semi.Ring (Tropical.Semi.Ring.add Nat0.min) Tropical.Semi.Ring.Infinity
      (Tropical.Semi.Ring.mul Nat0.add) (Tropical.Semi.Ring.Finite Nat0.Zero) :=
  Tropical_Semi_Ring_semiring Nat0.minimum.left.distributivity.addition.

Instance Nat0_tropical_idempotent_semiring
  : Semi.Ring.Idempotent (Tropical.Semi.Ring.add Nat0.min) Tropical.Semi.Ring.Infinity
      (Tropical.Semi.Ring.mul Nat0.add) (Tropical.Semi.Ring.Finite Nat0.Zero) :=
  Tropical_Semi_Ring_idempotent_semiring Nat0.minimum.left.distributivity.addition.

Instance Nat0_tropical_conical_semiring
  : Semi.Ring.Conical (Tropical.Semi.Ring.add Nat0.min) Tropical.Semi.Ring.Infinity
      (Tropical.Semi.Ring.mul Nat0.add) (Tropical.Semi.Ring.Finite Nat0.Zero) :=
  Tropical_Semi_Ring_conical_semiring Nat0.minimum.left.distributivity.addition.

Instance Nat0_tropical_integral_semiring
  : Semi.Ring.Integral (Tropical.Semi.Ring.add Nat0.min) Tropical.Semi.Ring.Infinity
      (Tropical.Semi.Ring.mul Nat0.add) (Tropical.Semi.Ring.Finite Nat0.Zero) :=
  Tropical_Semi_Ring_integral_semiring Nat0.minimum.left.distributivity.addition.

Instance Nat0_divides_partial_order
  : Order.Partial Nat0.Divides :=
  {| Order.Partial.pre :=
      {| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := Nat0.divisibility.reflexivity |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity := @Nat0.divisibility.transitivity |} |}
  ; Order.Partial.antisymmetry :=
      {| Antisymmetric.antisymmetry := @Nat0.divisibility.antisymmetry |} |}.

(* Under [<=], [0] is below every number. *)
#[export] Instance Nat0_min_max_bounded_below_lattice
  : Lattice.Bounded.Below (Closure.Reflexive Nat0.LessThan) Nat0.min Nat0.max Nat0.Zero :=
  {| Lattice.Bounded.Below.lattice := Ordered_min_max_lattice
  ; Lattice.Bounded.Below.bottom := Nat0.order.bottom |}.

Export (notations) Nat0.Fast.

(* A number of the type is written in binary digits under its scope,
 * [1011%nat0_fast] for eleven, and a closed one prints that way; a literal with any
 * other digit is refused. It is also written in decimal digits under the
 * decimal scope, [11%nat0_fast_decimal] for the same eleven. The binary notation is
 * declared again last, so a closed number prints in binary unless the
 * decimal scope is open.
 *)
Number Notation Nat0.Fast.T Nat0.Fast.convert.from.numeral Nat0.Fast.convert.into.numeral
  : principia_nat0_fast_scope.
Number Notation Nat0.Fast.T Nat0.Fast.convert.from.numeral.dec Nat0.Fast.convert.into.numeral.dec
  : principia_nat0_fast_decimal_scope.
Number Notation Nat0.Fast.T Nat0.Fast.convert.from.numeral Nat0.Fast.convert.into.numeral
  : principia_nat0_fast_scope.

(* A [Nat.Fast] stands wherever a [Nat0.Fast] is expected, read as its
 * [Positive], and the conversion is printed where it happened.
 *)
Coercion Nat0.Fast.Positive : Nat.Fast >-> Nat0.Fast.
Add Printing Coercion Nat0.Fast.Positive.

Existing Instance Nat0.Fast.Nat0_Fast_ordered.

Instance Nat0_Fast_less_than_well_founded
  : WF (<)%nat0_fast :=
  {| WF.accessibility := Nat0.Fast.order.strict.wellfoundedness |}.

Instance Nat0_Fast_add_monoid
  : Monoid Nat0.Fast.add Nat0.Fast.Zero := {|
    Monoid.semigroup :=
      {| Semi.Group.associativity := Nat0.Fast.addition.associativity |}
  ; Monoid.identity := Nat0.Fast.addition.identity
  |}.

Instance Nat0_Fast_add_cancellative
  : Cancellative Nat0.Fast.add := {|
    Cancellative.cancellativity := Nat0.Fast.addition.cancellativity
  |}.

Instance Nat0_Fast_mul_monoid
  : Monoid Nat0.Fast.mul Nat.Fast.Unity := {|
    Monoid.semigroup := {|
      Semi.Group.associativity := Nat0.Fast.multiplication.associativity |}
  ; Monoid.identity := Nat0.Fast.multiplication.identity |}.

Instance Nat0_Fast_add_commutative
  : Commutative Nat0.Fast.add := {|
      Commutative.commutativity := Nat0.Fast.addition.commutativity
  |}.

Instance Nat0_Fast_add_abelian_monoid
  : Monoid.Abelian Nat0.Fast.add Nat0.Fast.Zero :=
  {| Monoid.Abelian.monoid      := Nat0_Fast_add_monoid
   ; Monoid.Abelian.commutative := Nat0_Fast_add_commutative |}.

Instance Nat0_Fast_mul_commutative
  : Commutative Nat0.Fast.mul := {|
    Commutative.commutativity := Nat0.Fast.multiplication.commutativity
  |}.

Instance Nat0_Fast_min_semigroup
  : Semi.Group Nat0.Fast.min :=
  {| Semi.Group.associativity := Ordered.minimum.associativity |}.

Instance Nat0_Fast_max_monoid
  : Monoid Nat0.Fast.max Nat0.Fast.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Ordered.maximum.associativity |}
   ; Monoid.identity := Nat0.Fast.maximum.identity |}.

Instance Nat0_Fast_min_commutative
  : Commutative Nat0.Fast.min :=
  {| Commutative.commutativity := Ordered.minimum.commutativity |}.

Instance Nat0_Fast_max_commutative
  : Commutative Nat0.Fast.max :=
  {| Commutative.commutativity := Ordered.maximum.commutativity |}.

Instance Nat0_Fast_semiring
  : Semi.Ring Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      Nat.Fast.Unity :=
  {| Semi.Ring.abelian_monoid := Nat0_Fast_add_abelian_monoid
   ; Semi.Ring.monoid         := Nat0_Fast_mul_monoid
   ; Semi.Ring.distributivity := Nat0.Fast.multiplication.distributivity.over.addition
   ; Semi.Ring.annihilation   := Nat0.Fast.multiplication.annihilation |}.

Instance Nat0_Fast_conical_semiring
  : Semi.Ring.Conical Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      Nat.Fast.Unity :=
  {| Semi.Ring.Conical.semiring   := Nat0_Fast_semiring
   ; Semi.Ring.Conical.conicality := Nat0.Fast.addition.conicality |}.

Instance Nat0_Fast_integral_semiring
  : Semi.Ring.Integral Nat0.Fast.add Nat0.Fast.Zero Nat0.Fast.mul
      Nat.Fast.Unity :=
  {| Semi.Ring.Integral.semiring    := Nat0_Fast_semiring
   ; Semi.Ring.Integral.integrality := Nat0.Fast.multiplication.integrality |}.

(* The bitwise operators, as [Bool] declares them. [&&] is a semigroup and no
 * more: [0] annihilates it, and its identity would need every bit set, which
 * no number of this type has. So there is no [Ring] here as [Bool] has.
 *)
Instance Nat0_Fast_and_semigroup
  : Semi.Group Nat0.Fast.and :=
  {| Semi.Group.associativity := Nat0.Fast.conjunction.associativity |}.

Instance Nat0_Fast_or_monoid
  : Monoid Nat0.Fast.or Nat0.Fast.Zero :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Nat0.Fast.disjunction.associativity |}
   ; Monoid.identity       := Nat0.Fast.disjunction.identity |}.

Instance Nat0_Fast_xor_monoid
  : Monoid Nat0.Fast.xor Nat0.Fast.Zero :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Nat0.Fast.sejunction.associativity |}
   ; Monoid.identity       := Nat0.Fast.sejunction.identity |}.

Instance Nat0_Fast_and_commutative
  : Commutative Nat0.Fast.and :=
  {| Commutative.commutativity := Nat0.Fast.conjunction.commutativity |}.

Instance Nat0_Fast_or_commutative
  : Commutative Nat0.Fast.or :=
  {| Commutative.commutativity := Nat0.Fast.disjunction.commutativity |}.

Instance Nat0_Fast_and_idempotent
  : Idempotent Nat0.Fast.and :=
  {| Idempotent.idempotence := Nat0.Fast.conjunction.idempotence |}.

Instance Nat0_Fast_or_idempotent
  : Idempotent Nat0.Fast.or :=
  {| Idempotent.idempotence := Nat0.Fast.disjunction.idempotence |}.

Instance Nat0_Fast_xor_commutative
  : Commutative Nat0.Fast.xor :=
  {| Commutative.commutativity := Nat0.Fast.sejunction.commutativity |}.

Instance Nat0_Fast_xor_group
  : Group Nat0.Fast.xor Nat0.Fast.Zero (fun (n : Nat0.Fast) . n) :=
  {| Group.monoid  := Nat0_Fast_xor_monoid
   ; Group.inverse := Nat0.Fast.sejunction.inverse |}.

Instance Nat0_Fast_xor_abelian_group
  : Group.Abelian Nat0.Fast.xor Nat0.Fast.Zero (fun (n : Nat0.Fast) . n) :=
  {| Group.Abelian.group       := Nat0_Fast_xor_group
   ; Group.Abelian.commutative := Nat0_Fast_xor_commutative |}.
