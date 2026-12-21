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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Decrement.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

Module Nat. (* Nat *)

(* Zero is not a [Nat]; [One] is the smallest.
 * [Types.Number.Nat0] is the type that has it.
 *)
(* Nat.T *)
Inductive T : \Universe :=
  | One       : T
  | Successor : T -> T.

#[export]
Abbreviation Nat := T.

(* The type written as a word. *)
#[global]
Notation "\Nat" := T (only parsing)
  : principia_type_scope.

#[local]
Open Scope principia_nat_scope.

(* Nat.induction *)
Definition induction
  : \forall (P : \Nat -> \Prop),
      P One ->
      (\forall (n : \Nat), P n -> P (Successor n)) ->
      \forall (n : \Nat), P n
  := \fun (P : \Nat -> \Prop)
      (base : P One)
      (step : \forall (n : \Nat), P n -> P (Successor n)) .
      fix go (n : \Nat) : P n :=
        match n with
        | One          => base
        | Successor n' => step n' (go n')
        end.

#[local]
Notation "1" := One (only parsing).

#[local]
Abbreviation S := Successor (only parsing).

(* Nat.add *)
(* [\Nat -> \Nat -> \Nat] *)
Fixpoint add (m : \Nat) (n : \Nat) : \Nat :=
  match m with
  | 1    => S n
  | S m' => S (add m' n)
  end.

#[export]
Instance Nat_add
  : Add \Nat \Nat \Nat :=
  {| Add.add := add |}.

(* Nat.mul *)
(* [\Nat -> \Nat -> \Nat] *)
Fixpoint mul (m : \Nat) (n : \Nat) : \Nat :=
  match m with
  | 1    => n
  | S m' => n \add (mul m' n)
  end.

#[export]
Instance Nat_mul
  : Mul \Nat \Nat \Nat :=
  {| Mul.mul := mul |}.

(* Nat.square *)
(* [\Nat -> \Nat] *)
Definition square := \fun (n : \Nat) . n \mul n.

(* Nat.increment *)
(* [\Nat -> \Nat] *)
Definition increment := \fun (n : \Nat) . S n.

#[export]
Instance Nat_increment
  : Increment \Nat \Nat :=
  {| Increment.increment := increment |}.

Module Proposition. (* Nat.Proposition *)

(* Nat.Proposition.LessThan *)
(* [\Nat -> \Nat -> \Prop] *)
Definition LessThan := \fun (m : \Nat) (n : \Nat) . \forsome (k : \Nat), m \add k = n.

(* Nat.Proposition.LessThanOrEqualTo *)
(* [\Nat -> \Nat -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive Proposition.LessThan.

End Proposition. (* Nat.Proposition *)

#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_nat_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_nat_scope.

#[global]
Notation "m < n" := (Proposition.LessThan m n) (only parsing)
  : principia_nat_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_nat_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_nat_scope.

#[global]
Notation "m <= n" := (Proposition.LessThanOrEqualTo m n) (only parsing)
  : principia_nat_scope.

#[global]
Notation "m > n" := ( n < m ) (only parsing)
  : principia_nat_scope.

#[global]
Notation "m >= n" := (Proposition.LessThanOrEqualTo n m) (only parsing)
  : principia_nat_scope.

(* Nat.power *)
(* [\Nat -> \Nat -> \Nat] *)
Fixpoint power (m : \Nat) (n : \Nat) : \Nat :=
  match n with
  | 1    => m
  | S n' => m \mul power m n'
  end.

#[export]
Instance Nat_pow
  : Pow \Nat \Nat \Nat :=
  {| Pow.pow := power |}.

(* Nat.equal_to *)
(* [\Nat -> \Nat -> \Bool] *)
Fixpoint equal_to (m : \Nat) (n : \Nat) : \Bool :=
  match m, n with
  | 1, 1       => true
  | 1, S _     => false
  | S _, 1     => false
  | S m', S n' => equal_to m' n'
  end.

Module hash. (* Nat.hash *)

(* [n] read into a hasher in unary: a [1] for each [Successor], then a [0]
 * for [One], so that the bits of one number never begin those of another.
 *)
(* Nat.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> \Nat -> S -> S] *)
Fixpoint absorb {S : \Universe} {Code : \Universe} {H : Hasher S Code} (n : \Nat) (s : S) : S :=
  match n with
  | 1    => Hasher.absorb false s
  | S n' => absorb n' (Hasher.absorb true s)
  end.

End hash. (* Nat.hash *)

(* Nat.less_than *)
(* [\Nat -> \Nat -> \Bool] *)
Fixpoint less_than (m : \Nat) (n : \Nat) : \Bool :=
  match m, n with
  | 1, 1       => false
  | 1, S _     => true
  | S _, 1     => false
  | S m', S n' => less_than m' n'
  end.


(* Nat.sub *)
(* [\Nat -> \Nat -> Option \Nat] *)
Fixpoint sub (m : \Nat) (n : \Nat) : Option \Nat :=
  match m with
  | 1 => None
  | S m' =>
      match n with
      | 1    => Some m'
      | S n' => sub m' n'
      end
  end.

#[export]
Instance Nat_sub
  : Sub \Nat \Nat (Option \Nat) :=
  {| Sub.sub := sub |}.

Module sub. (* Nat.sub *)

(* Nat.sub.saturating *)
(* [\Nat -> \Nat -> \Nat] *)
Definition saturating := \fun (m : \Nat) (n : \Nat) .
  match m \sub n with
  | Some k => k
  | None   => 1
  end.

End sub. (* Nat.sub *)

(* One less than [n], [None] when [n] is [1]. *)
(* Nat.decrement *)
(* [\Nat -> Option \Nat] *)
Definition decrement := \fun (n : \Nat) . n \sub 1.

#[export]
Instance Nat_decrement
  : Decrement \Nat (Option \Nat) :=
  {| Decrement.decrement := decrement |}.

Module decrement. (* Nat.decrement *)

(* One less than [n], and [1] when [n] is [1]. *)
(* Nat.decrement.saturating *)
(* [\Nat -> \Nat] *)
Definition saturating := \fun (n : \Nat) . sub.saturating n 1.

End decrement. (* Nat.decrement *)

#[local]
Abbreviation ten := (S (S (S (S (S (S (S (S (S 1))))))))) (only parsing).

#[local]
Abbreviation sixteen := (S (S (S (S (S (S ten)))))) (only parsing).

Module append. (* Nat.append *)

(* [n] followed by the digit [d] in base [base]. [None] stands for zero on
 * both sides: a literal's digits may open with 0, and [Nat] has no zero.
 *)
(* Nat.append.digit *)
(* [\Nat -> Option \Nat -> Option \Nat -> Option \Nat] *)
Definition digit := \fun (base : \Nat) (n : Option \Nat) (d : Option \Nat) .
  match n, d with
  | None,   _      => d
  | Some m, None   => Some (m \mul base)
  | Some m, Some k => Some (m \mul base \add k)
  end.

(* [n] with [bit] written after its lowest bit: [2n], or [2n \add 1] when [bit]
 * is [true].
 *)
(* Nat.append.bit *)
(* [\Bool -> \Nat -> \Nat] *)
Definition bit := \fun (bit : \Bool) (n : \Nat) .
  match bit with
  | true  => S (n \add n)
  | false => n \add n
  end.

End append. (* Nat.append *)

Module digit's. (* Nat.digit's *)

Module value. (* Nat.digit's.value *)

(* The value of the leading digit of [d], [None] for 0 and for no digit. *)
(* Nat.digit's.value.dec *)
(* [Literal.DEC.Unsigned -> Option \Nat] *)
Definition dec := \fun (d : Literal.DEC.Unsigned) .
  match d with
  | Literal.DEC.Unsigned.End     => None
  | Literal.DEC.Unsigned.Zero _  => None
  | Literal.DEC.Unsigned.One _   => Some 1
  | Literal.DEC.Unsigned.Two _   => Some (S 1)
  | Literal.DEC.Unsigned.Three _ => Some (S (S 1))
  | Literal.DEC.Unsigned.Four _  => Some (S (S (S 1)))
  | Literal.DEC.Unsigned.Five _  => Some (S (S (S (S 1))))
  | Literal.DEC.Unsigned.Six _   => Some (S (S (S (S (S 1)))))
  | Literal.DEC.Unsigned.Seven _ => Some (S (S (S (S (S (S 1))))))
  | Literal.DEC.Unsigned.Eight _ => Some (S (S (S (S (S (S (S 1)))))))
  | Literal.DEC.Unsigned.Nine _  => Some (S (S (S (S (S (S (S (S 1))))))))
  end.

(* The value of the leading digit of [h], [None] for 0 and for no digit. *)
(* Nat.digit's.value.hex *)
(* [Literal.HEX.Unsigned -> Option \Nat] *)
Definition hex := \fun (h : Literal.HEX.Unsigned) .
  match h with
  | Literal.HEX.Unsigned.End        => None
  | Literal.HEX.Unsigned.Zero _     => None
  | Literal.HEX.Unsigned.One _      => Some 1
  | Literal.HEX.Unsigned.Two _      => Some (S 1)
  | Literal.HEX.Unsigned.Three _    => Some (S (S 1))
  | Literal.HEX.Unsigned.Four _     => Some (S (S (S 1)))
  | Literal.HEX.Unsigned.Five _     => Some (S (S (S (S 1))))
  | Literal.HEX.Unsigned.Six _      => Some (S (S (S (S (S 1)))))
  | Literal.HEX.Unsigned.Seven _    => Some (S (S (S (S (S (S 1))))))
  | Literal.HEX.Unsigned.Eight _    => Some (S (S (S (S (S (S (S 1)))))))
  | Literal.HEX.Unsigned.Nine _     => Some (S (S (S (S (S (S (S (S 1))))))))
  | Literal.HEX.Unsigned.Ten _      => Some ten
  | Literal.HEX.Unsigned.Eleven _   => Some (S ten)
  | Literal.HEX.Unsigned.Twelve _   => Some (S (S ten))
  | Literal.HEX.Unsigned.Thirteen _ => Some (S (S (S ten)))
  | Literal.HEX.Unsigned.Fourteen _ => Some (S (S (S (S ten))))
  | Literal.HEX.Unsigned.Fifteen _  => Some (S (S (S (S (S ten)))))
  end.

End value. (* Nat.digit's.value *)

End digit's. (* Nat.digit's *)

(* [d] with every digit 0, the same length. *)
(* Nat.zeros *)
(* [Literal.DEC.Unsigned -> Literal.DEC.Unsigned] *)
Fixpoint zeros (d : Literal.DEC.Unsigned) : Literal.DEC.Unsigned :=
  match d with
  | Literal.DEC.Unsigned.End      => Literal.DEC.Unsigned.End
  | Literal.DEC.Unsigned.Zero d'  => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.One d'   => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Two d'   => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Three d' => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Four d'  => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Five d'  => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Six d'   => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Seven d' => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Eight d' => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Nine d'  => Literal.DEC.Unsigned.Zero (zeros d')
  end.

(* A digit written by [keep] before the rest [d'] plus one, [r]; when that
 * rest carried ([r] is [None]), the next digit, written by [next], before
 * its zeros.
 *)
(* Nat.carry *)
(* [(Literal.DEC.Unsigned -> Literal.DEC.Unsigned) ->
 *  (Literal.DEC.Unsigned -> Literal.DEC.Unsigned) ->
 *  Literal.DEC.Unsigned -> Option Literal.DEC.Unsigned -> Literal.DEC.Unsigned]
 *)
Definition carry :=
  \fun (keep : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (next : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (d' : Literal.DEC.Unsigned)
    (r : Option Literal.DEC.Unsigned) .
    match r with
    | Some e => keep e
    | None   => next (zeros d')
    end.

Module increment. (* Nat.increment *)

(* [d] plus one, [None] when the carry passes the leading digit: every digit
 * of [d] was 9.
 *)
(* Nat.increment.dec *)
(* [Literal.DEC.Unsigned -> Option Literal.DEC.Unsigned] *)
Fixpoint dec (d : Literal.DEC.Unsigned) : Option Literal.DEC.Unsigned :=
  match d with
  | Literal.DEC.Unsigned.End      => None
  | Literal.DEC.Unsigned.Zero d'  =>
      Some (carry Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.One d' (dec d'))
  | Literal.DEC.Unsigned.One d'   =>
      Some (carry Literal.DEC.Unsigned.One Literal.DEC.Unsigned.Two d' (dec d'))
  | Literal.DEC.Unsigned.Two d'   =>
      Some (carry Literal.DEC.Unsigned.Two Literal.DEC.Unsigned.Three d' (dec d'))
  | Literal.DEC.Unsigned.Three d' =>
      Some (carry Literal.DEC.Unsigned.Three Literal.DEC.Unsigned.Four d' (dec d'))
  | Literal.DEC.Unsigned.Four d'  =>
      Some (carry Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.Five d' (dec d'))
  | Literal.DEC.Unsigned.Five d'  =>
      Some (carry Literal.DEC.Unsigned.Five Literal.DEC.Unsigned.Six d' (dec d'))
  | Literal.DEC.Unsigned.Six d'   =>
      Some (carry Literal.DEC.Unsigned.Six Literal.DEC.Unsigned.Seven d' (dec d'))
  | Literal.DEC.Unsigned.Seven d' =>
      Some (carry Literal.DEC.Unsigned.Seven Literal.DEC.Unsigned.Eight d' (dec d'))
  | Literal.DEC.Unsigned.Eight d' =>
      Some (carry Literal.DEC.Unsigned.Eight Literal.DEC.Unsigned.Nine d' (dec d'))
  | Literal.DEC.Unsigned.Nine d'  =>
      match dec d' with
      | Some e => Some (Literal.DEC.Unsigned.Nine e)
      | None   => None
      end
  end.

End increment. (* Nat.increment *)

Module represent. (* Nat.represent *)

(* The decimal digits of [n], counted up from 1: [Nat] has no division by
 * ten to take them apart.
 *)
(* Nat.represent.digits *)
(* [\Nat -> Literal.DEC.Unsigned] *)
Fixpoint digits (n : \Nat) : Literal.DEC.Unsigned :=
  match n with
  | 1    => Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End
  | S n' =>
      let d := digits n' in
      match increment.dec d with
      | Some e => e
      | None   => Literal.DEC.Unsigned.One (zeros d)
      end
  end.

(* [n] as a literal, in decimal. *)
(* Nat.represent.numeral *)
(* [\Nat -> Literal.Unsigned] *)
Definition numeral := Literal.Unsigned.DEC \compose represent.digits.

End represent. (* Nat.represent *)

Module interpret. (* Nat.interpret *)

(* [acc] with the decimal digits [d] appended, most significant first. *)
(* Nat.interpret.dec *)
(* [Option \Nat -> Literal.DEC.Unsigned -> Option \Nat] *)
Fixpoint dec (acc : Option \Nat) (d : Literal.DEC.Unsigned) : Option \Nat :=
  match d with
  | Literal.DEC.Unsigned.End      => acc
  | Literal.DEC.Unsigned.Zero d'  => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.One d'   => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Two d'   => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Three d' => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Four d'  => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Five d'  => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Six d'   => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Seven d' => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Eight d' => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Nine d'  => dec (append.digit ten acc (digit's.value.dec d)) d'
  end.

(* [n] with the hexadecimal digits [h] appended, most significant first. *)
(* Nat.interpret.hex *)
(* [Option \Nat -> Literal.HEX.Unsigned -> Option \Nat] *)
Fixpoint hex (n : Option \Nat) (h : Literal.HEX.Unsigned) : Option \Nat :=
  match h with
  | Literal.HEX.Unsigned.End         => n
  | Literal.HEX.Unsigned.Zero h'     =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.One h'      =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Two h'      =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Three h'    =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Four h'     =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Five h'     =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Six h'      =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Seven h'    =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Eight h'    =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Nine h'     =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Ten h'      =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Eleven h'   =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Twelve h'   =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Thirteen h' =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Fourteen h' =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Fifteen h'  =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  end.

(* The number a literal spells, in decimal or hexadecimal; [None] for 0,
 * which is no [Nat].
 *)
(* Nat.interpret.numeral *)
(* [Literal.Unsigned -> Option \Nat] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => interpret.dec None d
  | Literal.Unsigned.HEX h => interpret.hex None h
  end.

End interpret. (* Nat.interpret *)

Module Law1. (* Nat.Law *)

Module successor. (* Nat.Law.successor *)

(* Nat.Law.successor.injectivity *)
Lemma injectivity
  : \forall {m : \Nat} {n : \Nat}, S m = S n -> m = n.
Proof.
  intros m n e.
  exue e |- facto.
  ipso facto.
Qed.

Module order. (* Nat.Law.successor.order *)

(* "Strict" names the order preserved, not a direction: a strictly monotone
 * function carries [<] to [<] (equality excluded), a monotone one [<=] to
 * [<=]. The reversed [>] is [<] read from the other side and needs no law
 * of its own.
 *)
(* Nat.Law.successor.order.monotonicity *)
Theorem monotonicity
  : \forall {m : \Nat} {n : \Nat},
      m < n -> S m < S n.
Proof.
  intros m n h.
  unfold ( _ < _ ) in h.
  match h : Exists with | introduction k e end.
  unfold ( _ < _ ) in |- *.
  exists k.
  leibniz (symm e) in |- *.
  quod idem est.
Qed.

Module monotonicity. (* Nat.Law.successor.order.monotonicity *)

(* Nat.Law.successor.order.monotonicity.inversion *)
Lemma inversion
  : \forall {m : \Nat} {n : \Nat}, S m < S n -> m < n.
Proof.
  intros m n h.
  unfold ( _ < _ ) in h.
  match h : Exists with | introduction k e end.
  let proof e'
    : m \add k = n
    := successor.injectivity e.
  unfold ( _ < _ ) in |- *.
  exists k.
  ipso e'.
Qed.

End monotonicity. (* Nat.Law.successor.order.monotonicity *)

End order. (* Nat.Law.successor.order *)

End successor. (* Nat.Law.successor *)

Module decrementation. (* Nat.Law.decrementation *)

(* Nat.Law.decrementation.retraction *)
Theorem retraction : \forall (n : \Nat), \decrement (\increment n) = Some n.
Proof.
  intro n.
  quod idem est.
Qed.

(* Nat.Law.decrementation.truncation *)
Theorem truncation : \decrement 1 = None.
Proof.
  quod idem est.
Qed.

Module saturating. (* Nat.Law.decrementation.saturating *)

(* Nat.Law.decrementation.saturating.retraction *)
Theorem retraction : \forall (n : \Nat), decrement.saturating (\increment n) = n.
Proof.
  intro n.
  quod idem est.
Qed.

(* Nat.Law.decrementation.saturating.truncation *)
Theorem truncation : decrement.saturating 1 = 1.
Proof.
  quod idem est.
Qed.

End saturating. (* Nat.Law.decrementation.saturating *)

End decrementation. (* Nat.Law.decrementation *)

Module addition. (* Nat.Law.addition *)

(* Nat.Law.addition.associativity *)
Theorem associativity
  : \forall (l : \Nat) (m : \Nat) (n : \Nat), (l \add m) \add n = l \add (m \add n).
Proof.
  intros l m n.
  match l with | One | Successor (l' by IH) end by Nat.induction; try? [quod idem est].
  ipso (congru Successor, IH).
Qed.

(* Nat.Law.addition.commutativity *)
Theorem commutativity : \forall (m : \Nat) (n : \Nat), m \add n = n \add m.
Proof.
  intros m n.
  match m with | One | Successor (m' by IH) end by Nat.induction.
  -
    unfold (_ \add _) in |- *.
    simpl.
    match n with | One | Successor (n' by IH2) end by Nat.induction; try? [quod idem est].
    simpl.
    leibniz (symm IH2) in |- *.
    quod idem est.
  -
    let proof e
      : S m' \add n = S (n \add m')
      := congru Successor, IH.
    leibniz e in |- *.
    rm e IH.
    match n with | One | Successor (n' by IH2) end by Nat.induction; try? [quod idem est].
    ipso (congru Successor, IH2).
Qed.

Module identity. (* Nat.Law.addition.identity *)

(* Nat.Law.addition.identity.absence *)
Theorem absence : \forall (k : \Nat) (n : \Nat), \neg (k \add n = n).
Proof.
  intros k n.
  match n with | One | Successor (n' by IH) end by Nat.induction.
  -
    intro e.
    leibniz (addition.commutativity k 1) in e.
    ex e quodlibet.
  -
    intro e.
    leibniz (addition.commutativity k (S n')) in e.
    let proof e'
      : n' \add k = n'
      := successor.injectivity e.
    leibniz (addition.commutativity n' k) in e'.
    unfold (\neg _) in IH.
    ipso (modus ponens IH, e').
Qed.

End identity. (* Nat.Law.addition.identity *)

Module left. (* Nat.Law.addition.left *)

(* Nat.Law.addition.left.cancellation *)
Theorem cancellation
  : \forall {m : \Nat} {n : \Nat} {k : \Nat}, m \add n = m \add k -> n = k.
Proof.
  intros m n k.
  match m with | One | Successor (m' by IH) end by Nat.induction.
  - intro e.
    ipso (successor.injectivity e).
  - intro e.
    let proof e'
      : m' \add n = m' \add k
      := successor.injectivity e.
    ipso (modus ponens IH, e').
Qed.

(* Nat.Law.addition.left.commutativity *)
Lemma commutativity
  : \forall (l : \Nat) (m : \Nat) (n : \Nat), l \add (m \add n) = m \add (l \add n).
Proof.
  intros l m n.
  euclid l \add (m \add n)
    = (m \add n) \add l per addition.commutativity l (m \add n)
    = m \add (n \add l) per addition.associativity m n l
    = m \add (l \add n) per addition.commutativity n l.
Qed.

End left. (* Nat.Law.addition.left *)

Module right. (* Nat.Law.addition.right *)

(* Nat.Law.addition.right.cancellation *)
Theorem cancellation
  : \forall {m : \Nat} {n : \Nat} {k : \Nat}, m \add n = k \add n -> m = k.
Proof.
  intros m n k e.
  leibniz (addition.commutativity k n) in e.
  leibniz (addition.commutativity m n) in e.
  ipso (addition.left.cancellation e).
Qed.

(* Nat.Law.addition.right.commutativity *)
Lemma commutativity
  : \forall (l : \Nat) (m : \Nat) (n : \Nat), (l \add m) \add n = (l \add n) \add m.
Proof.
  intros l m n.
  euclid (l \add m) \add n
    = l \add (m \add n) per addition.associativity l m n
    = l \add (n \add m) per addition.commutativity m n
    = (l \add n) \add m per addition.associativity l n m.
Qed.

(* A successor on the right comes out, as one on the left does by the
 * definition of [add].
 *)
(* Nat.Law.addition.right.successor *)
Theorem successor
  : \forall (m : \Nat) (n : \Nat), m \add S n = S (m \add n).
Proof.
  intros m n.
  leibniz (addition.commutativity m (S n)) in |- *.
  ipso (congru Successor, (addition.commutativity n m)).
Qed.

End right. (* Nat.Law.addition.right *)

(* Nat.Law.addition.successor *)
Theorem successor
  : \forall (m : \Nat) (n : \Nat), S m \add S n = S (S (m \add n)).
Proof.
  intros m n.
  ipso (congru Successor, (addition.right.successor m n)).
Qed.

(* Nat.Law.addition.interchange *)
Theorem interchange
  : \forall (a : \Nat) (b : \Nat) (c : \Nat) (d : \Nat),
      (a \add b) \add (c \add d) = (a \add c) \add (b \add d).
Proof.
  intros a b c d.
  euclid (a \add b) \add (c \add d)
    = a \add (b \add (c \add d)) per addition.associativity a b (c \add d)
    = a \add (c \add (b \add d)) per addition.left.commutativity b c d
    = (a \add c) \add (b \add d) per addition.associativity a c (b \add d).
Qed.

(* Nat.Law.addition.cancellativity *)
Theorem cancellativity
  : \forall (m : \Nat) (n : \Nat) (k : \Nat),
    (m \add n = m \add k -> n = k) \Conjunction (m \add n = k \add n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m n k).
Qed.

Module order. (* Nat.Law.addition.order *)

(* Nat.Law.addition.order.extensivity *)
Theorem extensivity : \forall (m : \Nat) (k : \Nat), m < m \add k.
Proof.
  intros m k.
  unfold ( _ < _ ) in |- *.
  exists k.
  quod idem est.
Qed.

(* Nat.Law.addition.order.monotonicity *)
Theorem monotonicity
  : \forall (k : \Nat) (m : \Nat) (n : \Nat), m < n -> k \add m < k \add n.
Proof.
  intros k m n h.
  unfold ( _ < _ ) in h.
  match h : Exists with | introduction d e end.
  unfold ( _ < _ ) in |- *.
  exists d.
  leibniz (addition.associativity k m d) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

End order. (* Nat.Law.addition.order *)

End addition. (* Nat.Law.addition *)

Module order. (* Nat.Law.order *)

Module strict. (* Nat.Law.order.strict *)

(* Nat.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (n : \Nat), \neg (n < n).
Proof.
  unfold (\neg _) in |- *.

  intros n h.
  unfold ( _ < _ ) in h.

  match h : Exists with | introduction k e end.
  leibniz (addition.commutativity n k) in e.

  let proof i := addition.identity.absence k n.
  unfold (\neg _) in i.

  modus ponens i, e |- falso.

  ex falso quodlibet.
Qed.

(* Nat.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {l : \Nat} {m : \Nat} {n : \Nat},
      l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.

  unfold ( _ < _ ) in h1, h2.

  match h1 : Exists with | introduction k1 e1 end.

  match h2 : Exists with | introduction k2 e2 end.

  unfold ( _ < _ ) in |- *.

  exists (k1 \add k2).

  let proof a := symm (addition.associativity l k1 k2).
  leibniz
    -> a,
    -> e1
    in |- *.

  ipso e2.
Qed.

(* Trichotomy, "cut in three": for any [m] and [n], exactly one of
 * [m < n], [m = n], [n < m] holds. This theorem is the "at
 * least one" half; "at most one" is [order.strict.irreflexivity] with
 * [Order.Partial.Strict.Law.asymmetry].
 *)
(* Nat.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (m : \Nat) (n : \Nat), (m < n) \Disjunction (m = n) \Disjunction (n < m).
Proof.
  intro m.
  match m with | One | Successor (m' by IH) end by Nat.induction;
  intro n; match n with | One | Successor n' end.
  -
    let proof id
      : 1 = 1
      := refl 1.
    ipso (_ \disj (id \disj _)).
  -
    lemma facto : 1 < Successor n'.
    {
      unfold ( _ < _ ) in |- *.
      exists n'.
      quod idem est.
    }
    disj facto, _.
  -
    lemma facto : 1 < Successor m'.
    {
      unfold ( _ < _ ) in |- *.
      exists m'.
      quod idem est.
    }
    ipso (_ \disj (_ \disj facto)).
  -
    let proof t := IH n'.
    match t : Disjunction with | introduction_left lt | introduction_right rest end.
    +
      ipso ((successor.order.monotonicity lt) \disj _).
    +
      match rest : Disjunction with | introduction_left eq | introduction_right gt end.
      *
        lemma facto : Successor m' = Successor n'.
        {
          leibniz eq in |- *.
          quod idem est.
        }
        ipso (_ \disj (facto \disj _)).
      *
        ipso (_ \disj (_ \disj (successor.order.monotonicity gt))).
Qed.

(* Nat.Law.order.strict.reflection *)
Theorem reflection
  : \forall (m : \Nat) (n : \Nat), less_than m n = true \Biconditional m < n.
Proof.
  intro m.
  match m with | One | Successor (m' by IH) end by Nat.induction;
  intro n; match n with | One | Successor n' end; unfold less_than in |- *.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      ex (order.strict.irreflexivity 1 h) quodlibet.
  - divide et impera.
    + intro e.
      unfold ( _ < _ ) in |- *.
      exists n'.
      quod idem est.
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      unfold ( _ < _ ) in h.
      match h : Exists with | introduction k e end.
      ex e quodlibet.
  - divide et impera.
    + intro e.
      let proof less := modus aequans (IH n'), e.
      ipso (successor.order.monotonicity less).
    + intro h.
      ipso (modus aequans (IH n'), (successor.order.monotonicity.inversion h)).
Qed.

End strict. (* Nat.Law.order.strict *)

(* Nat.Law.order.discreteness *)
Theorem discreteness
  : \forall (m : \Nat) (n : \Nat), m < S n \Biconditional m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    unfold ( _ < _ ) in h.
    match h : Exists with | introduction k e end.
    unfold ( _ <= _ ) in |- *.
    match k with | One | Successor k' end.
    + leibniz (addition.commutativity m 1) in e.
      ipso ((successor.injectivity e) \disj _).
    + leibniz (addition.right.successor m k') in e.
      lemma below : m < n.
      {
        unfold ( _ < _ ) in |- *.
        exists k'.
        ipso (successor.injectivity e).
      }
      disj _, below.
  - intro h.
    unfold ( _ <= _ ) in h.
    unfold ( _ < _ ) in |- *.
    match h : Disjunction with | introduction_left e | introduction_right lt end.
    + exists 1.
      leibniz e in |- *.
      leibniz (addition.commutativity n 1) in |- *.
      quod idem est.
    + unfold ( _ < _ ) in lt.
      match lt : Exists with | introduction k e end.
      exists (S k).
      leibniz (addition.right.successor m k) in |- *.
      leibniz e in |- *.
      quod idem est.
Qed.

End order. (* Nat.Law.order *)

Module multiplication. (* Nat.Law.multiplication *)

(* Nat.Law.multiplication.commutativity *)
Theorem commutativity : \forall (m : \Nat) (n : \Nat), m \mul n = n \mul m.
Proof.
  intros m n.
  match m with | One | Successor (m' by IH) end
      by Nat.induction.
  -
    match n with | One | Successor (n' by IH2) end
        by Nat.induction.
    +
      quod idem est.
    +
      ipso (congru Successor, IH2).
  -
    lemma facto : n \add (n \mul m') = n \mul S m'.
    {
      rm IH.
      match n with | One | Successor (n' by IH2) end
          by Nat.induction.
      +
        quod idem est.
      +
        euclid S n' \add (S n' \mul m')
          = S (n' \add (m' \add (n' \mul m'))) per definitionem
          = S (m' \add (n' \add (n' \mul m'))) per addition.left.commutativity n' m' (n' \mul m')
          = S (m' \add (n' \mul S m'))         per IH2
          = S n' \mul S m'                     per definitionem.
    }
    euclid S m' \mul n
      = n \add (m' \mul n) per definitionem
      = n \add (n \mul m') per IH
      = n \mul S m'        per facto.
Qed.

Module left. (* Nat.Law.multiplication.left *)

(* Nat.Law.multiplication.left.identity *)
Theorem identity : \forall (n : \Nat), 1 \mul n = n.
Proof.
  intro n.
  quod idem est.
Qed.

Module distributivity. (* Nat.Law.multiplication.left.distributivity *)

Module over. (* Nat.Law.multiplication.left.distributivity.over *)

(* Nat.Law.multiplication.left.distributivity.over.addition *)
Theorem addition
  : \forall (l : \Nat) (m : \Nat) (n : \Nat),
      l \mul (m \add n) = (l \mul m) \add (l \mul n).
Proof.
  intros l m n.
  match l with | One | Successor (l' by IH) end by Nat.induction; try? [quod idem est].
  euclid S l' \mul (m \add n)
    = (m \add n) \add (l' \mul (m \add n))           per definitionem
    = (m \add n) \add ((l' \mul m) \add (l' \mul n)) per IH
    = m \add (n \add ((l' \mul m) \add (l' \mul n)))
      per addition.associativity m n ((l' \mul m) \add (l' \mul n))
    = m \add ((l' \mul m) \add (n \add (l' \mul n)))
      per addition.left.commutativity n (l' \mul m) (l' \mul n)
    = (m \add (l' \mul m)) \add (n \add (l' \mul n))
      per addition.associativity m (l' \mul m) (n \add (l' \mul n))
    = (S l' \mul m) \add (S l' \mul n)               per definitionem.
Qed.

End over. (* Nat.Law.multiplication.left.distributivity.over *)

End distributivity. (* Nat.Law.multiplication.left.distributivity *)

(* Nat.Law.multiplication.left.commutativity *)
Lemma commutativity
  : \forall (l : \Nat) (m : \Nat) (n : \Nat), l \mul (m \mul n) = m \mul (l \mul n).
Proof.
  intros l m n.
  match l with | One | Successor (l' by IH) end by Nat.induction; try? [quod idem est].
  euclid S l' \mul (m \mul n)
    = (m \mul n) \add (l' \mul (m \mul n)) per definitionem
    = (m \mul n) \add (m \mul (l' \mul n)) per IH
    = m \mul (n \add (l' \mul n))          per multiplication.left.distributivity.over.addition
      m n (l' \mul n)
    = m \mul (S l' \mul n)                 per definitionem.
Qed.

Module order. (* Nat.Law.multiplication.left.order *)

(* Nat.Law.multiplication.left.order.monotonicity *)
Theorem monotonicity
  : \forall (k : \Nat) (m : \Nat) (n : \Nat),
      m < n -> k \mul m < k \mul n.
Proof.
  intros k m n h.
  unfold ( _ < _ ) in h.
  match h : Exists with | introduction d e end.
  unfold ( _ < _ ) in |- *.
  exists (k \mul d).
  let proof dist := symm
                (multiplication.left.distributivity.over.addition k m d).
  leibniz dist in |- *.
  leibniz e    in |- *.
  quod idem est.
Qed.

End order. (* Nat.Law.multiplication.left.order *)

(* Nat.Law.multiplication.left.cancellation *)
Theorem cancellation
  : \forall {m : \Nat} {n : \Nat} {k : \Nat}, m \mul n = m \mul k -> n = k.
Proof.
  intros m n k e.
  let proof t := order.strict.trichotomy n k.
  match t : Disjunction with | introduction_left lt | introduction_right rest end.
  - let proof lt'
      := multiplication.left.order.monotonicity m n k lt.
    let proof i
      := order.strict.irreflexivity (m \mul k).
    unfold (\neg _) in i.
    leibniz e in lt'.
    modus ponens i, lt' |- falso.
    ex falso quodlibet.
  - match rest : Disjunction with | introduction_left eq | introduction_right gt end.
    + ipso eq.
    + let proof gt' := multiplication.left.order.monotonicity m k n gt.
      leibniz e in gt'.
      let proof i := order.strict.irreflexivity (m \mul k).
      unfold (\neg _) in i.
      modus ponens i, gt' |- falso.
      ex falso quodlibet.
Qed.

End left. (* Nat.Law.multiplication.left *)

Module right. (* Nat.Law.multiplication.right *)

(* Nat.Law.multiplication.right.identity *)
Theorem identity : \forall (n : \Nat), n \mul 1 = n.
Proof.
  intro n.
  leibniz (multiplication.commutativity n 1) in |- *.
  ipso (multiplication.left.identity n).
Qed.

Module distributivity. (* Nat.Law.multiplication.right.distributivity *)

Module over. (* Nat.Law.multiplication.right.distributivity.over *)

(* Nat.Law.multiplication.right.distributivity.over.addition *)
Theorem addition
  : \forall (l : \Nat) (m : \Nat) (n : \Nat),
      (m \add n) \mul l = (m \mul l) \add (n \mul l).
Proof.
  intros l m n.
  euclid (m \add n) \mul l
    = l \mul (m \add n)          per multiplication.commutativity (m \add n) l
    = (l \mul m) \add (l \mul n) per multiplication.left.distributivity.over.addition l m n
    = (m \mul l) \add (l \mul n) per multiplication.commutativity l m
    = (m \mul l) \add (n \mul l) per multiplication.commutativity l n.
Qed.

End over. (* Nat.Law.multiplication.right.distributivity.over *)

End distributivity. (* Nat.Law.multiplication.right.distributivity *)

(* Nat.Law.multiplication.right.cancellation *)
Theorem cancellation
  : \forall {m : \Nat} {n : \Nat} {k : \Nat}, m \mul n = k \mul n -> m = k.
Proof.
  intros m n k e.
  leibniz (multiplication.commutativity m n) in e.
  leibniz (multiplication.commutativity k n) in e.
  ipso (multiplication.left.cancellation e).
Qed.

(* Nat.Law.multiplication.right.commutativity *)
Lemma commutativity
  : \forall (l : \Nat) (m : \Nat) (n : \Nat), (l \mul m) \mul n = (l \mul n) \mul m.
Proof.
  intros l m n.
  euclid (l \mul m) \mul n
    = n \mul (l \mul m) per multiplication.commutativity (l \mul m) n
    = l \mul (n \mul m) per multiplication.left.commutativity n l m
    = l \mul (m \mul n) per multiplication.commutativity n m
    = m \mul (l \mul n) per multiplication.left.commutativity m l n
    = (l \mul n) \mul m per multiplication.commutativity (l \mul n) m.
Qed.

End right. (* Nat.Law.multiplication.right *)

(* Nat.Law.multiplication.associativity *)
Theorem associativity
  : \forall (l : \Nat) (m : \Nat) (n : \Nat),
    (l \mul m) \mul n = l \mul (m \mul n).
Proof.
  intros l m n.
  match l with | One | Successor (l' by IH) end by Nat.induction; try? [quod idem est].
  euclid (S l' \mul m) \mul n
    = (m \add (l' \mul m)) \mul n          per definitionem
    = (m \mul n) \add ((l' \mul m) \mul n)
      per multiplication.right.distributivity.over.addition n m (l' \mul m)
    = (m \mul n) \add (l' \mul (m \mul n)) per IH
    = S l' \mul (m \mul n)                 per definitionem.
Qed.

(* Nat.Law.multiplication.identity *)
Theorem identity
  : \forall (n : \Nat), (1 \mul n = n) \Conjunction (n \mul 1 = n).
Proof.
  intro n.
  divide et impera.
  - ipso (multiplication.left.identity n).
  - ipso (multiplication.right.identity n).
Qed.

Module identity. (* Nat.Law.multiplication.identity *)

(* Nat.Law.multiplication.identity.factorization *)
Theorem factorization
  : \forall {k : \Nat} {j : \Nat}, k \mul j = 1 -> k = 1 \Conjunction j = 1.
Proof.
  intros k j e.
  match k with | One | Successor k' end.
  - divide et impera; try? [quod idem est].
    ipso e.
  - match j with
    | One
    | Successor j' end; ex e quodlibet.
Qed.

End identity. (* Nat.Law.multiplication.identity *)

Module distributivity. (* Nat.Law.multiplication.distributivity *)

Module over. (* Nat.Law.multiplication.distributivity.over *)

(* Nat.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (a : \Nat) (b : \Nat) (c : \Nat) (d : \Nat),
      (a \add b) \mul (c \add d) = ((a \mul c) \add (a \mul d)) \add ((b \mul c) \add (b \mul d)).
Proof.
  intros a b c d.
  euclid (a \add b) \mul (c \add d)
    = (a \mul (c \add d)) \add (b \mul (c \add d))
      per multiplication.right.distributivity.over.addition (c \add d) a b
    = ((a \mul c) \add (a \mul d)) \add (b \mul (c \add d))
      per multiplication.left.distributivity.over.addition a c d
    = ((a \mul c) \add (a \mul d)) \add ((b \mul c) \add (b \mul d))
      per multiplication.left.distributivity.over.addition b c d.
Qed.

End over. (* Nat.Law.multiplication.distributivity.over *)

End distributivity. (* Nat.Law.multiplication.distributivity *)

(* Nat.Law.multiplication.cancellativity *)
Theorem cancellativity
  : \forall (m : \Nat) (n : \Nat) (k : \Nat),
      (m \mul n = m \mul k -> n = k)
    \Conjunction (m \mul n = k \mul n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@multiplication.left.cancellation  m n k).
  - ipso (@multiplication.right.cancellation m n k).
Qed.

End multiplication. (* Nat.Law.multiplication *)

Module exponentiation. (* Nat.Law.exponentiation *)

Module order. (* Nat.Law.exponentiation.order *)

(* Nat.Law.exponentiation.order.extensivity *)
Theorem extensivity : \forall (m : \Nat) (n : \Nat), m <= m \pow n.
Proof.
  intros m n.
  lemma wider : \forall (x : \Nat) (y : \Nat), x <= x \mul y.
  {
    intros x y.
    let proof unit := multiplication.right.identity x.
    match y with | One | Successor y' end.
    - leibniz unit in |- *.
      ipso (Closure.Reflexive.Law.reflexivity x).
    - lemma above : Nat.One < Nat.Successor y'.
      {
        unfold Proposition.LessThan in |- *.
        exists y'.
        quod idem est.
      }
      let proof g := multiplication.left.order.monotonicity x _ _ above.
      leibniz unit in g.
      ipso (Closure.Reflexive.Law.inclusion _ _ g).
  }
  match n with | One | Successor n' end.
  - ipso (Closure.Reflexive.Law.reflexivity m).
  - ipso (wider m (m \pow n')).
Qed.

End order. (* Nat.Law.exponentiation.order *)

End exponentiation. (* Nat.Law.exponentiation *)

Module equality. (* Nat.Law.equality *)

(* Nat.Law.equality.reflection *)
Theorem reflection
  : \forall (m : \Nat) (n : \Nat), equal_to m n = true \Biconditional m = n.
Proof.
  intro m.
  match m with | One | Successor (m' by IH) end by Nat.induction;
  intro n; match n with | One | Successor n' end; unfold equal_to in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; quod est absurdum.
  - divide et impera; quod est absurdum.
  - divide et impera.
    + intro e.
      leibniz (modus aequans (IH n'), e) in |- *.
      quod idem est.
    + intro e.
      ipso (modus aequans (IH n'), (successor.injectivity e)).
Qed.

(* Nat.Law.equality.decidability *)
Theorem decidability
  : \forall (m : \Nat) (n : \Nat), m = n \Disjunction (\neg (m = n)).
Proof.
  intros m n.
  match (equal_to m n) with | true | false end |- e.
  - ipso ((modus aequans (equality.reflection m n), e) \disj _).
  - lemma facto : \neg (m = n).
    {
      intro h.
      let proof b := modus aequans (equality.reflection m n), h.
      leibniz e in b.
      ex b quodlibet.
    }
    disj _, facto.
Qed.

(* Nat.Law.equality.uniqueness *)
Theorem uniqueness
  : \forall (m : \Nat) (n : \Nat) (p : m = n) (q : m = n), p = q.
Proof.
  intros m n p q.
  ipso (Identity.Law.Hedberg.uniqueness equality.decidability m n p q).
Qed.

End equality. (* Nat.Law.equality *)

Module subtraction. (* Nat.Law.subtraction *)

(* Nat.Law.subtraction.truncation *)
Theorem truncation
  : \forall {m : \Nat} {n : \Nat}, m <= n -> m \sub n = None.
Proof.
  intros m n h.
  unfold ( _ <= _ ) in h.
  match h : Disjunction with | introduction_left e | introduction_right lt end.
  -
    leibniz e in |- *.
    rm e.
    match n with | One | Successor (n' by IH) end
        by Nat.induction.
    + quod idem est.
    + ipso IH.
  -
    unfold ( _ < _ ) in lt.
    match lt : Exists with | introduction k e end.
    let proof e' := symm e.
    leibniz e' in |- *.
    rm e e'.
    match m with | One | Successor (m' by IH) end
        by Nat.induction.
    + quod idem est.
    + ipso IH.
Qed.

Module inversion. (* Nat.Law.subtraction.inversion *)

(* Nat.Law.subtraction.inversion.addition *)
Theorem addition
  : \forall (m : \Nat) (n : \Nat), (m \add n) \sub n = Some m.
Proof.
  intros m n.
  match n with | One | Successor (n' by IH) end by Nat.induction.
  - leibniz (addition.commutativity m 1) in |- *.
    quod idem est.
  - leibniz (addition.commutativity m (S n')) in |- *.
    leibniz (addition.commutativity m n') in IH.
    ipso IH.
Qed.

End inversion. (* Nat.Law.subtraction.inversion *)

(* Nat.Law.subtraction.cancellation *)
Theorem cancellation
  : \forall (k : \Nat) (m : \Nat) (n : \Nat), (k \add m) \sub (k \add n) = m \sub n.
Proof.
  intros k m n.
  match k with | One | Successor (k' by IH) end by Nat.induction;
    try? [quod idem est].
  ipso IH.
Qed.

Module forward. (* Nat.Law.subtraction.forward *)

(* Nat.Law.subtraction.forward.specification *)
Lemma specification
  : \forall {m : \Nat} {n : \Nat} {k : \Nat}, m \sub n = Some k -> n \add k = m.
Proof.
  intros m.
  match m with | One | Successor (m' by IH) end by Nat.induction.
  -
    quod est absurdum.
  -
    intros n k.
    match n with
    | One
    | Successor n' end.
    +
      intro e.
      let proof e' := Option.Law.some.injectivity e.
      leibniz e' in |- *.
      quod idem est.
    +
      intro e.
      ipso (congru Successor, (IH n' k e)).
Qed.

End forward. (* Nat.Law.subtraction.forward *)

Module backward. (* Nat.Law.subtraction.backward *)

(* Nat.Law.subtraction.backward.specification *)
Lemma specification
  : \forall {m : \Nat} {n : \Nat} {k : \Nat}, n \add k = m -> m \sub n = Some k.
Proof.
  intros m n k e.
  symm in e.
  leibniz e in |- *.
  leibniz (addition.commutativity n k) in |- *.
  ipso (subtraction.inversion.addition k n).
Qed.

End backward. (* Nat.Law.subtraction.backward *)

(* Nat.Law.subtraction.specification *)
Theorem specification
  : \forall (m : \Nat) (n : \Nat) (k : \Nat), m \sub n = Some k \Biconditional n \add k = m.
Proof.
  intros m n k.
  divide et impera.
  - ipso (@subtraction.forward.specification  m n k).
  - ipso (@subtraction.backward.specification m n k).
Qed.

Module saturating. (* Nat.Law.subtraction.saturating *)

(* Nat.Law.subtraction.saturating.truncation *)
Theorem truncation
  : \forall {m : \Nat} {n : \Nat}, m <= n -> sub.saturating m n = 1.
Proof.
  intros m n h.
  unfold sub.saturating in |- *.
  leibniz (subtraction.truncation h) in |- *.
  quod idem est.
Qed.

Module inversion. (* Nat.Law.subtraction.saturating.inversion *)

(* Nat.Law.subtraction.saturating.inversion.addition *)
Theorem addition
  : \forall (m : \Nat) (n : \Nat), sub.saturating (m \add n) n = m.
Proof.
  intros m n.
  unfold sub.saturating in |- *.
  leibniz (subtraction.inversion.addition m n) in |- *.
  quod idem est.
Qed.

End inversion. (* Nat.Law.subtraction.saturating.inversion *)

(* Nat.Law.subtraction.saturating.specification *)
Theorem specification
  : \forall {m : \Nat} {n : \Nat}, n < m -> n \add sub.saturating m n = m.
Proof.
  intros m n h.
  unfold ( _ < _ ) in h.
  match h : Exists with | introduction k e end.
  unfold sub.saturating in |- *.
  leibniz (subtraction.backward.specification e) in |- *.
  simpl.
  ipso e.
Qed.

End saturating. (* Nat.Law.subtraction.saturating *)

End subtraction. (* Nat.Law.subtraction *)

End Law1. (* Nat.Law *)
Import Law1.

#[export]
Instance Nat_comparable
  : Comparable \Nat :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := equality.reflection |}.

#[export]
Instance Nat_hash
  : Hash \Nat :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Nat_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := order.strict.reflection
   ; Ordered.irreflexivity := order.strict.irreflexivity
   ; Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.trichotomy    := order.strict.trichotomy |}.

Module Law2. (* Nat.Law *)

Module maximum. (* Nat.Law.maximum *)

(* Nat.Law.maximum.identity *)
Theorem identity
  : \forall (n : \Nat), (\max 1 n = n) \Conjunction (\max n 1 = n).
Proof.
  intros n.
  match n with | One | Successor n' end; divide et impera; quod idem est.
Qed.

End maximum. (* Nat.Law.maximum *)

End Law2. (* Nat.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Nat.Law *)

Module order. (* Nat.order *)

Module strict. (* Nat.order.strict *)

(* Descending from [n] cannot go on for ever, since [One] has nothing below
 * it and each step down lands on a smaller [Nat]. Every
 * [Accessible.introduction] is built outright, never carried along an
 * equation that a lemma proves, and the proof ends in [Defined]: a descent on
 * [<] then reduces in Rocq, the facts about [<] it passes on being only ever
 * handed along, never taken apart.
 *)
(* Nat.order.strict.wellfoundedness *)
Theorem wellfoundedness : \forall (n : \Nat), Accessible (<) n.
Proof.
  lemma empty : \forall (y : \Nat), y < 1 -> \Falsum.
  {
    intros y h.
    match h : Exists with | introduction k e end.
    match y with | One | Successor y' end; ex e quodlibet.
  }
  lemma narrowing : \forall (z : \Nat) (y : \Nat) (n : \Nat), z < y -> y < Successor n -> z < n.
  {
    intros z y n s h.
    match h : Exists with | introduction k e end.
    leibniz (Nat.Law.addition.commutativity y k) in e.
    match k with | One | Successor k' end.
    - let proof e' : y = n := Nat.Law.successor.injectivity e.
      leibniz e' in s.
      ipso s.
    - let proof e' : k' \add y = n := Nat.Law.successor.injectivity e.
      lemma smaller : y < n.
      {
        unfold ( _ < _ ) in |- *.
        exists k'.
        leibniz (Nat.Law.addition.commutativity y k') in |- *.
        ipso e'.
      }
      ipso (Nat.Law.order.strict.transitivity s smaller).
  }
  lemma below : \forall (n : \Nat) (y : \Nat), y < n -> Accessible (<) y.
  {
    intro n.
    match n with | One | Successor (n' by IH) end by Nat.induction.
    - intros y h.
      ipso (match empty y h return Accessible (<) y with end).
    - intros y h.
      let proof facto
        := Accessible.introduction
            (\fun (z : \Nat) (s : z < y) . IH z (narrowing z y n' s h)).
      ipso facto.
  }
  intros n.
  ipso (Accessible.introduction (\fun (z : \Nat) (s : z < n) . below n z s)).
Defined.

End strict. (* Nat.order.strict *)

End order. (* Nat.order *)

End Nat. (* Nat *)

#[export]
Abbreviation Nat := Nat.T.

Export (notations) Nat.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [3%n] or [0x1F%n], and a closed one prints in decimal; [0%n] is
 * refused. A literal is built in full, one constructor per unit, so one of
 * 5000 or more draws a warning.
 *)
#[global]
Number Notation Nat Nat.interpret.numeral Nat.represent.numeral (warning after 5000)
  : principia_nat_scope.

#[global]
Bind Scope principia_nat_scope with Nat.

#[export]
Instance Nat_less_than_well_founded
  : WF (<)%n :=
  {| WF.accessibility := Nat.order.strict.wellfoundedness |}.

#[export]
Existing Instance Nat.Nat_add.
#[export]
Existing Instance Nat.Nat_mul.
#[export]
Existing Instance Nat.Nat_pow.
#[export]
Existing Instance Nat.Nat_sub.
#[export]
Existing Instance Nat.Nat_decrement.
#[export]
Existing Instance Nat.Nat_increment.
#[export]
Existing Instance Nat.Nat_comparable.
#[export]
Existing Instance Nat.Nat_hash.
#[export]
Existing Instance Nat.Nat_ordered.

#[export]
Instance Nat_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Nat.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance Nat_add_semigroup
  : Semi.Group (A := \Nat) (\add) :=
  {| Semi.Group.associativity
    := {| Associative.associativity := Nat.Law.addition.associativity |} |}.

#[export]
Instance Nat_add_cancellative
  : Cancellative (A := \Nat) (\add) :=
  {| Cancellative.cancellativity := Nat.Law.addition.cancellativity |}.

#[export]
Instance Nat_mul_cancellative
  : Cancellative (A := \Nat) (\mul) :=
  {| Cancellative.cancellativity := Nat.Law.multiplication.cancellativity |}.

#[export]
Instance Nat_mul_monoid
  : Monoid (\mul) Nat.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Nat.Law.multiplication.associativity |} |}
   ; Monoid.identity := Nat.Law.multiplication.identity |}.

#[export]
Instance Nat_add_commutative
  : Commutative (A := \Nat) (\add) :=
  {| Commutative.commutativity := Nat.Law.addition.commutativity |}.

#[export]
Instance Nat_mul_commutative
  : Commutative (A := \Nat) (\mul) :=
  {| Commutative.commutativity := Nat.Law.multiplication.commutativity |}.

#[export]
Instance Nat_min_semigroup
  : Semi.Group (A := \Nat) (\min) :=
  {| Semi.Group.associativity
    := {| Associative.associativity := Ordered.Law.minimum.associativity |} |}.

#[export]
Instance Nat_max_monoid
  : Monoid (\max) Nat.One :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity
        := {| Associative.associativity := Ordered.Law.maximum.associativity |} |}
   ; Monoid.identity := Nat.Law.maximum.identity |}.

#[export]
Instance Nat_min_commutative
  : Commutative (A := \Nat) (\min) :=
  {| Commutative.commutativity := Ordered.Law.minimum.commutativity |}.

#[export]
Instance Nat_max_commutative
  : Commutative (A := \Nat) (\max) :=
  {| Commutative.commutativity := Ordered.Law.maximum.commutativity |}.
