(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.Cancellative.
From Principia Require Import Algebra.Commutative.
From Principia Require Import Algebra.Monoid.
From Principia Require Import Algebra.Semi.Group.
From Principia Require Import Core.All.
From Principia Require Import Tactic.EX_FALSO_QUODLIBET.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.WF.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Nat. (* Nat *)

(* Zero is not a [Nat]; [One] is the smallest.
 * [Types.Number.Nat0] is the type that has it.
 *)
(* Nat.T *)
Inductive T : Type :=
  | One       : T
  | Successor : T -> T.

Abbreviation Nat := T.

Local Open Scope principia_nat_scope.

(* Nat.induction *)
Definition induction
  : forall (P : Nat -> Prop),
      P One ->
      (forall (n : Nat), P n -> P (Successor n)) ->
      forall (n : Nat), P n
  := fun (P : Nat -> Prop)
      (base : P One)
      (step : forall (n : Nat), P n -> P (Successor n)) .
      fix go (n : Nat) : P n :=
        match n with
        | One          => base
        | Successor n' => step n' (go n')
        end.

Local Notation "1" := One (only parsing).

Local Abbreviation S := Successor (only parsing).

(* Nat.add *)
(* [Nat -> Nat -> Nat] *)
Fixpoint add (m : Nat) (n : Nat) : Nat :=
  match m with
  | 1    => S n
  | S m' => S (add m' n)
  end.

(* Nat.mul *)
(* [Nat -> Nat -> Nat] *)
Fixpoint mul (m : Nat) (n : Nat) : Nat :=
  match m with
  | 1    => n
  | S m' => add n (mul m' n)
  end.

Notation "m + n" := (add m n) (only parsing)
  : principia_nat_scope.
Notation "m * n" := (mul m n) (only parsing)
  : principia_nat_scope.

(* Nat.square *)
(* [Nat -> Nat] *)
Definition square := fun (n : Nat) . n * n.

(* Nat.increment *)
(* [Nat -> Nat] *)
Definition increment := fun (n : Nat) . S n.

Notation "++ n" := (increment n) (only parsing)
  : principia_nat_scope.

(* Nat.LessThan *)
(* [Nat -> Nat -> Prop] *)
Definition LessThan := fun (m : Nat) (n : Nat) . forsome (k : Nat), m + k = n.

Notation "'(<)'" := LessThan (only parsing)
  : principia_nat_scope.

Notation "m < n" := (LessThan m n) (only parsing)
  : principia_nat_scope.
(* Nat.LessThanOrEqualTo *)
(* [Nat -> Nat -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : principia_nat_scope.

Notation "m <= n" := (LessThanOrEqualTo m n) (only parsing)
  : principia_nat_scope.

Notation "m > n" := ( n < m ) (only parsing)
  : principia_nat_scope.

Notation "m >= n" := (LessThanOrEqualTo n m) (only parsing)
  : principia_nat_scope.

(* Nat.power *)
(* [Nat -> Nat -> Nat] *)
Fixpoint power (m : Nat) (n : Nat) : Nat :=
  match n with
  | 1    => m
  | S n' => m * power m n'
  end.

Notation "m ^ n" := (power m n) (only parsing)
  : principia_nat_scope.

(* Nat.compare *)
(* [Nat -> Nat -> Comparison] *)
Fixpoint compare (m : Nat) (n : Nat) : Comparison :=
  match m, n with
  | 1, 1       => Comparison.Equal
  | 1, S _     => Comparison.Less
  | S _, 1     => Comparison.Greater
  | S m', S n' => compare m' n'
  end.

(* [Nat -> Nat -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Nat -> Nat -> Nat] *)
Abbreviation min := (Ordered.min compare).

(* [Nat -> Nat -> Nat] *)
Abbreviation max := (Ordered.max compare).

(* Nat.sub *)
(* [Nat -> Nat -> Option Nat] *)
Fixpoint sub (m : Nat) (n : Nat) : Option Nat :=
  match m with
  | 1 => None
  | S m' =>
      match n with
      | 1    => Some m'
      | S n' => sub m' n'
      end
  end.

Module sub. (* Nat.sub *)

(* Nat.sub.saturating *)
(* [Nat -> Nat -> Nat] *)
Definition saturating := fun (m : Nat) (n : Nat) .
  match sub m n with
  | Some k => k
  | None   => 1
  end.

End sub. (* Nat.sub *)

Local Abbreviation ten := (S (S (S (S (S (S (S (S (S 1))))))))) (only parsing).

Local Abbreviation sixteen := (S (S (S (S (S (S ten)))))) (only parsing).

Module append. (* Nat.append *)

(* [n] followed by the digit [d] in base [base]. [None] stands for zero on
 * both sides: a literal's digits may open with 0, and [Nat] has no zero.
 *)
(* Nat.append.digit *)
(* [Nat -> Option Nat -> Option Nat -> Option Nat] *)
Definition digit := fun (base : Nat) (n : Option Nat) (d : Option Nat) .
  match n, d with
  | None,   _      => d
  | Some m, None   => Some (m * base)
  | Some m, Some k => Some (m * base + k)
  end.

(* [n] with [bit] written after its lowest bit: [2n], or [2n + 1] when [bit]
 * is [true].
 *)
(* Nat.append.bit *)
(* [Bool -> Nat -> Nat] *)
Definition bit := fun (bit : Bool) (n : Nat) .
  match bit with
  | true  => S (n + n)
  | false => n + n
  end.

End append. (* Nat.append *)

Module digit's. (* Nat.digit's *)

Module value. (* Nat.digit's.value *)

(* The value of the leading digit of [d], [None] for 0 and for no digit. *)
(* Nat.digit's.value.dec *)
(* [Literal.DEC.Unsigned -> Option Nat] *)
Definition dec := fun (d : Literal.DEC.Unsigned) .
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
(* [Literal.HEX.Unsigned -> Option Nat] *)
Definition hex := fun (h : Literal.HEX.Unsigned) .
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
  fun (keep : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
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

Module convert. (* Nat.convert *)

Module into. (* Nat.convert.into *)

(* The decimal digits of [n], counted up from 1: [Nat] has no division by
 * ten to take them apart.
 *)
(* Nat.convert.into.digits *)
(* [Nat -> Literal.DEC.Unsigned] *)
Fixpoint digits (n : Nat) : Literal.DEC.Unsigned :=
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
(* Nat.convert.into.numeral *)
(* [Nat -> Literal.Unsigned] *)
Definition numeral := fun (n : Nat) . Literal.Unsigned.DEC (convert.into.digits n).

End into. (* Nat.convert.into *)

Module from. (* Nat.convert.from *)

(* [acc] with the decimal digits [d] appended, most significant first. *)
(* Nat.convert.from.dec *)
(* [Option Nat -> Literal.DEC.Unsigned -> Option Nat] *)
Fixpoint dec (acc : Option Nat) (d : Literal.DEC.Unsigned) : Option Nat :=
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
(* Nat.convert.from.hex *)
(* [Option Nat -> Literal.HEX.Unsigned -> Option Nat] *)
Fixpoint hex (n : Option Nat) (h : Literal.HEX.Unsigned) : Option Nat :=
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
(* Nat.convert.from.numeral *)
(* [Literal.Unsigned -> Option Nat] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => convert.from.dec None d
  | Literal.Unsigned.HEX h => convert.from.hex None h
  end.

End from. (* Nat.convert.from *)

End convert. (* Nat.convert *)

Module Law. (* Nat.Law *)

Module successor. (* Nat.Law.successor *)

(* Nat.Law.successor.injectivity *)
Lemma injectivity
  : forall {m : Nat} {n : Nat}, S m = S n -> m = n.
Proof.
  intros m n e.
  exue &e |- facto.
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
  : forall {m : Nat} {n : Nat},
      m < n -> S m < S n.
Proof.
  intros m n h.
  simpl ( _ < _ ) in h.
  match h with | k e end.
  simpl ( _ < _ ) in |- *.
  exists k.
  simpl in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

Module monotonicity. (* Nat.Law.successor.order.monotonicity *)

(* Nat.Law.successor.order.monotonicity.inversion *)
Lemma inversion
  : forall {m : Nat} {n : Nat}, S m < S n -> m < n.
Proof.
  intros m n h.
  simpl ( _ < _ ) in h.
  match h with | k e end.
  simpl in e.
  let proof e' := successor.injectivity e.
  simpl ( _ < _ ) in |- *.
  exists &k.
  ipso &e'.
Qed.

End monotonicity. (* Nat.Law.successor.order.monotonicity *)

End order. (* Nat.Law.successor.order *)

End successor. (* Nat.Law.successor *)

Module addition. (* Nat.Law.addition *)

(* Nat.Law.addition.associativity *)
Theorem associativity
  : forall (l : Nat) (m : Nat) (n : Nat), (l + m) + n = l + (m + n).
Proof.
  intros l m n.
  match l with | | l' by IH end per Nat.induction; try? [quod idem est].
  simpl in |- *.
  leibniz IH in |- *.
  quod idem est.
Qed.

(* Nat.Law.addition.commutativity *)
Theorem commutativity : forall (m : Nat) (n : Nat), m + n = n + m.
Proof.
  intros m n.
  match &m with | | m' by IH end per Nat.induction.
  -
    simpl in |- *.
    match &n with | | n' by IH2 end per Nat.induction; try? [quod idem est].
    simpl in |- *.
    leibniz (symm IH2) in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz IH in |- *.
    rm IH.
    match &n with | | n' by IH2 end per Nat.induction; try? [quod idem est].
    simpl in |- *.
    leibniz (symm IH2) in |- *.
    quod idem est.
Qed.

Module identity. (* Nat.Law.addition.identity *)

(* Nat.Law.addition.identity.absence *)
Theorem absence : forall (k : Nat) (n : Nat), ~ (k + n = n).
Proof.
  intros k n.
  match &n with | | n' by IH end per Nat.induction.
  -
    simpl (~ _) in |- *.
    intro e.
    leibniz (addition.commutativity k 1) in e.
    ex e quodlibet.
  -
    simpl (~ _) in |- *.
    intro e.
    leibniz (addition.commutativity k (S n')) in e.
    simpl in e.
    let proof e' := successor.injectivity e.
    leibniz (addition.commutativity n' k) in e'.
    simpl (~ _) in IH.
    ipso (modus ponens IH, e').
Qed.

End identity. (* Nat.Law.addition.identity *)

Module left. (* Nat.Law.addition.left *)

(* Nat.Law.addition.left.cancellation *)
Theorem cancellation
  : forall {m : Nat} {n : Nat} {k : Nat}, m + n = m + k -> n = k.
Proof.
  intros m n k.
  match &m with | | m' by IH end per Nat.induction.
  - simpl in |- *.
    intro e.
    ipso (successor.injectivity e).
  - simpl in |- *.
    intro e.
    let proof e' := successor.injectivity e.
    ipso (modus ponens IH, e').
Qed.

(* Nat.Law.addition.left.commutativity *)
Lemma commutativity
  : forall (l : Nat) (m : Nat) (n : Nat), l + (m + n) = m + (l + n).
Proof.
  intros l m n.
  leibniz (addition.commutativity l (m + n)) in |- *.
  leibniz (addition.associativity m n l)     in |- *.
  leibniz (addition.commutativity n l)       in |- *.
  quod idem est.
Qed.

End left. (* Nat.Law.addition.left *)

Module right. (* Nat.Law.addition.right *)

(* Nat.Law.addition.right.cancellation *)
Theorem cancellation
  : forall {m : Nat} {n : Nat} {k : Nat}, m + n = k + n -> m = k.
Proof.
  intros m n k e.
  leibniz (addition.commutativity k n) in e.
  leibniz (addition.commutativity m n) in e.
  ipso (addition.left.cancellation e).
Qed.

(* Nat.Law.addition.right.commutativity *)
Lemma commutativity
  : forall (l : Nat) (m : Nat) (n : Nat), (l + m) + n = (l + n) + m.
Proof.
  intros l m n.
  leibniz (addition.associativity l m n) in |- *.
  leibniz (addition.associativity l n m) in |- *.
  leibniz (addition.commutativity m n)   in |- *.
  quod idem est.
Qed.

(* A successor on the right comes out, as one on the left does by the
 * definition of [add].
 *)
(* Nat.Law.addition.right.successor *)
Theorem successor
  : forall (m : Nat) (n : Nat), m + S n = S (m + n).
Proof.
  intros m n.
  leibniz (addition.commutativity m (S n)) in |- *.
  simpl in |- *.
  leibniz (addition.commutativity n m) in |- *.
  quod idem est.
Qed.

End right. (* Nat.Law.addition.right *)

(* Nat.Law.addition.successor *)
Theorem successor
  : forall (m : Nat) (n : Nat), S m + S n = S (S (m + n)).
Proof.
  intros m n.
  simpl in |- *.
  leibniz (addition.right.successor &m &n) in |- *.
  quod idem est.
Qed.

(* Nat.Law.addition.interchange *)
Theorem interchange
  : forall (a : Nat) (b : Nat) (c : Nat) (d : Nat),
      (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  intros a b c d.
  leibniz (addition.associativity a b (c + d))    in |- *.
  leibniz (addition.left.commutativity b c d)     in |- *.
  leibniz <- (addition.associativity a c (b + d)) in |- *.
  quod idem est.
Qed.

(* Nat.Law.addition.cancellativity *)
Theorem cancellativity
  : forall (m : Nat) (n : Nat) (k : Nat),
    (m + n = m + k -> n = k) /\ (m + n = k + n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m n k).
Qed.

Module order. (* Nat.Law.addition.order *)

(* Nat.Law.addition.order.extensivity *)
Theorem extensivity : forall (m : Nat) (k : Nat), m < m + k.
Proof.
  intros m k.
  simpl ( _ < _ ) in |- *.
  exists k.
  quod idem est.
Qed.

(* Nat.Law.addition.order.monotonicity *)
Theorem monotonicity
  : forall (k : Nat) (m : Nat) (n : Nat), m < n -> k + m < k + n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  simpl ( _ < _ ) in |- *.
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
Theorem irreflexivity : forall (n : Nat), ~ (n < n).
Proof.
  simpl (~ _) in |- *.

  intros n h.
  simpl ( _ < _ ) in h.

  match &h with | k e end.
  leibniz (addition.commutativity n k) in e.

  let proof i := addition.identity.absence k n.
  simpl (~ _) in i.

  modus ponens i, e |- falso.

  ex falso quodlibet.
Qed.

(* Nat.Law.order.strict.transitivity *)
Theorem transitivity
  : forall {l : Nat} {m : Nat} {n : Nat},
      l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.

  simpl ( _ < _ ) in h1, h2.

  match &h1 with | k1 e1 end.

  match &h2 with | k2 e2 end.

  simpl ( _ < _ ) in |- *.

  exists (k1 + k2).

  let proof a := symm (addition.associativity l k1 k2).
  leibniz a, e1 in |- *.

  ipso e2.
Qed.

(* Trichotomy, "cut in three": for any [m] and [n], exactly one of
 * [m < n], [m = n], [n < m] holds. This theorem is the "at
 * least one" half; "at most one" is [order.strict.irreflexivity] with
 * [Order.Partial.Strict.Law.asymmetry].
 *)
(* Nat.Law.order.strict.trichotomy *)
Theorem trichotomy
  : forall (m : Nat) (n : Nat), (m < n) \/ (m = n) \/ (n < m).
Proof.
  intro m.
  match m with | | m' by IH end per Nat.induction;
  intro n; match n with | | n' end.
  -
    let proof id
      : 1 = 1
      := refl 1.
    ipso (disjoin _, (disjoin id, _)).
  -
    lemma facto : 1 < Successor &n'.
    {
      simpl ( _ < _ ) in |- *.
      exists n'.
      quod idem est.
    }
    ipso (disjoin facto, _).
  -
    lemma facto : 1 < Successor &m'.
    {
      simpl ( _ < _ ) in |- *.
      exists m'.
      quod idem est.
    }
    ipso (disjoin _, (disjoin _, facto)).
  -
    let proof t := IH n'.
    match t with | lt | rest end.
    +
      ipso (disjoin (successor.order.monotonicity &lt), _).
    +
      match rest with | eq | gt end.
      *
        lemma facto : Successor &m' = Successor &n'.
        {
          leibniz &eq in |- *.
          quod idem est.
        }
        ipso (disjoin _, (disjoin facto, _)).
      *
        ipso (disjoin _, (disjoin _, (successor.order.monotonicity &gt))).
Qed.

End strict. (* Nat.Law.order.strict *)

(* Nat.Law.order.discreteness *)
Theorem discreteness
  : forall (m : Nat) (n : Nat), m < S n <-> m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    simpl ( _ < _ ) in h.
    match h with | k e end.
    simpl ( _ <= _ ) in |- *.
    match k with | | k' end.
    + leibniz (addition.commutativity m 1) in e.
      simpl in e.
      ipso (disjoin (successor.injectivity e), _).
    + leibniz (addition.right.successor m k') in e.
      lemma below : m < n.
      {
        simpl ( _ < _ ) in |- *.
        exists k'.
        ipso (successor.injectivity e).
      }
      ipso (disjoin _, &below).
  - intro h.
    simpl ( _ <= _ ) in h.
    simpl ( _ < _ ) in |- *.
    match h with | e | lt end.
    + exists 1.
      leibniz e in |- *.
      leibniz (addition.commutativity n 1) in |- *.
      quod idem est.
    + simpl ( _ < _ ) in lt.
      match &lt with | k e end.
      exists (S k).
      leibniz (addition.right.successor m k) in |- *.
      leibniz e in |- *.
      quod idem est.
Qed.

End order. (* Nat.Law.order *)

Module multiplication. (* Nat.Law.multiplication *)

(* Nat.Law.multiplication.commutativity *)
Theorem commutativity : forall (m : Nat) (n : Nat), m * n = n * m.
Proof.
  intros m n.
  match m with | | m' by IH end
      per Nat.induction;
      simpl in |- *.
  -
    match n with | | n' by IH2 end
        per Nat.induction;
        simpl in |- *.
    +
      quod idem est.
    +
      let proof IH2' := symm IH2.
      leibniz IH2'
              in |- *.
      quod idem est.
  -
    leibniz IH in |- *.
    rm IH.
    match n with | | n' by IH2 end
        per Nat.induction;
        simpl in |- *.
    +
      quod idem est.
    +
      symm in IH2.
      leibniz IH2
          in |- *.
      leibniz (addition.left.commutativity n' m' (n' * m'))
          in |- *.
      quod idem est.
Qed.

Module left. (* Nat.Law.multiplication.left *)

(* Nat.Law.multiplication.left.identity *)
Theorem identity : forall (n : Nat), 1 * n = n.
Proof.
  intro n.
  quod idem est.
Qed.

Module distributivity. (* Nat.Law.multiplication.left.distributivity *)

Module over. (* Nat.Law.multiplication.left.distributivity.over *)

(* Nat.Law.multiplication.left.distributivity.over.addition *)
Theorem addition
  : forall (l : Nat) (m : Nat) (n : Nat),
      l * (m + n) = (l * m) + (l * n).
Proof.
  intros l m n.
  match l with | | l' by IH end per Nat.induction; simpl in |- *; try? [quod idem est].
  leibniz IH in |- *.
  leibniz (addition.associativity m n ((l' * m) + (l' * n))) in |- *.
  leibniz (addition.left.commutativity n (l' * m) (l' * n))  in |- *.
  leibniz (addition.associativity m (l' * m) (n + (l' * n))) in |- *.
  quod idem est.
Qed.

End over. (* Nat.Law.multiplication.left.distributivity.over *)

End distributivity. (* Nat.Law.multiplication.left.distributivity *)

(* Nat.Law.multiplication.left.commutativity *)
Lemma commutativity
  : forall (l : Nat) (m : Nat) (n : Nat), l * (m * n) = m * (l * n).
Proof.
  intros l m n.
  match l with | | l' by IH end per Nat.induction; simpl in |- *; try? [quod idem est].
  leibniz IH in |- *.
  leibniz (multiplication.left.distributivity.over.addition m n (l' * n)) in |- *.
  quod idem est.
Qed.

Module order. (* Nat.Law.multiplication.left.order *)

(* Nat.Law.multiplication.left.order.monotonicity *)
Theorem monotonicity
  : forall (k : Nat) (m : Nat) (n : Nat),
      m < n -> k * m < k * n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  simpl ( _ < _ ) in |- *.
  exists (k * d).
  let proof dist := symm
                (multiplication.left.distributivity.over.addition k m d).
  leibniz dist in |- *.
  leibniz e    in |- *.
  quod idem est.
Qed.

End order. (* Nat.Law.multiplication.left.order *)

(* Nat.Law.multiplication.left.cancellation *)
Theorem cancellation
  : forall {m : Nat} {n : Nat} {k : Nat}, m * n = m * k -> n = k.
Proof.
  intros m n k e.
  let proof t := order.strict.trichotomy n k.
  match t with | lt | rest end.
  - let proof lt'
      := multiplication.left.order.monotonicity m n k &lt.
    let proof i
      := order.strict.irreflexivity (m * k).
    simpl (~ _) in i.
    leibniz e in lt'.
    modus ponens i, lt' |- falso.
    ex falso quodlibet.
  - match rest with | eq | gt end.
    + ipso &eq.
    + let proof gt' := multiplication.left.order.monotonicity m k n &gt.
      leibniz e in gt'.
      let proof i := order.strict.irreflexivity (m * k).
      simpl (~ _) in i.
      modus ponens i, gt' |- falso.
      ex falso quodlibet.
Qed.

End left. (* Nat.Law.multiplication.left *)

Module right. (* Nat.Law.multiplication.right *)

(* Nat.Law.multiplication.right.identity *)
Theorem identity : forall (n : Nat), n * 1 = n.
Proof.
  intro n.
  leibniz (multiplication.commutativity &n 1) in |- *.
  ipso (multiplication.left.identity &n).
Qed.

Module distributivity. (* Nat.Law.multiplication.right.distributivity *)

Module over. (* Nat.Law.multiplication.right.distributivity.over *)

(* Nat.Law.multiplication.right.distributivity.over.addition *)
Theorem addition
  : forall (l : Nat) (m : Nat) (n : Nat),
      (m + n) * l = (m * l) + (n * l).
Proof.
  intros l m n.
  leibniz (multiplication.commutativity (m + n) l)                 in |- *.
  leibniz (multiplication.left.distributivity.over.addition l m n) in |- *.
  leibniz (multiplication.commutativity l m)                       in |- *.
  leibniz (multiplication.commutativity l n)                       in |- *.
  quod idem est.
Qed.

End over. (* Nat.Law.multiplication.right.distributivity.over *)

End distributivity. (* Nat.Law.multiplication.right.distributivity *)

(* Nat.Law.multiplication.right.cancellation *)
Theorem cancellation
  : forall {m : Nat} {n : Nat} {k : Nat}, m * n = k * n -> m = k.
Proof.
  intros m n k e.
  leibniz (multiplication.commutativity m n) in e.
  leibniz (multiplication.commutativity k n) in e.
  ipso (multiplication.left.cancellation e).
Qed.

(* Nat.Law.multiplication.right.commutativity *)
Lemma commutativity
  : forall (l : Nat) (m : Nat) (n : Nat), (l * m) * n = (l * n) * m.
Proof.
  intros l m n.
  leibniz (multiplication.commutativity (l * m) n)  in |- *.
  leibniz (multiplication.commutativity (l * n) m)  in |- *.
  leibniz (multiplication.left.commutativity n l m) in |- *.
  leibniz (multiplication.left.commutativity m l n) in |- *.
  leibniz (multiplication.commutativity n m)        in |- *.
  quod idem est.
Qed.

End right. (* Nat.Law.multiplication.right *)

(* Nat.Law.multiplication.associativity *)
Theorem associativity
  : forall (l : Nat) (m : Nat) (n : Nat),
    (l * m) * n = l * (m * n).
Proof.
  intros l m n.
  match l with | | l' by IH end per Nat.induction; simpl in |- *; try? [quod idem est].
  leibniz (multiplication.right.distributivity.over.addition n m (l' * m)) in |- *.
  leibniz IH in |- *.
  quod idem est.
Qed.

(* Nat.Law.multiplication.identity *)
Theorem identity
  : forall (n : Nat), (1 * n = n) /\ (n * 1 = n).
Proof.
  intro n.
  divide et impera.
  - ipso (multiplication.left.identity &n).
  - ipso (multiplication.right.identity &n).
Qed.

Module identity. (* Nat.Law.multiplication.identity *)

(* Nat.Law.multiplication.identity.factorization *)
Theorem factorization
  : forall {k : Nat} {j : Nat}, k * j = 1 -> k = 1 /\ j = 1.
Proof.
  intros k j e.
  match k with | | k' end; simpl in e.
  - divide et impera; try? [quod idem est].
    ipso e.
  - match j with
    |
    | j' end; ex e quodlibet.
Qed.

End identity. (* Nat.Law.multiplication.identity *)

Module distributivity. (* Nat.Law.multiplication.distributivity *)

Module over. (* Nat.Law.multiplication.distributivity.over *)

(* Nat.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (a : Nat) (b : Nat) (c : Nat) (d : Nat),
      (a + b) * (c + d) = ((a * c) + (a * d)) + ((b * c) + (b * d)).
Proof.
  intros a b c d.
  leibniz (multiplication.right.distributivity.over.addition (c + d) a b) in |- *.
  leibniz (multiplication.left.distributivity.over.addition a c d)        in |- *.
  leibniz (multiplication.left.distributivity.over.addition b c d)        in |- *.
  quod idem est.
Qed.

End over. (* Nat.Law.multiplication.distributivity.over *)

End distributivity. (* Nat.Law.multiplication.distributivity *)

(* Nat.Law.multiplication.cancellativity *)
Theorem cancellativity
  : forall (m : Nat) (n : Nat) (k : Nat),
      (m * n = m * k -> n = k)
    /\ (m * n = k * n -> m = k).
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
Theorem extensivity : forall (m : Nat) (n : Nat), m <= m ^ n.
Proof.
  intros m n.
  lemma wider : forall (x : Nat) (y : Nat), x <= x * y.
  {
    intros x y.
    let proof unit := multiplication.right.identity &x.
    match &y with | One | Successor y' end.
    - leibniz &unit in |- *.
      ipso (Closure.Reflexive.Law.reflexivity &x).
    - lemma above : Nat.One < Nat.Successor &y'.
      {
        simpl LessThan in |- *.
        exists &y'.
        quod idem est.
      }
      let proof g := multiplication.left.order.monotonicity &x _ _ &above.
      leibniz &unit in &g.
      ipso (Closure.Reflexive.Law.inclusion _ _ &g).
  }
  match &n with | One | Successor n' end.
  - ipso (Closure.Reflexive.Law.reflexivity &m).
  - ipso (&wider &m (&m ^ &n')).
Qed.

End order. (* Nat.Law.exponentiation.order *)

End exponentiation. (* Nat.Law.exponentiation *)

Module comparison. (* Nat.Law.comparison *)

Module strict. (* Nat.Law.comparison.strict *)

Module forward. (* Nat.Law.comparison.strict.forward *)

(* Nat.Law.comparison.strict.forward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, compare m n = Comparison.Less -> m < n.
Proof.
  intros m.
  match m with
  |
  | m' by IH
  end per Nat.induction; intro n;
  match n with
  |
  | n' end;
  simpl in |- *; intro e.
  -
    ex e quodlibet.
  -
    simpl ( _ < _ ) in |- *.
    exists n'.
    quod idem est.
  -
    ex e quodlibet.
  -
    ipso (successor.order.monotonicity (IH n' e)).
Qed.

End forward. (* Nat.Law.comparison.strict.forward *)

Module backward. (* Nat.Law.comparison.strict.backward *)

(* Nat.Law.comparison.strict.backward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, m < n -> compare m n = Comparison.Less.
Proof.
  intros m.
  match m with | | m' by IH end per Nat.induction; intro n;
  match n with | | n' end; intro h; simpl in |- *.
  +
    let proof i := order.strict.irreflexivity 1.
    simpl (~ _) in i.
    modus ponens i, h |- f.
    ex f quodlibet.
  +
    quod idem est.
  +
    simpl ( _ < _ ) in h.
    match h with | k e end.
    ex e quodlibet.
  +
    ipso (IH n' (successor.order.monotonicity.inversion h)).
Qed.

End backward. (* Nat.Law.comparison.strict.backward *)

End strict. (* Nat.Law.comparison.strict *)

Module equality. (* Nat.Law.comparison.equality *)

Module forward. (* Nat.Law.comparison.equality.forward *)

(* Nat.Law.comparison.equality.forward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, compare m n = Comparison.Equal -> m = n.
Proof.
  intros m.
  match m with | | m' by IH end per Nat.induction; intro n;
  match n with | | n' end; intro e; simpl in e; try? [quod idem est | quod est absurdum].
  leibniz (IH n' e) in |- *.
  quod idem est.
Qed.

End forward. (* Nat.Law.comparison.equality.forward *)

Module backward. (* Nat.Law.comparison.equality.backward *)

(* Nat.Law.comparison.equality.backward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, m = n -> compare m n = Comparison.Equal.
Proof.
  intros m n e.
  leibniz e in |- *.
  rm e.
  match n with | | n' by IH end per Nat.induction; try? [quod idem est].
  simpl in |- *.
  ipso IH.
Qed.

End backward. (* Nat.Law.comparison.equality.backward *)

End equality. (* Nat.Law.comparison.equality *)

(* Nat.Law.comparison.specification *)
Theorem specification
  : forall (m : Nat) (n : Nat),
      (compare m n = Comparison.Less <-> m < n) /\ (compare m n = Comparison.Equal <-> m = n).
Proof.
  intros m n.
  divide et impera; divide et impera.
  - ipso (@comparison.strict.forward.specification    m n).
  - ipso (@comparison.strict.backward.specification   m n).
  - ipso (@comparison.equality.forward.specification  m n).
  - ipso (@comparison.equality.backward.specification m n).
Qed.

(* Nat.Law.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (m : Nat) (n : Nat), compare m n = Comparison.transpose (compare n m).
Proof.
  intros m.
  match m with | | m' by IH end per Nat.induction;
      intros n;
  match n with | | n' end;
      simpl in |- *.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (IH n').
Qed.

Module maximum. (* Nat.Law.comparison.maximum *)

Module right. (* Nat.Law.comparison.maximum.right *)

(* Nat.Law.comparison.maximum.right.identity *)
Lemma identity : forall (n : Nat), max n 1 = n.
Proof.
  intros n.
  simpl Ordered.max in |- *.
  match (compare n 1) with | | | end |- c; try? [quod idem est].
  let proof lt := comparison.strict.forward.specification c.
  simpl ( _ < _ ) in lt.
  match &lt with | k e end.
  match n with
  |
  | n' end; ex e quodlibet.
Qed.

End right. (* Nat.Law.comparison.maximum.right *)

Module left. (* Nat.Law.comparison.maximum.left *)

(* Nat.Law.comparison.maximum.left.identity *)
Lemma identity : forall (n : Nat), max 1 n = n.
Proof.
  intros n.
  simpl Ordered.max in |- *.
  match n with | | n' end; quod idem est.
Qed.

End left. (* Nat.Law.comparison.maximum.left *)

(* Nat.Law.comparison.maximum.identity *)
Theorem identity
  : forall (n : Nat), (max 1 n = n) /\ (max n 1 = n).
Proof.
  intros n.
  divide et impera.
  - ipso (comparison.maximum.left.identity  n).
  - ipso (comparison.maximum.right.identity n).
Qed.

End maximum. (* Nat.Law.comparison.maximum *)

End comparison. (* Nat.Law.comparison *)

Module equality. (* Nat.Law.equality *)

(* Nat.Law.equality.decidability *)
Theorem decidability
  : forall (m : Nat) (n : Nat), m = n \/ ~ (m = n).
Proof.
  intros m n.
  match (compare m n) with | | | end |- e.
  - lemma facto : ~ (&m = &n).
    {
      simpl (~ _) in |- *.
      intro h.
      let proof b := comparison.equality.backward.specification h.
      leibniz e in b.
      ex b quodlibet.
    }
    ipso (disjoin _, facto).
  - ipso (disjoin (comparison.equality.forward.specification e), _).
  - lemma facto : ~ (&m = &n).
    {
      simpl (~ _) in |- *.
      intro h.
      let proof b := comparison.equality.backward.specification h.
      leibniz e in b.
      ex b quodlibet.
    }
    ipso (disjoin _, facto).
Qed.

(* Nat.Law.equality.uniqueness *)
Theorem uniqueness
  : forall (m : Nat) (n : Nat) (p : m = n) (q : m = n), p = q.
Proof.
  intros m n p q.
  ipso (Identity.Law.Hedberg.uniqueness equality.decidability m n p q).
Qed.

End equality. (* Nat.Law.equality *)

Module subtraction. (* Nat.Law.subtraction *)

(* Nat.Law.subtraction.truncation *)
Theorem truncation
  : forall {m : Nat} {n : Nat}, m <= n -> sub m n = None.
Proof.
  intros m n h.
  simpl ( _ <= _ ) in h.
  match h with | e | lt end.
  -
    leibniz e in |- *.
    rm e.
    match n with | | n' by IH end
        per Nat.induction;
        simpl in |- *.
    + quod idem est.
    + ipso IH.
  -
    simpl ( _ < _ ) in lt.
    match &lt with | k e end.
    let proof e' := symm e.
    leibniz e' in |- *.
    rm e e'.
    match m with | | m' by IH end
        per Nat.induction;
        simpl in |- *.
    + quod idem est.
    + ipso IH.
Qed.

Module inversion. (* Nat.Law.subtraction.inversion *)

(* Nat.Law.subtraction.inversion.addition *)
Theorem addition
  : forall (m : Nat) (n : Nat), sub (m + n) n = Some m.
Proof.
  intros m n.
  match n with | | n' by IH end per Nat.induction.
  - leibniz (addition.commutativity m 1) in |- *.
    quod idem est.
  - leibniz (addition.commutativity m (S n')) in |- *.
    simpl in |- *.
    leibniz (addition.commutativity n' m) in |- *.
    ipso IH.
Qed.

End inversion. (* Nat.Law.subtraction.inversion *)

(* Nat.Law.subtraction.cancellation *)
Theorem cancellation
  : forall (k : Nat) (m : Nat) (n : Nat), sub (k + m) (k + n) = sub m n.
Proof.
  intros k m n.
  match k with | | k' by IH end per Nat.induction; simpl in |- *; try? [quod idem est].
  ipso IH.
Qed.

Module forward. (* Nat.Law.subtraction.forward *)

(* Nat.Law.subtraction.forward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat} {k : Nat}, sub m n = Some k -> n + k = m.
Proof.
  intros m.
  match &m with | | m' by IH end per Nat.induction.
  -
    intros n k e.
    ex e quodlibet.
  -
    intros n k.
    simpl in |- *.
    match n with
    |
    | n' end.
    +
      intro e.
      let proof e' := Option.Law.some.injectivity e.
      leibniz e' in |- *.
      quod idem est.
    +
      intro e.
      simpl in |- *.
      leibniz (IH n' k e) in |- *.
      quod idem est.
Qed.

End forward. (* Nat.Law.subtraction.forward *)

Module backward. (* Nat.Law.subtraction.backward *)

(* Nat.Law.subtraction.backward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat} {k : Nat}, n + k = m -> sub m n = Some k.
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
  : forall (m : Nat) (n : Nat) (k : Nat), sub m n = Some k <-> n + k = m.
Proof.
  intros m n k.
  divide et impera.
  - ipso (@subtraction.forward.specification  m n k).
  - ipso (@subtraction.backward.specification m n k).
Qed.

Module saturating. (* Nat.Law.subtraction.saturating *)

(* Nat.Law.subtraction.saturating.truncation *)
Theorem truncation
  : forall {m : Nat} {n : Nat}, m <= n -> sub.saturating m n = 1.
Proof.
  intros m n h.
  simpl sub.saturating in |- *.
  leibniz (subtraction.truncation h) in |- *.
  quod idem est.
Qed.

Module inversion. (* Nat.Law.subtraction.saturating.inversion *)

(* Nat.Law.subtraction.saturating.inversion.addition *)
Theorem addition
  : forall (m : Nat) (n : Nat), sub.saturating (m + n) n = m.
Proof.
  intros m n.
  simpl sub.saturating in |- *.
  leibniz (subtraction.inversion.addition m n) in |- *.
  quod idem est.
Qed.

End inversion. (* Nat.Law.subtraction.saturating.inversion *)

(* Nat.Law.subtraction.saturating.specification *)
Theorem specification
  : forall {m : Nat} {n : Nat}, n < m -> n + sub.saturating m n = m.
Proof.
  intros m n h.
  simpl ( _ < _ ) in h.
  match &h with | k e end.
  simpl sub.saturating in |- *.
  leibniz (subtraction.backward.specification e) in |- *.
  simpl in |- *.
  ipso e.
Qed.

End saturating. (* Nat.Law.subtraction.saturating *)

End subtraction. (* Nat.Law.subtraction *)

End Law. (* Nat.Law *)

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
Theorem wellfoundedness : forall (n : Nat), Accessible (<) n.
Proof.
  lemma empty : forall (y : Nat), y < 1 -> Falsum.
  {
    intros y h.
    match &h with | k e end.
    match &y with | | y' end; ex &e quodlibet.
  }
  lemma narrowing : forall (z : Nat) (y : Nat) (n : Nat), z < y -> y < Successor n -> z < n.
  {
    intros z y n s h.
    match &h with | k e end.
    leibniz (Nat.Law.addition.commutativity &y &k) in &e.
    match &k with | | k' end.
    - simpl in &e.
      let proof e' := Nat.Law.successor.injectivity &e.
      leibniz &e' in &s.
      ipso &s.
    - simpl in &e.
      let proof e' := Nat.Law.successor.injectivity &e.
      lemma smaller : &y < &n.
      {
        simpl ( _ < _ ) in |- *.
        exists &k'.
        leibniz (Nat.Law.addition.commutativity &y &k') in |- *.
        ipso &e'.
      }
      ipso (Nat.Law.order.strict.transitivity &s &smaller).
  }
  lemma below : forall (n : Nat) (y : Nat), y < n -> Accessible (<) y.
  {
    intro n.
    match &n with | | n' by IH end per Nat.induction.
    - intros y h.
      ipso (match &empty &y &h return Accessible (<) &y with end).
    - intros y h.
      let proof facto
        := Accessible.introduction
            (fun (z : Nat) (s : z < &y) . &IH z (&narrowing z &y &n' s &h)).
      ipso facto.
  }
  intros n.
  ipso (Accessible.introduction (fun (z : Nat) (s : z < &n) . &below &n z s)).
Defined.

End strict. (* Nat.order.strict *)

End order. (* Nat.order *)

End Nat. (* Nat *)

Abbreviation Nat := Nat.T.

Export (notations) Nat.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [3%n] or [0x1F%n], and a closed one prints in decimal; [0%n] is
 * refused. A literal is built in full, one constructor per unit, so one of
 * 5000 or more draws a warning.
 *)
Number Notation Nat.T Nat.convert.from.numeral Nat.convert.into.numeral (warning after 5000)
  : principia_nat_scope.

Bind Scope principia_nat_scope with Nat.T.

Instance Nat_less_than_well_founded
  : WF (<)%n :=
  {| WF.accessibility := Nat.order.strict.wellfoundedness |}.

Instance Nat_ordered
  : Ordered Nat.compare (<)%n :=
  {| Ordered.transitivity  := @Nat.Law.order.strict.transitivity
   ; Ordered.specification := Nat.Law.comparison.specification
   ; Ordered.antisymmetry  := Nat.Law.comparison.antisymmetry |}.

Instance Nat_add_semigroup
  : Semi.Group Nat.add :=
  {| Semi.Group.associativity := Nat.Law.addition.associativity |}.

Instance Nat_add_cancellative
  : Cancellative Nat.add :=
  {| Cancellative.cancellativity := Nat.Law.addition.cancellativity |}.

Instance Nat_mul_cancellative
  : Cancellative Nat.mul :=
  {| Cancellative.cancellativity := Nat.Law.multiplication.cancellativity |}.

Instance Nat_mul_monoid
  : Monoid Nat.mul Nat.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Nat.Law.multiplication.associativity |}
   ; Monoid.identity := Nat.Law.multiplication.identity |}.

Instance Nat_add_commutative
  : Commutative Nat.add :=
  {| Commutative.commutativity := Nat.Law.addition.commutativity |}.

Instance Nat_mul_commutative
  : Commutative Nat.mul :=
  {| Commutative.commutativity := Nat.Law.multiplication.commutativity |}.

Instance Nat_min_semigroup
  : Semi.Group Nat.min :=
  {| Semi.Group.associativity := Ordered.Law.minimum.associativity |}.

Instance Nat_max_monoid
  : Monoid Nat.max Nat.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Ordered.Law.maximum.associativity |}
   ; Monoid.identity := Nat.Law.comparison.maximum.identity |}.

Instance Nat_min_commutative
  : Commutative Nat.min :=
  {| Commutative.commutativity := Ordered.Law.minimum.commutativity |}.

Instance Nat_max_commutative
  : Commutative Nat.max :=
  {| Commutative.commutativity := Ordered.Law.maximum.commutativity |}.
