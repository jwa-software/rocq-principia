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
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Decrement.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Into.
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

(* [Positive] wraps a [Nat], so an operation here reduces to the [Nat] one
 * plus the [Zero] cases.
 *)
(* Nat0.T *)
Inductive T : \Universe :=
  | Zero     : T
  | Positive : Nat -> T.

#[export]
Abbreviation Nat0 := T.

(* The type written as a word. *)
#[global]
Notation "\Nat0" := T (only parsing)
  : principia_type_scope.

(* Short spellings for this module only. [+ p] is a prefix, apart from the
 * infix [+].
 *)
#[local]
Notation "0" := Zero (only parsing).
#[local]
Notation "+ p" := (Positive p)
  (at level 35, right associativity, only parsing).

#[local]
Abbreviation two := (Nat.Successor Nat.One) (only parsing).

(* Nat0.add *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition add := \fun (m : \Nat0) (n : \Nat0) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => + (p \add q)
      end
  end.

#[export]
Instance Nat0_add
  : Add \Nat0 \Nat0 \Nat0 :=
  {| Add.add := add |}.

(* Nat0.mul *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition mul := \fun (m : \Nat0) (n : \Nat0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => + (p \mul q)
      end
  end.

#[export]
Instance Nat0_mul
  : Mul \Nat0 \Nat0 \Nat0 :=
  {| Mul.mul := mul |}.

#[local]
Open Scope principia_nat0_scope.

(* Nat0.increment *)
(* [\Nat0 -> \Nat0] *)
Definition increment := \fun (n : \Nat0) .
  match n with
  | 0   => + Nat.One
  | + p => + (Nat.Successor p)
  end.

#[export]
Instance Nat0_increment
  : Increment \Nat0 \Nat0 :=
  {| Increment.increment := increment |}.

(* [n \add 1] as a [Nat], which it always is. *)
(* Nat0.successor *)
(* [\Nat0 -> \Nat] *)
Definition successor := \fun (n : \Nat0) .
  match n with
  | 0   => Nat.One
  | + p => Nat.Successor p
  end.

(* Nat0.power *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition power := \fun (m : \Nat0) (n : \Nat0) .
  match n with
  | 0   => + Nat.One
  | + q =>
      match m with
      | 0   => 0
      | + p => + (p \pow q)
      end
  end.

#[export]
Instance Nat0_pow
  : Pow \Nat0 \Nat0 \Nat0 :=
  {| Pow.pow := power |}.

Module Proposition. (* Nat0.Proposition *)

(* Nat0.Proposition.LessThan *)
(* [\Nat0 -> \Nat0 -> \Prop] *)
Definition LessThan := \fun (m : \Nat0) (n : \Nat0) .
  \forsome (k : \Nat), m \add (+ k) = n.

(* Nat0.Proposition.LessThanOrEqualTo *)
(* [\Nat0 -> \Nat0 -> \Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive Proposition.LessThan.

(* [d] divides [n] when some multiple of [d] is [n]. It is a partial order:
 * reflexive with [Positive Nat.One], transitive by multiplying the witnesses,
 * antisymmetric since [Nat.One] is the only unit.
 *)
(* Nat0.Proposition.Divides *)
(* [\Nat0 -> \Nat0 -> \Prop] *)
Definition Divides := \fun (d : \Nat0) (n : \Nat0) .
  \forsome (k : \Nat0), d \mul k = n.

(* Nat0.Proposition.Even *)
(* [\Nat0 -> \Prop] *)
Definition Even := \fun (n : \Nat0) . Proposition.Divides (+ two) n.

(* Nat0.Proposition.Odd *)
(* [\Nat0 -> \Prop] *)
Definition Odd := \fun (n : \Nat0) .
  \forsome (k : \Nat0), ((+ two) \mul k) \add (+ Nat.One) = n.

(* [a] and [b] share no divisor but one. *)
(* Nat0.Proposition.Coprime *)
(* [\Nat0 -> \Nat0 -> \Prop] *)
Definition Coprime := \fun (a : \Nat0) (b : \Nat0) .
  \forall (d : \Nat0), Proposition.Divides d a -> Proposition.Divides d b -> d = + Nat.One.

(* [p] is above one and divisible by one and itself alone. *)
(* Nat0.Proposition.Prime *)
(* [\Nat0 -> \Prop] *)
Definition Prime := \fun (p : \Nat0) .
  Proposition.LessThan (+ Nat.One) p
  \Conjunction \forall (d : \Nat0), Proposition.Divides d p -> d = + Nat.One \Disjunction d = p.

(* [n] has a divisor strictly between one and itself, which it names. *)
(* Nat0.Proposition.Composite *)
(* [\Nat0 -> \Prop] *)
Definition Composite := \fun (n : \Nat0) .
  \forsome (d : \Nat0),
    Proposition.LessThan (+ Nat.One) d \Conjunction Proposition.LessThan d n
    \Conjunction Proposition.Divides d n.

(* [n] is [0]. *)
(* Nat0.Proposition.Zero *)
(* [\Nat0 -> \Prop] *)
Definition Zero := \fun (n : \Nat0) .
  match n with
  | 0   => \Verum
  | + _ => \Falsum
  end.

(* [n] is not [0]. *)
(* Nat0.Proposition.Positive *)
(* [\Nat0 -> \Prop] *)
Definition Positive := \fun (n : \Nat0) .
  match n with
  | 0   => \Falsum
  | + _ => \Verum
  end.

End Proposition. (* Nat0.Proposition *)

#[global]
Notation "m < n" := (Proposition.LessThan m n) (only parsing)
  : principia_nat0_scope.

#[global]
Notation "m <= n" := (Proposition.LessThanOrEqualTo m n) (only parsing)
  : principia_nat0_scope.

(* The reversed spellings name no new relation: [m > n] is [n < m] with the
 * arguments the other way round, so no law is stated for them.
 *)
#[global]
Notation "m > n" := (Proposition.LessThan n m) (only parsing)
  : principia_nat0_scope.
#[global]
Notation "m >= n" := (Proposition.LessThanOrEqualTo n m) (only parsing)
  : principia_nat0_scope.

#[global]
Notation "'(<)'" := Proposition.LessThan (only parsing)
  : principia_nat0_scope.
#[global]
Notation "'(>)'" := (\swap Proposition.LessThan) (only parsing)
  : principia_nat0_scope.
#[global]
Notation "'(<=)'" := Proposition.LessThanOrEqualTo (only parsing)
  : principia_nat0_scope.
#[global]
Notation "'(>=)'" := (\swap Proposition.LessThanOrEqualTo) (only parsing)
  : principia_nat0_scope.

(* Nat0.equal_to *)
(* [\Nat0 -> \Nat0 -> \Bool] *)
Definition equal_to := \fun (m : \Nat0) (n : \Nat0) .
  match m, n with
  | 0,   0   => true
  | + p, + q => (p == q)
  | _,   _   => false
  end.

Module hash. (* Nat0.hash *)

(* A bit for the constructor, then the [Nat] by [Nat.hash.absorb]. *)
(* Nat0.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> \Nat0 -> S -> S] *)
Definition absorb :=
  \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (n : \Nat0) (s : S) .
  match n with
  | 0   => Hasher.absorb false s
  | + p => Nat.hash.absorb p (Hasher.absorb true s)
  end.

End hash. (* Nat0.hash *)

(* Nat0.less_than *)
(* [\Nat0 -> \Nat0 -> \Bool] *)
Definition less_than := \fun (m : \Nat0) (n : \Nat0) .
  match m, n with
  | 0,   + _ => true
  | + p, + q => (p \precedes q)
  | _,   _   => false
  end.


Module sub. (* Nat0.sub *)

(* Nat0.sub.saturating *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition saturating := \fun (m : \Nat0) (n : \Nat0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => + p
      | + q =>
          match (\sub) p q with
          | None   => 0
          | Some k => + k
          end
      end
  end.

End sub. (* Nat0.sub *)

Module decrement. (* Nat0.decrement *)

(* One less than [n], and [0] when [n] is [0]. *)
(* Nat0.decrement.saturating *)
(* [\Nat0 -> \Nat0] *)
Definition saturating := \fun (n : \Nat0) . sub.saturating n (+ Nat.One).

End decrement. (* Nat0.decrement *)

(* One less than [n], [None] when [n] is [0]. *)
(* Nat0.decrement *)
(* [\Nat0 -> Option \Nat0] *)
Definition decrement := \fun (n : \Nat0) .
  match n with
  | 0   => None
  | + _ => Some (decrement.saturating n)
  end.

#[export]
Instance Nat0_decrement
  : Decrement \Nat0 (Option \Nat0) :=
  {| Decrement.decrement := decrement |}.


Module represent. (* Nat0.represent *)

(* [n] as a literal, in decimal. *)
(* Nat0.represent.numeral *)
(* [\Nat0 -> Literal.Unsigned] *)
Definition numeral := \fun (n : \Nat0) .
  match n with
  | 0   => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | + p => Nat.represent.numeral p
  end.

End represent. (* Nat0.represent *)

Module interpret. (* Nat0.interpret *)

(* The number a literal spells, in decimal or hexadecimal: what [Nat] reads,
 * and [0] where it reads none.
 *)
(* Nat0.interpret.numeral *)
(* [Literal.Unsigned -> \Nat0] *)
Definition numeral := \fun (u : Literal.Unsigned) .
  match Nat.interpret.numeral u with
  | Some p => + p
  | None   => 0
  end.

End interpret. (* Nat0.interpret *)

(* A [Nat] read as its [Positive]. *)
#[export]
Instance Nat_into_nat0
  : \Nat \Into \Nat0 :=
  {| Into.into := Positive |}.

(* The conversion down to [Nat], which has no zero: [None] at [0]. *)
#[export]
Instance Nat0_into_option_nat
  : \Nat0 \Into Option \Nat :=
  {| Into.into :=
      \fun (n : \Nat0) .
        match n with
        | 0   => None
        | + p => Some p
        end |}.


Module Law1. (* Nat0.Law *)

Module conversion. (* Nat0.Law.conversion *)

Module from. (* Nat0.Law.conversion.from *)

Module nat. (* Nat0.Law.conversion.from.nat *)

(* Nat0.Law.conversion.from.nat.computation *)
Theorem computation
  : \forall (p : \Nat), p \into \Nat0 = + p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Nat0.Law.conversion.from.nat.power *)
Theorem power
  : \forall (m : \Nat) (k : \Nat), (m \into \Nat0) \pow (k \into \Nat0) = (m \pow k) \into \Nat0.
Proof.
  intros m k.
  quod idem est.
Qed.

End nat. (* Nat0.Law.conversion.from.nat *)

End from. (* Nat0.Law.conversion.from *)
End conversion. (* Nat0.Law.conversion *)

Module positive. (* Nat0.Law.positive *)

(* Nat0.Law.positive.injectivity *)
Theorem injectivity
  : \forall {m : \Nat} {n : \Nat}, (+ m) = + n -> m = n.
Proof.
  intros m n e.
  congru (\fun (x : \Nat0) . match x with | 0 => m | + y => y end), e |- e'.
  simpl e'.
  ipso e'.
Qed.

Module order. (* Nat0.Law.positive.order *)

(* Nat0.Law.positive.order.embedding *)
Lemma embedding
  : \forall (m : \Nat) (n : \Nat),
      Proposition.LessThan (+ m) (+ n) \Biconditional Nat.Proposition.LessThan m n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    unfold ( _ < _ ) in h.
    match h with | k e end.
    let proof e'
      : m \add k = n
      := positive.injectivity e.
    unfold ( _ < _ )%n in |- *.
    exists k.
    ipso e'.
  - intro h.
    unfold ( _ < _ )%n in h.
    match h with | k e end.
    unfold ( _ < _ ) in |- *.
    exists k.
    leibniz (symm e) in |- *.
    quod idem est.
Qed.

(* Nat0.Law.positive.order.positivity *)
Theorem positivity : \forall (n : \Nat), 0 < (+ n).
Proof.
  intro n.
  unfold Proposition.LessThan in |- *.
  exists n.
  quod idem est.
Qed.

End order. (* Nat0.Law.positive.order *)

End positive. (* Nat0.Law.positive *)

Module incrementation. (* Nat0.Law.incrementation *)

(* Nat0.Law.incrementation.specification *)
Lemma specification : \forall (n : \Nat0), (\increment n) = (+ Nat.One) \add n.
Proof.
  intros n.
  match n with | | p end; quod idem est.
Qed.

(* Nat0.Law.incrementation.injectivity *)
Theorem injectivity : \forall {m : \Nat0} {n : \Nat0}, (\increment m) = (\increment n) -> m = n.
Proof.
  intros m n e.
  match m with | | p end; match n with | | q end; unfold (\increment _) in e; simpl e.
  - quod idem est.
  - let proof e' := positive.injectivity e.
    ex e' quodlibet.
  - let proof e' := positive.injectivity e.
    ex e' quodlibet.
  - let proof e' := Nat.Law.successor.injectivity (positive.injectivity e).
    leibniz e' in |- *.
    quod idem est.
Qed.

Module order. (* Nat0.Law.incrementation.order *)

(* Nat0.Law.incrementation.order.extensivity *)
Theorem extensivity : \forall (n : \Nat0), n < (\increment n).
Proof.
  intros n.
  unfold ( _ < _ ) in |- *.
  exists Nat.One.
  match n with | | p end; try? [quod idem est].
  ipso (congru Positive, (Nat.Law.addition.commutativity p Nat.One)).
Qed.

(* Nat0.Law.incrementation.order.positivity *)
Theorem positivity : \forall (n : \Nat0), 0 < (\increment n).
Proof.
  intros n.
  unfold ( _ < _ ) in |- *.
  match n with | | p end.
  - exists Nat.One.
    quod idem est.
  - exists (\increment p).
    quod idem est.
Qed.

End order. (* Nat0.Law.incrementation.order *)

End incrementation. (* Nat0.Law.incrementation *)

Module decrementation. (* Nat0.Law.decrementation *)

(* Nat0.Law.decrementation.retraction *)
Theorem retraction : \forall (n : \Nat0), \decrement (\increment n) = Some n.
Proof.
  intro n.
  match n with | | p end; quod idem est.
Qed.

(* Nat0.Law.decrementation.truncation *)
Theorem truncation : \decrement 0 = None.
Proof.
  quod idem est.
Qed.

Module saturating. (* Nat0.Law.decrementation.saturating *)

(* Nat0.Law.decrementation.saturating.retraction *)
Theorem retraction : \forall (n : \Nat0), decrement.saturating (\increment n) = n.
Proof.
  intro n.
  match n with | | p end; quod idem est.
Qed.

(* Nat0.Law.decrementation.saturating.truncation *)
Theorem truncation : decrement.saturating 0 = 0.
Proof.
  quod idem est.
Qed.

End saturating. (* Nat0.Law.decrementation.saturating *)

End decrementation. (* Nat0.Law.decrementation *)

Module addition. (* Nat0.Law.addition *)

(* Nat0.Law.addition.associativity *)
Theorem associativity
  : \forall (l : \Nat0) (m : \Nat0) (n : \Nat0),
    (l \add m) \add n = l \add (m \add n).
Proof.
  intros l m n.
  match l with | | l' end; try? [quod idem est].
  match m with | | m' end; try? [quod idem est].
  match n with | | n' end; try? [quod idem est].
  ipso (congru Positive, (Nat.Law.addition.associativity l' m' n')).
Qed.

(* Nat0.Law.addition.commutativity *)
Theorem commutativity
  : \forall (m : \Nat0) (n : \Nat0), m \add n = n \add m.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end; try? [quod idem est].
  ipso (congru Positive, (Nat.Law.addition.commutativity m' n')).
Qed.

Module left. (* Nat0.Law.addition.left *)

(* Nat0.Law.addition.left.identity *)
Theorem identity : \forall (n : \Nat0), 0 \add n = n.
Proof.
  intro n.
  quod idem est.
Qed.

(* Nat0.Law.addition.left.cancellation *)
Theorem cancellation
  : \forall {n : \Nat0} {m : \Nat0} {k : \Nat0},
      n \add m = n \add k -> m = k.
Proof.
  intros n m k.
  match n with | | n' end.
  - ut supra.
  - match m with | | m' end; match k with | | k' end.
    + intro e.
      quod idem est.
    + intro e.
      let proof e
        := symm (positive.injectivity e).
      leibniz
        (Nat.Law.addition.commutativity n' k') in e.
      let proof h
        := Nat.Law.addition.identity.absence k' n'.
      unfold (\neg _) in h.
      modus ponens h, e |- falso.
      ex falso quodlibet.
    + intro e.
      let proof e
        := positive.injectivity e.
      leibniz
        (Nat.Law.addition.commutativity n' m') in e.
      let proof h
        := Nat.Law.addition.identity.absence m' n'.
      unfold (\neg _) in h.
      modus ponens h, e |- falso.
      ex falso quodlibet.
    + intro e.
      let proof e
        := positive.injectivity e.
      let proof e
        := Nat.Law.addition.left.cancellation e.
      leibniz e in |- *.
      quod idem est.
Qed.

(* Nat0.Law.addition.left.commutativity *)
Lemma commutativity
  : \forall (l : \Nat0) (m : \Nat0) (n : \Nat0),
      l \add (m \add n) = m \add (l \add n).
Proof.
  intros l m n.
  euclid l \add (m \add n)
    = (m \add n) \add l per addition.commutativity l (m \add n)
    = m \add (n \add l) per addition.associativity m n l
    = m \add (l \add n) per addition.commutativity n l.
Qed.

End left. (* Nat0.Law.addition.left *)

Module right. (* Nat0.Law.addition.right *)

(* Nat0.Law.addition.right.identity *)
Theorem identity : \forall (n : \Nat0), n \add 0 = n.
Proof.
  intro n.
  leibniz (addition.commutativity n 0) in |- *.
  ipso (addition.left.identity n).
Qed.

(* Nat0.Law.addition.right.cancellation *)
Theorem cancellation
  : \forall {m : \Nat0} {k : \Nat0} {n : \Nat0},
      m \add n = k \add n -> m = k.
Proof.
  intros m k n e.
  leibniz (addition.commutativity m n) in e.
  leibniz (addition.commutativity k n) in e.
  ipso (addition.left.cancellation e).
Qed.

Module identity. (* Nat0.Law.addition.right.identity *)

(* Nat0.Law.addition.right.identity.absence *)
Lemma absence
  : \forall (m : \Nat0) (n : \Nat), \neg (m \add (+ n) = 0).
Proof.
  intros m n.
  unfold (\neg _) in |- *.
  match m with | | m' end; quod est absurdum.
Qed.

End identity. (* Nat0.Law.addition.right.identity *)

Module order. (* Nat0.Law.addition.right.order *)

(* Nat0.Law.addition.right.order.extensivity *)
Theorem extensivity
  : \forall (m : \Nat0) (n : \Nat0), n <= m \add n.
Proof.
  intros m n.
  unfold ( _ <= _ ) in |- *.
  match m with | | m' end.
  - ipso (Closure.Reflexive.Same (refl n)).
  - lemma facto : n < (+ m') \add n.
    {
      unfold ( _ < _ ) in |- *.
      exists m'.
      ipso (addition.commutativity n (+ m')).
    }
    ipso (Closure.Reflexive.Step facto).
Qed.

(* Nat0.Law.addition.right.order.positivity *)
Theorem positivity
  : \forall (n : \Nat0) (k : \Nat), 0 < n \add (+ k).
Proof.
  intros n k.
  unfold ( _ < _ ) in |- *.
  match n with | | n' end.
  - exists k.
    quod idem est.
  - exists (n' \add k).
    quod idem est.
Qed.

End order. (* Nat0.Law.addition.right.order *)

End right. (* Nat0.Law.addition.right *)

(* Nat0.Law.addition.identity *)
Theorem identity
  : \forall (n : \Nat0), (0 \add n = n) \Conjunction (n \add 0 = n).
Proof.
  intro n.
  divide et impera.
  - ipso (addition.left.identity n).
  - ipso (addition.right.identity n).
Qed.

(* Nat0.Law.addition.cancellativity *)
Theorem cancellativity
  : \forall (m : \Nat0) (n : \Nat0) (k : \Nat0),
    (m \add n = m \add k -> n = k) \Conjunction (m \add n = k \add n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m k n).
Qed.

(* Nat0.Law.addition.interchange *)
Theorem interchange
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0) (d : \Nat0),
      (a \add b) \add (c \add d) = (a \add c) \add (b \add d).
Proof.
  intros a b c d.
  euclid (a \add b) \add (c \add d)
    = a \add (b \add (c \add d)) per addition.associativity a b (c \add d)
    = a \add (c \add (b \add d)) per addition.left.commutativity b c d
    = (a \add c) \add (b \add d) per addition.associativity a c (b \add d).
Qed.

(* Nat0.Law.addition.conicality *)
Theorem conicality
  : \forall (m : \Nat0) (n : \Nat0), m \add n = 0 -> m = 0 \Conjunction n = 0.
Proof.
  intros m n e.
  match m with | | m' end; match n with | | n' end; try? [quod est absurdum].
  divide et impera; quod idem est.
Qed.

Module order. (* Nat0.Law.addition.order *)

Module strict. (* Nat0.Law.addition.order.strict *)

(* "Strict" names the order preserved, not a direction: a strictly monotone
 * function carries [<] to [<] (equality excluded), a monotone one [<=] to
 * [<=].
 *)
(* Nat0.Law.addition.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0), m < n -> k \add m < k \add n.
Proof.
  intros k m n h.
  unfold ( _ < _ ) in h.
  match h with | d e end.
  unfold ( _ < _ ) in |- *.
  exists d.
  leibniz (addition.associativity k m (+ d)) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

(* Nat0.Law.addition.order.strict.cancellation *)
Theorem cancellation
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0), k \add m < k \add n -> m < n.
Proof.
  intros k m n h.
  unfold ( _ < _ ) in h.
  match h with | d e end.
  leibniz (addition.associativity k m (+ d)) in e.
  unfold ( _ < _ ) in |- *.
  exists d.
  ipso (addition.left.cancellation e).
Qed.

End strict. (* Nat0.Law.addition.order.strict *)

(* Nat0.Law.addition.order.monotonicity *)
Theorem monotonicity
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0), m <= n -> k \add m <= k \add n.
Proof.
  intros k m n h.
  unfold ( _ <= _ ) in h.
  match h with | e | lt end.
  - leibniz e in |- *.
    unfold ( _ <= _ ) in |- *.
    ipso (Closure.Reflexive.Same (refl (k \add n))).
  - unfold ( _ <= _ ) in |- *.
    ipso (Closure.Reflexive.Step (addition.order.strict.monotonicity k m n lt)).
Qed.

(* Nat0.Law.addition.order.cancellation *)
Theorem cancellation
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0), k \add m <= k \add n -> m <= n.
Proof.
  intros k m n h.
  unfold ( _ <= _ ) in h |- *.
  match h with | same | smaller end.
  - ipso (Closure.Reflexive.Same (addition.left.cancellation same)).
  - ipso (Closure.Reflexive.Step (addition.order.strict.cancellation k m n smaller)).
Qed.

(* Both sums move up by the two gaps, the gap of [a \add b] below [c \add d] being their sum. *)
(* Nat0.Law.addition.order.accumulation *)
Theorem accumulation
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0) (d : \Nat0),
      a <= c -> b <= d -> a \add b <= c \add d.
Proof.
  intros a b c d hac hbd.
  unfold ( _ <= _ ) in hac, hbd |- *.
  match hac with | ac | ac end.
  - match hbd with | bd | bd end.
    + leibniz
        -> ac,
        -> bd
        in |- *.
      ipso (Closure.Reflexive.Same (refl (c \add d))).
    + leibniz ac in |- *.
      ipso (Closure.Reflexive.Step (addition.order.strict.monotonicity c b d bd)).
  - match hbd with | bd | bd end.
    + leibniz
        -> bd,
        -> (addition.commutativity a d),
        -> (addition.commutativity c d)
        in |- *.
      ipso (Closure.Reflexive.Step (addition.order.strict.monotonicity d a c ac)).
    + lemma strict : a \add b < c \add d.
      {
        unfold ( _ < _ ) in ac, bd |- *.
        match ac with | p ep end.
        match bd with | q eq end.
        exists (q \add p).
        lemma sum : Positive (q \add p) = Positive q \add Positive p.
        {
          quod idem est.
        }
        euclid a \add b \add Positive (q \add p)
          = a \add b \add (Positive q \add Positive p)   per sum
          = a \add b \add Positive q \add Positive p
              per addition.associativity (a \add b) (Positive q) (Positive p)
          = a \add (b \add Positive q)
            \add Positive p   per addition.associativity a b (Positive q)
          = a \add d \add Positive p                   per eq
          = d \add a \add Positive p                   per addition.commutativity a d
          = d
            \add (a \add Positive p)                 per addition.associativity d a
              (Positive p)
          = d \add c                                 per ep
          = c \add d                                 per addition.commutativity d c.
      }
      ipso (Closure.Reflexive.Step strict).
Qed.

End order. (* Nat0.Law.addition.order *)

End addition. (* Nat0.Law.addition *)

Module multiplication. (* Nat0.Law.multiplication *)

(* Nat0.Law.multiplication.commutativity *)
Theorem commutativity
  : \forall (m : \Nat0) (n : \Nat0), m \mul n = n \mul m.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end; try? [quod idem est].
  ipso (congru Positive, (Nat.Law.multiplication.commutativity m' n')).
Qed.

(* Nat0.Law.multiplication.associativity *)
Theorem associativity
  : \forall (l : \Nat0) (m : \Nat0) (n : \Nat0), (l \mul m) \mul n = l \mul (m \mul n).
Proof.
  intros l m n.
  match l with | | l' end; try? [quod idem est].
  match m with | | m' end; try? [quod idem est].
  match n with | | n' end; try? [quod idem est].
  ipso (congru Positive, (Nat.Law.multiplication.associativity l' m' n')).
Qed.

(* Nat0.Law.multiplication.annihilativity *)
Theorem annihilativity
  : \forall (n : \Nat0), (0 \mul n = 0) \Conjunction (n \mul 0 = 0).
Proof.
  intros n.
  divide et impera; try? [quod idem est].
  leibniz (multiplication.commutativity n 0) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.multiplication.integrality *)
Theorem integrality
  : \forall (m : \Nat0) (n : \Nat0), m \mul n = 0 -> m = 0 \Disjunction n = 0.
Proof.
  intros m n e.
  match m with | | m' end.
  - ipso ((refl 0) \disj _).
  - match n with | | n' end; try? [quod est absurdum].
    ipso (_ \disj (refl 0)).
Qed.

(* Nat0.Law.multiplication.interchange *)
Theorem interchange
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0) (d : \Nat0),
      (a \mul b) \mul (c \mul d) = (a \mul c) \mul (b \mul d).
Proof.
  intros a b c d.
  euclid (a \mul b) \mul (c \mul d)
    = a \mul (b \mul (c \mul d))   per multiplication.associativity a b (c \mul d)
    = a \mul ((b \mul c) \mul d)   per multiplication.associativity b c d
    = a \mul ((c \mul b) \mul d)   per multiplication.commutativity b c
    = a \mul (c \mul (b \mul d))   per multiplication.associativity c b d
    = (a \mul c) \mul (b \mul d)   per multiplication.associativity a c (b \mul d).
Qed.

Module left. (* Nat0.Law.multiplication.left *)

(* Nat0.Law.multiplication.left.identity *)
Lemma identity : \forall (n : \Nat0), (+ Nat.One) \mul n = n.
Proof.
  intros n.
  match n with | | n' end; quod idem est.
Qed.

(* Nat0.Law.multiplication.left.commutativity *)
Theorem commutativity : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0),
  a \mul (b \mul c) = b \mul (a \mul c).
Proof.
  intros a b c.
  euclid a \mul (b \mul c)
    = (a \mul b) \mul c   per multiplication.associativity a b c
    = (b \mul a) \mul c   per multiplication.commutativity a b
    = b \mul (a \mul c)   per multiplication.associativity b a c.
Qed.

(* A positive factor is [+ c], and [c \mul p = c \mul q] in [Nat] gives [p = q]. *)
(* Nat0.Law.multiplication.left.cancellation *)
Theorem cancellation
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0), 0 < k -> k \mul m = k \mul n -> m = n.
Proof.
  intros k m n h e.
  match k with | | c end.
  - match h with | d f end.
    ex f quodlibet.
  - match m with | | p end; match n with | | q end; try? [quod idem est | quod est absurdum].
    let proof g := positive.injectivity e.
    leibniz (Nat.Law.multiplication.left.cancellation g) in |- *.
    quod idem est.
Qed.

(* Nat0.Law.multiplication.left.doubling *)
Theorem doubling : \forall (n : \Nat0), (+ two) \mul n = n \add n.
Proof.
  intro n.
  match n with | | q end; quod idem est.
Qed.

Module distributivity. (* Nat0.Law.multiplication.left.distributivity *)

Module over. (* Nat0.Law.multiplication.left.distributivity.over *)

(* Nat0.Law.multiplication.left.distributivity.over.addition *)
Theorem addition
  : \forall (l : \Nat0) (m : \Nat0) (n : \Nat0),
      l \mul (m \add n) = (l \mul m) \add (l \mul n).
Proof.
  intros l m n.
  match l with | | l' end; try? [quod idem est].
  match m with | | m' end; try? [quod idem est].
  match n with | | n' end; try? [quod idem est].
  ipso (congru Positive, (Nat.Law.multiplication.left.distributivity.over.addition l' m' n')).
Qed.

End over. (* Nat0.Law.multiplication.left.distributivity.over *)

End distributivity. (* Nat0.Law.multiplication.left.distributivity *)

Module order. (* Nat0.Law.multiplication.left.order *)

Module strict. (* Nat0.Law.multiplication.left.order.strict *)

(* Nat0.Law.multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : \forall (k : \Nat) (m : \Nat0) (n : \Nat0),
      m < n -> (+ k) \mul m < (+ k) \mul n.
Proof.
  intros k m n h.
  unfold ( _ < _ ) in h.
  match h with | d e end.
  symm in e.
  unfold ( _ < _ ) in |- *.
  exists (k \mul d).
  match m with | | m' end.
  - leibniz e in |- *.
    quod idem est.
  - leibniz e in |- *.
    ipso (congru Positive, (Nat.Law.multiplication.left.distributivity.over.addition k m' d)).
Qed.

(* A zero factor or a zero [n] leaves nothing below [k \mul n]; for positive
 * [m] and [n] the order of [c \mul p] and [c \mul q] in [Nat] is that of [p] and [q].
 *)
(* Nat0.Law.multiplication.left.order.strict.cancellation *)
Theorem cancellation : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0), k \mul m < k \mul n -> m < n.
Proof.
  intros k m n l.
  match k with | | c end.
  - match l with | d e end.
    ex e quodlibet.
  - match m with | | p end; match n with | | q end.
    + match l with | d e end.
      ex e quodlibet.
    + ipso (positive.order.positivity q).
    + match l with | d e end.
      ex e quodlibet.
    + let proof u := modus aequans (positive.order.embedding (c \mul p) (c \mul q)), l.
      lemma below : (p < q)%n.
      {
        match (Nat.Law.order.strict.trichotomy p q) with | less | rest end.
        - ipso less.
        - match rest with | same | greater end.
          + leibniz same in u.
            ex (Nat.Law.order.strict.irreflexivity _ u) quodlibet.
          + let proof up := Nat.Law.multiplication.left.order.monotonicity c q p greater.
            ex (Nat.Law.order.strict.irreflexivity _ (Nat.Law.order.strict.transitivity u up))
              quodlibet.
      }
      ipso (modus aequans (positive.order.embedding p q), below).
Qed.

End strict. (* Nat0.Law.multiplication.left.order.strict *)

(* Nat0.Law.multiplication.left.order.monotonicity *)
Theorem monotonicity
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0), m <= n -> k \mul m <= k \mul n.
Proof.
  intros k m n h.
  unfold ( _ <= _ ) in h |- *.
  match h with | same | smaller end.
  - leibniz same in |- *.
    ipso (Closure.Reflexive.Same (refl (k \mul n))).
  - match k with | | c end.
    + match (multiplication.annihilativity m) with | zm _ end.
      match (multiplication.annihilativity n) with | zn _ end.
      leibniz
        -> zm,
        -> zn
        in |- *.
      ipso (Closure.Reflexive.Same (refl 0)).
    + ipso (Closure.Reflexive.Step (multiplication.left.order.strict.monotonicity c m n smaller)).
Qed.

(* Nat0.Law.multiplication.left.order.cancellation *)
Theorem cancellation
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0), 0 < k -> k \mul m <= k \mul n -> m <= n.
Proof.
  intros k m n h l.
  unfold ( _ <= _ ) in l |- *.
  match l with | same | less end.
  - ipso (Closure.Reflexive.Same (multiplication.left.cancellation k m n h same)).
  - ipso (Closure.Reflexive.Step (multiplication.left.order.strict.cancellation k m n less)).
Qed.

End order. (* Nat0.Law.multiplication.left.order *)

End left. (* Nat0.Law.multiplication.left *)

Module right. (* Nat0.Law.multiplication.right *)

(* Nat0.Law.multiplication.right.identity *)
Lemma identity : \forall (m : \Nat0), m \mul (+ Nat.One) = m.
Proof.
  intros m.
  match m with | | m' end; try? [quod idem est].
  ipso (congru Positive, (Nat.Law.multiplication.commutativity m' Nat.One)).
Qed.

(* Nat0.Law.multiplication.right.doubling *)
Theorem doubling : \forall (n : \Nat0), n \mul (+ two) = n \add n.
Proof.
  intro n.
  leibniz (multiplication.commutativity n (+ two)) in |- *.
  ipso (multiplication.left.doubling n).
Qed.

Module distributivity. (* Nat0.Law.multiplication.right.distributivity *)

Module over. (* Nat0.Law.multiplication.right.distributivity.over *)

(* Nat0.Law.multiplication.right.distributivity.over.addition *)
Theorem addition
  : \forall (l : \Nat0) (m : \Nat0) (n : \Nat0),
      (m \add n) \mul l = (m \mul l) \add (n \mul l).
Proof.
  intros l m n.
  euclid (m \add n) \mul l
    = l \mul (m \add n)          per multiplication.commutativity (m \add n) l
    = (l \mul m) \add (l \mul n) per multiplication.left.distributivity.over.addition l m n
    = (m \mul l) \add (l \mul n) per multiplication.commutativity l m
    = (m \mul l) \add (n \mul l) per multiplication.commutativity l n.
Qed.

End over. (* Nat0.Law.multiplication.right.distributivity.over *)

End distributivity. (* Nat0.Law.multiplication.right.distributivity *)

Module order. (* Nat0.Law.multiplication.right.order *)

(* Nat0.Law.multiplication.right.order.extensivity *)
Theorem extensivity
  : \forall (k : \Nat) (n : \Nat0), n <= (+ k) \mul n.
Proof.
  intros k n.
  unfold ( _ <= _ ) in |- *.
  match n with | | p end.
  - ipso (Closure.Reflexive.Same (refl 0)).
  - match k with | | k' end.
    + ipso (Closure.Reflexive.Same (refl (+ p))).
    + lemma facto
      : (+ p) < (+ Nat.Successor k') \mul (+ p).
      {
        unfold ( _ < _ ) in |- *.
        exists (k' \mul p).
        quod idem est.
      }
      ipso (Closure.Reflexive.Step facto).
Qed.

End order. (* Nat0.Law.multiplication.right.order *)

End right. (* Nat0.Law.multiplication.right *)

(* Nat0.Law.multiplication.identity *)
Theorem identity
  : \forall (n : \Nat0), ((+ Nat.One) \mul n = n) \Conjunction (n \mul (+ Nat.One) = n).
Proof.
  intros n.
  divide et impera.
  - ipso (multiplication.left.identity  n).
  - ipso (multiplication.right.identity n).
Qed.

Module distributivity. (* Nat0.Law.multiplication.distributivity *)

Module over. (* Nat0.Law.multiplication.distributivity.over *)

(* Nat0.Law.multiplication.distributivity.over.addition *)
Theorem addition
  : \forall (x : \Nat0) (y : \Nat0) (z : \Nat0),
      (x \mul (y \add z) = (x \mul y) \add (x \mul z))
        \Conjunction ((y \add z) \mul x = (y \mul x) \add (z \mul x)).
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

End over. (* Nat0.Law.multiplication.distributivity.over *)

End distributivity. (* Nat0.Law.multiplication.distributivity *)

End multiplication. (* Nat0.Law.multiplication *)

Module exponentiation. (* Nat0.Law.exponentiation *)

Module addition. (* Nat0.Law.exponentiation.addition *)

(* Nat0.Law.exponentiation.addition.homomorphism *)
Theorem homomorphism
  : \forall (m : \Nat0) (a : \Nat0) (b : \Nat0), m \pow (a \add b) = m \pow a \mul m \pow b.
Proof.
  lemma split
    : \forall (x : \Nat) (i : \Nat) (j : \Nat), (x \pow (i \add j) = x \pow i \mul x \pow j).
  {
    intros x i j.
    match i with | | i' by IH end by Nat.induction; try? [quod idem est].
    euclid x \pow (Nat.Successor i' \add j)
      = x \mul x \pow (i' \add j)         per definitionem
      = x \mul (x \pow i' \mul x \pow j) per IH
      = (x \mul x \pow i')
        \mul x \pow j per Nat.Law.multiplication.associativity x (x \pow i') (x \pow j)
      = x \pow Nat.Successor i' \mul x \pow j per definitionem.
  }
  intros m a b.
  match m with | | x end; match a with | | p end; match b with | | q end.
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
  - ipso (congru Positive, (Nat.Law.multiplication.right.identity (x \pow p))).
  - ipso (congru Positive, (split x p q)).
Qed.

End addition. (* Nat0.Law.exponentiation.addition *)

End exponentiation. (* Nat0.Law.exponentiation *)

Module order. (* Nat0.Law.order *)

Module strict. (* Nat0.Law.order.strict *)

(* Nat0.Law.order.strict.irreflexivity *)
Theorem irreflexivity : \forall (n : \Nat0), \neg (n < n).
Proof.
  intros n.
  intro h.
  unfold ( _ < _ ) in h.
  match h with | k e end.
  match n with | | n' end; try? [quod est absurdum].
  let proof e
    := positive.injectivity e.
  leibniz
    (Nat.Law.addition.commutativity n' k) in e.
  let proof i
    := Nat.Law.addition.identity.absence k n'.
  unfold (\neg _) in i.
  modus ponens i, e |- falso.
  ex falso quodlibet.
Qed.

(* Nat0.Law.order.strict.transitivity *)
Theorem transitivity
  : \forall {l : \Nat0} {m : \Nat0} {n : \Nat0}, l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  unfold ( _ < _ ) in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  unfold ( _ < _ ) in |- *.
  exists (k1 \add k2).
  symm in e1, e2.
  leibniz
    -> e2,
    -> e1
    in |- *.
  leibniz (addition.associativity l (+ k1) (+ k2)) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.order.strict.distinction *)
Theorem distinction : \forall {m : \Nat0} {n : \Nat0}, m < n -> \neg (m = n).
Proof.
  intros m n s.
  intro e.
  leibniz e in s.
  ex (order.strict.irreflexivity n s) quodlibet.
Qed.


(* Nat0.Law.order.strict.trichotomy *)
Theorem trichotomy
  : \forall (m : \Nat0) (n : \Nat0), (m < n) \Disjunction (m = n) \Disjunction (n < m).
Proof.
  intros m n.
  match m with | Zero | Positive p end; match n with | Zero | Positive q end.
  - ipso (_ \disj ((refl 0) \disj _)).
  - lemma facto : 0 < + q.
    {
      unfold ( _ < _ ) in |- *.
      exists q.
      quod idem est.
    }
    disj facto, _.
  - lemma facto : 0 < + p.
    {
      unfold ( _ < _ ) in |- *.
      exists p.
      quod idem est.
    }
    ipso (_ \disj (_ \disj facto)).
  - match (Nat.Law.order.strict.trichotomy p q) : Disjunction with
    | introduction_left less | introduction_right rest
    end.
    + disj (modus aequans (positive.order.embedding p q), less), _.
    + match rest : Disjunction with | introduction_left same | introduction_right greater end.
      * leibniz same in |- *.
        ipso (_ \disj ((refl (+ q)) \disj _)).
      * ipso (_ \disj (_ \disj (modus aequans (positive.order.embedding q p), greater))).
Qed.

(* Nat0.Law.order.strict.reflection *)
Theorem reflection
  : \forall (m : \Nat0) (n : \Nat0), less_than m n = true \Biconditional m < n.
Proof.
  intros m n.
  match m with | Zero | Positive p end; match n with | Zero | Positive q end;
    unfold less_than in |- *.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      ex (order.strict.irreflexivity 0 h) quodlibet.
  - divide et impera.
    + intro e.
      unfold ( _ < _ ) in |- *.
      exists q.
      quod idem est.
    + intro h.
      quod idem est.
  - divide et impera.
    + quod est absurdum.
    + intro h.
      unfold ( _ < _ ) in h.
      match h : Exists with | introduction k e end.
      ex e quodlibet.
  - let proof r := Ordered.reflection p q.
    let proof s := positive.order.embedding p q.
    divide et impera.
    + intro c.
      ipso (modus aequans s, (modus aequans r, c)).
    + intro h.
      ipso (modus aequans r, (modus aequans s, h)).
Qed.

End strict. (* Nat0.Law.order.strict *)

(* Nat0.Law.order.discreteness *)
Theorem discreteness
  : \forall (m : \Nat0) (n : \Nat0),
      m < n \add (+ Nat.One) \Biconditional m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    unfold ( _ < _ )  in h.
    unfold ( _ <= _ ) in |- *.
    match h with | k e end.
    match k with | | k' end.
    + ipso (Closure.Reflexive.Same (addition.right.cancellation e)).
    + lemma facto : m < n.
      {
        unfold ( _ < _ ) in |- *.
        exists k'.
        let proof e
          : m \add ((+ Nat.One) \add (+ k')) = n \add (+ Nat.One)
          := e.
        leibniz (addition.commutativity (+ Nat.One) (+ k')) in e.
        leibniz (symm (addition.associativity m (+ k') (+ Nat.One))) in e.
        ipso (addition.right.cancellation e).
      }
      ipso (Closure.Reflexive.Step facto).
  - intro h.
    unfold ( _ <= _ ) in h.
    unfold ( _ < _ )  in |- *.
    match h with | e | lt end.
    + exists Nat.One.
      leibniz e in |- *.
      quod idem est.
    + unfold ( _ < _ ) in lt.
      match lt with | k e end.
      exists (Nat.Successor k).
      lemma facto
      : m \add ((+ Nat.One) \add (+ k)) = n \add (+ Nat.One).
      {
        euclid m \add ((+ Nat.One) \add (+ k))
          = m \add ((+ k) \add (+ Nat.One)) per addition.commutativity (+ Nat.One) (+ k)
          = (m \add (+ k)) \add (+ Nat.One) per addition.associativity m (+ k) (+ Nat.One)
          = n \add (+ Nat.One)               per e.
      }
      ipso facto.
Qed.

(* Doubling keeps a strict order with one to spare: below [n \add n] there is
 * room for the successor of [m \add m].
 *)
(* Nat0.Law.order.doubling *)
Theorem doubling : \forall (m : \Nat0) (n : \Nat0), m < n -> (\increment (m \add m)) < n \add n.
Proof.
  intros m n h.
  lemma raised : (\increment m) < n \add (+ Nat.One).
  {
    leibniz
      -> (incrementation.specification m),
      -> (addition.commutativity n (+ Nat.One))
      in |- *.
    ipso (addition.order.strict.monotonicity (+ Nat.One) m n h).
  }
  let proof step := modus aequans (order.discreteness (\increment m) n), raised.
  lemma split : \increment (m \add m) = m \add (\increment m).
  {
    leibniz?
      (incrementation.specification (m \add m)),
      (incrementation.specification m),
      (addition.associativity (+ Nat.One) m m)
      in |- *.
    ipso (addition.commutativity ((+ Nat.One) \add m) m).
  }
  leibniz split in |- *.
  let proof upper := addition.order.strict.monotonicity n m n h.
  leibniz (addition.commutativity n m) in upper.
  unfold ( _ <= _ ) in step.
  match step with | same | smaller end.
  - leibniz same in |- *.
    ipso upper.
  - let proof facto
      := order.strict.transitivity
          (addition.order.strict.monotonicity m (\increment m) n smaller)
          upper.
    ipso facto.
Qed.

(* Nat0.Law.order.bottom *)
Theorem bottom : \forall (n : \Nat0), 0 <= n.
Proof.
  intros n.
  match n with | | p end.
  - ipso (Closure.Reflexive.Same (refl 0)).
  - lemma facto : 0 < (+ p).
    {
      unfold Proposition.LessThan in |- *.
      exists p.
      quod idem est.
    }
    ipso (Closure.Reflexive.Step facto).
Qed.

(* A gap of one closes the order, a wider gap leaves [m \add 1] below [n]. *)
(* Nat0.Law.order.succession *)
Theorem succession
  : \forall (m : \Nat0) (n : \Nat0), m < n -> m \add (+ Nat.One) <= n.
Proof.
  intros m n h.
  unfold Proposition.LessThan in h.
  match h with | k e end.
  unfold ( _ <= _ ) in |- *.
  match k with | One | Successor k' end.
  - ipso (Closure.Reflexive.Same e).
  - lemma facto : m \add (+ Nat.One) < n.
    {
      unfold Proposition.LessThan in |- *.
      exists k'.
      lemma successor : (+ Nat.One) \add (+ k') = + (Nat.Successor k').
      {
        quod idem est.
      }
      leibniz
        -> (addition.associativity m (+ Nat.One) (+ k')),
        -> &successor
        in |- *.
      ipso e.
    }
    ipso (Closure.Reflexive.Step facto).
Qed.

Module positional. (* Nat0.Law.order.positional *)

(* [k \mul q \add r] stays below [k \mul (q \add 1)], which is at most [k \mul b]. *)
(* Nat0.Law.order.positional.boundedness *)
Theorem boundedness
  : \forall (k : \Nat0) (q : \Nat0) (b : \Nat0) (r : \Nat0),
      q < b -> r < k -> k \mul q \add r < k \mul b.
Proof.
  intros k q b r hq hr.
  let proof step := addition.order.strict.monotonicity (k \mul q) r k hr.
  match (multiplication.distributivity.over.addition k q (+ Nat.One)) with | spread _ end.
  leibniz (multiplication.right.identity k) in spread.
  leibniz (symm spread) in step.
  let proof next
    :=
      multiplication.left.order.monotonicity k (q \add (+ Nat.One)) b
        (order.succession q b hq).
  match next with | same | smaller end.
  - leibniz same in step.
    ipso step.
  - ipso (order.strict.transitivity step smaller).
Qed.

(* Nat0.Law.order.positional.monotonicity *)
Theorem monotonicity
  : \forall (k : \Nat0) (q1 : \Nat0) (r1 : \Nat0) (q2 : \Nat0) (r2 : \Nat0),
      q1 < q2 -> r1 < k -> k \mul q1 \add r1 < k \mul q2 \add r2.
Proof.
  intros k q1 r1 q2 r2 hq hr.
  let proof below := order.positional.boundedness k q1 q2 r1 hq hr.
  let proof wider := addition.right.order.extensivity r2 (k \mul q2).
  leibniz (addition.commutativity r2 (k \mul q2)) in wider.
  match wider with | same | larger end.
  - leibniz same in below.
    ipso below.
  - ipso (order.strict.transitivity below larger).
Qed.

End positional. (* Nat0.Law.order.positional *)

End order. (* Nat0.Law.order *)

Module equality. (* Nat0.Law.equality *)

(* Nat0.Law.equality.reflection *)
Theorem reflection
  : \forall (m : \Nat0) (n : \Nat0), equal_to m n = true \Biconditional m = n.
Proof.
  intros m n.
  match m with | Zero | Positive p end; match n with | Zero | Positive q end;
    unfold equal_to in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; quod est absurdum.
  - divide et impera; quod est absurdum.
  - let proof r := Setoid.Decidable.reflection p q.
    divide et impera.
    + intro c.
      leibniz (modus aequans r, c) in |- *.
      quod idem est.
    + intro e.
      ipso (modus aequans r, (positive.injectivity e)).
Qed.

End equality. (* Nat0.Law.equality *)

End Law1. (* Nat0.Law *)
Import Law1.

Module order. (* Nat0.order *)

Module strict. (* Nat0.order.strict *)

Module zero. (* Nat0.order.strict.zero *)

(* Nat0.order.strict.zero.accessibility *)
Lemma accessibility : Accessible (<) 0.
Proof.
  lemma below
  : \forall (y : \Nat0), (y < 0) -> Accessible (<) y.
  {
    intros y h.
    match h with | k e end.
    match y with
    |
    | q
    end; ex e quodlibet.
  }
  ipso (Accessible.introduction below).
Defined.

End zero. (* Nat0.order.strict.zero *)

(* Every [Accessible.introduction] below is built outright, never carried
 * along an equation that a lemma proves, and the proof ends in [Defined]:
 * a descent on [<] then reduces in Rocq, the facts about [<] it passes on
 * being only ever handed along, never taken apart.
 *)
(* Nat0.order.strict.wellfoundedness *)
Theorem wellfoundedness : \forall (n : \Nat0), Accessible (<) n.
Proof.
  lemma empty : \forall (z : \Nat0) (y : \Nat0), z < y -> y < (+ Nat.One) -> \Falsum.
  {
    intros z y s h.
    unfold ( _ < _ ) in s, h.
    match s with | k1 e1 end.
    match h with | k2 e2 end.
    match y with | | q end.
    - match z with | | z' end; ex e1 quodlibet.
    - let proof falso := positive.injectivity e2.
      match q with | | q' end; ex falso quodlibet.
  }
  lemma narrowing
    : \forall (z : \Nat0) (y : \Nat0) (p : \Nat), z < y -> y < (+ Nat.Successor p) -> z < (+ p).
  {
    intros z y p s h.
    unfold ( _ < _ ) in h.
    match h with | k e end.
    match y with | | q end.
    - unfold ( _ < _ ) in s.
      match s with | k' e' end.
      match z with | | z' end; ex e' quodlibet.
    - let proof e := positive.injectivity e.
      leibniz (Nat.Law.addition.commutativity q k) in e.
      match k with | | k' end.
      + let proof e := Nat.Law.successor.injectivity e.
        leibniz e in s.
        ipso s.
      + let proof e : k' \add q = p := Nat.Law.successor.injectivity e.
        lemma smaller : (+ q) < (+ p).
        {
          unfold ( _ < _ ) in |- *.
          exists k'.
          leibniz (Nat.Law.addition.commutativity k' q) in e.
          ipso (congru Positive, e).
        }
        ipso (order.strict.transitivity s smaller).
  }
  lemma below : \forall (p : \Nat) (y : \Nat0), y < (+ p) -> Accessible (<) y.
  {
    intro p.
    match p with | | p' by IH end by Nat.induction.
    - intros y h.
      let proof facto
        := Accessible.introduction
            (\fun (z : \Nat0) (s : z < y) .
              match empty z y s h return Accessible (<) z with end).
      ipso facto.
    - intros y h.
      let proof facto
        := Accessible.introduction
            (\fun (z : \Nat0) (s : z < y) . IH z (narrowing z y p' s h)).
      ipso facto.
  }
  intros n.
  match n with | | p end.
  - ipso order.strict.zero.accessibility.
  - let proof facto := Accessible.introduction (\fun (z : \Nat0) (s : z < (+ p)) . below p z s).
    ipso facto.
Defined.

End strict. (* Nat0.order.strict *)

End order. (* Nat0.order *)

#[export]
Instance Nat0_comparable
  : Comparable \Nat0 :=
  {| Setoid.Decidable.equal_to   := equal_to
   ; Setoid.Decidable.reflection := equality.reflection |}.

#[export]
Instance Nat0_hash
  : Hash \Nat0 :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

#[export]
Instance Nat0_ordered
  : Ordered (<) :=
  {| Ordered.precedes      := less_than
   ; Ordered.reflection    := order.strict.reflection
   ; Ordered.irreflexivity := order.strict.irreflexivity
   ; Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.trichotomy    := order.strict.trichotomy |}.

(* Nat0.sub *)
(* [\Nat0 -> \Nat0 -> Option \Nat0] *)
Definition sub := \fun (m : \Nat0) (n : \Nat0) .
  match (n \precedes_or_equal_to m) with
  | true  => Some (sub.saturating m n)
  | false => None
  end.

#[export]
Instance Nat0_sub
  : Sub \Nat0 \Nat0 (Option \Nat0) :=
  {| Sub.sub := sub |}.

(* Euclidean division of a positive by a positive, by walking the dividend
 * down: each step adds one to the remainder, and the quotient goes up when
 * the remainder reaches the divisor. The divisor is a [Nat], so it is never
 * zero. The result is the pair of quotient and remainder.
 *)

Module divide. (* Nat0.divide *)

Module euclidean. (* Nat0.divide.euclidean *)

(* [\Nat -> \Nat -> \Nat0 \Product \Nat0] *)
(* Nat0.divide.euclidean.nat *)
Fixpoint nat (dividend : \Nat) (divisor : \Nat) : \Nat0 \Product \Nat0 :=
  match dividend with
  | Nat.One =>
      match divisor with
      | Nat.One         => ((+ Nat.One) \product 0)
      | Nat.Successor _ => (0 \product (+ Nat.One))
      end
  | Nat.Successor dividend' =>
      match nat dividend' divisor with
      | (quotient \product remainder) =>
          match ((\increment remainder) == (+ divisor)) with
          | true  => ((\increment quotient) \product 0)
          | false => (quotient \product (\increment remainder))
          end
      end
  end.

End euclidean. (* Nat0.divide.euclidean *)

(* Zero is the one dividend [divide.euclidean.nat] cannot take, and it is handled here so
 * that [divide] and [modulo] are projections and nothing else.
 *)
(* Nat0.divide.euclidean *)
(* [\Nat0 -> \Nat -> \Nat0 \Product \Nat0] *)
Definition euclidean := \fun (n : \Nat0) (divisor : \Nat) .
  match n with
  | 0          => (0 \product 0)
  | + dividend => divide.euclidean.nat dividend divisor
  end.

End divide. (* Nat0.divide *)

(* Nat0.divide *)
(* [\Nat0 -> \Nat -> \Nat0] *)
Definition divide := \fun (n : \Nat0) (divisor : \Nat) . \pi_1 (divide.euclidean n divisor).

#[export]
Instance Nat0_div
  : Div \Nat0 \Nat \Nat0 :=
  {| Div.div := divide |}.

(* Nat0.modulo *)
(* [\Nat0 -> \Nat -> \Nat0] *)
Definition modulo := \fun (n : \Nat0) (divisor : \Nat) . \pi_2 (divide.euclidean n divisor).

#[export]
Instance Nat0_modulo
  : Modulo \Nat0 \Nat \Nat0 :=
  {| Modulo.modulo := modulo |}.

Module append. (* Nat0.append *)

(* [n] with [bit] written after its lowest bit: [2n], or [2n \add 1] when [bit]
 * is [true].
 *)
(* Nat0.append.bit *)
(* [\Bool -> \Nat0 -> \Nat0] *)
Definition bit := \fun (bit : \Bool) (n : \Nat0) .
  match bit with
  | true  => \increment (n \add n)
  | false => n \add n
  end.

End append. (* Nat0.append *)

(* [n] with its lowest bit dropped. *)
(* Nat0.halve *)
(* [\Nat0 -> \Nat0] *)
Definition halve := \fun (n : \Nat0) . n \div two.

Module shift. (* Nat0.shift *)

(* [n] with [k] 0s appended, [n \mul 2 \pow k]. *)
(* Nat0.shift.left *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition left := \fun (n : \Nat0) (k : \Nat0) . n \mul (+ two) \pow k.

(* [n] with its [k] lowest bits dropped. *)
(* Nat0.shift.right *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition right := \fun (n : \Nat0) (k : \Nat0) .
  match k with
  | 0    => n
  | + k' => n \div (two \pow k')
  end.

End shift. (* Nat0.shift *)

(* [divides d n] decides [Proposition.Divides d n]: zero divides zero alone, and a
 * positive [d] divides [n] when it leaves no remainder.
 *)
(* Nat0.divides *)
(* [\Nat0 -> \Nat0 -> \Bool] *)
Definition divides := \fun (d : \Nat0) (n : \Nat0) .
  match d with
  | 0   => (n == 0)
  | + p => ((n \modulo p) == 0)
  end.

Module Euclid. (* Nat0.Euclid *)

Module avec. (* Nat0.Euclid.avec *)

(* Euclid's algorithm with fuel, so that it is structural and evaluates: each
 * call strips a [Successor]. From [gcd] the second argument never exceeds the
 * fuel, so at fuel [One] it is [+ One], and [+ q] is the right answer there.
 *)
(* Nat0.Euclid.avec.fuel *)
(* [\Nat -> \Nat0 -> \Nat0 -> \Nat0] *)
Fixpoint fuel (bound : \Nat) (a : \Nat0) (b : \Nat0) : \Nat0 :=
  match b with
  | 0   => a
  | + q =>
      match bound with
      | Nat.One          => + q
      | Nat.Successor f' => fuel f' (+ q) (a \modulo q)
      end
  end.

End avec. (* Nat0.Euclid.avec *)

End Euclid. (* Nat0.Euclid *)

(* Greatest Common Divisor, [b]'s own magnitude serving as the fuel. *)
(* Nat0.gcd *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition gcd := \fun (a : \Nat0) (b : \Nat0) .
  match b with
  | 0   => a
  | + q => Euclid.avec.fuel q a (+ q)
  end.

(* Least Common Multiple, [a] times [b] divided by their [gcd], and [0] when both are [0]. *)
(* Nat0.lcm *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition lcm := \fun (a : \Nat0) (b : \Nat0) .
  match gcd a b with
  | 0   => 0
  | + g => a \mul (b \div g)
  end.

(* Trial division: whether one of the divisors [2] to [d \add 1] divides [n]. *)
(* Nat0.trial *)
(* [\Nat0 -> \Nat -> \Bool] *)
Fixpoint trial (n : \Nat0) (d : \Nat) : \Bool :=
  match d with
  | Nat.One          => divides (+ two) n
  | Nat.Successor d' => (divides (+ (Nat.Successor d)) n) \or (trial n d')
  end.

Module test. (* Nat0.test *)

(* Nat0.test.even *)
(* [\Nat0 -> \Bool] *)
Definition even := \fun (n : \Nat0) . divides (+ two) n.

(* Nat0.test.odd *)
(* [\Nat0 -> \Bool] *)
Definition odd := \fun (n : \Nat0) . ((n \modulo two) == (+ Nat.One)).

(* Bit [i] of [n], [true] for 1, counted from 0 at the lowest bit. *)
(* Nat0.test.bit *)
(* [\Nat0 -> \Nat0 -> \Bool] *)
Definition bit := \fun (n : \Nat0) (i : \Nat0) . test.odd (shift.right n i).

(* Nat0.test.coprime *)
(* [\Nat0 -> \Nat0 -> \Bool] *)
Definition coprime := \fun (a : \Nat0) (b : \Nat0) . ((gcd a b) == (+ Nat.One)).

(* [d \add 2] is prime when none of [2] to [d \add 1] divides it. *)
(* Nat0.test.prime *)
(* [\Nat0 -> \Bool] *)
Definition prime := \fun (n : \Nat0) .
  match n with
  | 0                                   => false
  | + Nat.One                           => false
  | + (Nat.Successor Nat.One)           => true
  | + (Nat.Successor (Nat.Successor d)) => \not (trial n d)
  end.

(* Nat0.test.composite *)
(* [\Nat0 -> \Bool] *)
Definition composite := \fun (n : \Nat0) .
  match n with
  | 0                                   => false
  | + Nat.One                           => false
  | + (Nat.Successor Nat.One)           => false
  | + (Nat.Successor (Nat.Successor d)) => trial n d
  end.

End test. (* Nat0.test *)

(* The operations that make one number out of two. *)
Module combine. (* Nat0.combine *)

Module bitwise. (* Nat0.combine.bitwise *)

(* What stands for the bits of [n] above the highest bit of [m]: [n] itself
 * where [keep] holds, and [0] where it does not.
 *)
(* Nat0.combine.bitwise.rest *)
(* [\Bool -> \Nat0 -> \Nat0] *)
Definition rest := \fun (keep : \Bool) (n : \Nat0) .
  match keep with
  | true  => n
  | false => 0
  end.

(* [op] on the bits of [m] and [n], from the lowest, one step for each unit
 * of [bound]; the last step takes [m] to have no bit above its lowest, so
 * the answer is right once [m] is at most [bound]. [and], [or] and [xor] are
 * this one function at three operations of [Bool].
 *)
(* Nat0.combine.bitwise.with_fuel *)
(* [(\Bool -> \Bool -> \Bool) -> \Bool -> \Nat -> \Nat0 -> \Nat0 -> \Nat0] *)
#[local]
Fixpoint with_fuel (op : \Bool -> \Bool -> \Bool) (keep : \Bool) (bound : \Nat)
  (m : \Nat0) (n : \Nat0) : \Nat0 :=
  match m with
  | 0   => combine.bitwise.rest keep n
  | + _ =>
      match bound with
      | Nat.One =>
          append.bit (op (test.bit m 0) (test.bit n 0)) (combine.bitwise.rest keep (halve n))
      | Nat.Successor bound' =>
          append.bit (op (test.bit m 0) (test.bit n 0))
            (with_fuel op keep bound' (halve m) (halve n))
      end
  end.

End bitwise. (* Nat0.combine.bitwise *)

(* [m] and [n] read as binary numbers: bit [i] of the answer is [op] on bit
 * [i] of [m] and bit [i] of [n] up to the highest bit of [m], and bit [i] of
 * [combine.bitwise.rest keep n] above it.
 *)
(* Nat0.combine.bitwise *)
(* [(\Bool -> \Bool -> \Bool) -> \Bool -> \Nat0 -> \Nat0 -> \Nat0] *)
Definition bitwise
  := \fun (op : \Bool -> \Bool -> \Bool) (keep : \Bool) (m : \Nat0) (n : \Nat0) .
  combine.bitwise.with_fuel op keep (successor m) m n.

End combine. (* Nat0.combine *)

Module and. (* Nat0.and *)

Module avec. (* Nat0.and.avec *)

(* Each bit the [and] of the two; no bit of [n] stays above the highest
 * bit of [m].
 *)
(* Nat0.and.avec.fuel *)
(* [\Nat -> \Nat0 -> \Nat0 -> \Nat0] *)
Definition fuel := combine.bitwise.with_fuel (\and) false.

End avec. (* Nat0.and.avec *)

End and. (* Nat0.and *)

(* [m] and [n] bit by bit, [m \add 1] serving as the fuel. *)
(* Nat0.and *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition and := \fun (m : \Nat0) (n : \Nat0) . and.avec.fuel (successor m) m n.

#[export]
Instance Nat0_and
  : And \Nat0 \Nat0 \Nat0 :=
  {| And.and := and |}.

Module or. (* Nat0.or *)

Module avec. (* Nat0.or.avec *)

(* As [and.avec.fuel], each bit the [or] of the two. *)
(* Nat0.or.avec.fuel *)
(* [\Nat -> \Nat0 -> \Nat0 -> \Nat0] *)
Definition fuel := combine.bitwise.with_fuel (\or) true.

End avec. (* Nat0.or.avec *)

End or. (* Nat0.or *)

(* Nat0.or *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition or := \fun (m : \Nat0) (n : \Nat0) . or.avec.fuel (successor m) m n.

#[export]
Instance Nat0_or
  : Or \Nat0 \Nat0 \Nat0 :=
  {| Or.or := or |}.

Module xor. (* Nat0.xor *)

Module avec. (* Nat0.xor.avec *)

(* As [and.avec.fuel], each bit the [xor] of the two. *)
(* Nat0.xor.avec.fuel *)
(* [\Nat -> \Nat0 -> \Nat0 -> \Nat0] *)
Definition fuel := combine.bitwise.with_fuel (\xor) true.

End avec. (* Nat0.xor.avec *)

End xor. (* Nat0.xor *)

(* Nat0.xor *)
(* [\Nat0 -> \Nat0 -> \Nat0] *)
Definition xor := \fun (m : \Nat0) (n : \Nat0) . xor.avec.fuel (successor m) m n.

#[export]
Instance Nat0_xor
  : Xor \Nat0 \Nat0 \Nat0 :=
  {| Xor.xor := xor |}.

(* The pair of Fibonacci numbers [p] and [p \add 1], each step from the one
 * before, so that [p] steps compute both where the recurrence written out
 * would branch twice at every step.
 *)
(* Nat0.fibonacci_pair *)
(* [\Nat -> \Nat0 \Product \Nat0] *)
Fixpoint fibonacci_pair (p : \Nat) : \Nat0 \Product \Nat0 :=
  match p with
  | Nat.One          => ((+ Nat.One) \product (+ Nat.One))
  | Nat.Successor p' =>
      let r := fibonacci_pair p' in
      ((\pi_2 r) \product (\pi_1 r \add \pi_2 r))
  end.

(* The Fibonacci numbers, from [fibonacci 0 = 0] and [fibonacci 1 = 1]. *)
(* Nat0.fibonacci *)
(* [\Nat0 -> \Nat0] *)
Definition fibonacci := \fun (n : \Nat0) .
  match n with
  | 0   => 0
  | + p => \pi_1 (fibonacci_pair p)
  end.

Module gcd. (* Nat0.gcd *)

(* [gcd] with its [+] taken off. [gcd a (+ q)] is never [0], so the [0] arm
 * is never taken; it answers [Nat.One], not [q], so that the arm reads the
 * same whatever the arguments, which [recurrence] needs.
 *)
(* [\Nat0 -> \Nat -> \Nat] *)
(* Nat0.gcd.nat *)
Definition nat := \fun (a : \Nat0) (q : \Nat) .
  match gcd a (+ q) with
  | 0   => Nat.One
  | + g => g
  end.

End gcd. (* Nat0.gcd *)

Module Law2. (* Nat0.Law *)

Module comparison. (* Nat0.Law.comparison *)

Module right. (* Nat0.Law.comparison.right *)

(* A positive factor on the right of both sides leaves a comparison as it is. *)
(* Nat0.Law.comparison.right.scaling *)
Theorem scaling
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat),
      ((a \mul (+ c)) <=> (b \mul (+ c))) = (a <=> b).
Proof.
  intros a b c.
  lemma scaled : \forall (x : \Nat0) (y : \Nat0), x < y -> x \mul (+ c) < y \mul (+ c).
  {
    intros x y h.
    let proof g := multiplication.left.order.strict.monotonicity c x y h.
    leibniz
      -> (multiplication.commutativity (+ c) x),
      -> (multiplication.commutativity (+ c) y)
      in g.
    ipso g.
  }
  let proof strict := Ordered.Law.comparison.strict.specification (A := \Nat0).
  let proof greater := Ordered.Law.comparison.strict.transposition.specification (A := \Nat0).
  match (a <=> b) with | Less | Equal | Greater end |- k.
  - let proof l := modus aequans (strict a b), k.
    ipso (modus aequans (strict (a \mul (+ c)) (b \mul (+ c))), (scaled a b l)).
  - leibniz (modus aequans (Ordered.Law.comparison.equality.specification a b), k) in |- *.
    ipso (Ordered.Law.comparison.reflexivity (b \mul (+ c))).
  - let proof g := modus aequans (greater a b), k.
    ipso (modus aequans (greater (a \mul (+ c)) (b \mul (+ c))), (scaled b a g)).
Qed.

End right. (* Nat0.Law.comparison.right *)

End comparison. (* Nat0.Law.comparison *)

Module maximum. (* Nat0.Law.maximum *)

Module left. (* Nat0.Law.maximum.left *)

(* Nat0.Law.maximum.left.identity *)
Lemma identity : \forall (n : \Nat0), \max 0 n = n.
Proof.
  intros n.
  unfold (\max) in |- *.
  match n with | | n' end; quod idem est.
Qed.

End left. (* Nat0.Law.maximum.left *)

Module right. (* Nat0.Law.maximum.right *)

(* Nat0.Law.maximum.right.identity *)
Lemma identity : \forall (n : \Nat0), \max n 0 = n.
Proof.
  intros n.
  let proof swap
    : \max n 0 = \max 0 n
    := Ordered.Law.maximum.commutativity n 0.
  leibniz swap in |- *.
  ipso (maximum.left.identity n).
Qed.

End right. (* Nat0.Law.maximum.right *)

(* Nat0.Law.maximum.identity *)
Theorem identity
  : \forall (n : \Nat0), (\max 0 n = n) \Conjunction (\max n 0 = n).
Proof.
  intros n.
  divide et impera.
  - ipso (maximum.left.identity  n).
  - ipso (maximum.right.identity n).
Qed.

End maximum. (* Nat0.Law.maximum *)

Module minimum. (* Nat0.Law.minimum *)

Module left. (* Nat0.Law.minimum.left *)

(* Nat0.Law.minimum.left.annihilation *)
Lemma annihilation : \forall (n : \Nat0), \min 0 n = 0.
Proof.
  intros n.
  unfold (\min) in |- *.
  match n with | | n' end; quod idem est.
Qed.

Module distributivity. (* Nat0.Law.minimum.left.distributivity *)

(* Nat0.Law.minimum.left.distributivity.addition *)
Theorem addition
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0),
      k \add (\min) m n = \min (k \add m) (k \add n).
Proof.
  intros k m n.
  let proof spec
    := Ordered.Law.minimum.specification (A := \Nat0).
  let proof totality
    := Closure.Reflexive.Law.totality m n.
  match totality with | h | h end.
  -
    let proof e1
      : \min m n = m
      := modus aequans (spec m n), h.
    leibniz e1 in |- *.
    let proof law1 := Ordered.Law.minimum.specification (k \add m) (k \add n).
    let proof e2
      : \min (k \add m) (k \add n) = k \add m
      := modus aequans law1, (addition.order.monotonicity k m n h).
    leibniz e2 in |- *.

    quod idem est.
  -
    let proof c1
      : \min m n = \min n m
      := Ordered.Law.minimum.commutativity m n.
    let proof c2
      : \min (k \add m) (k \add n) = \min (k \add n) (k \add m)
      := Ordered.Law.minimum.commutativity (k \add m) (k \add n).
    leibniz c1 in |- *.
    leibniz c2 in |- *.

    let proof e1
      : \min n m = n
      := modus aequans (spec n m), h.
    leibniz e1 in |- *.
    let proof law2 := Ordered.Law.minimum.specification (k \add n) (k \add m).
    let proof e2
      : \min (k \add n) (k \add m) = k \add n
      := modus aequans law2, (addition.order.monotonicity k n m h).
    leibniz e2 in |- *.

    quod idem est.
Qed.

End distributivity. (* Nat0.Law.minimum.left.distributivity *)

End left. (* Nat0.Law.minimum.left *)

Module right. (* Nat0.Law.minimum.right *)

(* Nat0.Law.minimum.right.annihilation *)
Lemma annihilation : \forall (n : \Nat0), \min n 0 = 0.
Proof.
  intros n.
  let proof swap
    : \min n 0 = \min 0 n
    := Ordered.Law.minimum.commutativity n 0.
  leibniz swap in |- *.
  ipso (minimum.left.annihilation n).
Qed.

Module distributivity. (* Nat0.Law.minimum.right.distributivity *)

(* Nat0.Law.minimum.right.distributivity.addition *)
Theorem addition
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0),
      \min m n \add k = \min (m \add k) (n \add k).
Proof.
  intros k m n.
  euclid (\min) m n \add k
    = k \add (\min) m n            per addition.commutativity (\min m n) k
    = \min (k \add m) (k \add n)   per minimum.left.distributivity.addition k m n
    = \min (m \add k) (k \add n)   per addition.commutativity k m
    = \min (m \add k) (n \add k)   per addition.commutativity k n.
Qed.

End distributivity. (* Nat0.Law.minimum.right.distributivity *)

End right. (* Nat0.Law.minimum.right *)

Module distributivity. (* Nat0.Law.minimum.distributivity *)

(* Addition distributes over [min] from both sides, so that [Nat0] with [min]
 * as its sum and [\add] as its product is a tropical semiring.
 *)
(* Nat0.Law.minimum.distributivity.addition *)
Theorem addition
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0),
      k \add (\min) m n = \min (k \add m) (k \add n)
      \Conjunction \min m n \add k = \min (m \add k) (n \add k).
Proof.
  intros k m n.
  divide et impera.
  - ipso (minimum.left.distributivity.addition k m n).
  - ipso (minimum.right.distributivity.addition k m n).
Qed.

End distributivity. (* Nat0.Law.minimum.distributivity *)

(* Nat0.Law.minimum.annihilativity *)
Theorem annihilativity
  : \forall (n : \Nat0), (\min 0 n = 0) \Conjunction (\min n 0 = 0).
Proof.
  intros n.
  divide et impera.
  - ipso (minimum.left.annihilation  n).
  - ipso (minimum.right.annihilation n).
Qed.

End minimum. (* Nat0.Law.minimum *)

Module subtraction. (* Nat0.Law.subtraction *)

Module saturating. (* Nat0.Law.subtraction.saturating *)

Module inversion. (* Nat0.Law.subtraction.saturating.inversion *)

(* Nat0.Law.subtraction.saturating.inversion.addition *)
Theorem addition
  : \forall (m : \Nat0) (n : \Nat0), sub.saturating (m \add n) n = m.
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

  - simpl.
    leibniz (Nat.Law.subtraction.truncation (Closure.Reflexive.Law.reflexivity n')) in |- *.
    quod idem est.

  - simpl.
    leibniz (Nat.Law.subtraction.inversion.addition m' n') in |- *.
    quod idem est.
Qed.

End inversion. (* Nat0.Law.subtraction.saturating.inversion *)

(* Nat0.Law.subtraction.saturating.truncation *)
Theorem truncation
  : \forall {m : \Nat0} {n : \Nat0}, m <= n -> sub.saturating m n = 0.
Proof.
  intros m n h.
  unfold ( _ <= _ ) in h.
  match h with | e | lt end.

  -
    leibniz e in |- *.
    match n with | | n' end; try? [quod idem est].
    simpl.
    leibniz (Nat.Law.subtraction.truncation (Closure.Reflexive.Law.reflexivity n')) in |- *.
    quod idem est.

  -
    unfold ( _ < _ ) in lt.
    match lt with | k e end.
    leibniz (symm e) in |- *.
    match m with | | m' end; try? [quod idem est].
    simpl.
    leibniz
      (Nat.Law.subtraction.truncation (Closure.Reflexive.Step (Nat.Law.addition.order.extensivity m' k))) in |- *.
    quod idem est.
Qed.

(* Nat0.Law.subtraction.saturating.specification *)
Theorem specification
  : \forall {m : \Nat0} {n : \Nat0},
      n <= m -> n \add sub.saturating m n = m.
Proof.
  intros m n h.
  unfold ( _ <= _ ) in h.
  match h with | e | lt end.
  -
    leibniz e in |- *.
    leibniz (subtraction
              .saturating
              .truncation (Closure.Reflexive.Law.reflexivity m)) in |- *.
    match m with | | m' end; quod idem est.
  -
    unfold ( _ < _ ) in lt.
    match lt with | k e end.
    euclid n \add sub.saturating m n
      = n \add sub.saturating (n \add (+ k)) n per e
      = n \add sub.saturating ((+ k) \add n) n per addition.commutativity n (+ k)
      = n \add (+ k)                           per subtraction.saturating.inversion.addition (+ k) n
      = m                                      per e.
Qed.

Module right. (* Nat0.Law.subtraction.saturating.right *)

(* Nat0.Law.subtraction.saturating.right.identity *)
Theorem identity : \forall (n : \Nat0), sub.saturating n 0 = n.
Proof.
  intros n.
  match n with | | n' end; quod idem est.
Qed.

End right. (* Nat0.Law.subtraction.saturating.right *)

(* Nat0.Law.subtraction.saturating.cancellation *)
Theorem cancellation
  : \forall (k : \Nat0) (m : \Nat0) (n : \Nat0),
      sub.saturating (k \add m) (k \add n) = sub.saturating m n.
Proof.
  intros k m n.
  match k with | | k' end; try? [quod idem est].
  match m with | | m' end; match n with | | n' end.
  - simpl.
    leibniz (Nat.Law.subtraction.truncation (Closure.Reflexive.Law.reflexivity k')) in |- *.
    quod idem est.
  - simpl.
    leibniz
      (Nat.Law.subtraction.truncation (Closure.Reflexive.Step (Nat.Law.addition.order.extensivity k' n'))) in |- *.
    quod idem est.
  - simpl.
    leibniz (Nat.Law
              .addition.commutativity k' m') in |- *.
    leibniz (Nat.Law.subtraction.inversion.addition m' k') in |- *.
    quod idem est.
  - simpl.
    leibniz (Nat.Law.subtraction.cancellation k' m' n') in |- *.
    quod idem est.
Qed.

Module zero. (* Nat0.Law.subtraction.saturating.zero *)

(* Nat0.Law.subtraction.saturating.zero.specification *)
Theorem specification
  : \forall (m : \Nat0) (n : \Nat0), sub.saturating m n = 0 \Biconditional m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro z.
    match (order.strict.trichotomy m n) : Disjunction with
    | introduction_left l | introduction_right rest
    end.
    + ipso (Closure.Reflexive.Step l).
    + match rest : Disjunction with | introduction_left e | introduction_right l end.
      * ipso (Closure.Reflexive.Same e).
      * let proof s := @subtraction.saturating.specification m n (Closure.Reflexive.Step l).
        leibniz z in s.
        leibniz (addition.right.identity n) in s.
        ex (order.strict.distinction l s) quodlibet.
  - intro h.
    ipso (subtraction.saturating.truncation h).
Qed.

End zero. (* Nat0.Law.subtraction.saturating.zero *)

End saturating. (* Nat0.Law.subtraction.saturating *)

(* Nat0.Law.subtraction.truncation *)
Theorem truncation
  : \forall {m : \Nat0} {n : \Nat0}, m < n -> m \sub n = None.
Proof.
  intros m n h.
  unfold (_ \sub _) in |- *.
  simpl.
  unfold sub in |- *.
  match (n \precedes_or_equal_to m) with | | end |- c; try? [quod idem est].
  let proof r := Ordered.Law.order.reflection n m.
  modus aequans r, c |- order.
  match order with | e | lt end.
  - leibniz e in h.
    let proof i := order.strict.irreflexivity m.
    unfold (\neg _) in i.
    modus ponens i, h |- falso.
    ex falso quodlibet.
  - let proof a := Order.Partial.Strict.Law.asymmetry m n h.
    unfold (\neg _) in a.
    modus ponens a, lt |- falso.
    ex falso quodlibet.
Qed.

Module inversion. (* Nat0.Law.subtraction.inversion *)

(* Nat0.Law.subtraction.inversion.addition *)
Theorem addition
  : \forall (m : \Nat0) (n : \Nat0), (m \add n) \sub n = Some m.
Proof.
  intros m n.
  unfold (_ \sub _) in |- *.
  simpl.
  unfold sub in |- *.
  leibniz (subtraction.saturating
            .inversion.addition m n) in |- *.
  let proof law3 := Ordered.Law.order.reflection n (m \add n).
  let proof e
    : (n \precedes_or_equal_to (m \add n)) = true
    := modus aequans law3, (addition.right.order.extensivity m n).
  leibniz e in |- *.
  quod idem est.
Qed.

End inversion. (* Nat0.Law.subtraction.inversion *)

(* Nat0.Law.subtraction.specification *)
Theorem specification
  : \forall (m : \Nat0) (n : \Nat0) (k : \Nat0),
      m \sub n = Some k \Biconditional n \add k = m.
Proof.
  intros m n k.
  divide et impera.

  - intro e.
    symm in e.
    unfold (_ \sub _) in e.
    simpl e.
    unfold sub in e.
    match (n \precedes_or_equal_to m) with | | end |- c; try? [quod est absurdum].
    let proof e' := Option.Law.some.injectivity e.
    let proof r := Ordered.Law.order.reflection n m.
    modus aequans r, c |- order.
    leibniz e' in |- *.
    ipso (subtraction.saturating.specification order).

  - intro e.
    symm in e.
    leibniz e in |- *.
    leibniz (addition.commutativity n k) in |- *.
    ipso (subtraction.inversion.addition k n).
Qed.

End subtraction. (* Nat0.Law.subtraction *)

Module division. (* Nat0.Law.division *)

Module nat. (* Nat0.Law.division.nat *)

(* Nat0.Law.division.nat.specification *)
Lemma specification
  : \forall (p : \Nat) (d : \Nat),
      ((((+ p) \div d) \mul (+ d)) \add ((+ p) \modulo d) = + p)
      \Conjunction ((+ p) \modulo d) < + d.
Proof.
  intros p d.
  unfold (_ \div _), (_ \modulo _) in |- *.
  simpl.
  unfold divide, modulo, divide.euclidean in |- *.
  match p with | | p' by IH end by Nat.induction.
  - match d with | | d' end; divide et impera; simpl.
    * quod idem est.
    * unfold ( _ < _ ) in |- *.
      exists Nat.One.
      quod idem est.
    * quod idem est.
    * unfold ( _ < _ ) in |- *.
      exists d'.
      quod idem est.
  - match IH with | e lt end.
    simpl.
    match (divide.euclidean.nat p' d) with | q r end |- D.
    simpl e.
    simpl lt.
    match ((\increment r) == (+ d)) with | | end |- E; divide et impera; simpl.
    * let proof law4 := Setoid.Decidable.reflection (\increment r) (+ d).
      modus aequans
        law4,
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
                (q \mul (+ d)))
      in |- *.
      leibniz (addition.right.identity ((q \mul (+ d)) \add (+ d))) in |- *.
      leibniz (symm full) in e |- *.
      leibniz (addition.left.commutativity
                (q \mul ((+ Nat.One) \add r))
                (+ Nat.One)
                r)
      in |- *.
      leibniz e in |- *.
      quod idem est.
    * unfold ( _ < _ ) in |- *.
      exists d.
      quod idem est.
    * leibniz (incrementation.specification r) in |- *.
      leibniz (addition.left.commutativity (q \mul (+ d)) (+ Nat.One) r) in |- *.
      leibniz e in |- *.
      quod idem est.
    * unfold ( _ < _ ) in lt.
      match lt with | k ek end.
      leibniz (incrementation.specification r) in E.
      leibniz (addition.commutativity (+ Nat.One) r) in E.
      leibniz (incrementation.specification r) in |- *.
      leibniz (addition.commutativity (+ Nat.One) r) in |- *.
      match k with | | k' end.
      let proof law5 := Setoid.Decidable.reflection (r \add (+ Nat.One)) (+ d).
      {
        let proof full
          : ((r \add (+ Nat.One)) == (+ d)) = true
          := modus aequans law5, ek.
        leibniz full in E.
        ex E quodlibet.
      }
      {
        unfold ( _ < _ ) in |- *.
        exists k'.
        leibniz (addition.associativity r (+ Nat.One) (+ k')) in |- *.
        ipso ek.
      }
Qed.

Module dividend. (* Nat0.Law.division.nat.dividend *)

(* Nat0.Law.division.nat.dividend.reconstruction *)
Theorem reconstruction
  : \forall (p : \Nat) (d : \Nat), (((+ p) \div d) \mul (+ d)) \add ((+ p) \modulo d) = + p.
Proof.
  intros p d.
  match (division.nat.specification p d) with | h1 h2 end.
  ipso h1.
Qed.

End dividend. (* Nat0.Law.division.nat.dividend *)

Module remainder. (* Nat0.Law.division.nat.remainder *)

(* Nat0.Law.division.nat.remainder.boundedness *)
Theorem boundedness
  : \forall (p : \Nat) (d : \Nat), ((+ p) \modulo d) < + d.
Proof.
  intros p d.
  match (division.nat.specification p d) with | h1 h2 end.
  ipso h2.
Qed.

End remainder. (* Nat0.Law.division.nat.remainder *)

Module quotient. (* Nat0.Law.division.nat.quotient *)

(* Nat0.Law.division.nat.quotient.positivity *)
Theorem positivity
  : \forall (d : \Nat) (g : \Nat), Proposition.Divides (+ g) (+ d) -> \neg ((+ d) \div g = 0).
Proof.
  intros d g h.
  intro e.
  let proof reconstruction := division.nat.dividend.reconstruction d g.
  leibniz e in reconstruction.
  match (multiplication.annihilativity (+ g)) with | annihilation _ end.
  leibniz annihilation in reconstruction.
  leibniz (addition.left.identity ((+ d) \modulo g)) in reconstruction.
  let proof bound := division.nat.remainder.boundedness d g.
  leibniz reconstruction in bound.
  match h with | k hk end.
  match k with | | k' end.
  - match (multiplication.annihilativity (+ g)) with | _ annihilation' end.
    leibniz annihilation' in hk.
    ex hk quodlibet.
  - match k' with | | k'' end.
    +
      leibniz (multiplication.right.identity (+ g)) in hk.
      leibniz hk in bound.
      let proof irreflexivity
        := order.strict.irreflexivity (+ d).
      unfold (\neg _) in irreflexivity.
      modus ponens irreflexivity, bound |- falso.
      ex falso quodlibet.
    +
      let proof hk
        : (+ g) \mul ((+ Nat.One) \add (+ k'')) = (+ d)
        := hk.
      leibniz (multiplication
                  .left
                  .distributivity.over.addition (+ g) (+ Nat.One) (+ k'')) in hk.
      leibniz (multiplication
                  .right
                  .identity (+ g)) in hk.
      leibniz (addition
                  .commutativity
                  (+ g)
                  ((+ g) \mul (+ k''))) in hk.
      let proof extensivity
        := addition.right.order.extensivity ((+ g) \mul (+ k'')) (+ g).
      leibniz hk in extensivity.
      unfold ( _ <= _ ) in extensivity.
      match extensivity with | equal | less end.
      *
        leibniz equal in bound.
        let proof irreflexivity
          := order.strict.irreflexivity (+ d).
        unfold (\neg _) in irreflexivity.
        modus ponens irreflexivity, bound |- falso.
        ex falso quodlibet.
      *
        let proof circular
          := order.strict.transitivity bound less.
        let proof irreflexivity
          := order.strict.irreflexivity (+ d).
        unfold (\neg _) in irreflexivity.
        modus ponens irreflexivity, circular |- falso.
        ex falso quodlibet.
Qed.

End quotient. (* Nat0.Law.division.nat.quotient *)

End nat. (* Nat0.Law.division.nat *)

Module dividend. (* Nat0.Law.division.dividend *)

(* Nat0.Law.division.dividend.reconstruction *)
Theorem reconstruction
  : \forall (n : \Nat0) (d : \Nat), ((n \div d) \mul (+ d)) \add (n \modulo d) = n.
Proof.
  intros n d.
  match n with | | p end; try? [quod idem est].
  ipso (division.nat.dividend.reconstruction p d).
Qed.

End dividend. (* Nat0.Law.division.dividend *)

Module quotient. (* Nat0.Law.division.quotient *)

(* Nat0.Law.division.quotient.boundedness *)
Theorem boundedness : \forall (n : \Nat0) (d : \Nat), (n \div d) <= n.
Proof.
  intros n d.
  lemma scaled : (n \div d) <= (n \div d) \mul (+ d).
  {
    leibniz (multiplication.commutativity (n \div d) (+ d)) in |- *.
    ipso (multiplication.right.order.extensivity d (n \div d)).
  }
  lemma padded : (n \div d) \mul (+ d) <= ((n \div d) \mul (+ d)) \add (n \modulo d).
  {
    leibniz (addition.commutativity ((n \div d) \mul (+ d)) (n \modulo d)) in |- *.
    ipso (addition.right.order.extensivity (n \modulo d) ((n \div d) \mul (+ d))).
  }
  leibniz (division.dividend.reconstruction n d) in padded.
  unfold ( _ <= _ ) in |- *.
  match scaled with | same | below end.
  - leibniz same in |- *.
    unfold ( _ <= _ ) in padded.
    ipso padded.
  - match padded with | same | below' end.
    + leibniz same in below.
      ipso (Closure.Reflexive.Step below).
    + ipso (Closure.Reflexive.Step (order.strict.transitivity below below')).
Qed.

Module strict. (* Nat0.Law.division.quotient.strict *)

(* A divisor above one takes the quotient strictly below a positive dividend. *)
(* Nat0.Law.division.quotient.strict.boundedness *)
Theorem boundedness
  : \forall (p : \Nat) (d : \Nat), \neg (d = Nat.One) -> ((+ p) \div d) < + p.
Proof.
  intros p d h.
  lemma beyond : (1 < d)%n.
  {
    match d with | One | Successor m end.
    - ex (h (refl Nat.One)) quodlibet.
    - unfold Nat.Proposition.LessThan in |- *.
      exists m.
      quod idem est.
  }
  let proof one := modus aequans (positive.order.embedding Nat.One d), beyond.
  lemma shrinks : \forall (n : \Nat0), 0 < n -> (n \div d) < n.
  {
    intros n hn.
    let proof r := division.dividend.reconstruction n d.
    match (n \div d) with | Zero | Positive q end |- f.
    - ipso hn.
    - lemma grows : Positive q < Positive q \mul Positive d.
      {
        let proof m
          := multiplication.left.order.strict.monotonicity q (Positive Nat.One) (Positive d) one.
        leibniz (multiplication.right.identity (Positive q)) in m.
        ipso m.
      }
      lemma padded : Positive q \mul Positive d <= n.
      {
        leibniz (symm r) in |- *.
        leibniz (addition.commutativity (Positive q \mul Positive d) (n \modulo d)) in |- *.
        let proof facto :=
          addition.right.order.extensivity (n \modulo d) (Positive q \mul Positive d).
        ipso facto.
      }
      match padded with | same | smaller end.
      + leibniz (symm same) in |- *.
        ipso grows.
      + ipso (order.strict.transitivity grows smaller).
  }
  lemma positive : 0 < + p.
  {
    unfold Proposition.LessThan in |- *.
    exists p.
    quod idem est.
  }
  ipso (shrinks (+ p) positive).
Qed.

End strict. (* Nat0.Law.division.quotient.strict *)

End quotient. (* Nat0.Law.division.quotient *)

Module remainder. (* Nat0.Law.division.remainder *)

(* Nat0.Law.division.remainder.boundedness *)
Theorem boundedness : \forall (n : \Nat0) (d : \Nat), (n \modulo d) < + d.
Proof.
  intros n d.
  match n with | | p end.
  - unfold ( _ < _ ) in |- *.
    exists d.
    quod idem est.
  - ipso (division.nat.remainder.boundedness p d).
Qed.

End remainder. (* Nat0.Law.division.remainder *)

(* Nat0.Law.division.specification *)
Theorem specification
  : \forall (n : \Nat0) (d : \Nat),
      (((n \div d) \mul (+ d)) \add (n \modulo d) = n)
      \Conjunction (n \modulo d) < + d.
Proof.
  intros n d.
  divide et impera.
  - ipso (division.dividend.reconstruction n d).
  - ipso (division.remainder.boundedness n d).
Qed.

(* Nat0.Law.division.uniqueness *)
Theorem uniqueness
  : \forall (n : \Nat0) (d : \Nat) (m : \Nat0) (r : \Nat0),
      ((m \mul (+ d)) \add r = n \Conjunction r < (+ d))
        -> ((n \div d) = m) \Conjunction ((n \modulo d) = r).
Proof.
  intros n d m r h.
  match h with | e b end.
  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.
  lemma quotient : (n \div d) = m.
  {
    let proof t
      := Ordered.trichotomy (n \div d) m.
    match t with | below | rest end.
    - unfold ( _ < _ ) in below.
      match below with | k hk end.
      symm in hk.
      leibniz hk in e.
      leibniz (multiplication.right.distributivity.over.addition
                  (+ d) (n \div d) (+ k)) in e.
      leibniz (addition.associativity
                  ((n \div d) \mul (+ d)) ((+ k) \mul (+ d)) r) in e.
      symm in recon.
      let proof chain
        := trans e, recon.
      let proof excess
        := addition.left.cancellation chain.
      symm in excess.
      leibniz excess in bound.
      leibniz (addition.commutativity ((+ k) \mul (+ d)) r) in bound.
      let proof reach
        := multiplication.right.order.extensivity k (+ d).
      let proof grow
        := addition.right.order.extensivity r ((+ k) \mul (+ d)).
      euclid + d
        <= (+ k) \mul (+ d)         per reach
        <= r \add ((+ k) \mul (+ d))   per grow
        <  + d                   per bound
        |- loop.
      ex (order.strict.irreflexivity (+ d) loop) quodlibet.
    - match rest with | equal | above end.
      + ipso equal.
      + unfold ( _ < _ ) in above.
        match above with | k hk end.
        leibniz (symm hk) in recon.
        leibniz (multiplication.right.distributivity.over.addition
                    (+ d)
                    m
                    (+ k)) in recon.
        leibniz (addition.associativity
                    (m \mul (+ d))
                    ((+ k) \mul (+ d))
                    (n \modulo d)) in recon.
        let proof chain
          := trans recon, (symm e).
        let proof excess
          := addition.left.cancellation chain.
        leibniz (symm excess) in b.
        leibniz (addition.commutativity
                    ((+ k) \mul (+ d))
                    (n \modulo d)) in b.
        let proof reach
          := multiplication.right.order.extensivity k (+ d).
        let proof grow
          := addition.right.order.extensivity
                (n \modulo d)
                ((+ k) \mul (+ d)).
        euclid + d
          <= (+ k) \mul (+ d)                per reach
          <= (n \modulo d) \add ((+ k) \mul (+ d))   per grow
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

(* Nat0.Law.division.invariance *)
Theorem invariance
  : \forall (n : \Nat0) (d : \Nat) (k : \Nat),
      (((+ k) \mul n) \div (k \mul d)) = n \div d.
Proof.
  intros n d k.

  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.

  lemma witness
  : (((n \div d) \mul (+ (k \mul d))) \add ((+ k) \mul (n \modulo d)) = (+ k) \mul n)
  \Conjunction ((+ k) \mul (n \modulo d)) < (+ (k \mul d)).
  {
    divide et impera.
    -
      lemma facto
      : ((n \div d) \mul ((+ k) \mul (+ d))) \add ((+ k) \mul (n \modulo d)) = (+ k) \mul n.
      {
        leibniz (multiplication.commutativity (n \div d) ((+ k) \mul (+ d))) in |- *.
        leibniz (multiplication.associativity (+ k) (+ d) (n \div d))     in |- *.
        leibniz (multiplication.commutativity (+ d) (n \div d))           in |- *.
        let proof dist
          := symm
                (multiplication.left.distributivity.over.addition
                    (+ k)
                    ((n \div d) \mul (+ d))
                    (n \modulo d)).
        leibniz
          -> dist,
          -> recon
          in |- *.
        quod idem est.
      }
      ipso facto.
    -
      lemma facto
      : ((+ k) \mul (n \modulo d)) < (+ k) \mul (+ d).
      {
        let proof facto := multiplication.left.order.strict.monotonicity
          k
          (n \modulo d)
          (+ d)
          bound.
        ipso facto.
      }
      ipso facto.
  }

  match (division.uniqueness
          ((+ k) \mul n)
          (k \mul d)
          (n \div d)
          ((+ k) \mul (n \modulo d))
          witness)
  with | facto _ end.
  ipso facto.
Qed.

(* Nat0.Law.division.exactness *)
Theorem exactness
  : \forall (n : \Nat0) (d : \Nat), Proposition.Divides (+ d) n -> (n \div d) \mul (+ d) = n.
Proof.
  intros n d h.
  unfold Proposition.Divides in h.
  match h with | k hk end.

  lemma witness
  : ((k \mul (+ d)) \add 0 = n) \Conjunction 0 < (+ d).
  {
    divide et impera.
    - leibniz (addition.right.identity (k \mul (+ d))) in |- *.
      leibniz (multiplication.commutativity k (+ d)) in |- *.
      ipso hk.
    - unfold ( _ < _ ) in |- *.
      exists d.
      quod idem est.
  }

  match (division.uniqueness n d k 0 witness) with | quotient _ end.
  leibniz quotient in |- *.
  leibniz (multiplication.commutativity k (+ d)) in |- *.
  ipso hk.
Qed.

(* Nat0.Law.division.iteration *)
Theorem iteration
  : \forall (n : \Nat0) (a : \Nat) (b : \Nat),
      ((n \div a) \div b) = (n \div (a \mul b)).
Proof.
  intros n a b.
  match (division.specification n a) with | e1 bound1 end.
  match (division.specification (n \div a) b) with | e2 bound2 end.
  lemma product : (+ (b \mul a)) = (+ b) \mul (+ a).
  {
    quod idem est.
  }
  lemma reconstruction
    : (((n \div a) \div b) \mul (+ (a \mul b)))
      \add ((((n \div a) \modulo b) \mul (+ a)) \add (n \modulo a))
      = n.
  {
    leibniz
      -> (Nat.Law.multiplication.commutativity a b),
      -> product
      in |- *.
    leibniz (symm (multiplication.associativity ((n \div a) \div b) (+ b) (+ a))) in |- *.
    leibniz (symm (addition.associativity
      ((((n \div a) \div b) \mul (+ b)) \mul (+ a))
      (((n \div a) \modulo b) \mul (+ a))
      (n \modulo a))) in |- *.
    leibniz (symm (multiplication.right.distributivity.over.addition
      (+ a) (((n \div a) \div b) \mul (+ b)) ((n \div a) \modulo b))) in |- *.
    leibniz e2 in |- *.
    ipso e1.
  }
  lemma bound
    : ((((n \div a) \modulo b) \mul (+ a)) \add (n \modulo a)) < (+ (a \mul b)).
  {
    unfold ( _ < _ ) in bound2.
    match bound2 with | k ek end.
    lemma small : (n \modulo a) < (+ k) \mul (+ a).
    {
      let proof extension := multiplication.right.order.extensivity k (+ a).
      unfold ( _ <= _ ) in extension.
      match extension with | same | larger end.
      -
        leibniz (symm same) in |- *.
        ipso bound1.
      -
        ipso (order.strict.transitivity bound1 larger).
    }
    leibniz
      -> (Nat.Law.multiplication.commutativity a b),
      -> product
      in |- *.
    leibniz (symm ek) in |- *.
    leibniz (multiplication.right.distributivity.over.addition
      (+ a) ((n \div a) \modulo b) (+ k)) in |- *.
    let proof facto := addition.order.strict.monotonicity
      (((n \div a) \modulo b) \mul (+ a)) (n \modulo a) ((+ k) \mul (+ a)) small.
    ipso facto.
  }
  match (division.uniqueness n (a \mul b) ((n \div a) \div b)
      ((((n \div a) \modulo b) \mul (+ a)) \add (n \modulo a))
      (reconstruction \conj bound))
    with | quotient _ end.
  ipso quotient.
Qed.

(* [m \mul d] fits in [n] exactly when [m] is at most the quotient [n \div d]. *)
(* Nat0.Law.division.characterization *)
Theorem characterization
  : \forall (m : \Nat0) (n : \Nat0) (d : \Nat), m \mul (+ d) <= n \Biconditional m <= n \div d.
Proof.
  intros m n d.
  match (division.specification n d) with | e below end.
  let q := n \div d in e |- *.
  let r := n \modulo d in e, below.
  lemma raised : \forall (a : \Nat0) (b : \Nat0), a <= b -> a \mul (+ d) <= b \mul (+ d).
  {
    intros a b h.
    match h with | same | smaller end.
    - leibniz same in |- *.
      ipso (Closure.Reflexive.Same (Identity.reflexivity (b \mul (+ d)))).
    - leibniz
        -> (multiplication.commutativity a (+ d)),
        -> (multiplication.commutativity b (+ d))
        in |- *.
      ipso (Closure.Reflexive.Step (multiplication.left.order.strict.monotonicity d a b smaller)).
  }
  lemma lowered : \forall (a : \Nat0) (b : \Nat0), a \mul (+ d) < b \mul (+ d) -> a < b.
  {
    intros a b h.
    match (Ordered.trichotomy a b) with | smaller | rest end.
    - ipso smaller.
    - lemma reversed : b \mul (+ d) <= a \mul (+ d).
      {
        match rest with | same | greater end.
        - ipso (raised b a (Closure.Reflexive.Same (symm same))).
        - ipso (raised b a (Closure.Reflexive.Step greater)).
      }
      ex (order.strict.irreflexivity (a \mul (+ d))
            (Closure.Reflexive.Law.right.absorption h reversed)) quodlibet.
  }
  divide et impera.
  - intro h.
    leibniz (symm e) in h.
    lemma next : q \mul (+ d) \add r < (q \add (+ Nat.One)) \mul (+ d).
    {
      match (multiplication.distributivity.over.addition (+ d) q (+ Nat.One))
        with | _ distributed end.
      leibniz
        -> distributed,
        -> (multiplication.left.identity (+ d))
        in |- *.
      ipso (addition.order.strict.monotonicity (q \mul (+ d)) r (+ d) below).
    }
    let proof f := Closure.Reflexive.Law.left.absorption h next.
    let proof g := lowered m (q \add (+ Nat.One)) f.
    match (Ordered.trichotomy m q) with | smaller | rest end.
    + ipso (Closure.Reflexive.Step smaller).
    + match rest with | same | greater end.
      * ipso (Closure.Reflexive.Same same).
      * let proof s := order.succession q m greater.
        ex (order.strict.irreflexivity m (Closure.Reflexive.Law.right.absorption g s))
          quodlibet.
  - intro h.
    leibniz (symm e) in |- *.
    lemma whole : q \mul (+ d) <= q \mul (+ d) \add r.
    {
      leibniz (addition.commutativity (q \mul (+ d)) r) in |- *.
      ipso (addition.right.order.extensivity r (q \mul (+ d))).
    }
    euclid m \mul (+ d)
      <= q \mul (+ d)        per raised m q h
      <= q \mul (+ d) \add r   per whole.
Qed.

(* Adding the divisor adds one to the quotient: [((n \div d) \add 1) \mul d] plus
 * the old remainder is [n \add d], and [division.uniqueness] takes it from there.
 *)
(* Nat0.Law.division.translation *)
Theorem translation
  : \forall (n : \Nat0) (d : \Nat), (n \add (+ d)) \div d = (n \div d) \add (+ Nat.One).
Proof.
  intros n d.
  match (division.specification n d) with | e lt end.
  lemma sum : (((n \div d) \add (+ Nat.One)) \mul (+ d)) \add (n \modulo d) = n \add (+ d).
  {
    match (multiplication.distributivity.over.addition (+ d) (n \div d) (+ Nat.One))
      with | _ right end.
    leibniz right in |- *.
    leibniz (multiplication.left.identity (+ d)) in |- *.
    euclid ((n \div d) \mul (+ d) \add (+ d)) \add (n \modulo d)
      = (n \div d) \mul (+ d) \add ((+ d) \add (n \modulo d))
          per addition.associativity ((n \div d) \mul (+ d)) (+ d) (n \modulo d)
      = (n \div d) \mul (+ d) \add ((n \modulo d) \add (+ d))
          per addition.commutativity (+ d) (n \modulo d)
      = ((n \div d) \mul (+ d) \add (n \modulo d)) \add (+ d)
          per addition.associativity ((n \div d) \mul (+ d)) (n \modulo d) (+ d)
      = n \add (+ d)   per e.
  }
  match (division.uniqueness (n \add (+ d)) d ((n \div d) \add (+ Nat.One)) (n \modulo d)
          (sum \conj lt))
    with | quotient _ end.
  ipso quotient.
Qed.

Module succession. (* Nat0.Law.division.succession *)

(* Below the divisor, one more is one more remainder. *)
(* Nat0.Law.division.succession.interior *)
Theorem interior
  : \forall (n : \Nat0) (d : \Nat),
      (n \modulo d) \add (+ Nat.One) < + d
      -> ((n \add (+ Nat.One)) \div d = n \div d)
        \Conjunction ((n \add (+ Nat.One)) \modulo d = (n \modulo d) \add (+ Nat.One)).
Proof.
  intros n d h.
  match (division.specification n d) with | e _ end.
  lemma sum : ((n \div d) \mul (+ d)) \add ((n \modulo d) \add (+ Nat.One)) = n \add (+ Nat.One).
  {
    leibniz?
      (addition.associativity ((n \div d) \mul (+ d)) (n \modulo d) (+ Nat.One)),
      e
      in |- *.
    quod idem est.
  }
  let proof facto :=
    division.uniqueness (n \add (+ Nat.One)) d (n \div d) ((n \modulo d) \add (+ Nat.One))
    (sum \conj h).
  ipso facto.
Qed.

(* Reaching the divisor carries one into the quotient and leaves no
 * remainder.
 *)
(* Nat0.Law.division.succession.carry *)
Theorem carry
  : \forall (n : \Nat0) (d : \Nat),
      (n \modulo d) \add (+ Nat.One) = + d
      -> ((n \add (+ Nat.One)) \div d = (n \div d) \add (+ Nat.One))
        \Conjunction ((n \add (+ Nat.One)) \modulo d = 0).
Proof.
  intros n d h.
  match (division.specification n d) with | e _ end.
  lemma sum : (((n \div d) \add (+ Nat.One)) \mul (+ d)) \add 0 = n \add (+ Nat.One).
  {
    leibniz (addition.right.identity (((n \div d) \add (+ Nat.One)) \mul (+ d))) in |- *.
    match (multiplication.distributivity.over.addition (+ d) (n \div d) (+ Nat.One))
      with | _ distributed end.
    leibniz distributed in |- *.
    leibniz (multiplication.left.identity (+ d)) in |- *.
    lemma stepped : ((n \div d) \mul (+ d)) \add ((n \modulo d) \add (+ Nat.One))
      = n \add (+ Nat.One).
    {
      leibniz?
        (addition.associativity ((n \div d) \mul (+ d)) (n \modulo d) (+ Nat.One)),
        e
        in |- *.
      quod idem est.
    }
    leibniz h in stepped.
    ipso stepped.
  }
  lemma positive : 0 < + d.
  {
    unfold Proposition.LessThan in |- *.
    exists d.
    quod idem est.
  }
  let proof facto := division.uniqueness (n \add (+ Nat.One)) d ((n \div d) \add (+ Nat.One)) 0
    (sum \conj positive).
  ipso facto.
Qed.

End succession. (* Nat0.Law.division.succession *)

End division. (* Nat0.Law.division *)

End Law2. (* Nat0.Law *)
Import Law2.

Module quotient. (* Nat0.quotient *)

Module nat. (* Nat0.quotient.nat *)

(* [\forall (d : \Nat) (g : \Nat), Proposition.Divides (+ g) (+ d) -> \Nat] *)
(* Nat0.quotient.nat.exact *)
Definition exact :=
  \fun (d : \Nat) (g : \Nat) (h : Proposition.Divides (+ g) (+ d)) .
    match (+ d) \div g as q
    with (* the Zero branch is never reachable *)
    | 0    => \fun (n : \neg (0 = 0)) . match n (refl 0) return \Nat with end
    | + q' => \fun (_ : \neg ((+ q') = 0)) . q'
    end (division.nat.quotient.positivity d g h).

End nat. (* Nat0.quotient.nat *)

End quotient. (* Nat0.quotient *)

Module Law3. (* Nat0.Law *)

Module quotient. (* Nat0.Law.quotient *)

Module nat. (* Nat0.Law.quotient.nat *)


Module exact. (* Nat0.Law.quotient.nat.exact *)

(* Nat0.Law.quotient.nat.exact.specification *)
Theorem specification
  : \forall (d : \Nat) (g : \Nat) (h : Proposition.Divides (+ g) (+ d)),
      (+ (quotient.nat.exact d g h)) = (+ d) \div g.
Proof.
  intros d g h.
  unfold quotient.nat.exact in |- *.
  let n
    := division.nat.quotient.positivity d g h in |- *.
  let proof n
    := n.
  extro n.
  match ((+ d) \div g) with | | q' end.
  - intro n.
    modus ponens n, (refl 0) |- f.
    ex f quodlibet.
  - intro n.
    quod idem est.
Qed.

(* Nat0.Law.quotient.nat.exact.congruence *)
Theorem congruence
  : \forall (d1 : \Nat) (g1 : \Nat) (h1 : Proposition.Divides (+ g1) (+ d1))
      (d2 : \Nat) (g2 : \Nat) (h2 : Proposition.Divides (+ g2) (+ d2)),
      (+ d1) \div g1 = (+ d2) \div g2
      -> quotient.nat.exact d1 g1 h1 = quotient.nat.exact d2 g2 h2.
Proof.
  intros d1 g1 h1 d2 g2 h2 e.
  let proof s1 := quotient.nat.exact.specification d1 g1 h1.
  let proof s2 := quotient.nat.exact.specification d2 g2 h2.
  leibniz e in s1.
  symm in s2.
  let proof full := trans s1, s2.
  ipso (positive.injectivity full).
Qed.

End exact. (* Nat0.Law.quotient.nat.exact *)

End nat. (* Nat0.Law.quotient.nat *)

End quotient. (* Nat0.Law.quotient *)

Module modulo. (* Nat0.Law.modulo *)

(* Nat0.Law.modulo.homogeneity *)
Theorem homogeneity
  : \forall (n : \Nat0) (d : \Nat) (k : \Nat),
      (((+ k) \mul n) \modulo (k \mul d)) = (+ k) \mul (n \modulo d).
Proof.
  intros n d k.

  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.

  lemma witness
  : (((n \div d) \mul (+ (k \mul d))) \add ((+ k) \mul (n \modulo d)) = (+ k) \mul n)
  \Conjunction ((+ k) \mul (n \modulo d)) < (+ (k \mul d)).
  {
    divide et impera.
    - lemma facto
      : ((n \div d) \mul ((+ k) \mul (+ d))) \add ((+ k) \mul (n \modulo d))
          = (+ k) \mul n.
      {
        leibniz (multiplication.commutativity (n \div d) ((+ k) \mul (+ d))) in |- *.
        leibniz (multiplication.associativity (+ k) (+ d) (n \div d))     in |- *.
        leibniz (multiplication.commutativity (+ d) (n \div d))           in |- *.
        let proof dist := symm (multiplication
                                  .left
                                  .distributivity.over.addition
                                    (+ k)
                                    ((n \div d) \mul (+ d))
                                    (n \modulo d)).
        leibniz dist  in |- *.
        leibniz recon in |- *.
        quod idem est.
      }
      ipso facto.
    - lemma facto
      : ((+ k) \mul (n \modulo d)) < (+ k) \mul (+ d).
      {
        let proof facto :=
          multiplication.left.order.strict.monotonicity k (n \modulo d) (+ d) bound.
        ipso facto.
      }
      ipso facto.
  }

  match (division.uniqueness
          ((+ k) \mul n)
          (k \mul d)
          (n \div d)
          ((+ k) \mul (n \modulo d))
          witness)
  with | _ facto end.
  ipso facto.
Qed.

(* Nat0.Law.modulo.identity *)
Theorem identity : \forall (n : \Nat0) (d : \Nat), n < + d -> n \modulo d = n.
Proof.
  intros n d h.
  lemma witness : (0 \mul (+ d)) \add n = n \Conjunction n < + d.
  {
    divide et impera; try? [quod idem est].
    ipso h.
  }
  match (division.uniqueness n d 0 n witness) with | _ facto end.
  ipso facto.
Qed.

Module sum. (* Nat0.Law.modulo.sum *)

Module left. (* Nat0.Law.modulo.sum.left *)

(* Nat0.Law.modulo.sum.left.absorption *)
Theorem absorption
  : \forall (a : \Nat0) (b : \Nat0) (d : \Nat),
      ((a \modulo d) \add b) \modulo d = (a \add b) \modulo d.
Proof.
  intros a b d.
  lemma witness
    : ((a \div d \add (a \modulo d \add b) \div d) \mul (+ d))
        \add (a \modulo d \add b) \modulo d
        = a \add b
      \Conjunction (a \modulo d \add b) \modulo d < + d.
  {
    divide et impera.
    - euclid ((a \div d \add (a \modulo d \add b) \div d) \mul (+ d))
        \add (a \modulo d \add b) \modulo d
        = (a \div d) \mul (+ d) \add ((a \modulo d \add b) \div d)
          \mul (+ d) \add (a \modulo d \add b) \modulo d
            per multiplication.right.distributivity.over.addition
                  (+ d) (a \div d) ((a \modulo d \add b) \div d)
        = (a \div d)
          \mul (+ d)
            \add
              (((a \modulo d \add b) \div d)
                \mul (+ d) \add (a \modulo d \add b) \modulo d)
            per addition.associativity
                  ((a \div d) \mul (+ d)) (((a \modulo d \add b) \div d) \mul (+ d))
                    ((a \modulo d \add b) \modulo d)
        = (a \div d) \mul (+ d) \add (a \modulo d \add b)
            per division.dividend.reconstruction (a \modulo d \add b) d
        = ((a \div d) \mul (+ d) \add a \modulo d) \add b
            per addition.associativity ((a \div d) \mul (+ d)) (a \modulo d) b
        = a \add b   per division.dividend.reconstruction a d.
    - ipso (division.remainder.boundedness (a \modulo d \add b) d).
  }
  match (division.uniqueness
          (a \add b) d (a \div d \add (a \modulo d \add b) \div d)
            ((a \modulo d \add b) \modulo d)
          witness)
  with | _ facto end.
  ipso facto.
Qed.

End left. (* Nat0.Law.modulo.sum.left *)

Module right. (* Nat0.Law.modulo.sum.right *)

(* Nat0.Law.modulo.sum.right.absorption *)
Theorem absorption
  : \forall (a : \Nat0) (b : \Nat0) (d : \Nat),
      (a \add (b \modulo d)) \modulo d = (a \add b) \modulo d.
Proof.
  intros a b d.
  euclid (a \add (b \modulo d)) \modulo d
    = ((b \modulo d) \add a) \modulo d   per addition.commutativity a (b \modulo d)
    = (b \add a) \modulo d           per modulo.sum.left.absorption b a d
    = (a \add b) \modulo d           per addition.commutativity b a.
Qed.

(* Nat0.Law.modulo.sum.right.invariance *)
Theorem invariance
  : \forall (a : \Nat0) (b : \Nat0) (d : \Nat),
      b \modulo d = 0 -> (a \add b) \modulo d = a \modulo d.
Proof.
  intros a b d h.
  leibniz?
    (modulo.sum.right.absorption a b d),
    h
    in |- *.
  leibniz (addition.right.identity a) in |- *.
  quod idem est.
Qed.

End right. (* Nat0.Law.modulo.sum.right *)

End sum. (* Nat0.Law.modulo.sum *)

Module product. (* Nat0.Law.modulo.product *)

Module left. (* Nat0.Law.modulo.product.left *)

(* Nat0.Law.modulo.product.left.absorption *)
Theorem absorption
  : \forall (a : \Nat0) (b : \Nat0) (d : \Nat),
      ((a \modulo d) \mul b) \modulo d = (a \mul b) \modulo d.
Proof.
  intros a b d.
  lemma witness
    : ((a \div d \mul b \add (a \modulo d \mul b) \div d) \mul (+ d))
        \add (a \modulo d \mul b) \modulo d
        = a \mul b
      \Conjunction (a \modulo d \mul b) \modulo d < + d.
  {
    divide et impera.
    - euclid ((a \div d \mul b \add (a \modulo d \mul b) \div d) \mul (+ d))
        \add (a \modulo d \mul b) \modulo d
        = (a \div d \mul b) \mul (+ d) \add ((a \modulo d \mul b) \div d)
          \mul (+ d) \add (a \modulo d \mul b) \modulo d
            per multiplication.right.distributivity.over.addition
                  (+ d) (a \div d \mul b) ((a \modulo d \mul b) \div d)
        = (a \div d \mul b)
          \mul (+ d)
            \add
              (((a \modulo d \mul b) \div d)
                \mul (+ d) \add (a \modulo d \mul b) \modulo d)
            per addition.associativity
                  ((a \div d \mul b) \mul (+ d)) (((a \modulo d \mul b) \div d) \mul (+ d))
                  ((a \modulo d \mul b) \modulo d)
        = (a \div d \mul b) \mul (+ d) \add (a \modulo d) \mul b
            per division.dividend.reconstruction (a \modulo d \mul b) d
        = (a \div d) \mul (b \mul (+ d)) \add (a \modulo d) \mul b
            per multiplication.associativity (a \div d) b (+ d)
        = (a \div d) \mul ((+ d) \mul b) \add (a \modulo d)
          \mul b   per multiplication.commutativity b (+ d)
        = ((a \div d) \mul (+ d)) \mul b \add (a \modulo d) \mul b
            per multiplication.associativity (a \div d) (+ d) b
        = ((a \div d) \mul (+ d) \add (a \modulo d)) \mul b
            per multiplication.right.distributivity.over.addition
                  b ((a \div d) \mul (+ d)) (a \modulo d)
        = a
          \mul b                                        per division.dividend.reconstruction a d.
    - ipso (division.remainder.boundedness (a \modulo d \mul b) d).
  }
  match (division.uniqueness
          (a \mul b) d (a \div d \mul b \add (a \modulo d \mul b) \div d)
            ((a \modulo d \mul b) \modulo d)
          witness)
  with | _ facto end.
  ipso facto.
Qed.

End left. (* Nat0.Law.modulo.product.left *)

Module right. (* Nat0.Law.modulo.product.right *)

(* Nat0.Law.modulo.product.right.absorption *)
Theorem absorption
  : \forall (a : \Nat0) (b : \Nat0) (d : \Nat),
      (a \mul (b \modulo d)) \modulo d = (a \mul b) \modulo d.
Proof.
  intros a b d.
  euclid (a \mul (b \modulo d)) \modulo d
    = ((b \modulo d) \mul a) \modulo d   per multiplication.commutativity a (b \modulo d)
    = (b \mul a) \modulo d           per modulo.product.left.absorption b a d
    = (a \mul b) \modulo d           per multiplication.commutativity b a.
Qed.

End right. (* Nat0.Law.modulo.product.right *)

End product. (* Nat0.Law.modulo.product *)

(* [n] is a multiple of [d \mul k] plus [n \modulo (d \mul k)], and the multiple is
 * also one of [d], so it leaves the remainder by [d] as it was.
 *)
(* Nat0.Law.modulo.nesting *)
Theorem nesting
  : \forall (n : \Nat0) (d : \Nat) (k : \Nat), (n \modulo (d \mul k)) \modulo d = n \modulo d.
Proof.
  intros n d k.
  match (division.specification n (d \mul k)) with | e _ end.
  lemma self : (+ d) \modulo d = 0.
  {
    lemma positive : 0 < + d.
    {
      unfold Proposition.LessThan in |- *.
      exists d.
      quod idem est.
    }
    lemma sum : ((+ Nat.One) \mul (+ d)) \add 0 = + d.
    {
      leibniz
        -> (addition.right.identity ((+ Nat.One) \mul (+ d))),
        -> (multiplication.left.identity (+ d))
        in |- *.
      quod idem est.
    }
    match (division.uniqueness (+ d) d (+ Nat.One) 0 (sum \conj positive))
      with | _ remainder end.
    ipso remainder.
  }
  lemma multiple : ((n \div (d \mul k)) \mul (+ (d \mul k))) \modulo d = 0.
  {
    lemma reordered
      : (n \div (d \mul k)) \mul ((+ d) \mul (+ k)) = (+ d) \mul ((n \div (d \mul k)) \mul (+ k)).
    {
      euclid (n \div (d \mul k)) \mul ((+ d) \mul (+ k))
        = ((n \div (d \mul k)) \mul (+ d)) \mul (+ k)
            per multiplication.associativity (n \div (d \mul k)) (+ d) (+ k)
        = ((+ d) \mul (n \div (d \mul k))) \mul (+ k)
            per multiplication.commutativity (n \div (d \mul k)) (+ d)
        = (+ d) \mul ((n \div (d \mul k)) \mul (+ k))
            per multiplication.associativity (+ d) (n \div (d \mul k)) (+ k).
    }
    lemma facto : ((n \div (d \mul k)) \mul ((+ d) \mul (+ k))) \modulo d = 0.
    {
      leibniz reordered in |- *.
      leibniz (symm (modulo.product.left.absorption (+ d) ((n \div (d \mul k)) \mul (+ k)) d))
        in |- *.
      leibniz self in |- *.
      match (multiplication.annihilativity ((n \div (d \mul k)) \mul (+ k))) with | left _ end.
      leibniz left in |- *.
      quod idem est.
    }
    ipso facto.
  }
  lemma facto
    : (((n \div (d \mul k)) \mul (+ (d \mul k))) \add (n \modulo (d \mul k))) \modulo d
        = (n \modulo (d \mul k)) \modulo d.
  {
    leibniz
      (addition.commutativity ((n \div (d \mul k)) \mul (+ (d \mul k)))
        (n \modulo (d \mul k)))
      in |- *.
    let proof facto := modulo.sum.right.invariance (n \modulo (d \mul k))
      ((n \div (d \mul k)) \mul (+ (d \mul k))) d multiple.
    ipso facto.
  }
  leibniz e in facto.
  ipso facto.
Qed.

End modulo. (* Nat0.Law.modulo *)

Module divisibility. (* Nat0.Law.divisibility *)

(* Nat0.Law.divisibility.reflexivity *)
Theorem reflexivity : \forall (n : \Nat0), Proposition.Divides n n.
Proof.
  intros n.
  unfold Proposition.Divides in |- *.
  exists (+ Nat.One).
  ipso (multiplication.right.identity n).
Qed.

(* Nat0.Law.divisibility.transitivity *)
Theorem transitivity
  : \forall {l : \Nat0} {m : \Nat0} {n : \Nat0},
      Proposition.Divides l m -> Proposition.Divides m n -> Proposition.Divides l n.
Proof.
  intros l m n h1 h2.
  unfold Proposition.Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  unfold Proposition.Divides in |- *.
  exists (k1 \mul k2).
  leibniz (symm (multiplication.associativity l k1 k2)) in |- *.
  leibniz e1 in |- *.
  ipso e2.
Qed.

(* Nat0.Law.divisibility.antisymmetry *)
Theorem antisymmetry
  : \forall {m : \Nat0} {n : \Nat0}, Proposition.Divides m n -> Proposition.Divides n m -> m = n.
Proof.
  intros m n h1 h2.
  unfold Proposition.Divides in h1, h2.
  match h1 with | k e1 end.
  match h2 with | j e2 end.
  match m with | | p end.
  - ipso e1.
  - let proof e1' := symm e1.
    leibniz e1' in e2.
    match k with | | k' end; try? [quod est absurdum].
    match j with | | j' end; try? [quod est absurdum].

    let proof e3
      := positive.injectivity e2.
    leibniz (Nat.Law.multiplication.associativity p k' j') in e3.

    let proof c
      := symm (Nat.Law.multiplication.right.identity p).

    let proof e4
      := trans e3, c.

    let proof e5
      := Nat.Law.multiplication.left.cancellation e4.

    let proof f
      := Nat.Law.multiplication.identity.factorization e5.
    match f with | ek ej end.

    leibniz ek in e1.
    leibniz (multiplication.right.identity (+ p)) in e1.

    ipso e1.
Qed.

(* Nat0.Law.divisibility.bottom *)
Theorem bottom : \forall (n : \Nat0), Proposition.Divides (+ Nat.One) n.
Proof.
  intros n.
  unfold Proposition.Divides in |- *.
  exists n.
  ipso (multiplication.left.identity n).
Qed.

(* Nat0.Law.divisibility.top *)
Theorem top : \forall (n : \Nat0), Proposition.Divides n 0.
Proof.
  intros n.
  unfold Proposition.Divides in |- *.
  exists 0.
  leibniz (multiplication.commutativity n 0) in |- *.
  quod idem est.
Qed.

Module addition. (* Nat0.Law.divisibility.addition *)

(* Nat0.Law.divisibility.addition.closure *)
Theorem closure
  : \forall {d : \Nat0} {m : \Nat0} {n : \Nat0},
      Proposition.Divides d m -> Proposition.Divides d n -> Proposition.Divides d (m \add n).
Proof.
  intros d m n h1 h2.
  unfold Proposition.Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  unfold Proposition.Divides in |- *.
  exists (k1 \add k2).
  euclid d \mul (k1 \add k2)
    = (d \mul k1) \add (d \mul k2)
        per multiplication.left.distributivity.over.addition d k1 k2
    = m \add (d \mul k2) per e1
    = m \add n           per e2.
Qed.

(* The quotients are what the subtraction happens on, so the witness is
 * [k2 \sub k1] and the work is showing that [k1] is not the larger.
 *)
(* Nat0.Law.divisibility.addition.cancellation *)
Theorem cancellation
  : \forall {d : \Nat0} {m : \Nat0} {n : \Nat0},
      Proposition.Divides d m -> Proposition.Divides d (m \add n) -> Proposition.Divides d n.
Proof.
  intros d m n h1 h2.
  unfold Proposition.Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  match d with | | c end.
  - match (multiplication.annihilativity k1) with | z1 z2 end.
    leibniz z1 in e1.
    match (multiplication.annihilativity k2) with | w1 w2 end.
    leibniz w1 in e2.
    leibniz (symm e1) in e2.
    leibniz (addition.left.identity n) in e2.
    leibniz (symm e2) in |- *.
    ipso (divisibility.top 0).
  - match (Closure.Reflexive.Law.totality k1 k2) with | le | ge end.
    + unfold Proposition.Divides in |- *.
      exists (sub.saturating k2 k1).
      let proof s
        := subtraction.saturating.specification le.
      let proof dist
        := multiplication
            .left
            .distributivity.over.addition
                (+ c) k1 (sub.saturating k2 k1).
      leibniz
        -> s,
        -> e1,
        -> e2
        in dist.
      symm in dist.
      ipso (addition.left.cancellation dist).
    + match ge with | eq | lt end.
      * leibniz eq in e2.
        leibniz e1 in e2.
        let proof e3
          := trans (addition.right.identity m), e2.
        let proof e4
          := addition.left.cancellation e3.
        leibniz (symm e4) in |- *.
        ipso (divisibility.top (+ c)).
      * let proof mono
          := multiplication
              .left
              .order.strict.monotonicity c k2 k1 lt.
        leibniz
          -> e1,
          -> e2
          in mono.
        unfold ( _ < _ ) in mono.
        match mono with | j ej end.
        leibniz (addition.associativity m n (+ j)) in ej.
        let proof e3
          := trans ej, (symm (addition.right.identity m)).
        let proof e4
          := addition.left.cancellation e3.
        let proof pos
          := addition.right.order.positivity n j.
        leibniz e4 in pos.
        let proof facto := Falsum.Law.elimination
          (Proposition.Divides (+ c) n)
          (order.strict.irreflexivity 0 pos).
        ipso facto.
Qed.

End addition. (* Nat0.Law.divisibility.addition *)

Module multiplication. (* Nat0.Law.divisibility.multiplication *)

(* Nat0.Law.divisibility.multiplication.closure *)
Theorem closure
  : \forall (d : \Nat0) (m : \Nat0) (n : \Nat0),
      Proposition.Divides d m -> Proposition.Divides d (m \mul n).
Proof.
  intros d m n h.
  unfold Proposition.Divides in h.
  match h with | k e end.
  unfold Proposition.Divides in |- *.
  exists (k \mul n).
  leibniz (symm (multiplication.associativity d k n)) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

(* The witness of the product is the product of the two witnesses. *)
(* Nat0.Law.divisibility.multiplication.monotonicity *)
#[local]
Lemma monotonicity
  : \forall {x : \Nat0} {y : \Nat0} {u : \Nat0} {v : \Nat0},
      Proposition.Divides x y -> Proposition.Divides u v -> Proposition.Divides (x \mul u) (y \mul v).
Proof.
  intros x y u v h1 h2.
  unfold Proposition.Divides in h1, h2 |- *.
  match h1 with | k e1 end.
  match h2 with | j e2 end.
  exists (k \mul j).
  leibniz
    <- e1,
    <- e2
    in |- *.
  euclid (x \mul u) \mul (k \mul j)
    = x \mul (u \mul (k \mul j))   per multiplication.associativity x u (k \mul j)
    = x \mul ((u \mul k) \mul j)   per multiplication.associativity u k j
    = x \mul ((k \mul u) \mul j)   per multiplication.commutativity u k
    = x \mul (k \mul (u \mul j))   per multiplication.associativity k u j
    = (x \mul k) \mul (u \mul j)   per multiplication.associativity x k (u \mul j).
Qed.

(* A positive factor shared by both sides cancels, as it does from an equation. *)
(* Nat0.Law.divisibility.multiplication.cancellation *)
#[local]
Lemma cancellation
  : \forall (k : \Nat) {x : \Nat0} {y : \Nat0},
      Proposition.Divides ((+ k) \mul x) ((+ k) \mul y) -> Proposition.Divides x y.
Proof.
  intros k x y h.
  unfold Proposition.Divides in h |- *.
  match h with | w e end.
  exists w.
  leibniz (multiplication.associativity (+ k) x w) in e.
  match (x \mul w) with | | q end; match y with | | r end;
    try? [quod idem est | quod est absurdum].
  let proof qr := Nat.Law.multiplication.left.cancellation (positive.injectivity e).
  leibniz qr in |- *.
  quod idem est.
Qed.

End multiplication. (* Nat0.Law.divisibility.multiplication *)

(* Nat0.Law.divisibility.remainder *)
Theorem remainder
  : \forall (n : \Nat0) (d : \Nat), Proposition.Divides (+ d) n \Biconditional n \modulo d = 0.
Proof.
  intros n d.
  divide et impera.
  - intro h.
    lemma sum : n \add (n \modulo d) = n \add 0.
    {
      leibniz (addition.right.identity n) in |- *.
      let proof r := division.dividend.reconstruction n d.
      leibniz (division.exactness n d h) in r.
      ipso r.
    }
    ipso (addition.left.cancellation sum).
  - intro e.
    unfold Proposition.Divides in |- *.
    exists (n \div d).
    let proof r := division.dividend.reconstruction n d.
    leibniz e in r.
    leibniz (addition.right.identity ((n \div d) \mul (+ d))) in r.
    leibniz (multiplication.commutativity (+ d) (n \div d)) in |- *.
    ipso r.
Qed.

(* Nat0.Law.divisibility.reflection *)
Theorem reflection
  : \forall (d : \Nat0) (n : \Nat0), divides d n = true \Biconditional Proposition.Divides d n.
Proof.
  intros d n.
  match d with | | p end; unfold divides in |- *.
  - divide et impera.
    + intro e.
      let proof law6 := Setoid.Decidable.reflection n 0.
      modus aequans law6, e |- z.
      unfold Proposition.Divides in |- *.
      exists 0.
      leibniz z in |- *.
      quod idem est.
    + intro h.
      unfold Proposition.Divides in h.
      match h with | k hk end.
      match (Setoid.Decidable.reflection n 0) with | _ back end.
      ipso (back (Identity.symmetry hk)).
  - let proof facto := Biconditional.Law.transitivity
      (Setoid.Decidable.reflection (n \modulo p) 0)
      (Biconditional.Law.symmetry (divisibility.remainder n p)).
    ipso facto.
Qed.


(* Nat0.Law.divisibility.bound *)
Theorem bound
  : \forall (d : \Nat0) (n : \Nat), Proposition.Divides d (+ n) -> d <= + n.
Proof.
  intros d n h.
  unfold Proposition.Divides in h.
  match h with | k e end.
  match k with | | k' end.
  - match d with | | p end; ex e quodlibet.
  - leibniz (symm e) in |- *.
    leibniz (multiplication.commutativity d (+ k')) in |- *.
    ipso (multiplication.right.order.extensivity k' d).
Qed.

End divisibility. (* Nat0.Law.divisibility *)


Module gcd. (* Nat0.Law.gcd *)

(* Nat0.Law.gcd.zero *)
Theorem zero : \forall (a : \Nat0), gcd a 0 = a.
Proof.
  intros a.
  quod idem est.
Qed.

(* The two sides of [recurrence] run on different fuels, so it rests on
 * [sufficiency]: any fuel at least [b] gives the same answer.
 *)
Module fuel. (* Nat0.Law.gcd.fuel *)

(* Nat0.Law.gcd.fuel.zero *)
Lemma zero : \forall (f : \Nat) (a : \Nat0), Euclid.avec.fuel f a 0 = a.
Proof.
  intros f a.
  match f with | | f' end; quod idem est.
Qed.

(* Fuel [One] is only ever reached with nothing left to divide. *)
(* Nat0.Law.gcd.fuel.exhaustion *)
Lemma exhaustion
  : \forall (x : \Nat0) (q : \Nat), x < + q -> + q <= + Nat.One -> x = 0.
Proof.
  intros x q hx hq.
  lemma below : x < + Nat.One.
  {
    unfold Proposition.LessThanOrEqualTo in hq.
    match hq with | e | l end.
    - leibniz (symm e) in |- *.
      ipso hx.
    - ipso (order.strict.transitivity hx l).
  }
  let proof d := modus aequans (order.discreteness x 0), below.
  unfold Proposition.LessThanOrEqualTo in d.
  match d with | e | l end.
  - ipso e.
  - unfold Proposition.LessThan in l.
    match l with | k e end.
    match x with | | x' end; try [quod idem est | quod est absurdum].
Qed.

(* One step of Euclid keeps the second argument within the remaining fuel. *)
(* Nat0.Law.gcd.fuel.bound *)
Lemma bound
  : \forall (x : \Nat0) (q : \Nat) (f : \Nat),
      x < + q -> + q <= + (Nat.Successor f) -> x <= + f.
Proof.
  intros x q f hx hq.
  lemma below : x < + (Nat.Successor f).
  {
    unfold Proposition.LessThanOrEqualTo in hq.
    match hq with | e | l end.
    - leibniz (symm e) in |- *.
      ipso hx.
    - ipso (order.strict.transitivity hx l).
  }
  lemma sum : (+ f) \add (+ Nat.One) = + (Nat.Successor f).
  {
    leibniz (addition.commutativity (+ f) (+ Nat.One)) in |- *.
    quod idem est.
  }
  leibniz (symm sum) in below.
  ipso (modus aequans (order.discreteness x (+ f)), below).
Qed.

(* Nat0.Law.gcd.fuel.sufficiency *)
Lemma sufficiency
  : \forall (f : \Nat) (g : \Nat) (a : \Nat0) (b : \Nat0),
      b <= + f -> b <= + g -> Euclid.avec.fuel f a b = Euclid.avec.fuel g a b.
Proof.
  intros f.
  match f with | | f' by IH end by Nat.induction.
  -
    intros g a b hf hg.
    match b with | | q end.
    +
      leibniz
        -> (fuel.zero Nat.One a),
        -> (fuel.zero g a)
        in |- *.
      quod idem est.
    +
      lemma r : (a \modulo q) = 0.
      {
        let proof facto :=
          fuel.exhaustion (a \modulo q) q (division.remainder.boundedness a q) hf.
        ipso facto.
      }
      match g with | | g' end; try? [quod idem est].
      simpl.
      leibniz
        -> r,
        -> (fuel.zero g' (+ q))
        in |- *.
      quod idem est.
  -
    intros g a b hf hg.
    match b with | | q end.
    +
      leibniz
        -> (fuel.zero (Nat.Successor f') a),
        -> (fuel.zero g a)
        in |- *.
      quod idem est.
    +
      match g with | | g' end.
      *
        lemma r : (a \modulo q) = 0.
        {
          let proof facto
            := fuel.exhaustion (a \modulo q) q (division.remainder.boundedness a q) hg.
          ipso facto.
        }
        simpl.
        leibniz
          -> r,
          -> (fuel.zero f' (+ q))
          in |- *.
        quod idem est.
      *
        simpl.
        let proof facto := IH g' (+ q) (a \modulo q)
          (fuel.bound (a \modulo q) q f' (division.remainder.boundedness a q) hf)
          (fuel.bound (a \modulo q) q g' (division.remainder.boundedness a q) hg).
        ipso facto.
Qed.

End fuel. (* Nat0.Law.gcd.fuel *)

(* Nat0.Law.gcd.recurrence *)
Theorem recurrence
  : \forall (a : \Nat0) (q : \Nat), gcd a (+ q) = gcd (+ q) ((a \modulo q)).
Proof.
  intros a q.
  match q with | | q' end.
  -
    lemma r : (a \modulo Nat.One) = 0.
    {
      let proof facto := fuel.exhaustion (a \modulo Nat.One) Nat.One
        (division.remainder.boundedness a Nat.One)
        (Closure.Reflexive.Same (refl _)).
      ipso facto.
    }
    leibniz r in |- *.
    quod idem est.
  -
    simpl.
    match (a \modulo Nat.Successor q') with | | r end |- E.
    +
      leibniz
        -> (fuel.zero q' (+ Nat.Successor q')),
        -> (zero (+ Nat.Successor q'))
        in |- *.
      quod idem est.
    +
      simpl.
      let proof B := division.remainder.boundedness a (Nat.Successor q').
      leibniz E in B.
      let proof facto := fuel.sufficiency q' r (+ Nat.Successor q') (+ r)
        (fuel.bound (+ r) (Nat.Successor q') q' B
          (Closure.Reflexive.Same (refl _)))
        (Closure.Reflexive.Same (refl _)).
      ipso facto.
Qed.

(* Nat0.Law.gcd.divisibility *)
Theorem divisibility
  : \forall (b : \Nat0) (a : \Nat0),
      Proposition.Divides (gcd a b) a \Conjunction Proposition.Divides (gcd a b) b.
Proof.
  intros b.
  lemma descent
  : Induction.Step
      (<)
      (\fun (c : \Nat0) . \forall (a : \Nat0),
        Proposition.Divides (gcd a c) a \Conjunction Proposition.Divides (gcd a c) c).
  {
    intros c recurse a.
    match c with | | q end.
    + leibniz (gcd.zero a) in |- *.
      divide et impera.
      * ipso (divisibility.reflexivity a).
      * ipso (divisibility.top a).
    + leibniz (gcd.recurrence a q) in |- *.
      match (recurse
              ((a \modulo q))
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
                (gcd (+ q) ((a \modulo q)))
                (+ q)
                ((a \div q))
                d1.
        leibniz (multiplication.commutativity (+ q) ((a \div q))) in hm.
        let proof ha
          := divisibility.addition.closure hm d2.
        leibniz s1 in ha.
        ipso ha.
      * ipso d1.
  }
  ipso (Accessible.recursion descent b (order.strict.wellfoundedness b)).
Qed.

Module left. (* Nat0.Law.gcd.left *)

(* Nat0.Law.gcd.left.divisibility *)
Theorem divisibility
  : \forall (a : \Nat0) (b : \Nat0), Proposition.Divides (gcd a b) a.
Proof.
  intros a b.
  match (gcd.divisibility b a) with | h1 h2 end.
  ipso h1.
Qed.

Module distributivity. (* Nat0.Law.gcd.left.distributivity *)

(* Nat0.Law.gcd.left.distributivity.multiplication *)
Theorem multiplication
  : \forall (k : \Nat) (b : \Nat0) (a : \Nat0),
      (+ k) \mul gcd a b = gcd ((+ k) \mul a) ((+ k) \mul b).
Proof.
  intros k b.
  lemma descent
    : Induction.Step
        (<)
        (\fun (c : \Nat0) . \forall (a : \Nat0),
          (+ k) \mul gcd a c = gcd ((+ k) \mul a) ((+ k) \mul c)).
  {
    intros c recurse a.
    match c with | | q end.
    + leibniz (gcd.zero a) in |- *.
      lemma facto
      : (+ k) \mul a = gcd ((+ k) \mul a) 0.
      {
        leibniz (gcd.zero ((+ k) \mul a)) in |- *.
        quod idem est.
      }
      ipso facto.
    + leibniz (gcd.recurrence a q) in |- *.
      lemma facto
      : (+ k) \mul gcd (+ q) (a \modulo q) = gcd ((+ k) \mul a) (+ (k \mul q)).
      {
        leibniz (gcd.recurrence ((+ k) \mul a) (k \mul q)) in |- *.
        leibniz (modulo.homogeneity a q k) in |- *.
        lemma facto
        : (+ k) \mul gcd (+ q) (a \modulo q)
        = gcd ((+ k) \mul (+ q)) ((+ k) \mul (a \modulo q)).
        {
          ipso (recurse ((a \modulo q)) (division.remainder.boundedness a q) (+ q)).
        }
        ipso facto.
      }
      ipso facto.
  }
  ipso (Accessible.recursion descent b (order.strict.wellfoundedness b)).
Qed.

End distributivity. (* Nat0.Law.gcd.left.distributivity *)

End left. (* Nat0.Law.gcd.left *)

Module right. (* Nat0.Law.gcd.right *)

(* Nat0.Law.gcd.right.divisibility *)
Theorem divisibility
  : \forall (a : \Nat0) (b : \Nat0), Proposition.Divides (gcd a b) b.
Proof.
  intros a b.
  match (gcd.divisibility b a) with | h1 h2 end.
  ipso h2.
Qed.

End right. (* Nat0.Law.gcd.right *)

(* Nat0.Law.gcd.universality *)
Theorem universality
  : \forall (a : \Nat0) (b : \Nat0) (d : \Nat0),
      Proposition.Divides d a -> Proposition.Divides d b -> Proposition.Divides d (gcd a b).
Proof.
  lemma descent
    : Induction.Step
        (<)
        (\fun (c : \Nat0) . \forall (a : \Nat0) (d : \Nat0),
          Proposition.Divides d a -> Proposition.Divides d c -> Proposition.Divides d (gcd a c)).
  {
    intros c recurse a d h1 h2.
    match c with | | q end.
    + leibniz (gcd.zero a) in |- *.
      ipso h1.
    + leibniz (gcd.recurrence a q) in |- *.
      lemma remainder : Proposition.Divides d (a \modulo q).
      {
        match (division.specification a q) with | s1 s2 end.
        leibniz (symm s1) in h1.
        let proof hm
          := divisibility.multiplication.closure
                d
                (+ q)
                ((a \div q))
                h2.
        leibniz (multiplication.commutativity (+ q) ((a \div q))) in hm.
        ipso (divisibility.addition.cancellation hm h1).
      }
      let proof below
        := recurse
            ((a \modulo q))
            (division.remainder.boundedness a q)
            (+ q)
            d
            h2.
      ipso (modus ponens below, remainder).
  }
  intros a b.
  ipso (Accessible.recursion descent b (order.strict.wellfoundedness b) a).
Qed.

(* Nat0.Law.gcd.commutativity *)
Theorem commutativity
  : \forall (a : \Nat0) (b : \Nat0), gcd a b = gcd b a.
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
(* Nat0.Law.gcd.infimum *)
#[local]
Lemma infimum
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0),
      Proposition.Divides c (gcd a b) \Biconditional (Proposition.Divides c a \Conjunction Proposition.Divides c b).
Proof.
  intros a b c.
  divide et impera.
  - intro h.
    let proof facto
      := (divisibility.transitivity h (gcd.left.divisibility a b)) \conj
          (divisibility.transitivity h (gcd.right.divisibility a b)).
    ipso facto.
  - intro h.
    match h with | ca cb end.
    ipso (gcd.universality a b c ca cb).
Qed.

Module multiplication. (* Nat0.Law.gcd.multiplication *)

(* Nat0.Law.gcd.multiplication.cancellation *)
Theorem cancellation
  : \forall (p : \Nat0) (q : \Nat0) (r : \Nat0),
      Proposition.Divides p (q \mul r) -> gcd p q = (+ Nat.One) -> Proposition.Divides p r.
Proof.
  intros p q r h unity.
  match r with | | s end.
  - ipso (divisibility.top p).
  - lemma scaled
    : gcd ((+ s) \mul p) ((+ s) \mul q) = (+ s).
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
            ((+ s) \mul p)
            ((+ s) \mul q)
            p hp h.
    leibniz scaled in u.
    ipso u.
Qed.

End multiplication. (* Nat0.Law.gcd.multiplication *)


Module nat. (* Nat0.Law.gcd.nat *)

(* Nat0.Law.gcd.nat.zero *)
Theorem zero
  : \forall (a : \Nat0) (q : \Nat), (a \modulo q) = 0 -> gcd.nat a q = q.
Proof.
  intros a q e.
  unfold gcd.nat in |- *.
  leibniz
    -> (gcd.recurrence a q),
    -> e,
    -> (gcd.zero (+ q))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Law.gcd.nat.recurrence *)
Theorem recurrence
  : \forall (a : \Nat0) (q : \Nat) (r : \Nat),
      (a \modulo q) = + r -> gcd.nat a q = gcd.nat (+ q) r.
Proof.
  intros a q r e.
  unfold gcd.nat in |- *.
  leibniz
    -> (gcd.recurrence a q),
    -> e
    in |- *.
  quod idem est.
Qed.

(* Nat0.Law.gcd.nat.specification *)
Theorem specification
  : \forall (q : \Nat) (a : \Nat0), gcd a (+ q) = + (gcd.nat a q).
Proof.
  intros q.
  lemma descent
  : Induction.Step
    (<)%n
    (\fun (c : \Nat) . \forall (a : \Nat0), gcd a (+ c) = + (gcd.nat a c)).
  {
    intros c recurse a.
    leibniz (gcd.recurrence a c) in |- *.
    match (a \modulo c) with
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
      ipso (recurse r lt (+ c)).
  }
  ipso (Accessible.recursion descent q (WF.accessibility q)).
Qed.

Module left. (* Nat0.Law.gcd.nat.left *)

(* Nat0.Law.gcd.nat.left.divisibility *)
Theorem divisibility
  : \forall (a : \Nat0) (q : \Nat), Proposition.Divides (+ (gcd.nat a q)) a.
Proof.
  intros a q.
  let proof h := gcd.left.divisibility a (+ q).
  leibniz (gcd.nat.specification q a) in h.
  ipso h.
Qed.

Module distributivity. (* Nat0.Law.gcd.nat.left.distributivity *)

(* Nat0.Law.gcd.nat.left.distributivity.multiplication *)
Theorem multiplication
  : \forall (k : \Nat) (q : \Nat) (a : \Nat0),
      (k \mul gcd.nat a q) = gcd.nat ((+ k) \mul a) (k \mul q).
Proof.
  intros k q a.
  let proof h
    := gcd.left.distributivity.multiplication k (+ q) a.
  leibniz (gcd.nat.specification q a) in h.
  let proof h
    : (+ k) \mul (+ (gcd.nat a q)) = gcd ((+ k) \mul a) (+ (k \mul q))
    := h.
  leibniz (gcd.nat.specification (k \mul q) ((+ k) \mul a)) in h.
  let proof h
    : (+ (k \mul gcd.nat a q)) = (+ (gcd.nat ((+ k) \mul a) (k \mul q)))
    := h.
  ipso (positive.injectivity h).
Qed.

End distributivity. (* Nat0.Law.gcd.nat.left.distributivity *)

End left. (* Nat0.Law.gcd.nat.left *)

Module right. (* Nat0.Law.gcd.nat.right *)

(* Nat0.Law.gcd.nat.right.divisibility *)
Theorem divisibility
  : \forall (a : \Nat0) (q : \Nat), Proposition.Divides (+ (gcd.nat a q)) (+ q).
Proof.
  intros a q.
  let proof h := gcd.right.divisibility a (+ q).
  leibniz (gcd.nat.specification q a) in h.
  ipso h.
Qed.

(* Nat0.Law.gcd.nat.right.annihilation *)
Theorem annihilation
  : \forall (a : \Nat0), gcd.nat a Nat.One = Nat.One.
Proof.
  intro a.
  let proof down := gcd.nat.right.divisibility a Nat.One.
  let proof up := divisibility.bottom (+ (gcd.nat a Nat.One)).
  let proof e := divisibility.antisymmetry down up.
  ipso (positive.injectivity e).
Qed.

End right. (* Nat0.Law.gcd.nat.right *)

(* Nat0.Law.gcd.nat.divisibility *)
Theorem divisibility
  : \forall (a : \Nat0) (q : \Nat),
      Proposition.Divides (+ (gcd.nat a q)) a \Conjunction Proposition.Divides (+ (gcd.nat a q)) (+ q).
Proof.
  intros a q.
  divide et impera.
  - ipso (gcd.nat.left.divisibility  a q).
  - ipso (gcd.nat.right.divisibility a q).
Qed.

(* Nat0.Law.gcd.nat.exhaustiveness *)
Theorem exhaustiveness
  : \forall (a : \Nat0) (q : \Nat),
      gcd.nat
        (a \div (gcd.nat a q))
        (quotient.nat.exact
          q (gcd.nat a q)
          (gcd.nat.right.divisibility a q))
      = Nat.One.
Proof.
  intros a q.
  lemma top
  : (+ (gcd.nat a q)) \mul (a \div (gcd.nat a q)) = a.
  {
    let proof e
      := division.exactness
            a (gcd.nat a q)
            (gcd.nat.left.divisibility a q).
    leibniz (multiplication.commutativity
                (+ (gcd.nat a q))
                (a \div (gcd.nat a q))) in |- *.
    ipso e.
  }
  lemma bottom
  : (gcd.nat a q \mul quotient.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))
  = q.
  {
    let proof s
      := quotient.nat.exact.specification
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
      (Nat.Law.multiplication.commutativity
          (gcd.nat a q)
          (quotient.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))) in |- *.
    ipso e.
  }
  let proof dist
    := gcd.nat.left.distributivity.multiplication
          (gcd.nat a q)
          (quotient.nat.exact q (gcd.nat a q) (gcd.nat.right.divisibility a q))
          (a \div (gcd.nat a q)).
  leibniz
    -> top,
    -> bottom
    in dist.
  match (Nat.Law
    .multiplication
    .identity (gcd.nat a q))
  with
  | _ unit
  end.
  let proof chain := trans dist, (symm unit).
  match (Nat.Law
    .multiplication.cancellativity
        (gcd.nat a q)
        (gcd.nat
            (a \div (gcd.nat a q))
            (quotient.nat.exact
                q (gcd.nat a q)
                (gcd.nat.right.divisibility a q)))
        Nat.One)
  with
  | cancel _
  end.
  ipso (cancel chain).
Qed.

End nat. (* Nat0.Law.gcd.nat *)

End gcd. (* Nat0.Law.gcd *)

Module lcm. (* Nat0.Law.lcm *)

Module right. (* Nat0.Law.lcm.right *)

(* Nat0.Law.lcm.right.annihilation *)
Theorem annihilation : \forall (a : \Nat0), lcm a 0 = 0.
Proof.
  intros a.
  unfold lcm in |- *.
  match a with | | p end; quod idem est.
Qed.

(* Nat0.Law.lcm.right.divisibility *)
Theorem divisibility
  : \forall (a : \Nat0) (b : \Nat0), Proposition.Divides b (lcm a b).
Proof.
  intros a b.
  unfold lcm in |- *.
  match (gcd a b) with | | g end |- e.
  - ipso (divisibility.top b).
  - let proof ga := gcd.left.divisibility a b.
    let proof gb := gcd.right.divisibility a b.
    leibniz e in ga, gb.
    let proof ea := division.exactness a g ga.
    let proof eb := division.exactness b g gb.
    lemma facto : Proposition.Divides b (a \mul (b \div g)).
    {
      unfold Proposition.Divides in |- *.
      exists (a \div g).
      lemma shuffle
        : ((b \div g) \mul (+ g)) \mul (a \div g)
            = ((a \div g) \mul (+ g)) \mul (b \div g).
      {
        euclid ((b \div g) \mul (+ g)) \mul (a \div g)
          = (b \div g) \mul ((+ g) \mul (a \div g))
              per multiplication.associativity (b \div g) (+ g) (a \div g)
          = (b \div g) \mul ((a \div g) \mul (+ g))
              per multiplication.commutativity (+ g) (a \div g)
          = ((b \div g) \mul (a \div g)) \mul (+ g)
              per multiplication.associativity (b \div g) (a \div g) (+ g)
          = ((a \div g) \mul (b \div g)) \mul (+ g)
              per multiplication.commutativity (b \div g) (a \div g)
          = (a \div g) \mul ((b \div g) \mul (+ g))
              per multiplication.associativity (a \div g) (b \div g) (+ g)
          = (a \div g) \mul ((+ g) \mul (b \div g))
              per multiplication.commutativity (+ g) (b \div g)
          = ((a \div g) \mul (+ g)) \mul (b \div g)
              per multiplication.associativity (a \div g) (+ g) (b \div g).
      }
      leibniz
        -> eb,
        -> ea
        in shuffle.
      ipso shuffle.
    }
    ipso facto.
Qed.

End right. (* Nat0.Law.lcm.right *)

(* Nat0.Law.lcm.product *)
Theorem product : \forall (a : \Nat0) (b : \Nat0), gcd a b \mul lcm a b = a \mul b.
Proof.
  intros a b.
  unfold lcm in |- *.
  match (gcd a b) with | | g end |- e.
  - let proof ga := gcd.left.divisibility a b.
    leibniz e in ga.
    unfold Proposition.Divides in ga.
    match ga with | w ew end.
    leibniz (symm ew) in |- *.
    quod idem est.
  - let proof gb := gcd.right.divisibility a b.
    leibniz e in gb.
    let proof eb := division.exactness b g gb.
    lemma facto : (+ g) \mul (a \mul (b \div g)) = a \mul b.
    {
      euclid (+ g) \mul (a \mul (b \div g))
        = ((+ g) \mul a) \mul (b \div g)
            per multiplication.associativity (+ g) a (b \div g)
        = (a \mul (+ g)) \mul (b \div g)
            per multiplication.commutativity (+ g) a
        = a \mul ((+ g) \mul (b \div g))
            per multiplication.associativity a (+ g) (b \div g)
        = a \mul ((b \div g) \mul (+ g))
            per multiplication.commutativity (+ g) (b \div g)
        = a \mul b per eb.
    }
    ipso facto.
Qed.

(* [a \mul b] divides [c \mul a] and [c \mul b], so it divides their [gcd], [c \mul gcd a b];
 * cancelling [gcd a b] leaves [lcm a b] dividing [c].
 *)
(* Nat0.Law.lcm.universality *)
Theorem universality
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0),
      Proposition.Divides a c -> Proposition.Divides b c -> Proposition.Divides (lcm a b) c.
Proof.
  intros a b c ha hb.
  match c with | | k end.
  - ipso (divisibility.top (lcm a b)).
  - unfold lcm in |- *.
    match (gcd a b) with | | g end |- e.
    + let proof ga := gcd.left.divisibility a b.
      leibniz e in ga.
      unfold Proposition.Divides in ga.
      match ga with | w ew end.
      leibniz (symm ew) in ha.
      ipso ha.
    + let proof p := lcm.product a b.
      unfold lcm in p.
      leibniz e in p.
      let proof p
        : (+ g) \mul (a \mul (b \div g)) = a \mul b
        := p.
      unfold Proposition.Divides in ha, hb.
      match ha with | s es end.
      match hb with | t et end.
      lemma ka : Proposition.Divides (a \mul b) ((+ k) \mul a).
      {
        unfold Proposition.Divides in |- *.
        exists t.
        euclid (a \mul b) \mul t
          = a \mul (b \mul t) per multiplication.associativity a b t
          = (b \mul t) \mul a per multiplication.commutativity (b \mul t) a
          = (+ k) \mul a       per et.
      }
      lemma kb : Proposition.Divides (a \mul b) ((+ k) \mul b).
      {
        unfold Proposition.Divides in |- *.
        exists s.
        euclid (a \mul b) \mul s
          = a \mul (b \mul s) per multiplication.associativity a b s
          = a \mul (s \mul b) per multiplication.commutativity s b
          = (a \mul s) \mul b per multiplication.associativity a s b
          = (+ k) \mul b       per es.
      }
      let proof u := gcd.universality ((+ k) \mul a) ((+ k) \mul b) (a \mul b) ka kb.
      leibniz (symm (gcd.left.distributivity.multiplication k b a)) in u.
      leibniz?
        e,
        p
        in u.
      leibniz (multiplication.commutativity (+ k) (+ g)) in u.
      unfold Proposition.Divides in u.
      match u with | w ew end.
      leibniz (multiplication.associativity (+ g) (a \mul (b \div g)) w) in ew.
      lemma facto : Proposition.Divides (a \mul (b \div g)) (+ k).
      {
        unfold Proposition.Divides in |- *.
        exists w.
        match (a \mul (b \div g) \mul w) with | | q end; try? [quod est absurdum].
        let proof qk := Nat.Law.multiplication.left.cancellation (positive.injectivity ew).
        leibniz qk in |- *.
        quod idem est.
      }
      ipso facto.
Qed.

Module left. (* Nat0.Law.lcm.left *)

(* Nat0.Law.lcm.left.annihilation *)
Theorem annihilation : \forall (a : \Nat0), lcm 0 a = 0.
Proof.
  intros a.
  unfold lcm in |- *.
  match (gcd 0 a) with | | g end; quod idem est.
Qed.

(* Nat0.Law.lcm.left.divisibility *)
Theorem divisibility
  : \forall (a : \Nat0) (b : \Nat0), Proposition.Divides a (lcm a b).
Proof.
  intros a b.
  unfold lcm in |- *.
  match (gcd a b) with | | g end.
  - ipso (divisibility.top a).
  - let proof facto
      := divisibility.multiplication.closure a a (b \div g) (divisibility.reflexivity a).
    ipso facto.
Qed.

Module distributivity. (* Nat0.Law.lcm.left.distributivity *)

(* The right side divides the left, as [gcd a b] and [gcd a c] both do. Back: with
 * [e] the [gcd] of those two, the left side times [e] divides [gcd a b \mul gcd a c],
 * which is [e] times the right side, and [e] cancels.
 *)
(* Nat0.Law.lcm.left.distributivity.gcd *)
Theorem gcd
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0), gcd a (lcm b c) = lcm (gcd a b) (gcd a c).
Proof.
  intros a b c.
  lemma scale : \forall (k : \Nat0) (u : \Nat0) (v : \Nat0),
    k \mul gcd u v = gcd (k \mul u) (k \mul v).
  {
    intros k u v.
    match k with | | p end; try? [quod idem est].
    ipso (gcd.left.distributivity.multiplication p v u).
  }
  lemma below : Proposition.Divides (lcm (gcd a b) (gcd a c)) (gcd a (lcm b c)).
  {
    let proof facto
      := lcm.universality (gcd a b) (gcd a c) (gcd a (lcm b c))
          (gcd.universality a (lcm b c) (gcd a b)
            (gcd.left.divisibility a b)
            (divisibility.transitivity
              (gcd.right.divisibility a b) (lcm.left.divisibility b c)))
          (gcd.universality a (lcm b c) (gcd a c)
            (gcd.left.divisibility a c)
            (divisibility.transitivity
              (gcd.right.divisibility a c) (lcm.right.divisibility b c))).
    ipso facto.
  }
  lemma above : Proposition.Divides (gcd a (lcm b c)) (lcm (gcd a b) (gcd a c)).
  {
    let proof ed1 := gcd.left.divisibility (gcd a b) (gcd a c).
    let proof ed2 := gcd.right.divisibility (gcd a b) (gcd a c).
    let proof product := lcm.product (gcd a b) (gcd a c).
    match (gcd (gcd a b) (gcd a c)) with | | k end.
    - unfold Proposition.Divides in ed1.
      match ed1 with | w ew end.
      let proof ew
        : 0 = gcd a b
        := ew.
      leibniz (symm ew) in |- *.
      leibniz (lcm.left.annihilation (gcd a c)) in |- *.
      ipso (divisibility.top (gcd a (lcm b c))).
    - let proof ea
        : Proposition.Divides (+ k) a
        := divisibility.transitivity ed1 (gcd.left.divisibility a b).
      let proof eb
        : Proposition.Divides (+ k) b
        := divisibility.transitivity ed1 (gcd.right.divisibility a b).
      let proof ec
        : Proposition.Divides (+ k) c
        := divisibility.transitivity ed2 (gcd.right.divisibility a c).
      let proof ebc
        : Proposition.Divides (+ k) (gcd b c)
        := gcd.universality b c (+ k) eb ec.
      let proof ga := gcd.left.divisibility a (lcm b c).
      let proof gl := gcd.right.divisibility a (lcm b c).
      let proof aa := divisibility.multiplication.monotonicity ga ea.
      let proof ac := divisibility.multiplication.monotonicity ga ec.
      let proof ba := divisibility.multiplication.monotonicity ga eb.
      leibniz (multiplication.commutativity a b) in ba.
      let proof bc := divisibility.multiplication.monotonicity gl ebc.
      leibniz
        -> (multiplication.commutativity (lcm b c) (gcd b c)),
        -> (lcm.product b c)
        in bc.
      let proof q1 := gcd.universality (a \mul a) (a \mul c) _ aa ac.
      leibniz?
        (scale a a c),
        (multiplication.commutativity a (gcd a c))
        in q1.
      let proof q2 := gcd.universality (b \mul a) (b \mul c) _ ba bc.
      leibniz?
        (scale b a c),
        (multiplication.commutativity b (gcd a c))
        in q2.
      let proof q3 := gcd.universality (gcd a c \mul a) (gcd a c \mul b) _ q1 q2.
      leibniz?
        (scale (gcd a c) a b),
        (multiplication.commutativity (gcd a c) (gcd a b)),
        &product,
        (multiplication.commutativity (gcd a (lcm b c)) (+ k))
        in q3.
      ipso (divisibility.multiplication.cancellation k q3).
  }
  ipso (divisibility.antisymmetry above below).
Qed.

End distributivity. (* Nat0.Law.lcm.left.distributivity *)

End left. (* Nat0.Law.lcm.left *)

(* Nat0.Law.lcm.commutativity *)
Theorem commutativity : \forall (a : \Nat0) (b : \Nat0), lcm a b = lcm b a.
Proof.
  intros a b.
  let proof facto := divisibility.antisymmetry
    (lcm.universality a b (lcm b a)
      (lcm.right.divisibility b a) (lcm.left.divisibility b a))
    (lcm.universality b a (lcm a b)
      (lcm.right.divisibility a b) (lcm.left.divisibility a b)).
  ipso facto.
Qed.

(* [lcm a b] divides [c] exactly when both do. *)
(* Nat0.Law.lcm.supremum *)
#[local]
Lemma supremum
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0),
      Proposition.Divides (lcm a b) c \Biconditional (Proposition.Divides a c \Conjunction Proposition.Divides b c).
Proof.
  intros a b c.
  divide et impera.
  - intro h.
    let proof facto
      := (divisibility.transitivity (lcm.left.divisibility a b) h) \conj
          (divisibility.transitivity (lcm.right.divisibility a b) h).
    ipso facto.
  - intro h.
    match h with | ac bc end.
    ipso (lcm.universality a b c ac bc).
Qed.

End lcm. (* Nat0.Law.lcm *)

Module lattice. (* Nat0.Law.lattice *)

(* Divisibility is a lattice on [Nat0], with [gcd] as meet and [lcm] as join. It is
 * not an instance, so the lattice found for [Nat0] stays the one of [<=].
 *)
(* Nat0.Law.lattice.divisibility *)
Theorem divisibility : Lattice Proposition.Divides gcd lcm.
Proof.
  let proof facto
    := {| Lattice.pre_order :=
            {| Order.Pre.reflexivity :=
                {| Reflexive.reflexivity := divisibility.reflexivity |}
            ; Order.Pre.transitivity :=
                {| Transitive.transitivity := @divisibility.transitivity |} |}
        ; Lattice.infimum := gcd.infimum
        ; Lattice.supremum := lcm.supremum |}.
  ipso facto.
Qed.

(* The bounds and the distributivity of the divisibility lattice, not instances either. *)
Module divisibility. (* Nat0.Law.lattice.divisibility *)

(* [1] divides every number, and every number divides [0]. *)
(* Nat0.Law.lattice.divisibility.bounded *)
Theorem bounded : Lattice.Bounded Proposition.Divides gcd lcm (+ Nat.One) 0.
Proof.
  let proof facto
    := {| Lattice.Bounded.bounded_below_lattice :=
            {| Lattice.Bounded.Below.lattice := lattice.divisibility
            ; Lattice.Bounded.Below.bottom := divisibility.bottom |}
        ; Lattice.Bounded.bounded_above_lattice :=
            {| Lattice.Bounded.Above.lattice := lattice.divisibility
            ; Lattice.Bounded.Above.top := divisibility.top |} |}.
  ipso facto.
Qed.

(* [gcd] distributes over [lcm]. *)
(* Nat0.Law.lattice.divisibility.distributive *)
Theorem distributive : Lattice.Distributive Proposition.Divides gcd lcm.
Proof.
  lemma distributivity
    : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0),
        Lattice.Proposition.Equivalent (L := lattice.divisibility)
          (gcd a (lcm b c)) (lcm (gcd a b) (gcd a c)).
  {
    intros a b c.
    leibniz (lcm.left.distributivity.gcd a b c) in |- *.
    let proof facto
      := Lattice.Law.equivalence.reflexivity (L := lattice.divisibility)
          (lcm (gcd a b) (gcd a c)).
    ipso facto.
  }
  let proof facto
    := {| Lattice.Distributive.lattice := lattice.divisibility
        ; Lattice.Distributive.distributivity := distributivity |}.
  ipso facto.
Qed.

End divisibility. (* Nat0.Law.lattice.divisibility *)

End lattice. (* Nat0.Law.lattice *)

Module coprimality. (* Nat0.Law.coprimality *)

(* [a] and [b] share no divisor but one exactly when their greatest common divisor is one. *)
(* Nat0.Law.coprimality.specification *)
Theorem specification
  : \forall (a : \Nat0) (b : \Nat0), Proposition.Coprime a b \Biconditional gcd a b = + Nat.One.
Proof.
  intros a b.
  unfold Proposition.Coprime in |- *.
  divide et impera.
  - intro only.
    ipso (only (gcd a b) (gcd.left.divisibility a b) (gcd.right.divisibility a b)).
  - intros one d da db.
    let proof below := gcd.universality a b d da db.
    leibniz one in below.
    ipso (divisibility.antisymmetry below (divisibility.bottom d)).
Qed.

(* Nat0.Law.coprimality.reflection *)
Theorem reflection
  : \forall (a : \Nat0) (b : \Nat0), test.coprime a b = true \Biconditional Proposition.Coprime a b.
Proof.
  intros a b.
  unfold test.coprime in |- *.
  let proof tested := Setoid.Decidable.reflection (gcd a b) (+ Nat.One).
  divide et impera.
  - intro t.
    ipso (modus aequans (coprimality.specification a b), (modus aequans tested, t)).
  - intro c.
    ipso (modus aequans tested, (modus aequans (coprimality.specification a b), c)).
Qed.


End coprimality. (* Nat0.Law.coprimality *)

Module trial. (* Nat0.Law.trial *)

(* Nat0.Law.trial.specification *)
Theorem specification
  : \forall (n : \Nat0) (d : \Nat),
      trial n d = true
      \Biconditional \forsome (e : \Nat), (e <= d)%n \Conjunction Proposition.Divides (+ (Nat.Successor e)) n.
Proof.
  intros n d.
  match d with | | d' by IH end by Nat.induction.
  - unfold trial in |- *.
    divide et impera.
    + intro h.
      modus aequans (divisibility.reflection (+ two) n), h |- dv.
      exists Nat.One.
      divide et impera.
      * ipso (Closure.Reflexive.Same (refl Nat.One)).
      * ipso dv.
    + intro h.
      match h with | e he end.
      match he with | bounded dv end.
      unfold ( _ <= _ )%n in bounded.
      match bounded with | same | below end.
      * leibniz same in dv.
        match (divisibility.reflection (+ two) n) with | _ back end.
        ipso (back dv).
      * unfold ( _ < _ )%n in below.
        match below with | k ek end.
        match e with | | e' end; ex ek quodlibet.
  - unfold trial in |- *.
    divide et impera.
    + intro h.
      match (divides (+ (Nat.Successor (Nat.Successor d'))) n) with | | end |- D.
      * modus aequans
          (divisibility.reflection (+ (Nat.Successor (Nat.Successor d'))) n), D
        |- dv.
        exists (Nat.Successor d').
        divide et impera.
        -- ipso (Closure.Reflexive.Same (refl (Nat.Successor d'))).
        -- ipso dv.
      * simpl h.
        modus aequans IH, h |- w.
        match w with | e he end.
        match he with | bounded dv end.
        match (Nat.Law.order.discreteness e d') with | _ back end.
        exists e.
        divide et impera.
        -- ipso (Closure.Reflexive.Step (back bounded)).
        -- ipso dv.
    + intro h.
      match h with | e he end.
      match he with | bounded dv end.
      unfold ( _ <= _ )%n in bounded.
      match bounded with | same | below end.
      * leibniz same in dv.
        match (divisibility.reflection (+ (Nat.Successor (Nat.Successor d'))) n) with | _ back end.
        leibniz (back dv) in |- *.
        quod idem est.
      * match (Nat.Law.order.discreteness e d') with | forth _ end.
        match IH with | _ back end.
        lemma rest : trial n d' = true.
        {
          ipso (back (Exists.introduction e ((forth below) \conj dv))).
        }
        match (divides (+ (Nat.Successor (Nat.Successor d'))) n) with | | end;
          simpl.
        -- quod idem est.
        -- ipso rest.
Qed.

End trial. (* Nat0.Law.trial *)

Module compositeness. (* Nat0.Law.compositeness *)

(* Nat0.Law.compositeness.reflection *)
Theorem reflection : \forall (n : \Nat0), test.composite n = true \Biconditional Proposition.Composite n.
Proof.
  intros n.
  match n with | | p end.
  - unfold test.composite in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      unfold Proposition.Composite in h.
      match h with | k hk end.
      match hk with | _ rest end.
      match rest with | below _ end.
      unfold ( _ < _ ) in below.
      match below with | j ej end.
      match k with | | q end; ex ej quodlibet.
  - match p with | | p' end.
    + unfold test.composite in |- *.
      divide et impera.
      * quod est absurdum.
      * intro h.
        unfold Proposition.Composite in h.
        match h with | k hk end.
        match hk with | above rest end.
        match rest with | below _ end.
        ex (order.strict.irreflexivity (+ Nat.One) (order.strict.transitivity above below))
          quodlibet.
    + match p' with | | d end.
      * unfold test.composite in |- *.
        divide et impera.
        --
          quod est absurdum.
        --
          intro h.
          unfold Proposition.Composite in h.
          match h with | k hk end.
          match hk with | above rest end.
          match rest with | below _ end.
          match k with | | q end.
          ++
            unfold ( _ < _ ) in above.
            match above with | j ej end.
            ex ej quodlibet.
          ++
            match q with | | e end.
            ** ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
            **
              match (positive.order.embedding (Nat.Successor e) two) with | forth _ end.
              let proof small := Nat.Law.successor.order.monotonicity.inversion (forth below).
              unfold ( _ < _ )%n in small.
              match small with | j ej end.
              match e with | | e' end; ex ej quodlibet.
      * unfold test.composite in |- *.
        divide et impera.
        --
          intro h.
          match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with | forth _ end.
          match (forth h) with | e he end.
          match he with | bounded dv end.
          unfold Proposition.Composite in |- *.
          exists (+ (Nat.Successor e)).
          match (positive.order.embedding Nat.One (Nat.Successor e)) with | _ up end.
          match (positive.order.embedding
                  (Nat.Successor e)
                  (Nat.Successor (Nat.Successor d))) with
          | _ up'
          end.
          match (Nat.Law.order.discreteness e d) with | _ back end.
          lemma above : (Nat.One < Nat.Successor e)%n.
          {
            unfold ( _ < _ )%n in |- *.
            exists e.
            quod idem est.
          }
          divide et impera.
          ++ ipso (up above).
          ++
            divide et impera.
            ** ipso (up' (Nat.Law.successor.order.monotonicity (back bounded))).
            ** ipso dv.
        --
          intro h.
          unfold Proposition.Composite in h.
          match h with | k hk end.
          match hk with | above rest end.
          match rest with | below dv end.
          match k with | | q end.
          ++
            unfold ( _ < _ ) in above.
            match above with | j ej end.
            ex ej quodlibet.
          ++
            match q with | | e end.
            ** ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
            **
              match (positive.order.embedding
                      (Nat.Successor e)
                      (Nat.Successor (Nat.Successor d))) with
              | forth _
              end.
              let proof small := Nat.Law.successor.order.monotonicity.inversion (forth below).
              match (Nat.Law.order.discreteness e d) with | down _ end.
              match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
              | _ back
              end.
              ipso (back (Exists.introduction e ((down small) \conj dv))).
Qed.


Module divisor. (* Nat0.Law.compositeness.divisor *)

(* A composite [n] is [d \mul k]: when [d \mul d] passes [n], the cofactor [k] lies
 * below [d], so [k \mul k] does not pass [n].
 *)
(* Nat0.Law.compositeness.divisor.boundedness *)
Theorem boundedness
  : \forall (n : \Nat0),
      Proposition.Composite n -> \forsome (d : \Nat0),
        (+ Nat.One) < d \Conjunction d \mul d <= n \Conjunction Proposition.Divides d n.
Proof.
  intros n h.
  match h with | d rest end.
  match rest with | above rest' end.
  match rest' with | below dv end.
  match dv with | k e end.
  match (Ordered.trichotomy (d \mul d) n) with | small | rest'' end.
  - exists d.
    ipso (above \conj ((Closure.Reflexive.Step small) \conj (Exists.introduction k e))).
  - match rest'' with | same | big end.
    + exists d.
      ipso (above \conj ((Closure.Reflexive.Same same) \conj (Exists.introduction k e))).
    + lemma smaller : k < d.
      {
        match (Ordered.trichotomy k d) with | less | rest3 end.
        - ipso less.
        - lemma lower : d <= k.
          {
            match rest3 with | same' | greater end.
            - ipso (Closure.Reflexive.Same (symm same')).
            - ipso (Closure.Reflexive.Step greater).
          }
          lemma reached : d \mul d <= n.
          {
            leibniz (symm e) in |- *.
            ipso (multiplication.left.order.monotonicity d d k lower).
          }
          ex (order.strict.irreflexivity n (Closure.Reflexive.Law.right.absorption big reached))
            quodlibet.
      }
      exists k.
      divide et impera.
      * match k with | | p end.
        { match (multiplication.annihilativity d) with | _ zero end.
          leibniz zero in e.
          leibniz (symm e) in below.
          ex (order.strict.irreflexivity 0
                (Closure.Reflexive.Law.left.absorption (order.bottom d) below))
            quodlibet.
        }
        match p with | One | Successor p' end.
        { leibniz (multiplication.right.identity d) in e.
          leibniz e in below.
          ex (order.strict.irreflexivity n below) quodlibet.
        }
        unfold Proposition.LessThan in |- *.
        exists p'.
        quod idem est.
      * divide et impera.
        { leibniz?
            e,
            (multiplication.commutativity d k)
            in |- *.
          let proof facto := multiplication.left.order.monotonicity k k d (Closure.Reflexive.Step smaller).
          ipso facto.
        }
        ipso (Exists.introduction d (trans (multiplication.commutativity k d), e)).
Qed.

End divisor. (* Nat0.Law.compositeness.divisor *)

End compositeness. (* Nat0.Law.compositeness *)

Module primality. (* Nat0.Law.primality *)

(* Nat0.Law.primality.reflection *)
Theorem reflection : \forall (n : \Nat0), test.prime n = true \Biconditional Proposition.Prime n.
Proof.
  intros n.
  match n with | | p end.
  - unfold test.prime in |- *.
    divide et impera.
    + quod est absurdum.
    + intro h.
      unfold Proposition.Prime in h.
      match h with | above _ end.
      unfold ( _ < _ ) in above.
      match above with | k e end.
      ex e quodlibet.
  - match p with | | p' end.
    + unfold test.prime in |- *.
      divide et impera.
      * quod est absurdum.
      * intro h.
        unfold Proposition.Prime in h.
        match h with | above _ end.
        ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
    + match p' with | | d end.
      * unfold test.prime in |- *.
        divide et impera.
        --
          intro h.
          unfold Proposition.Prime in |- *.
          divide et impera.
          ++
            unfold ( _ < _ ) in |- *.
            exists Nat.One.
            quod idem est.
          ++
            intros k hk.
            match (divisibility.bound k two hk) with | same | below end.
            ** ipso (_ \disj same).
            **
              match k with | | q end.
              --- unfold Proposition.Divides in hk.
                  match hk with | j ej end.
                  ex ej quodlibet.
              --- match q with | | e end.
                  +++ ipso ((refl (+ Nat.One)) \disj _).
                  +++ match (positive.order.embedding
                              (Nat.Successor e)
                              two) with
                      | forth _
                      end.
                      let proof small :=
                        Nat.Law.successor.order.monotonicity.inversion (forth below).
                      unfold ( _ < _ )%n in small.
                      match small with | j ej end.
                      match e with | | e' end; ex ej quodlibet.
        --
          intro h.
          quod idem est.
      * unfold test.prime in |- *.
        divide et impera.
        --
          intro h.
          match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried;
            try? [quod est absurdum].
          unfold Proposition.Prime in |- *.
          divide et impera.
          ++
            unfold ( _ < _ ) in |- *.
            exists (Nat.Successor d).
            quod idem est.
          ++
            intros k hk.
            match (divisibility.bound k (Nat.Successor (Nat.Successor d)) hk) with
            | same | below
            end.
            **  ipso (_ \disj same).
            **  match k with | | q end.
                --- unfold Proposition.Divides in hk.
                    match hk with | j ej end.
                    ex ej quodlibet.
                --- match q with | | e end.
                    +++ ipso ((refl (+ Nat.One)) \disj _).
                    +++ match (positive.order.embedding
                                (Nat.Successor e)
                                (Nat.Successor (Nat.Successor d))) with
                        | forth _
                        end.
                        let proof small
                          := Nat.Law.successor.order.monotonicity.inversion (forth below).
                        match (Nat.Law.order.discreteness e d) with | down _ end.
                        match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d)
                        with
                        | _ back
                        end.
                        let proof hit := back (Exists.introduction e ((down small) \conj hk)).
                        leibniz tried in hit.
                        ex hit quodlibet.
        --
          intro h.
          match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried;
            try? [quod idem est].
          match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
          | forth _
          end.
          match (forth tried) with | e he end.
          match he with | bounded dv end.
          unfold Proposition.Prime in h.
          match h with | _ only end.
          match (only (+ (Nat.Successor e)) dv) with | one | whole end.
          ++
            let proof one' := positive.injectivity one.
            ex one' quodlibet.
          ++
            let proof whole' := Nat.Law.successor.injectivity (positive.injectivity whole).
            match (Nat.Law.order.discreteness e d) with | _ up end.
            let proof strict := up bounded.
            leibniz whole' in strict.
            ex (Nat.Law.order.strict.irreflexivity (Nat.Successor d) strict) quodlibet.
Qed.

(* Nat0.Law.primality.parity *)
Theorem parity
  : \forall (p : \Nat0), Proposition.Prime p -> Proposition.Even p -> p = + two.
Proof.
  intros p h ev.
  unfold Proposition.Prime in h.
  match h with | _ only end.
  unfold Proposition.Even in ev.
  match (only (+ two) ev) with | one | whole end.
  - let proof one' := positive.injectivity one.
    ex one' quodlibet.
  - ipso whole.
Qed.

(* Nat0.Law.primality.coprimality *)
Theorem coprimality
  : \forall (p : \Nat0) (n : \Nat0), Proposition.Prime p -> \neg (Proposition.Divides p n) -> Proposition.Coprime p n.
Proof.
  intros p n h free.
  unfold Proposition.Prime in h.
  match h with | _ only end.
  lemma facto : gcd p n = + Nat.One.
  {
    match (only (gcd p n) (gcd.left.divisibility p n)) with | one | whole end.
    - ipso one.
    - let proof shared := gcd.right.divisibility p n.
      leibniz whole in shared.
      ex (free shared) quodlibet.
  }
  ipso (modus aequans (coprimality.specification p n), facto).
Qed.

(* Nat0.Law.primality.dichotomy *)
Theorem dichotomy
  : \forall (n : \Nat0), (+ Nat.One) < n -> Proposition.Prime n \Disjunction Proposition.Composite n.
Proof.
  intros n above.
  match n with | | p end.
  - unfold ( _ < _ ) in above.
    match above with | j ej end.
    ex ej quodlibet.
  - match p with | | p' end.
    + ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
    + match p' with | | d end.
      * lemma side : Proposition.Prime (+ two).
        {
          per reflexionem primality.reflection.
        }
        disj side, _.
      * match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried.
        --
          match (compositeness.reflection (+ (Nat.Successor (Nat.Successor d)))) with
          | forth _
          end.
          ipso (_ \disj (forth tried)).
        --
          lemma prime : test.prime (+ (Nat.Successor (Nat.Successor d))) = true.
          {
            unfold test.prime in |- *.
            leibniz tried in |- *.
            quod idem est.
          }
          match (primality.reflection (+ (Nat.Successor (Nat.Successor d)))) with | forth _ end.
          ipso ((forth prime) \disj _).
Qed.

End primality. (* Nat0.Law.primality *)


Module parity. (* Nat0.Law.parity *)

(* Nat0.Law.parity.totality *)
Theorem totality : \forall (n : \Nat0), Proposition.Even n \Disjunction Proposition.Odd n.
Proof.
  intros n.
  match n with | | p end.
  - lemma side : Proposition.Even 0.
    {
      per reflexionem divisibility.reflection.
    }
    disj side, _.
  - match p with | | p' by IH end by Nat.induction.
    + lemma side : Proposition.Odd (+ Nat.One).
      {
        unfold Proposition.Odd in |- *.
        exists 0.
        quod idem est.
      }
      disj _, side.
    + match IH with | even | odd end.
      * lemma side : Proposition.Odd (+ Nat.Successor p').
        {
          unfold Proposition.Even, Proposition.Divides in even.
          match even with | k e end.
          unfold Proposition.Odd in |- *.
          exists k.
          leibniz
            -> e,
            -> (addition.commutativity (+ p') (+ Nat.One))
            in |- *.
          quod idem est.
        }
        disj _, side.
      * lemma side : Proposition.Even (+ Nat.Successor p').
        {
          unfold Proposition.Odd in odd.
          match odd with | k e end.
          leibniz (addition.commutativity ((+ two) \mul k) (+ Nat.One)) in e.
          unfold Proposition.Even in |- *.
          unfold Proposition.Divides in |- *.
          exists ((+ Nat.One) \add k).
          leibniz
            (multiplication.left.distributivity.over.addition
                (+ two)
                (+ Nat.One)
                k) in |- *.
          lemma facto
          : ((+ Nat.One) \add (+ Nat.One)) \add ((+ two) \mul k)
          = (+ (Nat.Successor p')).
          {
            leibniz (addition.associativity
                        (+ Nat.One)
                        (+ Nat.One)
                        ((+ two) \mul k)) in |- *.
            leibniz e in |- *.
            quod idem est.
          }
          ipso facto.
        }
        disj side, _.
Qed.

Module even. (* Nat0.Law.parity.even *)

Module addition. (* Nat0.Law.parity.even.addition *)

(* Nat0.Law.parity.even.addition.closure *)
Theorem closure
  : \forall {m : \Nat0} {n : \Nat0}, Proposition.Even m -> Proposition.Even n -> Proposition.Even (m \add n).
Proof.
  intros m n h1 h2.
  unfold Proposition.Even in h1, h2 |- *.
  ipso (divisibility.addition.closure h1 h2).
Qed.

End addition. (* Nat0.Law.parity.even.addition *)

(* Nat0.Law.parity.even.reflection *)
Theorem reflection : \forall (n : \Nat0), test.even n = true \Biconditional Proposition.Even n.
Proof.
  intros n.
  unfold test.even, Proposition.Even in |- *.
  ipso (divisibility.reflection (+ two) n).
Qed.


End even. (* Nat0.Law.parity.even *)

Module odd. (* Nat0.Law.parity.odd *)

Module addition. (* Nat0.Law.parity.odd.addition *)

(* Nat0.Law.parity.odd.addition.evenness *)
Theorem evenness
  : \forall {m : \Nat0} {n : \Nat0}, Proposition.Odd m -> Proposition.Odd n -> Proposition.Even (m \add n).
Proof.
  intros m n h1 h2.
  unfold Proposition.Odd in h1, h2.
  unfold Proposition.Even in |- *.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  leibniz (addition.commutativity ((+ two) \mul k1) (+ Nat.One)) in e1.
  leibniz (addition.commutativity ((+ two) \mul k2) (+ Nat.One)) in e2.
  unfold Proposition.Divides in |- *.
  exists ((+ Nat.One) \add (k1 \add k2)).
  symm in e1, e2.
  leibniz
    -> e1,
    -> e2
    in |- *.
  leibniz (multiplication.left.distributivity.over.addition
              (+ two)
              (+ Nat.One)
              (k1 \add k2)) in |- *.
  leibniz (multiplication.left.distributivity.over.addition
              (+ two)
              k1
              k2) in |- *.
  lemma facto
  : ((+ Nat.One) \add (+ Nat.One)) \add (((+ two) \mul k1) \add ((+ two) \mul k2))
  = ((+ Nat.One) \add ((+ two) \mul k1)) \add ((+ Nat.One) \add ((+ two) \mul k2)).
  {
    leibniz (addition.interchange
                (+ Nat.One) ((+ two) \mul k1)
                (+ Nat.One) ((+ two) \mul k2)) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End addition. (* Nat0.Law.parity.odd.addition *)

(* Nat0.Law.parity.odd.reflection *)
Theorem reflection : \forall (n : \Nat0), test.odd n = true \Biconditional Proposition.Odd n.
Proof.
  intros n.
  unfold test.odd in |- *.
  divide et impera.
  - intro e.
    let proof law7 := Setoid.Decidable.reflection (n \modulo two) (+ Nat.One).
    modus aequans
      law7,
      e
    |- r1.
    unfold Proposition.Odd in |- *.
    exists (n \div two).
    let proof r := division.dividend.reconstruction n two.
    leibniz r1 in r.
    leibniz (multiplication.commutativity
              (+ two)
              (n \div two)) in |- *.
    ipso r.
  - intro h.
    unfold Proposition.Odd in h.
    match h with | k hk end.
    lemma witness
    : ((k \mul (+ two)) \add (+ Nat.One) = n)
      \Conjunction (+ Nat.One) < (+ two).
    {
      divide et impera.
      - leibniz (multiplication.commutativity k (+ two)) in |- *.
        ipso hk.
      - unfold ( _ < _ ) in |- *.
        exists Nat.One.
        quod idem est.
    }
    match (division.uniqueness n two k (+ Nat.One) witness) with | _ rest end.
    match (Setoid.Decidable.reflection
            (n \modulo two)
            (+ Nat.One)) with
    | _ back
    end.
    ipso (back rest).
Qed.


End odd. (* Nat0.Law.parity.odd *)

(* Nat0.Law.parity.exclusion *)
Theorem exclusion : \forall (n : \Nat0), \neg (Proposition.Even n \Conjunction Proposition.Odd n).
Proof.
  intros n.
  intro h.
  match h with | he ho end.
  unfold Proposition.Even in he.
  modus aequans (divisibility.remainder n two), he |- zero.
  match (parity.odd.reflection n) with | _ back end.
  let proof o := back ho.
  unfold test.odd in o.
  let proof law8 := Setoid.Decidable.reflection (n \modulo two) (+ Nat.One).
  modus aequans
    law8,
    o
  |- one.
  leibniz zero in one.
  ex one quodlibet.
Qed.

End parity. (* Nat0.Law.parity *)

Module fibonacci. (* Nat0.Law.fibonacci *)

(* Nat0.Law.fibonacci.zero *)
Theorem zero : fibonacci 0 = 0.
Proof.
  quod idem est.
Qed.

(* Nat0.Law.fibonacci.one *)
Theorem one : fibonacci (+ Nat.One) = + Nat.One.
Proof.
  quod idem est.
Qed.

(* Nat0.Law.fibonacci.recurrence *)
Theorem recurrence
  : \forall (n : \Nat0),
      fibonacci (\increment (\increment n)) = fibonacci (\increment n) \add fibonacci n.
Proof.
  intros n.
  match n with | | p end; try? [quod idem est].
  simpl.
  leibniz (addition.commutativity
            (\pi_1 (fibonacci_pair p))
            (\pi_2 (fibonacci_pair p))) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.fibonacci.monotonicity *)
Theorem monotonicity : \forall (n : \Nat0), fibonacci n <= fibonacci (\increment n).
Proof.
  intros n.
  match n with | | p end.
  - simpl.
    unfold ( _ <= _ ) in |- *.
    lemma below : 0 < + Nat.One.
    {
      unfold ( _ < _ ) in |- *.
      exists Nat.One.
      quod idem est.
    }
    ipso (Closure.Reflexive.Step below).
  - simpl.
    match p with | | q end.
    + simpl.
      unfold ( _ <= _ ) in |- *.
      ipso (Closure.Reflexive.Same (refl (+ Nat.One))).
    + simpl.
      let proof facto := addition.right.order.extensivity
        (\pi_1 (fibonacci_pair q))
        (\pi_2 (fibonacci_pair q)).
      ipso facto.
Qed.

(* Nat0.Law.fibonacci.coprimality *)
Theorem coprimality : \forall (n : \Nat0), Proposition.Coprime (fibonacci n) (fibonacci (\increment n)).
Proof.
  intros n.
  lemma facto : gcd (fibonacci n) (fibonacci (\increment n)) = + Nat.One.
  {
    lemma core
    : \forall (p : \Nat) (d : \Nat0),
        Proposition.Divides d (\pi_1 (fibonacci_pair p))
        -> Proposition.Divides d (\pi_2 (fibonacci_pair p))
        -> Proposition.Divides d (+ Nat.One).
    {
      intros p.
      match p with | | q by IH end by Nat.induction.
      - ut supra.
      - intros d h1 h2.
        simpl h1, h2.
        leibniz (addition.commutativity
                  (\pi_1 (fibonacci_pair q))
                  (\pi_2 (fibonacci_pair q))) in h2.
        ipso (IH d (divisibility.addition.cancellation h1 h2) h1).
    }
    match n with | | p end; try? [quod idem est].
    let proof g1 := gcd.left.divisibility (fibonacci (+ p)) (fibonacci (\increment (+ p))).
    let proof g2 := gcd.right.divisibility (fibonacci (+ p)) (fibonacci (\increment (+ p))).
    let proof unit := core p (gcd (fibonacci (+ p)) (fibonacci (\increment (+ p)))) g1 g2.
    let proof facto := divisibility.antisymmetry
      unit
      (divisibility.bottom (gcd (fibonacci (+ p)) (fibonacci (\increment (+ p))))).
    ipso facto.
  }
  ipso (modus aequans (coprimality.specification _ _), facto).
Qed.

(* Nat0.Law.fibonacci.addition *)
Theorem addition
  : \forall (m : \Nat0) (n : \Nat0),
      fibonacci (\increment (m \add n))
      = (fibonacci (\increment m) \mul fibonacci (\increment n))
        \add (fibonacci m \mul fibonacci n).
Proof.
  intros m n.
  match n with | | p end.
  - leibniz (addition.right.identity m) in |- *.
    let proof f1
      : fibonacci (\increment 0) = + Nat.One
      := refl (+ Nat.One).
    leibniz f1 in |- *.
    leibniz fibonacci.zero in |- *.
    leibniz (multiplication.right.identity (fibonacci (\increment m))) in |- *.
    match (multiplication.annihilativity (fibonacci m)) with | _ none end.
    leibniz none in |- *.
    leibniz (addition.right.identity (fibonacci (\increment m))) in |- *.
    quod idem est.
  - lemma core
    : \forall (q : \Nat) (a : \Nat0),
        fibonacci (\increment (a \add (+ q)))
        = (fibonacci (\increment a) \mul fibonacci (\increment (+ q)))
          \add (fibonacci a \mul fibonacci (+ q)).
    {
      intros q.
      match q with | | q' by IH end by Nat.induction.
      - intro a.
        lemma shift : a \add (+ Nat.One) = (\increment a).
        {
          leibniz (addition.commutativity a (+ Nat.One)) in |- *.
          leibniz (symm (incrementation.specification a)) in |- *.
          quod idem est.
        }
        leibniz shift in |- *.
        leibniz (fibonacci.recurrence a) in |- *.
        let proof f2
          : fibonacci (\increment (+ Nat.One)) = + Nat.One
          := refl (+ Nat.One).
        leibniz f2 in |- *.
        leibniz fibonacci.one in |- *.
        leibniz (multiplication.right.identity (fibonacci (\increment a))) in |- *.
        leibniz (multiplication.right.identity (fibonacci a)) in |- *.
        quod idem est.
      - intro a.
        lemma shift : a \add (+ (Nat.Successor q')) = (\increment a) \add (+ q').
        {
          let proof s
            : (+ (Nat.Successor q')) = (+ Nat.One) \add (+ q')
            := incrementation.specification (+ q').
          euclid a \add (+ (Nat.Successor q'))
            = a \add ((+ Nat.One) \add (+ q')) per s
            = (a \add (+ Nat.One)) \add (+ q') per addition.associativity a (+ Nat.One) (+ q')
            = ((+ Nat.One) \add a) \add (+ q') per addition.commutativity a (+ Nat.One)
            = (\increment a) \add (+ q')       per incrementation.specification a.
        }
        leibniz shift in |- *.
        leibniz (IH (\increment a)) in |- *.
        leibniz (fibonacci.recurrence a) in |- *.
        let proof ea
          : fibonacci (\increment (+ (Nat.Successor q')))
            = fibonacci (\increment (+ q')) \add fibonacci (+ q')
          := fibonacci.recurrence (+ q').
        let proof eb
          : fibonacci (+ (Nat.Successor q')) = fibonacci (\increment (+ q'))
          := refl (fibonacci (\increment (+ q'))).
        leibniz ea in |- *.
        leibniz eb in |- *.
        leibniz (multiplication.right.distributivity.over.addition
                  (fibonacci (\increment (+ q'))) (fibonacci (\increment a)) (fibonacci a)) in |- *.
        leibniz (multiplication.left.distributivity.over.addition
                  (fibonacci (\increment a)) (fibonacci (\increment (+ q'))) (fibonacci (+ q')))
                    in |- *.
        leibniz (addition.associativity
                  (fibonacci (\increment a) \mul fibonacci (\increment (+ q')))
                  (fibonacci a \mul fibonacci (\increment (+ q')))
                  (fibonacci (\increment a) \mul fibonacci (+ q'))) in |- *.
        leibniz (addition.associativity
                  (fibonacci (\increment a) \mul fibonacci (\increment (+ q')))
                  (fibonacci (\increment a) \mul fibonacci (+ q'))
                  (fibonacci a \mul fibonacci (\increment (+ q')))) in |- *.
        leibniz (addition.commutativity
                  (fibonacci a \mul fibonacci (\increment (+ q')))
                  (fibonacci (\increment a) \mul fibonacci (+ q'))) in |- *.
        quod idem est.
    }
    ipso (core p m).
Qed.

(* Nat0.Law.fibonacci.divisibility *)
Theorem divisibility
  : \forall (m : \Nat0) (n : \Nat0), Proposition.Divides m n -> Proposition.Divides (fibonacci m) (fibonacci n).
Proof.
  intros m n h.
  unfold Proposition.Divides in h.
  match h with | k e end.
  leibniz (symm e) in |- *.
  lemma core : \forall (c : \Nat0) (j : \Nat0),
    Proposition.Divides (fibonacci (\increment c)) (fibonacci ((\increment c) \mul j)).
  {
    intros c j.
    match j with | | q end.
    - match (multiplication.annihilativity (\increment c)) with | _ none end.
      leibniz none in |- *.
      leibniz fibonacci.zero in |- *.
      ipso (divisibility.top (fibonacci (\increment c))).
    - match q with | | q' by IH end by Nat.induction.
      + leibniz (multiplication.right.identity (\increment c)) in |- *.
        ipso (divisibility.reflexivity (fibonacci (\increment c))).
      + lemma index : (\increment c) \mul (+ (Nat.Successor q'))
          = (\increment (((\increment c) \mul (+ q')) \add c)).
        {
          let proof s
            : (+ (Nat.Successor q')) = (+ Nat.One) \add (+ q')
            := incrementation.specification (+ q').
          leibniz s in |- *.
          leibniz (addition.commutativity (+ Nat.One) (+ q')) in |- *.
          leibniz
            (multiplication.left.distributivity.over.addition (\increment c) (+ q') (+ Nat.One))
            in |- *.
          leibniz (multiplication.right.identity (\increment c)) in |- *.
          leibniz (incrementation.specification (((\increment c) \mul (+ q')) \add c)) in |- *.
          leibniz (incrementation.specification c) in |- *.
          leibniz (addition.left.commutativity (((+ Nat.One) \add c) \mul (+ q')) (+ Nat.One) c)
            in |- *.
          quod idem est.
        }
        leibniz index in |- *.
        leibniz (fibonacci.addition ((\increment c) \mul (+ q')) c) in |- *.
        let proof d1
          := divisibility.multiplication.closure
              (fibonacci (\increment c))
              (fibonacci (\increment c))
              (fibonacci (\increment ((\increment c) \mul (+ q'))))
              (divisibility.reflexivity (fibonacci (\increment c))).
        leibniz (multiplication.commutativity
                  (fibonacci (\increment c))
                  (fibonacci (\increment ((\increment c) \mul (+ q'))))) in d1.
        let proof d2
          := divisibility.multiplication.closure
              (fibonacci (\increment c))
              (fibonacci ((\increment c) \mul (+ q')))
              (fibonacci c)
              IH.
        ipso (divisibility.addition.closure d1 d2).
  }
  match m with | | r end.
  - simpl.
    ipso (divisibility.reflexivity 0).
  - match r with | | r' end.
    + ipso (core 0 k).
    + ipso (core (+ r') k).
Qed.

Module distributivity. (* Nat0.Law.fibonacci.distributivity *)

Module over. (* Nat0.Law.fibonacci.distributivity.over *)

(* Nat0.Law.fibonacci.distributivity.over.gcd *)
Theorem gcd
  : \forall (m : \Nat0) (n : \Nat0), fibonacci (gcd m n) = gcd (fibonacci m) (fibonacci n).
Proof.
  intros m n.
  lemma descent
  : Induction.Step
      (<)
      (\fun (c : \Nat0) .
        \forall (a : \Nat0) (d : \Nat0),
          Proposition.Divides d (fibonacci a)
          -> Proposition.Divides d (fibonacci c)
          -> Proposition.Divides d (fibonacci (gcd a c))).
  {
    intros c recurse a d da dc.
    match c with | | q end.
    - leibniz (gcd.zero a) in |- *.
      ipso da.
    - leibniz (gcd.recurrence a q) in |- *.
      lemma fb : Proposition.Divides d (fibonacci ((a \div q) \mul (+ q))).
      {
        lemma multiple : Proposition.Divides (+ q) ((a \div q) \mul (+ q)).
        {
          unfold Proposition.Divides in |- *.
          exists (a \div q).
          leibniz (multiplication.commutativity (+ q) (a \div q)) in |- *.
          quod idem est.
        }
        let proof facto
          :=
            divisibility.transitivity dc
              (fibonacci.divisibility (+ q) ((a \div q) \mul (+ q)) multiple).
        ipso facto.
      }
      lemma last
      : \forall (r : \Nat0),
          ((a \div q) \mul (+ q)) \add (\increment r) = a -> Proposition.Divides d (fibonacci (\increment r)).
      {
        intros r whole.
        lemma shift : ((a \div q) \mul (+ q)) \add (\increment r)
          = (\increment (((a \div q) \mul (+ q)) \add r)).
        {
          euclid ((a \div q) \mul (+ q)) \add (\increment r)
            = ((a \div q) \mul (+ q)) \add ((+ Nat.One) \add r)
                per incrementation.specification r
            = (+ Nat.One) \add (((a \div q) \mul (+ q)) \add r)
                per addition.left.commutativity ((a \div q) \mul (+ q)) (+ Nat.One) r
            = \increment (((a \div q) \mul (+ q)) \add r)
                per incrementation.specification (((a \div q) \mul (+ q)) \add r).
        }
        leibniz shift in whole.
        leibniz (symm whole) in da.
        leibniz (fibonacci.addition ((a \div q) \mul (+ q)) r) in da.
        leibniz (addition.commutativity
                  (fibonacci (\increment ((a \div q) \mul (+ q))) \mul fibonacci (\increment r))
                  (fibonacci ((a \div q) \mul (+ q)) \mul fibonacci r)) in da.
        let proof dp
          := divisibility.multiplication.closure
              d (fibonacci ((a \div q) \mul (+ q))) (fibonacci r) fb.
        let proof dq := divisibility.addition.cancellation dp da.
        lemma unity : gcd d (fibonacci (\increment ((a \div q) \mul (+ q)))) = + Nat.One.
        {
          let proof g1
            := gcd.left.divisibility d (fibonacci (\increment ((a \div q) \mul (+ q)))).
          let proof g2
            := gcd.right.divisibility d (fibonacci (\increment ((a \div q) \mul (+ q)))).
          let proof g3 := divisibility.transitivity g1 fb.
          let proof g4
            := gcd.universality
                (fibonacci ((a \div q) \mul (+ q)))
                (fibonacci (\increment ((a \div q) \mul (+ q))))
                (gcd d (fibonacci (\increment ((a \div q) \mul (+ q)))))
                g3 g2.
          let proof c1
            := modus aequans (coprimality.specification _ _),
                (fibonacci.coprimality ((a \div q) \mul (+ q))).
          leibniz c1 in g4.
          let proof facto := divisibility.antisymmetry
            g4
            (divisibility.bottom (gcd d (fibonacci (\increment ((a \div q) \mul (+ q)))))).
          ipso facto.
        }
        let proof facto := gcd.multiplication.cancellation
          d (fibonacci (\increment ((a \div q) \mul (+ q)))) (fibonacci (\increment r)) dq unity.
        ipso facto.
      }
      lemma dr : Proposition.Divides d (fibonacci (a \modulo q)).
      {
        let proof whole := division.dividend.reconstruction a q.
        match (a \modulo q) with | | s end |- rest.
        - leibniz fibonacci.zero in |- *.
          ipso (divisibility.top d).
        - match s with | | s' end.
          + ipso (last 0 whole).
          + ipso (last (+ s') whole).
      }
      let proof facto := recurse (a \modulo q) (division.remainder.boundedness a q) (+ q) d dc dr.
      ipso facto.
  }
  let proof below
    := Accessible.recursion descent n (order.strict.wellfoundedness n)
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

End over. (* Nat0.Law.fibonacci.distributivity.over *)

End distributivity. (* Nat0.Law.fibonacci.distributivity *)

End fibonacci. (* Nat0.Law.fibonacci *)

Module narrowing. (* Nat0.Law.narrowing *)

Module nat. (* Nat0.Law.narrowing.nat *)

(* Nat0.Law.narrowing.nat.retraction *)
Theorem retraction
  : \forall (p : \Nat), ((+ p) \into Option \Nat) = Some p.
Proof.
  intro p.
  quod idem est.
Qed.

(* Nat0.Law.narrowing.nat.specification *)
Theorem specification
  : \forall (n : \Nat0) (p : \Nat), (n \into Option \Nat) = Some p \Biconditional n = + p.
Proof.
  intros n p.
  divide et impera.
  - intro e.
    match n with | Zero | Positive q end; try? [quod est absurdum].
    leibniz (narrowing.nat.retraction q) in e.
    let proof f := Option.Law.some.injectivity e.
    leibniz f in |- *.
    quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat.retraction p).
Qed.

(* Nat0.Law.narrowing.nat.failure *)
Theorem failure
  : \forall (n : \Nat0), (n \into Option \Nat) = None \Biconditional n = 0.
Proof.
  intro n.
  divide et impera.
  - intro e.
    match n with | Zero | Positive q end; try [quod idem est | quod est absurdum].
  - intro e.
    leibniz e in |- *.
    quod idem est.
Qed.

End nat. (* Nat0.Law.narrowing.nat *)

End narrowing. (* Nat0.Law.narrowing *)

Module successor. (* Nat0.Law.successor *)

(* Nat0.Law.successor.specification *)
Theorem specification : \forall (n : \Nat0), (+ (successor n)) = n \add (+ Nat.One).
Proof.
  intro n.
  match n with | | p end; try? [quod idem est].
  ipso (congru Positive, (Nat.Law.addition.commutativity p Nat.One)).
Qed.

End successor. (* Nat0.Law.successor *)

(* [append.bit bit n] divided by two gives [n], and the bit as [1] or [0]. *)
(* Nat0.Law.appending_division *)
#[local]
Lemma appending_division
  : \forall (bit : \Bool) (n : \Nat0),
      (append.bit bit n \div two = n)
      \Conjunction
        (append.bit bit n \modulo two = match bit with | true => + Nat.One | false => 0 end).
Proof.
  intros bit n.
  let proof twice := multiplication.right.doubling n.
  match bit with | true | false end.
  -
    lemma sum : n \mul (+ two) \add (+ Nat.One) = append.bit true n.
    {
      leibniz
        -> twice,
        -> (addition.commutativity (n \add n) (+ Nat.One))
        in |- *.
      unfold append.bit in |- *.
      ipso (incrementation.specification (n \add n)).
    }
    lemma below : (+ Nat.One) < + two.
    {
      unfold Proposition.LessThan in |- *.
      exists Nat.One.
      quod idem est.
    }
    let proof facto
      := division.uniqueness (append.bit true n) two n (+ Nat.One) (sum \conj below).
    ipso facto.
  -
    lemma sum : n \mul (+ two) \add 0 = append.bit false n.
    {
      leibniz
        -> (addition.right.identity (n \mul (+ two))),
        -> twice
        in |- *.
      quod idem est.
    }
    let proof facto
      := division.uniqueness (append.bit false n) two n 0
          (sum \conj (addition.right.order.positivity 0 two)).
    ipso facto.
Qed.

Module halving. (* Nat0.Law.halving *)

(* Nat0.Law.halving.retraction *)
Theorem retraction
  : \forall (bit : \Bool) (n : \Nat0), halve (append.bit bit n) = n.
Proof.
  intros bit n.
  unfold halve in |- *.
  match (appending_division bit n) with | quotient _ end.
  ipso quotient.
Qed.

(* [halve n] and [halve (\increment n)] are the two halves of [n], the smaller first. *)
(* Nat0.Law.halving.partition *)
Theorem partition : \forall (n : \Nat0), halve n \add halve (\increment n) = n.
Proof.
  intro n.
  match n with | Zero | Positive p end.
  - quod idem est.
  - match p with | One | Successor (p' by IH) end by Nat.induction.
    + quod idem est.
    + lemma shift : \increment (\increment (+ p')) = (+ p') \add (+ two).
      {
        euclid \increment (\increment (+ p'))
          = (+ Nat.One)
            \add (\increment (+ p')) per incrementation.specification (\increment (+ p'))
          = (+ Nat.One) \add ((+ Nat.One) \add (+ p')) per incrementation.specification (+ p')
          = ((+ Nat.One) \add (+ Nat.One)) \add (+ p')
            per addition.associativity (+ Nat.One) (+ Nat.One) (+ p')
          = (+ two) \add (+ p') per definitionem
          = (+ p') \add (+ two) per addition.commutativity (+ two) (+ p').
      }
      lemma two_more : halve (\increment (\increment (+ p'))) = halve (+ p') \add (+ Nat.One).
      {
        unfold halve in |- *.
        leibniz shift in |- *.
        ipso (division.translation (+ p') two).
      }
      lemma one_more : (+ p') \add (+ Nat.One) = (\increment (+ p')).
      {
        euclid (+ p') \add (+ Nat.One)
          = (+ Nat.One) \add (+ p') per addition.commutativity (+ p') (+ Nat.One)
          = \increment (+ p') per incrementation.specification (+ p').
      }
      lemma facto : halve (\increment (+ p')) \add halve (\increment (\increment (+ p')))
        = (\increment (+ p')).
      {
        euclid halve (\increment (+ p')) \add halve (\increment (\increment (+ p')))
          = halve (\increment (+ p')) \add (halve (+ p') \add (+ Nat.One)) per two_more
          = halve (+ p') \add (halve (\increment (+ p')) \add (+ Nat.One))
            per addition.left.commutativity (halve (\increment (+ p'))) (halve (+ p')) (+ Nat.One)
          = (halve (+ p') \add halve (\increment (+ p'))) \add (+ Nat.One)
            per addition.associativity (halve (+ p')) (halve (\increment (+ p'))) (+ Nat.One)
          = (+ p') \add (+ Nat.One) per IH
          = \increment (+ p') per one_more.
      }
      ipso facto.
Qed.

Module doubling. (* Nat0.Law.halving.doubling *)

(* Twice [halve n] is [n] without its lowest bit. *)
(* Nat0.Law.halving.doubling.boundedness *)
Theorem boundedness : \forall (n : \Nat0), halve n \add halve n <= n.
Proof.
  intro n.
  let proof whole := division.dividend.reconstruction n two.
  let proof twice := multiplication.right.doubling (n \div two).
  leibniz
    -> twice,
    -> (addition.commutativity (n \div two \add n \div two) (n \modulo two))
    in whole.
  let proof grow :=
    addition.right.order.extensivity (n \modulo two) (n \div two \add n \div two).
  leibniz whole in grow.
  unfold halve in |- *.
  ipso grow.
Qed.

End doubling. (* Nat0.Law.halving.doubling *)

Module strict. (* Nat0.Law.halving.strict *)

(* Nat0.Law.halving.strict.boundedness *)
Theorem boundedness : \forall (p : \Nat), halve (+ p) < + p.
Proof.
  intro p.
  let proof r := division.dividend.reconstruction (+ p) two.
  unfold halve in |- *.
  match ((+ p) \div two) with | Zero | Positive q end |- e.
  -
    ipso (addition.right.order.positivity 0 p).
  -
    let proof twice := multiplication.right.doubling (+ q).
    leibniz twice in r.
    unfold Proposition.LessThan in |- *.
    match ((+ p) \modulo two) with | Zero | Positive s end |- f.
    +
      leibniz (addition.right.identity ((+ q) \add (+ q))) in r.
      exists q.
      ipso r.
    +
      leibniz (addition.associativity (+ q) (+ q) (+ s)) in r.
      exists (q \add s).
      ipso r.
Qed.

End strict. (* Nat0.Law.halving.strict *)

End halving. (* Nat0.Law.halving *)

(* The laws of [shift.left] and [shift.right]. *)
Module shifting. (* Nat0.Law.shifting *)

(* Nat0.Law.shifting.retraction *)
Theorem retraction
  : \forall (n : \Nat0) (k : \Nat0), shift.right (shift.left n k) k = n.
Proof.
  intros n k.
  match k with | | k' end.
  -
    unfold shift.left, shift.right in |- *.
    ipso (multiplication.right.identity n).
  -
    unfold shift.left, shift.right in |- *.
    lemma sum
      : n \mul (+ (two \pow k')) \add 0 = n \mul (+ (two \pow k')).
    {
      ipso (addition.right.identity (n \mul (+ (two \pow k')))).
    }
    match (division.uniqueness (n \mul (+ (two \pow k')))
      (two \pow k') n 0
      (sum \conj (addition.right.order.positivity 0 (two \pow k'))))
    with | quotient _ end.
    ipso quotient.
Qed.

Module left. (* Nat0.Law.shifting.left *)

(* Nat0.Law.shifting.left.doubling *)
Theorem doubling
  : \forall (n : \Nat0), shift.left n (+ Nat.One) = (+ two) \mul n.
Proof.
  intro n.
  unfold shift.left in |- *.
  ipso (multiplication.commutativity n (+ two)).
Qed.

(* Nat0.Law.shifting.left.successor *)
Theorem successor
  : \forall (n : \Nat0) (k : \Nat),
      shift.left n (+ (Nat.Successor k))
      = shift.left ((+ two) \mul n) (+ k).
Proof.
  intros n k.
  lemma facto
    : n \mul ((+ two) \mul (+ (two \pow k)))
      = ((+ two) \mul n) \mul (+ (two \pow k)).
  {
    leibniz?
      (multiplication.associativity
            n (+ two) (+ (two \pow k))),
      (multiplication.commutativity n (+ two))
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* Nat0.Law.shifting.left.multiplication *)
Theorem multiplication
  : \forall (n : \Nat0) (k : \Nat0), shift.left n k = n \mul shift.left (+ Nat.One) k.
Proof.
  intros n k.
  unfold shift.left in |- *.
  leibniz (multiplication.left.identity ((+ two) \pow k)) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.shifting.left.additivity *)
Theorem additivity
  : \forall (n : \Nat0) (a : \Nat0) (b : \Nat0),
      shift.left n (a \add b) = shift.left (shift.left n a) b.
Proof.
  intros n a b.
  unfold shift.left in |- *.
  leibniz?
    (exponentiation.addition.homomorphism (+ two) a b),
    (multiplication.associativity
        n ((+ two) \pow a) ((+ two) \pow b))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Law.shifting.left.product *)
Theorem product
  : \forall (n : \Nat0) (k : \Nat),
      shift.left n (k \into \Nat0) = n \mul ((two \pow k) \into \Nat0).
Proof.
  intros n k.
  quod idem est.
Qed.

End left. (* Nat0.Law.shifting.left *)

Module right. (* Nat0.Law.shifting.right *)

(* Nat0.Law.shifting.right.successor *)
Theorem successor
  : \forall (n : \Nat0) (i : \Nat0), shift.right n (\increment i) = shift.right (halve n) i.
Proof.
  intros n i.
  match i with | | k end; try? [quod idem est].
  unfold (\increment _) in |- *.
  unfold shift.right, halve in |- *.
  leibniz (division.iteration n two (two \pow k)) in |- *.
  quod idem est.
Qed.

(* Nat0.Law.shifting.right.quotient *)
Theorem quotient
  : \forall (n : \Nat0) (k : \Nat), shift.right n (+ k) = n \div (two \pow k).
Proof.
  intros n k.
  quod idem est.
Qed.

(* Nat0.Law.shifting.right.additivity *)
Theorem additivity
  : \forall (n : \Nat0) (a : \Nat0) (b : \Nat0),
      shift.right n (a \add b) = shift.right (shift.right n a) b.
Proof.
  intros n a b.
  match a with | | p end; match b with | | q end; try? [quod idem est].
  simpl.
  leibniz?
    (division.iteration n (two \pow p) (two \pow q)),
    (positive.injectivity (exponentiation.addition.homomorphism (+ two) (+ p) (+ q)))
    in |- *.
  quod idem est.
Qed.

End right. (* Nat0.Law.shifting.right *)

End shifting. (* Nat0.Law.shifting *)

Module bit. (* Nat0.Law.bit *)

(* Nat0.Law.bit.absence *)
Theorem absence
  : \forall (i : \Nat0), test.bit 0 i = false.
Proof.
  intro i.
  unfold test.bit, shift.right in |- *.
  match i with | | k end; quod idem est.
Qed.

(* Nat0.Law.bit.parity *)
Theorem parity
  : \forall (bit : \Bool) (n : \Nat0), test.bit (append.bit bit n) 0 = bit.
Proof.
  intros bit n.
  unfold test.bit, shift.right, test.odd in |- *.
  match (appending_division bit n) with | _ remainder end.
  leibniz remainder in |- *.
  match bit with | | end; quod idem est.
Qed.

(* Nat0.Law.bit.successor *)
Theorem successor
  : \forall (bit : \Bool) (n : \Nat0) (i : \Nat0),
      test.bit (append.bit bit n) (\increment i) = test.bit n i.
Proof.
  intros bit n i.
  unfold test.bit in |- *.
  leibniz
    -> (shifting.right.successor (append.bit bit n) i),
    -> (halving.retraction bit n)
    in |- *.
  quod idem est.
Qed.

End bit. (* Nat0.Law.bit *)

(* What [false] does on each side of the three operations of [Bool]: it
 * absorbs under [\and], where no bit is kept, and is neutral under [\or] and
 * [\xor], where every bit is.
 *)
(* Nat0.Law.bitwise_and_left *)
#[local]
Lemma bitwise_and_left : \forall (c : \Bool), (false \and c) = (false \and c).
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.Law.bitwise_and_right *)
#[local]
Lemma bitwise_and_right : \forall (b : \Bool), (b \and false) = (false \and b).
Proof.
  intro b.
  match b with | | end; quod idem est.
Qed.

(* Nat0.Law.bitwise_or_left *)
#[local]
Lemma bitwise_or_left : \forall (c : \Bool), (false \or c) = (true \and c).
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.Law.bitwise_or_right *)
#[local]
Lemma bitwise_or_right : \forall (b : \Bool), (b \or false) = (true \and b).
Proof.
  intro b.
  match b with | | end; quod idem est.
Qed.

(* Nat0.Law.bitwise_xor_left *)
#[local]
Lemma bitwise_xor_left : \forall (c : \Bool), (false \xor c) = (true \and c).
Proof.
  intro c.
  quod idem est.
Qed.

(* Nat0.Law.bitwise_xor_right *)
#[local]
Lemma bitwise_xor_right : \forall (b : \Bool), (b \xor false) = (true \and b).
Proof.
  intro b.
  match b with | | end; quod idem est.
Qed.

Module appending. (* Nat0.Law.appending *)

(* Nat0.Law.appending.decomposition *)
Lemma decomposition : \forall (n : \Nat0), append.bit (test.bit n 0) (halve n) = n.
Proof.
  intro n.
  let proof r := division.dividend.reconstruction n two.
  let proof b := division.remainder.boundedness n two.
  let proof twice := multiplication.right.doubling (n \div two).
  leibniz twice in r.
  unfold test.bit, shift.right, test.odd, halve in |- *.
  match (n \modulo two) with | Zero | Positive p end |- e.
  -
    let proof z
      : (Zero == (+ Nat.One)) = false
      := refl false.
    leibniz z in |- *.
    unfold append.bit in |- *.
    leibniz (addition.right.identity ((n \div two) \add (n \div two))) in r.
    ipso r.
  -
    lemma one : p = Nat.One.
    {
      let proof c := modus aequans (positive.order.embedding p two), b.
      unfold Nat.Proposition.LessThan in c.
      match c with | k f end.
      match p with | One | Successor p' end; try? [quod idem est].
      let proof g := Nat.Law.successor.injectivity f.
      match p' with | One | Successor p'' end; ex g quodlibet.
    }
    leibniz one in r |- *.
    let proof u
      : ((+ Nat.One) == (+ Nat.One)) = true
      := refl true.
    leibniz u in |- *.
    simpl.
    leibniz
      -> (incrementation.specification
        ((n \div two) \add (n \div two))),
      -> (addition.commutativity
        (+ Nat.One) ((n \div two) \add (n \div two)))
      in |- *.
    ipso r.
Qed.

(* Every number is [0] or a number with a bit appended, the halved number
 * being the smaller.
 *)
(* Nat0.Law.appending.induction *)
Theorem induction
  : \forall (P : \Nat0 -> \Prop),
      P 0 ->
      (\forall (bit : \Bool) (n : \Nat0), P n -> P (append.bit bit n)) ->
      \forall (n : \Nat0), P n.
Proof.
  intros P zero step n.
  lemma descent : Induction.Step (<) P.
  {
    intros x below.
    match x with | | p end.
    - ipso zero.
    - let proof h
        := step (test.bit (+ p) 0) (halve (+ p))
          (below (halve (+ p)) (halving.strict.boundedness p)).
      leibniz (appending.decomposition (+ p)) in h.
      ipso h.
  }
  ipso (Accessible.recursion descent n (order.strict.wellfoundedness n)).
Qed.

(* [and], [or] and [xor] run on fuel, and any fuel that covers the first
 * argument gives the same answer.
 *)
Module fuel. (* Nat0.Law.appending.fuel *)

(* Fuel [One] covers only the number one among the positives. *)
(* Nat0.Law.appending.fuel.exhaustion *)
Lemma exhaustion : \forall (p : \Nat), + p <= + Nat.One -> p = Nat.One.
Proof.
  intros p h.
  unfold Proposition.LessThanOrEqualTo in h.
  match h with | e | l end.
  - ipso (positive.injectivity e).
  - unfold Proposition.LessThan in l.
    match l with | k e end.
    let proof f := positive.injectivity e.
    match p with | One | Successor p' end; ex f quodlibet.
Qed.

(* One step keeps the halved argument within the remaining fuel. *)
(* Nat0.Law.appending.fuel.bound *)
Lemma bound
  : \forall (p : \Nat) (f : \Nat), + p <= + (Nat.Successor f) -> halve (+ p) <= + f.
Proof.
  intros p f h.
  let proof below := Closure.Reflexive.Law.right.absorption (halving.strict.boundedness p) h.
  lemma shifted : halve (+ p) < (+ f) \add (+ Nat.One).
  {
    lemma facto : (+ f) \add (+ Nat.One) = + (Nat.Successor f).
    {
      ipso (congru Positive, (Nat.Law.addition.commutativity f Nat.One)).
    }
    leibniz facto in |- *.
    ipso below.
  }
  ipso (modus aequans (order.discreteness (halve (+ p)) (+ f)), shifted).
Qed.

(* [halve] of one is zero. *)
(* Nat0.Law.appending.fuel.halving *)
Lemma halving : halve (+ Nat.One) = 0.
Proof.
  quod idem est.
Qed.

(* Any fuel that covers [m] gives the same answer, whatever [op] is. *)
(* Nat0.Law.appending.fuel.every_operation *)
#[local]
Lemma every_operation
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool) (f : \Nat) (g : \Nat) (m : \Nat0)
      (n : \Nat0),
      m <= + f -> m <= + g -> combine.bitwise.with_fuel op keep f m n
        = combine.bitwise.with_fuel op keep g m n.
Proof.
  intros op keep f.
  match f with | One | Successor (f' by IH) end by Nat.induction.
  -
    intros g m n hf hg.
    match m with | | p end.
    + match g with | | g' end; quod idem est.
    + leibniz (appending.fuel.exhaustion p hf) in |- *.
      match g with | | g' end; try? [quod idem est].
      simpl.
      leibniz appending.fuel.halving in |- *.
      match g' with | | g'' end; quod idem est.
  -
    intros g m n hf hg.
    match m with | | p end.
    + match g with | | g' end; quod idem est.
    + match g with | | g' end.
      * leibniz (appending.fuel.exhaustion p hg) in |- *.
        simpl.
        leibniz appending.fuel.halving in |- *.
        match f' with | | f'' end; quod idem est.
      * simpl.
        leibniz
          (IH g' (halve (+ p)) (halve n)
            (appending.fuel.bound p f' hf) (appending.fuel.bound p g' hg))
          in |- *.
        quod idem est.
Qed.

(* Nat0.Law.appending.fuel.and *)
Lemma and
  : \forall (f : \Nat) (g : \Nat) (m : \Nat0) (n : \Nat0),
      m <= + f -> m <= + g -> and.avec.fuel f m n = and.avec.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation (\and) false).
Qed.

(* Nat0.Law.appending.fuel.or *)
Lemma or
  : \forall (f : \Nat) (g : \Nat) (m : \Nat0) (n : \Nat0),
      m <= + f -> m <= + g -> or.avec.fuel f m n = or.avec.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation (\or) true).
Qed.

(* Nat0.Law.appending.fuel.xor *)
Lemma xor
  : \forall (f : \Nat) (g : \Nat) (m : \Nat0) (n : \Nat0),
      m <= + f -> m <= + g -> xor.avec.fuel f m n = xor.avec.fuel g m n.
Proof.
  ipso (appending.fuel.every_operation (\xor) true).
Qed.

(* The fuel [successor m] covers [m]. *)
(* Nat0.Law.appending.fuel.sufficiency *)
Lemma sufficiency : \forall (m : \Nat0), m <= + (successor m).
Proof.
  intro m.
  leibniz
    -> (successor.specification m),
    -> (addition.commutativity m (+ Nat.One))
    in |- *.
  ipso (addition.right.order.extensivity (+ Nat.One) m).
Qed.

(* A bit appended to [m] gives a number that still covers [m]. *)
(* Nat0.Law.appending.fuel.extent *)
Lemma extent : \forall (bit : \Bool) (m : \Nat0), m <= append.bit bit m.
Proof.
  intros bit m.
  match bit with | true | false end.
  - unfold append.bit in |- *.
    leibniz?
      (incrementation.specification (m \add m)),
      (addition.associativity (+ Nat.One) m m)
      in |- *.
    ipso (addition.right.order.extensivity ((+ Nat.One) \add m) m).
  - unfold append.bit in |- *.
    ipso (addition.right.order.extensivity m m).
Qed.

(* Only [false] appended to [0] gives [0]. *)
(* Nat0.Law.appending.fuel.zero *)
Lemma zero
  : \forall (bit : \Bool) (m : \Nat0), append.bit bit m = 0 -> bit = false \Conjunction m = 0.
Proof.
  intros bit m e.
  match bit with | true | false end.
  - unfold append.bit in e.
    leibniz
      -> (incrementation.specification (m \add m)),
      -> (addition.commutativity (+ Nat.One) (m \add m))
      in e.
    ex (addition.right.identity.absence (m \add m) Nat.One e) quodlibet.
  - unfold append.bit in e.
    match (addition.conicality m m e) with | z _ end.
    ipso ((Identity.reflexivity false) \conj z).
Qed.

End fuel. (* Nat0.Law.appending.fuel *)

Module distributivity. (* Nat0.Law.appending.distributivity *)

Module over. (* Nat0.Law.appending.distributivity.over *)

Module combination. (* Nat0.Law.appending.distributivity.over.combination *)

(* A bit on each argument comes out as [op] of the two bits, for every [op]
 * whose value at [false] on the left is the one [keep] names.
 *)
(* Nat0.Law.appending.distributivity.over.combination.bitwise *)
Theorem bitwise
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool),
      (\forall (c : \Bool), op false c = keep \and c) ->
      \forall (b : \Bool) (c : \Bool) (m : \Nat0) (n : \Nat0),
        append.bit (op b c) (combine.bitwise op keep m n)
        = combine.bitwise op keep (append.bit b m) (append.bit c n).
Proof.
  intros op keep left b c m n.
  unfold combine.bitwise in |- *.
  match (append.bit b m) with | Zero | Positive p end |- e.
  -
    match (appending.fuel.zero b m e) with | first second end.
    leibniz
      -> first,
      -> second
      in |- *.
    simpl.
    leibniz (left c) in |- *.
    match keep with | | end; quod idem est.
  -
    lemma step
      : combine.bitwise.with_fuel op keep (successor (+ p)) (+ p) (append.bit c n)
        = append.bit (op (test.bit (+ p) 0) (test.bit (append.bit c n) 0))
            (combine.bitwise.with_fuel op keep p (halve (+ p)) (halve (append.bit c n))).
    {
      quod idem est.
    }
    lemma reach : m <= + p.
    {
      leibniz (symm e) in |- *.
      ipso (appending.fuel.extent b m).
    }
    leibniz?
      step,
      e
      in |- *.
    leibniz
      -> (bit.parity b m),
      -> (bit.parity c n),
      -> (halving.retraction b m),
      -> (halving.retraction c n),
      -> (appending.fuel.every_operation op keep (successor m) p m n
        (appending.fuel.sufficiency m) reach)
      in |- *.
    quod idem est.
Qed.

End combination. (* Nat0.Law.appending.distributivity.over.combination *)

(* Nat0.Law.appending.distributivity.over.and *)
Theorem and
  : \forall (b : \Bool) (c : \Bool) (m : \Nat0) (n : \Nat0),
      append.bit (b \and c) (m \and n) = append.bit b m \and append.bit c n.
Proof.
  let proof facto
    := appending.distributivity.over.combination.bitwise (\and) false bitwise_and_left.
  ipso facto.
Qed.

(* Nat0.Law.appending.distributivity.over.or *)
Theorem or
  : \forall (b : \Bool) (c : \Bool) (m : \Nat0) (n : \Nat0),
      append.bit (b \or c) (m \or n) = append.bit b m \or append.bit c n.
Proof.
  let proof facto := appending.distributivity.over.combination.bitwise (\or) true bitwise_or_left.
  ipso facto.
Qed.

(* Nat0.Law.appending.distributivity.over.xor *)
Theorem xor
  : \forall (b : \Bool) (c : \Bool) (m : \Nat0) (n : \Nat0),
      append.bit (b \xor c) (m \xor n) = append.bit b m \xor append.bit c n.
Proof.
  let proof facto
    := appending.distributivity.over.combination.bitwise (\xor) true bitwise_xor_left.
  ipso facto.
Qed.

End over. (* Nat0.Law.appending.distributivity.over *)

End distributivity. (* Nat0.Law.appending.distributivity *)

End appending. (* Nat0.Law.appending *)

(* A law of [op] on [Bool] is a law of [combine.bitwise op]: the laws below carry the
 * zero, the commutativity, the associativity and the diagonal over.
 *)
(* Nat0.Law.bitwise_left_zero *)
#[local]
Lemma bitwise_left_zero
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool) (n : \Nat0),
      combine.bitwise op keep 0 n = combine.bitwise.rest keep n.
Proof.
  intros op keep n.
  quod idem est.
Qed.

(* The laws of [combine]. *)
Module combination. (* Nat0.Law.combination *)

Module bitwise. (* Nat0.Law.combination.bitwise *)

Module right. (* Nat0.Law.combination.bitwise.right *)

(* [0] on the right gives [n] or [0] as [keep] says, when [false] on either
 * side of [op] keeps or drops the other bit by the same [keep].
 *)
(* Nat0.Law.combination.bitwise.right.zero *)
Theorem zero
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool),
      (\forall (c : \Bool), op false c = keep \and c) ->
      (\forall (b : \Bool), op b false = keep \and b) ->
      \forall (n : \Nat0), combine.bitwise op keep n 0 = combine.bitwise.rest keep n.
Proof.
  intros op keep left right n.
  match n with | | b n' by IH end by appending.induction.
  - ipso (bitwise_left_zero op keep 0).
  -
    lemma zero : append.bit false 0 = 0.
    {
      quod idem est.
    }
    lemma split
      : combine.bitwise op keep (append.bit b n') 0
        = append.bit (op b false) (combine.bitwise op keep n' 0).
    {
      leibniz
        -> (appending.distributivity.over.combination.bitwise op keep left b false n' 0),
        -> zero
        in |- *.
      quod idem est.
    }
    leibniz
      -> split,
      -> IH,
      -> (right b)
      in |- *.
    match keep with | | end; quod idem est.
Qed.

End right. (* Nat0.Law.combination.bitwise.right *)

End bitwise. (* Nat0.Law.combination.bitwise *)

End combination. (* Nat0.Law.combination *)

(* Nat0.Law.bitwise_commutativity *)
#[local]
Lemma bitwise_commutativity
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool),
      (\forall (c : \Bool), op false c = keep \and c) ->
      (\forall (b : \Bool), op b false = keep \and b) ->
      (\forall (b : \Bool) (c : \Bool), op b c = op c b) ->
      \forall (m : \Nat0) (n : \Nat0), combine.bitwise op keep m n = combine.bitwise op keep n m.
Proof.
  intros op keep left right commutes m.
  match m with | | b m' by IH end by appending.induction.
  -
    intro n.
    leibniz
      -> (bitwise_left_zero op keep n),
      -> (combination.bitwise.right.zero op keep left right n)
      in |- *.
    quod idem est.
  -
    intro n.
    match n with | | c n' by _ end by appending.induction.
    +
      leibniz
        -> (bitwise_left_zero op keep (append.bit b m')),
        -> (combination.bitwise.right.zero op keep left right (append.bit b m'))
        in |- *.
      quod idem est.
    +
      leibniz
        <- (appending.distributivity.over.combination.bitwise op keep left b c m' n'),
        <- (appending.distributivity.over.combination.bitwise op keep left c b n' m')
        in |- *.
      leibniz
        -> (IH n'),
        -> (commutes b c)
        in |- *.
      quod idem est.
Qed.

(* Nat0.Law.bitwise_associativity *)
#[local]
Lemma bitwise_associativity
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool),
      (\forall (c : \Bool), op false c = keep \and c) ->
      (\forall (b : \Bool), op b false = keep \and b) ->
      (\forall (b : \Bool) (c : \Bool) (d : \Bool), op (op b c) d = op b (op c d)) ->
      \forall (m : \Nat0) (n : \Nat0) (o : \Nat0),
        combine.bitwise op keep (combine.bitwise op keep m n) o
        = combine.bitwise op keep m (combine.bitwise op keep n o).
Proof.
  intros op keep left right associates m.
  match m with | | b m' by IH end by appending.induction.
  -
    intros n o.
    leibniz
      -> (bitwise_left_zero op keep n),
      -> (bitwise_left_zero op keep (combine.bitwise op keep n o))
      in |- *.
    match keep with | | end.
    + quod idem est.
    + unfold combine.bitwise.rest in |- *.
      ipso (bitwise_left_zero op false o).
  -
    intros n o.
    match n with | | c n' by _ end by appending.induction.
    +
      leibniz
        -> (combination.bitwise.right.zero op keep left right (append.bit b m')),
        -> (bitwise_left_zero op keep o)
        in |- *.
      match keep with | | end; try? [quod idem est].
      unfold combine.bitwise.rest in |- *.
      leibniz
        -> (bitwise_left_zero op false o),
        -> (combination.bitwise.right.zero op false left right (append.bit b m'))
        in |- *.
      quod idem est.
    +
      match o with | | d o' by _ end by appending.induction.
      *
        leibniz
          -> (combination.bitwise.right.zero op keep left right
            (combine.bitwise op keep (append.bit b m') (append.bit c n'))),
          -> (combination.bitwise.right.zero op keep left right (append.bit c n'))
          in |- *.
        match keep with | | end; try? [quod idem est].
        unfold combine.bitwise.rest in |- *.
        leibniz
          (combination.bitwise.right.zero op false left right (append.bit b m'))
          in |- *.
        quod idem est.
      *
        leibniz
          <- (appending.distributivity.over.combination.bitwise op keep left b c m' n'),
          <- (appending.distributivity.over.combination.bitwise op keep left (op b c) d
              (combine.bitwise op keep m' n') o'),
          <- (appending.distributivity.over.combination.bitwise op keep left c d n' o'),
          <- (appending.distributivity.over.combination.bitwise op keep left b (op c d) m'
              (combine.bitwise op keep n' o'))
          in |- *.
        leibniz
          -> (IH n' o'),
          -> (associates b c d)
          in |- *.
        quod idem est.
Qed.

(* Nat0.Law.bitwise_idempotence *)
#[local]
Lemma bitwise_idempotence
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool),
      (\forall (c : \Bool), op false c = keep \and c) ->
      (\forall (b : \Bool), op b b = b) ->
      \forall (n : \Nat0), combine.bitwise op keep n n = n.
Proof.
  intros op keep left idempotent n.
  match n with | | b n' by IH end by appending.induction.
  -
    leibniz (bitwise_left_zero op keep 0) in |- *.
    match keep with | | end; quod idem est.
  -
    leibniz (symm (appending.distributivity.over.combination.bitwise op keep left b b n' n'))
      in |- *.
    leibniz
      -> IH,
      -> (idempotent b)
      in |- *.
    quod idem est.
Qed.

(* Nat0.Law.bitwise_nilpotence *)
#[local]
Lemma bitwise_nilpotence
  : \forall (op : \Bool -> \Bool -> \Bool) (keep : \Bool),
      (\forall (c : \Bool), op false c = keep \and c) ->
      (\forall (b : \Bool), op b b = false) ->
      \forall (n : \Nat0), combine.bitwise op keep n n = 0.
Proof.
  intros op keep left nilpotent n.
  match n with | | b n' by IH end by appending.induction.
  -
    leibniz (bitwise_left_zero op keep 0) in |- *.
    match keep with | | end; quod idem est.
  -
    leibniz (symm (appending.distributivity.over.combination.bitwise op keep left b b n' n'))
      in |- *.
    leibniz
      -> IH,
      -> (nilpotent b)
      in |- *.
    quod idem est.
Qed.

Module bitwise. (* Nat0.Law.bitwise *)

Module and. (* Nat0.Law.bitwise.and *)

(* Nat0.Law.bitwise.and.annihilativity *)
Theorem annihilativity
  : \forall (n : \Nat0), (0 \and n = 0) \Conjunction (n \and 0 = 0).
Proof.
  intro n.
  let proof facto
    := (bitwise_left_zero (\and) false n) \conj
        (combination.bitwise.right.zero (\and) false bitwise_and_left bitwise_and_right n).
  ipso facto.
Qed.

(* Nat0.Law.bitwise.and.commutativity *)
Theorem commutativity
  : \forall (m : \Nat0) (n : \Nat0), m \and n = n \and m.
Proof.
  let proof facto
    := bitwise_commutativity (\and) false bitwise_and_left bitwise_and_right
        Bool.Law.and.commutativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.and.associativity *)
Theorem associativity
  : \forall (m : \Nat0) (n : \Nat0) (o : \Nat0),
      (m \and n) \and o = m \and (n \and o).
Proof.
  let proof facto
    := bitwise_associativity (\and) false bitwise_and_left bitwise_and_right
        Bool.Law.and.associativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.and.idempotence *)
Theorem idempotence
  : \forall (n : \Nat0), n \and n = n.
Proof.
  let proof facto
    := bitwise_idempotence (\and) false bitwise_and_left Bool.Law.and.idempotence.
  ipso facto.
Qed.

Module remainder. (* Nat0.Law.bitwise.and.remainder *)

(* The Mersenne number [2^k \sub 1], whose [k] binary digits are all [1]. *)
(* Nat0.Law.bitwise.and.remainder.mersenne *)
(* [\Nat -> \Nat0] *)
#[local]
Fixpoint mersenne (k : \Nat) : \Nat0 :=
  match k with
  | Nat.One          => + Nat.One
  | Nat.Successor k' => append.bit true (mersenne k')
  end.

(* Nat0.Law.bitwise.and.remainder.succession *)
#[local]
Lemma succession
  : \forall (k : \Nat), mersenne k \add (+ Nat.One) = + (two \pow k).
Proof.
  intros k.
  match k with | | k' by IH end by Nat.induction.
  - quod idem est.
  - lemma next : mersenne (Nat.Successor k') = append.bit true (mersenne k').
    { quod idem est. }
    lemma twice : + (two \pow Nat.Successor k') = (+ (two \pow k')) \add (+ (two \pow k')).
    { quod idem est. }
    leibniz?
      next,
      twice,
      IH
      in |- *.
    unfold append.bit in |- *.
    leibniz
      -> (incrementation.specification (mersenne k' \add mersenne k')),
      -> (addition.commutativity (+ Nat.One) (mersenne k' \add mersenne k')),
      -> (addition.associativity (mersenne k') (mersenne k') (+ Nat.One)),
      -> (addition.associativity (mersenne k') (mersenne k' \add (+ Nat.One)) (+ Nat.One)),
      -> (addition.associativity (mersenne k') (+ Nat.One) (mersenne k' \add (+ Nat.One))),
      -> (addition.commutativity (+ Nat.One) (mersenne k' \add (+ Nat.One)))
      in |- *.
    quod idem est.
Qed.

(* Nat0.Law.bitwise.and.remainder.rearrangement *)
#[local]
Lemma rearrangement
  : \forall (a : \Nat0) (r : \Nat0), (a \add a) \add (r \add r) = (a \add r) \add (a \add r).
Proof.
  intros a r.
  leibniz?
    (addition.associativity a a (r \add r)),
    (addition.associativity a r r),
    (addition.commutativity (a \add r) r),
    (addition.associativity a r (a \add r))
    in |- *.
  quod idem est.
Qed.

(* Nat0.Law.bitwise.and.remainder.appending *)
#[local]
Lemma appending
  : \forall (b : \Bool) (a : \Nat0) (r : \Nat0),
      (a \add a) \add append.bit b r = append.bit b (a \add r).
Proof.
  intros b a r.
  match b with | | end; unfold append.bit in |- *.
  - leibniz?
      (incrementation.specification (r \add r)),
      (incrementation.specification ((a \add r) \add (a \add r))),
      (rearrangement a r),
      (addition.associativity (a \add a) (+ Nat.One) (r \add r)),
      (addition.commutativity (a \add a) (+ Nat.One)),
      (addition.associativity (+ Nat.One) (a \add a) (r \add r))
      in |- *.
    quod idem est.
  - ipso (rearrangement a r).
Qed.

(* Nat0.Law.bitwise.and.remainder.boundedness *)
#[local]
Lemma boundedness
  : \forall (b : \Bool) (r : \Nat0) (d : \Nat0), r < d -> append.bit b r < d \add d.
Proof.
  intros b r d h.
  match b with | | end; unfold append.bit in |- *.
  - ipso (order.doubling r d h).
  - ipso (order.strict.transitivity
            (incrementation.order.extensivity (r \add r))
            (order.doubling r d h)).
Qed.

(* A bit appended to [h] is appended to its remainder modulo [d], once the
 * divisor is doubled.
 *)
(* Nat0.Law.bitwise.and.remainder.doubling *)
#[local]
Lemma doubling
  : \forall (b : \Bool) (h : \Nat0) (d : \Nat),
      append.bit b h \modulo (two \mul d) = append.bit b (h \modulo d).
Proof.
  intros b h d.
  lemma twice : + (two \mul d) = (+ d) \add (+ d).
  { quod idem est. }
  lemma sum : (h \div d) \mul (+ (two \mul d)) \add append.bit b (h \modulo d)
    = append.bit b h.
  {
    leibniz
      -> twice,
      -> (multiplication.left.distributivity.over.addition (h \div d) (+ d) (+ d)),
      -> (appending b (h \div d \mul (+ d)) (h \modulo d)),
      -> (division.dividend.reconstruction h d)
      in |- *.
    quod idem est.
  }
  lemma bound : append.bit b (h \modulo d) < + (two \mul d).
  {
    leibniz twice in |- *.
    ipso (boundedness b (h \modulo d) (+ d) (division.remainder.boundedness h d)).
  }
  let proof u := division.uniqueness (append.bit b h) (two \mul d)
    (h \div d) (append.bit b (h \modulo d)) (sum \conj bound).
  match u with | _ r end.
  ipso r.
Qed.

(* Nat0.Law.bitwise.and.remainder.unity *)
#[local]
Lemma unity : \forall (h : \Nat0), h \modulo Nat.One = 0.
Proof.
  intros h.
  lemma sum : h \mul (+ Nat.One) \add 0 = h.
  {
    leibniz
      -> (addition.right.identity (h \mul (+ Nat.One))),
      -> (multiplication.right.identity h)
      in |- *.
    quod idem est.
  }
  let proof u := division.uniqueness h Nat.One h 0
    (sum \conj (incrementation.order.positivity 0)).
  match u with | _ r end.
  ipso r.
Qed.

(* Nat0.Law.bitwise.and.remainder.step *)
#[local]
Lemma step
  : \forall (b : \Bool) (h : \Nat0) (m : \Nat0) (d : \Nat),
      h \and m = h \modulo d
        -> append.bit b h \and append.bit true m = append.bit b h \modulo (two \mul d).
Proof.
  intros b h m d e.
  leibniz?
    (appending.distributivity.over.and b true h m),
    (doubling b h d),
    e
    in |- *.
  match b with | | end; quod idem est.
Qed.

(* [n] with all but its [k] lowest bits cleared is its remainder modulo
 * [2^k].
 *)
(* Nat0.Law.bitwise.and.remainder.characterization *)
#[local]
Lemma characterization
  : \forall (k : \Nat) (n : \Nat0), n \and mersenne k = n \modulo (two \pow k).
Proof.
  intros k.
  match k with | | k' by IH end by Nat.induction.
  - intros n.
    leibniz (symm (appending.decomposition n)) in |- *.
    lemma one : mersenne Nat.One = append.bit true 0.
    { quod idem est. }
    lemma two : (two \pow Nat.One) = (two \mul Nat.One).
    { quod idem est. }
    leibniz
      -> one,
      -> &two
      in |- *.
    lemma base : halve n \and 0 = halve n \modulo Nat.One.
    {
      leibniz (unity (halve n)) in |- *.
      match (and.annihilativity (halve n)) with | _ z end.
      ipso z.
    }
    ipso (step (test.bit n 0) (halve n) 0 Nat.One base).
  - intros n.
    leibniz (symm (appending.decomposition n)) in |- *.
    lemma next : mersenne (Nat.Successor k') = append.bit true (mersenne k').
    { quod idem est. }
    lemma twice : (two \pow Nat.Successor k') = (two \mul two \pow k').
    { quod idem est. }
    leibniz
      -> next,
      -> twice
      in |- *.
    ipso (step (test.bit n 0) (halve n) (mersenne k') (two \pow k') (IH (halve n))).
Qed.

End remainder. (* Nat0.Law.bitwise.and.remainder *)

(* A number one below [2^k] has the [k] lowest bits set, so [n] with only
 * those bits kept is its remainder modulo [2^k]: a remainder by a power of
 * two may be computed by [\and], which walks the bits once, in place of a
 * division.
 *)
(* Nat0.Law.bitwise.and.remainder *)
Theorem remainder
  : \forall (k : \Nat) (m : \Nat0) (n : \Nat0),
      m \add (+ Nat.One) = + (two \pow k) -> n \and m = n \modulo (two \pow k).
Proof.
  intros k m n e.
  leibniz (symm (remainder.succession k)) in e.
  let proof same := addition.right.cancellation e.
  leibniz same in |- *.
  ipso (remainder.characterization k n).
Qed.

(* Since [2^k] is one more than [d], [n] is [(n \div 2^k) \mul d] plus its bits
 * above the [k] lowest, shifted down, plus those [k] bits: modulo [d] the
 * first term vanishes, so a remainder by a Mersenne number may be taken of a
 * number about [k] bits shorter.
 *)
(* Nat0.Law.bitwise.and.folding *)
Theorem folding
  : \forall (k : \Nat) (d : \Nat) (n : \Nat0),
      (+ d) \add (+ Nat.One) = + (two \pow k)
      -> n \modulo d = ((n \and (+ d)) \add shift.right n (+ k)) \modulo d.
Proof.
  intros k d n e.
  leibniz (remainder k (+ d) n e) in |- *.
  unfold shift.right in |- *.
  let proof r := division.dividend.reconstruction n (two \pow k).
  leibniz (symm e) in r.
  leibniz
    ->
      (multiplication.left.distributivity.over.addition (n \div (two \pow k)) (+ d) (+ Nat.One)),
    -> (multiplication.right.identity (n \div (two \pow k)))
    in r.
  lemma multiple : ((n \div (two \pow k)) \mul (+ d)) \modulo d = 0.
  {
    lemma divides : Proposition.Divides (+ d) ((n \div (two \pow k)) \mul (+ d)).
    {
      unfold Proposition.Divides in |- *.
      exists (n \div (two \pow k)).
      ipso (multiplication.commutativity (+ d) (n \div (two \pow k))).
    }
    modus aequans (divisibility.remainder ((n \div (two \pow k)) \mul (+ d)) d), &divides |- m.
    ipso m.
  }
  lemma swap
    : ((n \div (two \pow k)) \mul (+ d) \add (n \div (two \pow k)))
        \add (n \modulo (two \pow k))
      = ((n \modulo (two \pow k)) \add (n \div (two \pow k))) \add (n \div (two \pow k))
        \mul (+ d).
  {
    leibniz
      -> (addition.associativity ((n \div (two \pow k)) \mul (+ d)) (n \div (two \pow k))
        (n \modulo (two \pow k))),
      -> (addition.commutativity ((n \div (two \pow k)) \mul (+ d))
        ((n \div (two \pow k)) \add (n \modulo (two \pow k)))),
      -> (addition.commutativity (n \div (two \pow k)) (n \modulo (two \pow k)))
      in |- *.
    quod idem est.
  }
  let proof v
    := modulo.sum.right.invariance ((n \modulo (two \pow k)) \add (n \div (two \pow k)))
      ((n \div (two \pow k)) \mul (+ d)) d multiple.
  leibniz?
    swap,
    r
    in v.
  ipso v.
Qed.

End and. (* Nat0.Law.bitwise.and *)

Module or. (* Nat0.Law.bitwise.or *)

(* Nat0.Law.bitwise.or.identity *)
Theorem identity
  : \forall (n : \Nat0), (0 \or n = n) \Conjunction (n \or 0 = n).
Proof.
  intro n.
  let proof facto
    := (bitwise_left_zero (\or) true n) \conj
        (combination.bitwise.right.zero (\or) true bitwise_or_left bitwise_or_right n).
  ipso facto.
Qed.

(* Nat0.Law.bitwise.or.commutativity *)
Theorem commutativity
  : \forall (m : \Nat0) (n : \Nat0), m \or n = n \or m.
Proof.
  let proof facto
    := bitwise_commutativity (\or) true bitwise_or_left bitwise_or_right
        Bool.Law.or.commutativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.or.associativity *)
Theorem associativity
  : \forall (m : \Nat0) (n : \Nat0) (o : \Nat0),
      (m \or n) \or o = m \or (n \or o).
Proof.
  let proof facto
    := bitwise_associativity (\or) true bitwise_or_left bitwise_or_right
        Bool.Law.or.associativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.or.idempotence *)
Theorem idempotence
  : \forall (n : \Nat0), n \or n = n.
Proof.
  let proof facto := bitwise_idempotence (\or) true bitwise_or_left Bool.Law.or.idempotence.
  ipso facto.
Qed.

End or. (* Nat0.Law.bitwise.or *)

Module xor. (* Nat0.Law.bitwise.xor *)

(* Nat0.Law.bitwise.xor.identity *)
Theorem identity
  : \forall (n : \Nat0), (0 \xor n = n) \Conjunction (n \xor 0 = n).
Proof.
  intro n.
  let proof facto
    := (bitwise_left_zero (\xor) true n) \conj
        (combination.bitwise.right.zero (\xor) true bitwise_xor_left bitwise_xor_right n).
  ipso facto.
Qed.

(* Nat0.Law.bitwise.xor.commutativity *)
Theorem commutativity
  : \forall (m : \Nat0) (n : \Nat0), m \xor n = n \xor m.
Proof.
  let proof facto
    := bitwise_commutativity (\xor) true bitwise_xor_left bitwise_xor_right
        Bool.Law.xor.commutativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.xor.associativity *)
Theorem associativity
  : \forall (m : \Nat0) (n : \Nat0) (o : \Nat0),
      (m \xor n) \xor o = m \xor (n \xor o).
Proof.
  let proof facto
    := bitwise_associativity (\xor) true bitwise_xor_left bitwise_xor_right
        Bool.Law.xor.associativity.
  ipso facto.
Qed.

(* Nat0.Law.bitwise.xor.irreflexivity *)
Theorem irreflexivity
  : \forall (n : \Nat0), n \xor n = 0.
Proof.
  let proof facto
    := bitwise_nilpotence (\xor) true bitwise_xor_left Bool.Law.xor.irreflexivity.
  ipso facto.
Qed.

(* [Group.inverse] for [\xor], whose inverse is the identity: both of its sides
 * are [irreflexivity], as in [Bool.Law.xor.inverse].
 *)
(* Nat0.Law.bitwise.xor.inverse *)
Theorem inverse
  : \forall (n : \Nat0), (n \xor n = 0) \Conjunction (n \xor n = 0).
Proof.
  intros n.
  divide et impera; ipso (xor.irreflexivity n).
Qed.

End xor. (* Nat0.Law.bitwise.xor *)

End bitwise. (* Nat0.Law.bitwise *)

End Law3. (* Nat0.Law *)
Import Law3.

Module Law := Law1 <+ Law2 <+ Law3. (* Nat0.Law *)

End Nat0. (* Nat0 *)

#[export]
Abbreviation Nat0 := Nat0.T.

Export (notations) Nat0.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [3%n0] or [0x1F%n0], and a closed one prints in decimal. One of
 * 5000 or more stays the call [Nat0.interpret.numeral] on its digits, not
 * 5000 constructors, until something computes it.
 *)
#[global]
Number Notation Nat0 Nat0.interpret.numeral Nat0.represent.numeral (abstract after 5000)
  : principia_nat0_scope.

#[global]
Bind Scope principia_nat0_scope with Nat0.

#[export]
Existing Instance Nat0.Nat_into_nat0.
#[export]
Existing Instance Nat0.Nat0_into_option_nat.
#[export]
Existing Instance Nat0.Nat0_add.
#[export]
Existing Instance Nat0.Nat0_and.
#[export]
Existing Instance Nat0.Nat0_decrement.
#[export]
Existing Instance Nat0.Nat0_div.
#[export]
Existing Instance Nat0.Nat0_increment.
#[export]
Existing Instance Nat0.Nat0_modulo.
#[export]
Existing Instance Nat0.Nat0_mul.
#[export]
Existing Instance Nat0.Nat0_or.
#[export]
Existing Instance Nat0.Nat0_pow.
#[export]
Existing Instance Nat0.Nat0_sub.
#[export]
Existing Instance Nat0.Nat0_xor.
#[export]
Existing Instance Nat0.Nat0_comparable.
#[export]
Existing Instance Nat0.Nat0_hash.
#[export]
Existing Instance Nat0.Nat0_ordered.

#[export]
Instance Nat0_less_than_well_founded
  : WF (<)%n0 :=
  {| WF.accessibility := Nat0.order.strict.wellfoundedness |}.

#[export]
Instance Nat0_add_monoid
  : Monoid (\add) Nat0.Zero := {|
    Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Nat0.Law.addition.associativity |} |}
  ; Monoid.identity := Nat0.Law.addition.identity
  |}.

#[export]
Instance Nat0_add_cancellative
  : Cancellative (A := \Nat0) (\add) := {|
    Cancellative.cancellativity := Nat0.Law.addition.cancellativity
  |}.

#[export]
Instance Nat0_mul_monoid
  : Monoid (A := \Nat0) (\mul) 1%n0 := {|
    Monoid.semi_group := {|
      Semi.Group.associativity :=
        {| Associative.associativity := Nat0.Law.multiplication.associativity |} |}
  ; Monoid.identity := Nat0.Law.multiplication.identity |}.

#[export]
Instance Nat0_add_commutative
  : Commutative (A := \Nat0) (\add) := {|
      Commutative.commutativity := Nat0.Law.addition.commutativity
  |}.

#[export]
Instance Nat0_add_abelian_monoid
  : Monoid.Abelian (\add) Nat0.Zero :=
  {| Monoid.Abelian.monoid      := Nat0_add_monoid
   ; Monoid.Abelian.commutativity := Nat0_add_commutative |}.

#[export]
Instance Nat0_mul_commutative
  : Commutative (A := \Nat0) (\mul) := {|
    Commutative.commutativity := Nat0.Law.multiplication.commutativity
  |}.

#[export]
Instance Nat0_min_semigroup
  : Semi.Group (A := \Nat0) (\min) :=
  {| Semi.Group.associativity :=
    {| Associative.associativity := Ordered.Law.minimum.associativity |} |}.

#[export]
Instance Nat0_max_monoid
  : Monoid (\max) Nat0.Zero :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Ordered.Law.maximum.associativity |} |}
   ; Monoid.identity := Nat0.Law.maximum.identity |}.

#[export]
Instance Nat0_min_commutative
  : Commutative (A := \Nat0) (\min) :=
  {| Commutative.commutativity := Ordered.Law.minimum.commutativity |}.

#[export]
Instance Nat0_max_commutative
  : Commutative (A := \Nat0) (\max) :=
  {| Commutative.commutativity := Ordered.Law.maximum.commutativity |}.

#[export]
Instance Nat0_min_idempotent
  : Idempotent (A := \Nat0) (\min) :=
  {| Idempotent.idempotence := Ordered.Law.minimum.idempotence |}.

#[export]
Instance Nat0_semiring
  : Semi.Ring (\add) Nat0.Zero (\mul)
      1%n0 :=
  {| Semi.Ring.abelian_monoid := Nat0_add_abelian_monoid
   ; Semi.Ring.monoid         := Nat0_mul_monoid
   ; Semi.Ring.distributivity :=
     {| Distributive.distributivity := Nat0.Law.multiplication.distributivity.over.addition |}
   ; Semi.Ring.annihilativity :=
     {| Annihilative.annihilativity := Nat0.Law.multiplication.annihilativity |} |}.

#[export]
Instance Nat0_conical_semiring
  : Semi.Ring.Conical (\add) Nat0.Zero (\mul)
      1%n0 :=
  {| Semi.Ring.Conical.semi_ring   := Nat0_semiring
   ; Semi.Ring.Conical.conicality := Nat0.Law.addition.conicality |}.

#[export]
Instance Nat0_integral_semiring
  : Semi.Ring.Integral (\add) Nat0.Zero (\mul)
      1%n0 :=
  {| Semi.Ring.Integral.semi_ring    := Nat0_semiring
   ; Semi.Ring.Integral.integrality := Nat0.Law.multiplication.integrality |}.

(* [\add] distributes over [min], so that the tropical semiring on [Nat0], with
 * [min] as its sum, [\add] as its product, [Infinity] as its zero and
 * [Finite 0] as its one, is found by its instances.
 *)
#[export]
Instance Nat0_add_min_distributive
  : Distributive (A := \Nat0) (\add) (\min) :=
  {| Distributive.distributivity := Nat0.Law.minimum.distributivity.addition |}.

#[export]
Instance Nat0_divides_partial_order
  : Order.Partial Nat0.Proposition.Divides :=
  {| Order.Partial.pre_order :=
      {| Order.Pre.reflexivity :=
          {| Reflexive.reflexivity := Nat0.Law.divisibility.reflexivity |}
      ; Order.Pre.transitivity :=
          {| Transitive.transitivity := @Nat0.Law.divisibility.transitivity |} |}
  ; Order.Partial.antisymmetry :=
      {| Antisymmetric.antisymmetry := @Nat0.Law.divisibility.antisymmetry |} |}.

(* Under [<=], [0] is below every number. *)
#[export]
Instance Nat0_min_max_bounded_below_lattice
  : Lattice.Bounded.Below (Closure.Reflexive Nat0.Proposition.LessThan) (\min) (\max) Nat0.Zero :=
  {| Lattice.Bounded.Below.lattice := Ordered.Law.lattice
  ; Lattice.Bounded.Below.bottom := Nat0.Law.order.bottom |}.

#[export]
Instance Nat0_min_max_distributive_lattice
  : Lattice.Distributive (Closure.Reflexive Nat0.Proposition.LessThan) (\min) (\max) :=
  Ordered.Law.lattice.distributivity.

#[export]
Instance Nat0_and_semigroup
  : Semi.Group (A := \Nat0) (\and) :=
  {| Semi.Group.associativity :=
      {| Associative.associativity := Nat0.Law.bitwise.and.associativity |} |}.

#[export]
Instance Nat0_and_commutative
  : Commutative (A := \Nat0) (\and) :=
  {| Commutative.commutativity := Nat0.Law.bitwise.and.commutativity |}.

#[export]
Instance Nat0_and_idempotent
  : Idempotent (A := \Nat0) (\and) :=
  {| Idempotent.idempotence := Nat0.Law.bitwise.and.idempotence |}.
