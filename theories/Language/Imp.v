(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Closure.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Assignment.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

(* The grammar of a program written between [\imp<{] and [}>]: [imp] reads the
 * commands, [imp_expression] the expressions in them.
 *)
Declare Custom Entry imp.
Declare Custom Entry imp_expression.

Module Imp. (* Imp *)

(* The state and the expressions stand before the commands, which name them. *)

(* A state gives each location, named by a number, an integer. *)
(* Imp.State *)
(* [\Universe] *)
Definition State := \Nat0 -> \Integer.

Module Arithmetic. (* Imp.Arithmetic *)

(* An arithmetic expression: [x \add 1], with [x] the location [0], is
 * [Addition (Location 0) (Number 1)].
 *)
(* Imp.Arithmetic.T *)
Inductive T : \Universe :=
  | Number         : \Integer -> T
  | Location       : \Nat0 -> T
  | Addition       : T -> T -> T
  | Subtraction    : T -> T -> T
  | Multiplication : T -> T -> T.

(* The eliminator that [match ... per] takes, written out. *)
(* Imp.Arithmetic.induction *)
Definition induction
  : \forall (P : T -> \Prop),
      (\forall (n : \Integer), P (Imp.Arithmetic.Number n)) ->
      (\forall (x : \Nat0), P (Imp.Arithmetic.Location x)) ->
      (\forall (a : T), P a -> \forall (b : T), P b -> P (Imp.Arithmetic.Addition a b)) ->
      (\forall (a : T), P a -> \forall (b : T), P b -> P (Imp.Arithmetic.Subtraction a b)) ->
      (\forall (a : T), P a -> \forall (b : T), P b -> P (Imp.Arithmetic.Multiplication a b)) ->
      (\forall (a : T), P a)
  := \fun (P : T -> \Prop)
      (number : \forall (n : \Integer), P (Imp.Arithmetic.Number n))
      (location : \forall (x : \Nat0), P (Imp.Arithmetic.Location x))
      (addition : \forall (a : T), P a -> \forall (b : T), P b -> P (Imp.Arithmetic.Addition a b))
      (subtraction
        : \forall (a : T), P a -> \forall (b : T), P b -> P (Imp.Arithmetic.Subtraction a b))
      (multiplication
        : \forall (a : T), P a -> \forall (b : T), P b -> P (Imp.Arithmetic.Multiplication a b)) .
      fix go (e : T) : P e :=
        match e with
        | Imp.Arithmetic.Number n           => number n
        | Imp.Arithmetic.Location x         => location x
        | Imp.Arithmetic.Addition a b       => addition a (go a) b (go b)
        | Imp.Arithmetic.Subtraction a b    => subtraction a (go a) b (go b)
        | Imp.Arithmetic.Multiplication a b => multiplication a (go a) b (go b)
        end.

(* The value of [e] in the state [s]. *)
(* Imp.Arithmetic.evaluate *)
(* [Arithmetic -> State -> \Integer] *)
Fixpoint evaluate (e : T) (s : State) : \Integer :=
  match e with
  | Imp.Arithmetic.Number n           => n
  | Imp.Arithmetic.Location x         => s x
  | Imp.Arithmetic.Addition a b       => ((evaluate a s) \add (evaluate b s))
  | Imp.Arithmetic.Subtraction a b    => ((evaluate a s) \sub (evaluate b s))
  | Imp.Arithmetic.Multiplication a b => ((evaluate a s) \mul (evaluate b s))
  end.

End Arithmetic. (* Imp.Arithmetic *)

#[export]
Abbreviation Arithmetic := Arithmetic.T.

Module Boolean. (* Imp.Boolean *)

(* A boolean expression: [x <= 1], with [x] the location [0], is
 * [LessOrEqual (Location 0) (Number 1)].
 *)
(* Imp.Boolean.T *)
Inductive T : \Universe :=
  | Constant    : \Bool -> T
  | Equal       : Arithmetic -> Arithmetic -> T
  | LessOrEqual : Arithmetic -> Arithmetic -> T
  | Negation    : T -> T
  | Conjunction : T -> T -> T
  | Disjunction : T -> T -> T.

(* The eliminator that [match ... per] takes, written out. *)
(* Imp.Boolean.induction *)
Definition induction
  : \forall (P : T -> \Prop),
      (\forall (v : \Bool), P (Imp.Boolean.Constant v)) ->
      (\forall (a : Arithmetic) (b : Arithmetic), P (Imp.Boolean.Equal a b)) ->
      (\forall (a : Arithmetic) (b : Arithmetic), P (Imp.Boolean.LessOrEqual a b)) ->
      (\forall (e : T), P e -> P (Imp.Boolean.Negation e)) ->
      (\forall (e : T), P e -> \forall (f : T), P f -> P (Imp.Boolean.Conjunction e f)) ->
      (\forall (e : T), P e -> \forall (f : T), P f -> P (Imp.Boolean.Disjunction e f)) ->
      (\forall (e : T), P e)
  := \fun (P : T -> \Prop)
      (constant : \forall (v : \Bool), P (Imp.Boolean.Constant v))
      (equal : \forall (a : Arithmetic) (b : Arithmetic), P (Imp.Boolean.Equal a b))
      (less_or_equal : \forall (a : Arithmetic) (b : Arithmetic), P (Imp.Boolean.LessOrEqual a b))
      (negation : \forall (e : T), P e -> P (Imp.Boolean.Negation e))
      (conjunction
        : \forall (e : T), P e -> \forall (f : T), P f -> P (Imp.Boolean.Conjunction e f))
      (disjunction
        : \forall (e : T), P e -> \forall (f : T), P f -> P (Imp.Boolean.Disjunction e f)) .
      fix go (g : T) : P g :=
        match g with
        | Imp.Boolean.Constant v      => constant v
        | Imp.Boolean.Equal a b       => equal a b
        | Imp.Boolean.LessOrEqual a b => less_or_equal a b
        | Imp.Boolean.Negation e      => negation e (go e)
        | Imp.Boolean.Conjunction e f => conjunction e (go e) f (go f)
        | Imp.Boolean.Disjunction e f => disjunction e (go e) f (go f)
        end.

(* The value of [g] in the state [s]. *)
(* Imp.Boolean.evaluate *)
(* [Boolean -> State -> \Bool] *)
Fixpoint evaluate (g : T) (s : State) : \Bool :=
  match g with
  | Imp.Boolean.Constant v      => v
  | Imp.Boolean.Equal a b       =>
      ((Imp.Arithmetic.evaluate a s) == (Imp.Arithmetic.evaluate b s))
  | Imp.Boolean.LessOrEqual a b =>
      ((Imp.Arithmetic.evaluate a s) \precedes_or_equal_to (Imp.Arithmetic.evaluate b s))
  | Imp.Boolean.Negation e      => \not (evaluate e s)
  | Imp.Boolean.Conjunction e f => (evaluate e s) \and (evaluate f s)
  | Imp.Boolean.Disjunction e f => (evaluate e s) \or (evaluate f s)
  end.

End Boolean. (* Imp.Boolean *)

#[export]
Abbreviation Boolean := Boolean.T.

(* Imp, the small imperative language of the textbooks (Winskel's IMP): a
 * program changes a state, which gives each location a number. [x := x \add 1],
 * with [x] the location [0], is [Assignment 0 (Addition (Location 0) (Number 1))].
 *)
(* Imp.T *)
Inductive T : \Universe :=
  | Skip        : T
  | Assignment  : \Nat0 -> Arithmetic -> T
  | Sequence    : T -> T -> T
  | Conditional : Boolean -> T -> T -> T
  | While       : Boolean -> T -> T.

#[export]
Abbreviation Imp := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Imp.induction *)
Definition induction
  : \forall (P : Imp -> \Prop),
      P Imp.Skip ->
      (\forall (x : \Nat0) (a : Arithmetic), P (Imp.Assignment x a)) ->
      (\forall (c : Imp), P c -> \forall (d : Imp), P d -> P (Imp.Sequence c d)) ->
      (\forall (b : Boolean) (c : Imp), P c -> \forall (d : Imp), P d ->
        P (Imp.Conditional b c d)) ->
      (\forall (b : Boolean) (c : Imp), P c -> P (Imp.While b c)) ->
      (\forall (c : Imp), P c)
  := \fun (P : Imp -> \Prop)
      (skip : P Imp.Skip)
      (assignment : \forall (x : \Nat0) (a : Arithmetic), P (Imp.Assignment x a))
      (sequence : \forall (c : Imp), P c -> \forall (d : Imp), P d -> P (Imp.Sequence c d))
      (conditional : \forall (b : Boolean) (c : Imp), P c -> \forall (d : Imp), P d ->
        P (Imp.Conditional b c d))
      (while : \forall (b : Boolean) (c : Imp), P c -> P (Imp.While b c)) .
      fix go (e : Imp) : P e :=
        match e with
        | Imp.Skip              => skip
        | Imp.Assignment x a    => assignment x a
        | Imp.Sequence c d      => sequence c (go c) d (go d)
        | Imp.Conditional b c d => conditional b c (go c) d (go d)
        | Imp.While b c         => while b c (go c)
        end.

(* A run of a command to its end, the big-step semantics: [Execution c s t]
 * when [c], started in the state [s], stops in the state [t].
 *)
Module Execution. (* Imp.Execution *)

(* Imp.Execution.T *)
Inductive T : Imp -> State -> State -> \Prop :=
  | skip : \forall (s : State), T Imp.Skip s s
  | assignment
      : \forall (x : \Nat0) (a : Arithmetic) (s : State),
          T (Imp.Assignment x a) s
            (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s))
  | sequence
      : \forall (c : Imp) (d : Imp) (s : State) (t : State) (u : State),
          T c s t -> T d t u -> T (Imp.Sequence c d) s u
  | consequent
      : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
          Imp.Boolean.evaluate b s = true -> T c s t -> T (Imp.Conditional b c d) s t
  | alternative
      : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
          Imp.Boolean.evaluate b s = false -> T d s t -> T (Imp.Conditional b c d) s t
  | exit
      : \forall (b : Boolean) (c : Imp) (s : State),
          Imp.Boolean.evaluate b s = false -> T (Imp.While b c) s s
  | iteration
      : \forall (b : Boolean) (c : Imp) (s : State) (t : State) (u : State),
          Imp.Boolean.evaluate b s = true -> T c s t -> T (Imp.While b c) t u
          -> T (Imp.While b c) s u.

(* The eliminator that [match ... per] takes, written out. Each run of a part
 * is followed by the hypothesis about it.
 *)
(* Imp.Execution.induction *)
Definition induction
  : \forall (P : Imp -> State -> State -> \Prop),
      (\forall (s : State), P Imp.Skip s s) ->
      (\forall (x : \Nat0) (a : Arithmetic) (s : State),
        P (Imp.Assignment x a) s
          (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s))) ->
      (\forall (c : Imp) (d : Imp) (s : State) (t : State) (u : State),
        T c s t -> P c s t -> T d t u -> P d t u -> P (Imp.Sequence c d) s u) ->
      (\forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
        Imp.Boolean.evaluate b s = true -> T c s t -> P c s t -> P (Imp.Conditional b c d) s t) ->
      (\forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
        Imp.Boolean.evaluate b s = false -> T d s t -> P d s t -> P (Imp.Conditional b c d) s t) ->
      (\forall (b : Boolean) (c : Imp) (s : State),
        Imp.Boolean.evaluate b s = false -> P (Imp.While b c) s s) ->
      (\forall (b : Boolean) (c : Imp) (s : State) (t : State) (u : State),
        Imp.Boolean.evaluate b s = true -> T c s t -> P c s t
        -> T (Imp.While b c) t u -> P (Imp.While b c) t u -> P (Imp.While b c) s u) ->
      \forall (c : Imp) (s : State) (t : State), T c s t -> P c s t
  := \fun (P : Imp -> State -> State -> \Prop)
      (at_skip : \forall (s : State), P Imp.Skip s s)
      (at_assignment : \forall (x : \Nat0) (a : Arithmetic) (s : State),
        P (Imp.Assignment x a) s
          (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)))
      (at_sequence : \forall (c : Imp) (d : Imp) (s : State) (t : State) (u : State),
        T c s t -> P c s t -> T d t u -> P d t u -> P (Imp.Sequence c d) s u)
      (at_then : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
        Imp.Boolean.evaluate b s = true -> T c s t -> P c s t -> P (Imp.Conditional b c d) s t)
      (at_else : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
        Imp.Boolean.evaluate b s = false -> T d s t -> P d s t -> P (Imp.Conditional b c d) s t)
      (at_exit : \forall (b : Boolean) (c : Imp) (s : State),
        Imp.Boolean.evaluate b s = false -> P (Imp.While b c) s s)
      (at_iteration : \forall (b : Boolean) (c : Imp) (s : State) (t : State) (u : State),
        Imp.Boolean.evaluate b s = true -> T c s t -> P c s t
        -> T (Imp.While b c) t u -> P (Imp.While b c) t u -> P (Imp.While b c) s u) .
      fix go (c : Imp) (s : State) (t : State) (h : T c s t) {struct h} : P c s t :=
        match h in T c' s' t' return P c' s' t' with
        | skip s                     => at_skip s
        | assignment x a s           => at_assignment x a s
        | sequence c d s t u p q     => at_sequence c d s t u p (go c s t p) q (go d t u q)
        | consequent b c d s t e p   => at_then b c d s t e p (go c s t p)
        | alternative b c d s t e p  => at_else b c d s t e p (go d s t p)
        | exit b c s e               => at_exit b c s e
        | iteration b c s t u e p q  =>
            at_iteration b c s t u e p (go c s t p) q (go (Imp.While b c) t u q)
        end.

End Execution. (* Imp.Execution *)

#[export]
Abbreviation Execution := Execution.T.

(* One step of a run, the small-step semantics, on a command and its state:
 * an expression is computed within the step that uses it.
 *)
Module Step. (* Imp.Step *)

(* Imp.Step.T *)
Inductive T : Imp \Product State -> Imp \Product State -> \Prop :=
  | assignment
      : \forall (x : \Nat0) (a : Arithmetic) (s : State),
          T ((Imp.Assignment x a) \product s)
            (Imp.Skip \product
              (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)))
  | sequence
      : \forall (c : Imp) (c' : Imp) (d : Imp) (s : State) (s' : State),
          T (c \product s) (c' \product s')
            -> T ((Imp.Sequence c d) \product s) ((Imp.Sequence c' d) \product s')
  | continuation : \forall (d : Imp) (s : State), T ((Imp.Sequence Imp.Skip d) \product s)
    (d \product s)
  | consequent
      : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State),
          Imp.Boolean.evaluate b s = true -> T ((Imp.Conditional b c d) \product s) (c \product s)
  | alternative
      : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State),
          Imp.Boolean.evaluate b s = false -> T ((Imp.Conditional b c d) \product s) (d \product s)
  | unfolding
      : \forall (b : Boolean) (c : Imp) (s : State),
          T ((Imp.While b c) \product s)
            ((Imp.Conditional b (Imp.Sequence c (Imp.While b c)) Imp.Skip) \product s).

(* The eliminator that [match ... per] takes, written out. A step inside a
 * sequence is followed by the hypothesis about it.
 *)
(* Imp.Step.induction *)
Definition induction
  : \forall (P : Imp \Product State -> Imp \Product State -> \Prop),
      (\forall (x : \Nat0) (a : Arithmetic) (s : State),
        P ((Imp.Assignment x a) \product s)
          (Imp.Skip \product
            (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)))) ->
      (\forall (c : Imp) (c' : Imp) (d : Imp) (s : State) (s' : State),
        T (c \product s) (c' \product s') -> P (c \product s) (c' \product s')
        -> P ((Imp.Sequence c d) \product s) ((Imp.Sequence c' d) \product s')) ->
      (\forall (d : Imp) (s : State), P ((Imp.Sequence Imp.Skip d) \product s) (d \product s)) ->
      (\forall (b : Boolean) (c : Imp) (d : Imp) (s : State),
        Imp.Boolean.evaluate b s = true -> P ((Imp.Conditional b c d) \product s) (c \product s)) ->
      (\forall (b : Boolean) (c : Imp) (d : Imp) (s : State),
        Imp.Boolean.evaluate b s = false
          -> P ((Imp.Conditional b c d) \product s) (d \product s)) ->
      (\forall (b : Boolean) (c : Imp) (s : State),
        P ((Imp.While b c) \product s)
          ((Imp.Conditional b (Imp.Sequence c (Imp.While b c)) Imp.Skip) \product s)) ->
      \forall (x : Imp \Product State) (y : Imp \Product State), T x y -> P x y
  := \fun (P : Imp \Product State -> Imp \Product State -> \Prop)
      (at_assignment : \forall (x : \Nat0) (a : Arithmetic) (s : State),
        P ((Imp.Assignment x a) \product s)
          (Imp.Skip \product
            (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s))))
      (at_sequence : \forall (c : Imp) (c' : Imp) (d : Imp) (s : State) (s' : State),
        T (c \product s) (c' \product s') -> P (c \product s) (c' \product s')
        -> P ((Imp.Sequence c d) \product s) ((Imp.Sequence c' d) \product s'))
      (at_continuation : \forall (d : Imp) (s : State), P ((Imp.Sequence Imp.Skip d) \product s)
        (d \product s))
      (at_then : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State),
        Imp.Boolean.evaluate b s = true -> P ((Imp.Conditional b c d) \product s) (c \product s))
      (at_else : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State),
        Imp.Boolean.evaluate b s = false -> P ((Imp.Conditional b c d) \product s) (d \product s))
      (at_unfolding : \forall (b : Boolean) (c : Imp) (s : State),
        P ((Imp.While b c) \product s)
          ((Imp.Conditional b (Imp.Sequence c (Imp.While b c)) Imp.Skip) \product s)) .
      fix go (x : Imp \Product State) (y : Imp \Product State) (h : T x y) {struct h} : P x y :=
        match h in T x' y' return P x' y' with
        | assignment x a s         => at_assignment x a s
        | sequence c c' d s s' p   => at_sequence c c' d s s' p
          (go (c \product s) (c' \product s') p)
        | continuation d s         => at_continuation d s
        | consequent b c d s e     => at_then b c d s e
        | alternative b c d s e    => at_else b c d s e
        | unfolding b c s          => at_unfolding b c s
        end.

End Step. (* Imp.Step *)

#[export]
Abbreviation Step := Step.T.

(* Zero steps or more. *)
(* Imp.Reduction *)
(* [Imp \Product State -> Imp \Product State -> \Prop] *)
Definition Reduction := \fun (x : Imp \Product State) (y : Imp \Product State) .
  Closure.Reflexive (Closure.Transitive Step) x y.

(* A property of a state. *)
(* Imp.Assertion *)
(* [\Universe] *)
Definition Assertion := State -> \Prop.

Module Law. (* Imp.Law *)

(* What a run of each form of command is made of. *)
(* Imp.Law.execution_inversion *)
#[local]
Lemma execution_inversion
  : \forall (c : Imp) (s : State) (u : State),
      Execution c s u
      -> match c with
         | Imp.Skip               => u = s
         | Imp.Assignment x a     =>
            u = Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)
         | Imp.Sequence c1 c2 =>
            \forsome (t : State), Execution c1 s t \Conjunction Execution c2 t u
         | Imp.Conditional b c1 c2 =>
            (Imp.Boolean.evaluate b s = true \Conjunction Execution c1 s u)
            \Disjunction (Imp.Boolean.evaluate b s = false \Conjunction Execution c2 s u)
         | Imp.While b c1         =>
            (Imp.Boolean.evaluate b s = false \Conjunction u = s)
            \Disjunction (Imp.Boolean.evaluate b s = true
                          \Conjunction \forsome (t : State),
                                        Execution c1 s t
                                          \Conjunction Execution (Imp.While b c1) t u)
         end.
Proof.
  intros c s u h.
  let proof facto
    := Execution.induction
      (\fun (c : Imp) (s : State) (u : State) .
        match c with
        | Imp.Skip               => u = s
        | Imp.Assignment x a     =>
            u = Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)
        | Imp.Sequence c1 c2 =>
          \forsome (t : State), Execution c1 s t \Conjunction Execution c2 t u
        | Imp.Conditional b c1 c2 =>
            (Imp.Boolean.evaluate b s = true \Conjunction Execution c1 s u)
            \Disjunction (Imp.Boolean.evaluate b s = false \Conjunction Execution c2 s u)
        | Imp.While b c1         =>
            (Imp.Boolean.evaluate b s = false \Conjunction u = s)
            \Disjunction (Imp.Boolean.evaluate b s = true
                          \Conjunction \forsome (t : State),
                                        Execution c1 s t
                                          \Conjunction Execution (Imp.While b c1) t u)
        end)
      (\fun (s : State) . refl s)
      (\fun (x : \Nat0) (a : Arithmetic) (s : State) . refl _)
      (\fun (c : Imp) (d : Imp) (s : State) (t : State) (u : State)
          (p : Execution c s t) _ (q : Execution d t u) _ .
        Exists.introduction t (p \conj q))
      (\fun (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State)
          (e : Imp.Boolean.evaluate b s = true) (p : Execution c s t) _ .
        (e \conj p) \disj _)
      (\fun (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State)
          (e : Imp.Boolean.evaluate b s = false) (p : Execution d s t) _ .
        _ \disj (e \conj p))
      (\fun (b : Boolean) (c : Imp) (s : State) (e : Imp.Boolean.evaluate b s = false) .
        (e \conj (refl s)) \disj _)
      (\fun (b : Boolean) (c : Imp) (s : State) (t : State) (u : State)
          (e : Imp.Boolean.evaluate b s = true) (p : Execution c s t) _
          (q : Execution (Imp.While b c) t u) _ .
        _ \disj (e \conj (Exists.introduction t (p \conj q))))
      &c &s &u &h.
  ipso facto.
Qed.

Module execution. (* Imp.Law.execution *)

(* Imp.Law.execution.determinism *)
Theorem determinism
  : \forall (c : Imp) (s : State) (t : State) (u : State),
      Execution c s t -> Execution c s u -> t = u.
Proof.
  intros c s t u h k.
  lemma at_skip : \forall (s : State) (v : State), Execution Imp.Skip s v -> s = v.
  {
    intros s' v k'.
    let proof e := execution_inversion Imp.Skip &s' &v &k'.
    ipso (symm &e).
  }
  lemma at_assignment
    : \forall (x : \Nat0) (a : Arithmetic) (s : State) (v : State),
        Execution (Imp.Assignment x a) s v
        -> Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s) = v.
  {
    intros x a s' v k'.
    let proof e := execution_inversion (Imp.Assignment &x &a) &s' &v &k'.
    ipso (symm &e).
  }
  lemma at_sequence
    : \forall (c : Imp) (d : Imp) (s : State) (t : State) (u : State),
        Execution c s t -> (\forall (v : State), Execution c s v -> t = v)
        -> Execution d t u -> (\forall (v : State), Execution d t v -> u = v)
        -> \forall (v : State), Execution (Imp.Sequence c d) s v -> u = v.
  {
    intros c' d s' t' u' p IHc q IHd v k'.
    let proof i := execution_inversion (Imp.Sequence &c' &d) &s' &v &k'.
    match &i with | w j end.
    match &j with | j1 j2 end.
    let proof e := &IHc &w &j1.
    leibniz (symm &e) in &j2.
    ipso (&IHd &v &j2).
  }
  lemma at_then
    : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
        Imp.Boolean.evaluate b s = true -> Execution c s t
        -> (\forall (v : State), Execution c s v -> t = v)
        -> \forall (v : State), Execution (Imp.Conditional b c d) s v -> t = v.
  {
    intros b c' d s' t' e p IH v k'.
    let proof i := execution_inversion (Imp.Conditional &b &c' &d) &s' &v &k'.
    match &i with | i1 | i2 end.
    - match &i1 with | f g end.
      ipso (&IH &v &g).
    - match &i2 with | f g end.
      leibniz &e in &f.
      ex &f quodlibet.
  }
  lemma at_else
    : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
        Imp.Boolean.evaluate b s = false -> Execution d s t
        -> (\forall (v : State), Execution d s v -> t = v)
        -> \forall (v : State), Execution (Imp.Conditional b c d) s v -> t = v.
  {
    intros b c' d s' t' e p IH v k'.
    let proof i := execution_inversion (Imp.Conditional &b &c' &d) &s' &v &k'.
    match &i with | i1 | i2 end.
    - match &i1 with | f g end.
      leibniz &e in &f.
      ex &f quodlibet.
    - match &i2 with | f g end.
      ipso (&IH &v &g).
  }
  lemma at_exit
    : \forall (b : Boolean) (c : Imp) (s : State),
        Imp.Boolean.evaluate b s = false
        -> \forall (v : State), Execution (Imp.While b c) s v -> s = v.
  {
    intros b c' s' e v k'.
    let proof i := execution_inversion (Imp.While &b &c') &s' &v &k'.
    match &i with | i1 | i2 end.
    - match &i1 with | f g end.
      ipso (symm &g).
    - match &i2 with | f g end.
      leibniz &e in &f.
      ex &f quodlibet.
  }
  lemma at_iteration
    : \forall (b : Boolean) (c : Imp) (s : State) (t : State) (u : State),
        Imp.Boolean.evaluate b s = true -> Execution c s t
        -> (\forall (v : State), Execution c s v -> t = v)
        -> Execution (Imp.While b c) t u
        -> (\forall (v : State), Execution (Imp.While b c) t v -> u = v)
        -> \forall (v : State), Execution (Imp.While b c) s v -> u = v.
  {
    intros b c' s' t' u' e p IHc q IHw v k'.
    let proof i := execution_inversion (Imp.While &b &c') &s' &v &k'.
    match &i with | i1 | i2 end.
    - match &i1 with | f g end.
      leibniz &e in &f.
      ex &f quodlibet.
    - match &i2 with | f g end.
      match &g with | w j end.
      match &j with | j1 j2 end.
      let proof e' := &IHc &w &j1.
      leibniz (symm &e') in &j2.
      ipso (&IHw &v &j2).
  }
  let proof facto
    := Execution.induction
      (\fun (c' : Imp) (s' : State) (t' : State) .
        \forall (v : State), Execution c' s' v -> t' = v)
      &at_skip &at_assignment &at_sequence &at_then &at_else &at_exit &at_iteration
      &c &s &t &h &u &k.
  ipso facto.
Qed.

(* A reduction of [c] is one of [c ; d], with [d] waiting after it. *)
(* Imp.Law.execution.sequence_reduction *)
#[local]
Lemma sequence_reduction
  : \forall (c : Imp) (c' : Imp) (d : Imp) (s : State) (s' : State),
      Reduction (c \product s) (c' \product s')
        -> Reduction ((Imp.Sequence c d) \product s) ((Imp.Sequence c' d) \product s').
Proof.
  intros c c' d s s' h.
  lemma lifted
    : \forall (x : Imp \Product State) (y : Imp \Product State),
        Step x y
        -> Step
            ((Imp.Sequence (\pi_1 x) &d) \product (\pi_2 x))
            ((Imp.Sequence (\pi_1 y) &d) \product (\pi_2 y)).
  {
    intros x y k.
    match &x with | c1 s1 end.
    match &y with | c2 s2 end.
    ipso (Step.sequence &c1 &c2 &d &s1 &s2 &k).
  }
  apply \delta-reduction Reduction, Closure.Reflexive to &h |- *.
  apply \beta-reduction to &h |- *.
  match &h with | e | chain end.
  - exue &e |- e1 e2.
    leibniz
      <- &e1,
      <- &e2
      in |- *.
    ipso ((refl _) \disj _).
  - let proof facto
      := Closure.Transitive.induction (Imp \Product State) Step
        (\fun (x : Imp \Product State) (y : Imp \Product State) .
          Closure.Transitive Step
            ((Imp.Sequence (\pi_1 x) &d) \product (\pi_2 x))
            ((Imp.Sequence (\pi_1 y) &d) \product (\pi_2 y)))
        (\fun (x : Imp \Product State) (y : Imp \Product State) (k : Step x y) .
          Closure.Transitive.Law.inclusion _ _ (&lifted x y k))
        (\fun (x : Imp \Product State) (y : Imp \Product State) (z : Imp \Product State)
            (k : Step x y) _
            (IH : Closure.Transitive Step
                    ((Imp.Sequence (\pi_1 y) &d) \product (\pi_2 y))
                    ((Imp.Sequence (\pi_1 z) &d) \product (\pi_2 z))) .
          Closure.Transitive.extension Step _ _ _ (&lifted x y k) IH)
        (&c \product &s) (&c' \product &s') &chain.
    disj _, facto.
Qed.

(* A run gives a reduction to [Skip] with the state it stops in. *)
(* Imp.Law.execution.reduction *)
Theorem reduction
  : \forall (c : Imp) (s : State) (t : State),
      Execution c s t -> Reduction (c \product s) (Imp.Skip \product t).
Proof.
  intros c s t h.
  lemma one : \forall (x : Imp \Product State) (y : Imp \Product State), Step x y -> Reduction x y.
  {
    intros x y k.
    ipso (Closure.Reflexive.Law.inclusion &x &y (Closure.Transitive.Law.inclusion &x &y &k)).
  }
  lemma at_sequence
    : \forall (c : Imp) (d : Imp) (s : State) (t : State) (u : State),
        Execution c s t -> Reduction (c \product s) (Imp.Skip \product t)
        -> Execution d t u -> Reduction (d \product t) (Imp.Skip \product u)
        -> Reduction ((Imp.Sequence c d) \product s) (Imp.Skip \product u).
  {
    intros c' d s' t' u' p IHc q IHd.
    let proof facto
      := Closure.Reflexive.Law.transitivity _ ((Imp.Sequence Imp.Skip &d) \product &t') _
        (execution.sequence_reduction &c' Imp.Skip &d &s' &t' &IHc)
        (Closure.Reflexive.Law.transitivity _ (&d \product &t') _
          (&one _ _ (Step.continuation &d &t')) &IHd).
    ipso facto.
  }
  lemma at_then
    : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
        Imp.Boolean.evaluate b s = true -> Execution c s t
          -> Reduction (c \product s) (Imp.Skip \product t)
        -> Reduction ((Imp.Conditional b c d) \product s) (Imp.Skip \product t).
  {
    intros b c' d s' t' e p IH.
    let proof facto
      := Closure.Reflexive.Law.transitivity _ (&c' \product &s') _
        (&one _ _ (Step.consequent &b &c' &d &s' &e)) &IH.
    ipso facto.
  }
  lemma at_else
    : \forall (b : Boolean) (c : Imp) (d : Imp) (s : State) (t : State),
        Imp.Boolean.evaluate b s = false -> Execution d s t
          -> Reduction (d \product s) (Imp.Skip \product t)
        -> Reduction ((Imp.Conditional b c d) \product s) (Imp.Skip \product t).
  {
    intros b c' d s' t' e p IH.
    let proof facto
      := Closure.Reflexive.Law.transitivity _ (&d \product &s') _
        (&one _ _ (Step.alternative &b &c' &d &s' &e)) &IH.
    ipso facto.
  }
  lemma at_exit
    : \forall (b : Boolean) (c : Imp) (s : State),
        Imp.Boolean.evaluate b s = false
          -> Reduction ((Imp.While b c) \product s) (Imp.Skip \product s).
  {
    intros b c' s' e.
    let proof facto
      := Closure.Reflexive.Law.transitivity _
        ((Imp.Conditional &b (Imp.Sequence &c' (Imp.While &b &c')) Imp.Skip) \product &s') _
        (&one _ _ (Step.unfolding &b &c' &s'))
        (&one _ _ (Step.alternative &b (Imp.Sequence &c' (Imp.While &b &c')) Imp.Skip &s' &e)).
    ipso facto.
  }
  lemma at_iteration
    : \forall (b : Boolean) (c : Imp) (s : State) (t : State) (u : State),
        Imp.Boolean.evaluate b s = true -> Execution c s t
          -> Reduction (c \product s) (Imp.Skip \product t)
        -> Execution (Imp.While b c) t u
          -> Reduction ((Imp.While b c) \product t) (Imp.Skip \product u)
        -> Reduction ((Imp.While b c) \product s) (Imp.Skip \product u).
  {
    intros b c' s' t' u' e p IHc q IHw.
    lemma body
      : Reduction ((Imp.Sequence &c' (Imp.While &b &c')) \product &s') (Imp.Skip \product &u').
    {
      ipso (&at_sequence &c' (Imp.While &b &c') &s' &t' &u' &p &IHc &q &IHw).
    }
    let proof facto
      := Closure.Reflexive.Law.transitivity _
        ((Imp.Conditional &b (Imp.Sequence &c' (Imp.While &b &c')) Imp.Skip) \product &s') _
        (&one _ _ (Step.unfolding &b &c' &s'))
        (Closure.Reflexive.Law.transitivity _ ((Imp.Sequence &c' (Imp.While &b &c')) \product &s') _
          (&one _ _ (Step.consequent &b (Imp.Sequence &c' (Imp.While &b &c')) Imp.Skip &s' &e))
          &body).
    ipso facto.
  }
  let proof facto
    := Execution.induction
      (\fun (c' : Imp) (s' : State) (t' : State) .
        Reduction (c' \product s') (Imp.Skip \product t'))
      (\fun (s' : State) . Closure.Reflexive.Law.reflexivity (Imp.Skip \product s'))
      (\fun (x : \Nat0) (a : Arithmetic) (s' : State) . &one _ _ (Step.assignment x a s'))
      &at_sequence &at_then &at_else &at_exit &at_iteration
      &c &s &t &h.
  ipso facto.
Qed.

End execution. (* Imp.Law.execution *)

Module reduction. (* Imp.Law.reduction *)

(* A step followed by a run is a run. *)
(* Imp.Law.reduction.step_execution *)
#[local]
Lemma step_execution
  : \forall (x : Imp \Product State) (y : Imp \Product State),
      Step x y
      -> \forall (t : State),
          Execution (\pi_1 y) (\pi_2 y) t
          -> Execution (\pi_1 x) (\pi_2 x) t.
Proof.
  intros x y h.
  lemma at_assignment
    : \forall (x : \Nat0) (a : Arithmetic) (s : State) (t : State),
        Execution Imp.Skip
          (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) t
        -> Execution (Imp.Assignment x a) s t.
  {
    intros z a s t k.
    let proof e
      : &t = Assignment.McCarthy.store &s (&z \assignment Imp.Arithmetic.evaluate &a &s)
      := execution_inversion Imp.Skip _ &t &k.
    leibniz &e in |- *.
    ipso (Execution.assignment &z &a &s).
  }
  lemma at_sequence
    : \forall (c : Imp) (c' : Imp) (d : Imp) (s : State) (s' : State),
        Step (c \product s) (c' \product s')
        -> (\forall (t : State), Execution c' s' t -> Execution c s t)
        -> \forall (t : State),
            Execution (Imp.Sequence c' d) s' t -> Execution (Imp.Sequence c d) s t.
  {
    intros c c' d s s' k IH t g.
    let proof i := execution_inversion (Imp.Sequence &c' &d) &s' &t &g.
    match &i with | w j end.
    match &j with | j1 j2 end.
    ipso (Execution.sequence &c &d &s &w &t (&IH &w &j1) &j2).
  }
  lemma at_unfolding
    : \forall (b : Boolean) (c : Imp) (s : State) (t : State),
        Execution (Imp.Conditional b (Imp.Sequence c (Imp.While b c)) Imp.Skip) s t
        -> Execution (Imp.While b c) s t.
  {
    intros b c s t g.
    let proof i
      := execution_inversion
        (Imp.Conditional &b (Imp.Sequence &c (Imp.While &b &c)) Imp.Skip) &s &t &g.
    match &i with | i1 | i2 end.
    - match &i1 with | e j end.
      let proof l := execution_inversion (Imp.Sequence &c (Imp.While &b &c)) &s &t &j.
      match &l with | w m end.
      match &m with | m1 m2 end.
      ipso (Execution.iteration &b &c &s &w &t &e &m1 &m2).
    - match &i2 with | e j end.
      let proof l
        : &t = &s
        := execution_inversion Imp.Skip &s &t &j.
      leibniz &l in |- *.
      ipso (Execution.exit &b &c &s &e).
  }
  let proof facto
    := Step.induction
      (\fun (x : Imp \Product State) (y : Imp \Product State) .
        \forall (t : State),
          Execution (\pi_1 y) (\pi_2 y) t
          -> Execution (\pi_1 x) (\pi_2 x) t)
      &at_assignment &at_sequence
      (\fun (d : Imp) (s : State) (t : State) (g : Execution d s t) .
        Execution.sequence Imp.Skip d s s t (Execution.skip s) g)
      (\fun (b : Boolean) (c : Imp) (d : Imp) (s : State) (e : Imp.Boolean.evaluate b s = true)
          (t : State) (g : Execution c s t) .
        Execution.consequent b c d s t e g)
      (\fun (b : Boolean) (c : Imp) (d : Imp) (s : State) (e : Imp.Boolean.evaluate b s = false)
          (t : State) (g : Execution d s t) .
        Execution.alternative b c d s t e g)
      &at_unfolding
      &x &y &h.
  ipso facto.
Qed.

(* A reduction to [Skip] gives a run that stops in its state. *)
(* Imp.Law.reduction.execution *)
Theorem execution
  : \forall (c : Imp) (s : State) (t : State),
      Reduction (c \product s) (Imp.Skip \product t) -> Execution c s t.
Proof.
  intros c s t h.
  apply \delta-reduction Reduction, Closure.Reflexive to &h.
  apply \beta-reduction to &h.
  match &h with | e | chain end.
  - exue &e |- e1 e2.
    leibniz
      -> &e1,
      -> &e2
      in |- *.
    ipso (Execution.skip &t).
  - let proof facto
      := Closure.Transitive.induction (Imp \Product State) Step
        (\fun (x : Imp \Product State) (y : Imp \Product State) .
          \forall (t : State),
            Execution (\pi_1 y) (\pi_2 y) t
            -> Execution (\pi_1 x) (\pi_2 x) t)
        reduction.step_execution
        (\fun (x : Imp \Product State) (y : Imp \Product State) (z : Imp \Product State)
            (k : Step x y) _
            (IH : \forall (t : State),
                    Execution (\pi_1 z) (\pi_2 z) t
                    -> Execution (\pi_1 y) (\pi_2 y) t)
            (t : State) (g : Execution (\pi_1 z) (\pi_2 z) t) .
          reduction.step_execution x y k t (IH t g))
        (&c \product &s) (Imp.Skip \product &t) &chain &t (Execution.skip &t).
    ipso facto.
Qed.

End reduction. (* Imp.Law.reduction *)

End Law. (* Imp.Law *)

(* Hoare logic for Imp: the triples [{{ p }} c {{ q }}] and the rules that
 * give them.
 *)
Module Hoare. (* Imp.Hoare *)

(* [c], started in a state where [p] holds, stops, if it stops, in a state
 * where [q] holds.
 *)
(* Imp.Hoare.Valid *)
(* [Assertion -> Imp -> Assertion -> \Prop] *)
Definition Valid := \fun (p : Assertion) (c : Imp) (q : Assertion) .
  \forall (s : State) (t : State), p s -> Execution c s t -> q t.

#[global]
Notation "{{ p }} c {{ q }}" := (Imp.Hoare.Valid p c q)
  (at level 0, p at level 200, c at level 0, q at level 200) : principia_imp_scope.

#[local]
Open Scope principia_imp_scope.

(* The triples the rules of Hoare logic give: a rule for each form of command,
 * and the rule of consequence.
 *)
Module Derivable. (* Imp.Hoare.Derivable *)

(* Imp.Hoare.Derivable.T *)
Inductive T : Assertion -> Imp -> Assertion -> \Prop :=
  | skip : \forall (p : Assertion), T p Imp.Skip p
  | assignment
      : \forall (q : Assertion) (x : \Nat0) (a : Arithmetic),
          T (\fun (s : State) .
              q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)))
            (Imp.Assignment x a) q
  | composition
      : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Imp) (d : Imp),
          T p c q -> T q d r -> T p (Imp.Sequence c d) r
  | conditional
      : \forall (p : Assertion) (q : Assertion) (b : Boolean) (c : Imp) (d : Imp),
          T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c q
          -> T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false) d q
          -> T p (Imp.Conditional b c d) q
  | iteration
      : \forall (p : Assertion) (b : Boolean) (c : Imp),
          T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c p
          -> T p (Imp.While b c)
            (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false)
  | consequence
      : \forall (p : Assertion) (p' : Assertion) (q : Assertion) (q' : Assertion) (c : Imp),
          (\forall (s : State), p' s -> p s) -> T p c q
          -> (\forall (s : State), q s -> q' s) -> T p' c q'.

(* The eliminator that [match ... per] takes, written out. Each triple a rule
 * takes is followed by the hypothesis about it.
 *)
(* Imp.Hoare.Derivable.induction *)
Definition induction
  : \forall (P : Assertion -> Imp -> Assertion -> \Prop),
      (\forall (p : Assertion), P p Imp.Skip p) ->
      (\forall (q : Assertion) (x : \Nat0) (a : Arithmetic),
        P (\fun (s : State) .
            q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)))
          (Imp.Assignment x a) q) ->
      (\forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Imp) (d : Imp),
        T p c q -> P p c q -> T q d r -> P q d r -> P p (Imp.Sequence c d) r) ->
      (\forall (p : Assertion) (q : Assertion) (b : Boolean) (c : Imp) (d : Imp),
        T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c q
        -> P (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c q
        -> T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false) d q
        -> P (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false) d q
        -> P p (Imp.Conditional b c d) q) ->
      (\forall (p : Assertion) (b : Boolean) (c : Imp),
        T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c p
        -> P (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c p
        -> P p (Imp.While b c)
          (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false)) ->
      (\forall (p : Assertion) (p' : Assertion) (q : Assertion) (q' : Assertion) (c : Imp),
        (\forall (s : State), p' s -> p s) -> T p c q -> P p c q
        -> (\forall (s : State), q s -> q' s) -> P p' c q') ->
      \forall (p : Assertion) (c : Imp) (q : Assertion), T p c q -> P p c q
  := \fun (P : Assertion -> Imp -> Assertion -> \Prop)
      (at_skip : \forall (p : Assertion), P p Imp.Skip p)
      (at_assignment : \forall (q : Assertion) (x : \Nat0) (a : Arithmetic),
        P (\fun (s : State) .
            q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)))
          (Imp.Assignment x a) q)
      (at_composition
        : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Imp) (d : Imp),
            T p c q -> P p c q -> T q d r -> P q d r -> P p (Imp.Sequence c d) r)
      (at_conditional
        : \forall (p : Assertion) (q : Assertion) (b : Boolean) (c : Imp) (d : Imp),
            T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c q
            -> P (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c q
            -> T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false) d q
            -> P (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false) d q
            -> P p (Imp.Conditional b c d) q)
      (at_iteration
        : \forall (p : Assertion) (b : Boolean) (c : Imp),
            T (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c p
            -> P (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c p
            -> P p (Imp.While b c)
                (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false))
      (at_consequence
        : \forall (p : Assertion) (p' : Assertion) (q : Assertion) (q' : Assertion) (c : Imp),
            (\forall (s : State), p' s -> p s) -> T p c q -> P p c q
            -> (\forall (s : State), q s -> q' s) -> P p' c q') .
      fix go (p : Assertion) (c : Imp) (q : Assertion) (h : T p c q) {struct h} : P p c q :=
        match h in T p' c' q' return P p' c' q' with
        | skip p                    => at_skip p
        | assignment q x a          => at_assignment q x a
        | composition p q r c d k l => at_composition p q r c d k (go p c q k) l (go q d r l)
        | conditional p q b c d k l =>
            at_conditional p q b c d
              k (go (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c q k)
              l (go (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false) d q l)
        | iteration p b c k         =>
            at_iteration p b c
              k (go (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c p k)
        | consequence p p' q q' c f k g =>
            at_consequence p p' q q' c f k (go p c q k) g
        end.

End Derivable. (* Imp.Hoare.Derivable *)

#[export]
Abbreviation Derivable := Derivable.T.

Module Precondition. (* Imp.Hoare.Precondition *)

(* The states from which every run of [c] that stops ends where [q] holds:
 * the weakest liberal precondition, which asks nothing of a run that never
 * stops.
 *)
(* Imp.Hoare.Precondition.Weakest *)
(* [Imp -> Assertion -> Assertion] *)
Definition Weakest := \fun (c : Imp) (q : Assertion) (s : State) .
  \forall (t : State), Execution c s t -> q t.

End Precondition. (* Imp.Hoare.Precondition *)

Module Annotated. (* Imp.Hoare.Annotated *)

(* A program whose loops carry their invariants, from which the precondition
 * and the conditions to prove are computed.
 *)
(* Imp.Hoare.Annotated.T *)
Inductive T : \Universe :=
  | Skip        : T
  | Assignment  : \Nat0 -> Arithmetic -> T
  | Sequence    : T -> T -> T
  | Conditional : Boolean -> T -> T -> T
  | While       : Assertion -> Boolean -> T -> T.

#[export]
Abbreviation Annotated := T.

(* The eliminator that [match ... per] takes, written out. *)
(* Imp.Hoare.Annotated.induction *)
Definition induction
  : \forall (P : Annotated -> \Prop),
      P Imp.Hoare.Annotated.Skip ->
      (\forall (x : \Nat0) (a : Arithmetic), P (Imp.Hoare.Annotated.Assignment x a)) ->
      (\forall (c : Annotated), P c -> \forall (d : Annotated), P d ->
        P (Imp.Hoare.Annotated.Sequence c d)) ->
      (\forall (b : Boolean) (c : Annotated), P c -> \forall (d : Annotated), P d ->
        P (Imp.Hoare.Annotated.Conditional b c d)) ->
      (\forall (i : Assertion) (b : Boolean) (c : Annotated), P c ->
        P (Imp.Hoare.Annotated.While i b c)) ->
      (\forall (c : Annotated), P c)
  := \fun (P : Annotated -> \Prop)
      (at_skip : P Imp.Hoare.Annotated.Skip)
      (at_assignment
        : \forall (x : \Nat0) (a : Arithmetic), P (Imp.Hoare.Annotated.Assignment x a))
      (at_sequence : \forall (c : Annotated), P c -> \forall (d : Annotated), P d ->
        P (Imp.Hoare.Annotated.Sequence c d))
      (at_conditional : \forall (b : Boolean) (c : Annotated),
        P c -> \forall (d : Annotated), P d ->
        P (Imp.Hoare.Annotated.Conditional b c d))
      (at_while : \forall (i : Assertion) (b : Boolean) (c : Annotated), P c ->
        P (Imp.Hoare.Annotated.While i b c)) .
      fix go (e : Annotated) : P e :=
        match e with
        | Imp.Hoare.Annotated.Skip              => at_skip
        | Imp.Hoare.Annotated.Assignment x a    => at_assignment x a
        | Imp.Hoare.Annotated.Sequence c d      => at_sequence c (go c) d (go d)
        | Imp.Hoare.Annotated.Conditional b c d => at_conditional b c (go c) d (go d)
        | Imp.Hoare.Annotated.While i b c       => at_while i b c (go c)
        end.

(* The program without its invariants. *)
(* Imp.Hoare.Annotated.erase *)
(* [Annotated -> Imp] *)
Definition erase := \fun (c : Annotated) .
  (fix go (c : Annotated) (k : Imp -> Imp) : Imp :=
    match c with
    | Imp.Hoare.Annotated.Skip              => k Imp.Skip
    | Imp.Hoare.Annotated.Assignment x a    => k (Imp.Assignment x a)
    | Imp.Hoare.Annotated.Sequence c d      =>
        go c (\fun (c' : Imp) . go d (\fun (d' : Imp) . k (Imp.Sequence c' d')))
    | Imp.Hoare.Annotated.Conditional b c d =>
        go c (\fun (c' : Imp) . go d (\fun (d' : Imp) . k (Imp.Conditional b c' d')))
    | Imp.Hoare.Annotated.While i b c       => go c (\fun (c' : Imp) . k (Imp.While b c'))
    end)
    c (\fun (c' : Imp) . c').

#[global]
Arguments erase : simpl never.

(* The precondition the rules give [c] for [q], read backward; a loop's is its
 * invariant.
 *)
(* Imp.Hoare.Annotated.Precondition *)
(* [Annotated -> Assertion -> Assertion] *)
Fixpoint Precondition (c : Annotated) (q : Assertion) : Assertion :=
  match c with
  | Imp.Hoare.Annotated.Skip              => q
  | Imp.Hoare.Annotated.Assignment x a    =>
      \fun (s : State) .
        q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s))
  | Imp.Hoare.Annotated.Sequence c d      => Precondition c (Precondition d q)
  | Imp.Hoare.Annotated.Conditional b c d =>
      \fun (s : State) .
        (Imp.Boolean.evaluate b s = true -> Precondition c q s)
        \Conjunction (Imp.Boolean.evaluate b s = false -> Precondition d q s)
  | Imp.Hoare.Annotated.While i b c       => i
  end.

(* What is left to prove for [c] to reach [q] from its precondition: for each
 * loop, that a turn keeps the invariant and that the invariant gives what
 * follows the loop.
 *)
(* Imp.Hoare.Annotated.Conditions *)
(* [Annotated -> Assertion -> \Prop] *)
Fixpoint Conditions (c : Annotated) (q : Assertion) : \Prop :=
  match c with
  | Imp.Hoare.Annotated.Skip              => \Verum
  | Imp.Hoare.Annotated.Assignment x a    => \Verum
  | Imp.Hoare.Annotated.Sequence c d =>
    Conditions c (Precondition d q) \Conjunction Conditions d q
  | Imp.Hoare.Annotated.Conditional b c d => Conditions c q \Conjunction Conditions d q
  | Imp.Hoare.Annotated.While i b c       =>
      (\forall (s : State), i s \Conjunction Imp.Boolean.evaluate b s = true -> Precondition c i s)
      \Conjunction Conditions c i
      \Conjunction (\forall (s : State), i s \Conjunction Imp.Boolean.evaluate b s = false -> q s)
  end.

Module Law. (* Imp.Hoare.Annotated.Law *)

Module erasure. (* Imp.Hoare.Annotated.Law.erasure *)

(* The loop of [erase] hands the program [erase] gives to its continuation. *)
#[local]
Lemma loop
  : \forall (c : Annotated) (k : Imp -> Imp),
      (fix go (c : Annotated) (k : Imp -> Imp) : Imp :=
        match c with
        | Imp.Hoare.Annotated.Skip              => k Imp.Skip
        | Imp.Hoare.Annotated.Assignment x a    => k (Imp.Assignment x a)
        | Imp.Hoare.Annotated.Sequence c d      =>
            go c (\fun (c' : Imp) . go d (\fun (d' : Imp) . k (Imp.Sequence c' d')))
        | Imp.Hoare.Annotated.Conditional b c d =>
            go c (\fun (c' : Imp) . go d (\fun (d' : Imp) . k (Imp.Conditional b c' d')))
        | Imp.Hoare.Annotated.While i b c       => go c (\fun (c' : Imp) . k (Imp.While b c'))
        end)
        c k
      = k (erase c).
Proof.
  intro c.
  match &c with
  | Skip
  | Assignment x a
  | Sequence (c1 by IH1) (c2 by IH2)
  | Conditional b (c1 by IH1) (c2 by IH2)
  | While i b (c1 by IH)
  end per Imp.Hoare.Annotated.induction;
    intro k.
  - quod idem est.
  - quod idem est.
  - ipso (trans (trans (&IH1 _), (&IH2 _)), (symm (congru &k, (trans (&IH1 _), (&IH2 _))))).
  - ipso (trans (trans (&IH1 _), (&IH2 _)), (symm (congru &k, (trans (&IH1 _), (&IH2 _))))).
  - ipso (trans (&IH _), (symm (congru &k, (&IH _)))).
Qed.

Module case. (* Imp.Hoare.Annotated.Law.erasure.case *)

Module base. (* Imp.Hoare.Annotated.Law.erasure.case.base *)

(* Imp.Hoare.Annotated.Law.erasure.case.base.skip *)
Theorem skip : erase Imp.Hoare.Annotated.Skip = Imp.Skip.
Proof.
  quod idem est.
Qed.

(* Imp.Hoare.Annotated.Law.erasure.case.base.assignment *)
Theorem assignment
  : \forall (x : \Nat0) (a : Arithmetic),
      erase (Imp.Hoare.Annotated.Assignment x a) = Imp.Assignment x a.
Proof.
  intros x a.
  quod idem est.
Qed.

End base. (* Imp.Hoare.Annotated.Law.erasure.case.base *)

Module recurrence. (* Imp.Hoare.Annotated.Law.erasure.case.recurrence *)

(* Imp.Hoare.Annotated.Law.erasure.case.recurrence.sequence *)
Theorem sequence
  : \forall (c : Annotated) (d : Annotated),
      erase (Imp.Hoare.Annotated.Sequence c d) = Imp.Sequence (erase c) (erase d).
Proof.
  intros c d.
  ipso (trans (erasure.loop &c _), (erasure.loop &d _)).
Qed.

(* Imp.Hoare.Annotated.Law.erasure.case.recurrence.conditional *)
Theorem conditional
  : \forall (b : Boolean) (c : Annotated) (d : Annotated),
      erase (Imp.Hoare.Annotated.Conditional b c d) = Imp.Conditional b (erase c) (erase d).
Proof.
  intros b c d.
  ipso (trans (erasure.loop &c _), (erasure.loop &d _)).
Qed.

(* Imp.Hoare.Annotated.Law.erasure.case.recurrence.while *)
Theorem while
  : \forall (i : Assertion) (b : Boolean) (c : Annotated),
      erase (Imp.Hoare.Annotated.While i b c) = Imp.While b (erase c).
Proof.
  intros i b c.
  ipso (erasure.loop &c _).
Qed.

End recurrence. (* Imp.Hoare.Annotated.Law.erasure.case.recurrence *)

End case. (* Imp.Hoare.Annotated.Law.erasure.case *)

End erasure. (* Imp.Hoare.Annotated.Law.erasure *)

Module conditions. (* Imp.Hoare.Annotated.Law.conditions *)

(* When the conditions hold, the rules give the computed precondition. *)
(* Imp.Hoare.Annotated.Law.conditions.soundness *)
Theorem soundness
  : \forall (c : Annotated) (q : Assertion),
      Conditions c q -> Derivable (Precondition c q) (erase c) q.
Proof.
  intros c.
  match &c with
  | Skip
  | Assignment x a
  | Sequence (c1 by IH1) (c2 by IH2)
  | Conditional b (c1 by IH1) (c2 by IH2)
  | While i b (c1 by IH)
  end per Imp.Hoare.Annotated.induction.
  - intros q h.
    ipso (Derivable.skip &q).
  - intros q h.
    ipso (Derivable.assignment &q &x &a).
  - intros q h.
    match &h with | h1 h2 end.
    leibniz (erasure.case.recurrence.sequence &c1 &c2) in |- *.
    ipso (Derivable.composition _ _ _ _ _ (&IH1 (Precondition &c2 &q) &h1) (&IH2 &q &h2)).
  - intros q h.
    match &h with | h1 h2 end.
    let proof consequent
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State)
            (g : Precondition (Imp.Hoare.Annotated.Conditional &b &c1 &c2) &q s
                \Conjunction Imp.Boolean.evaluate &b s = true) .
          match g with
          | Conjunction.introduction k e =>
              match k with Conjunction.introduction l _ => l e end
          end)
        (&IH1 &q &h1)
        (\fun (s : State) (g : &q s) . g).
    let proof alternative
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State)
            (g : Precondition (Imp.Hoare.Annotated.Conditional &b &c1 &c2) &q s
                \Conjunction Imp.Boolean.evaluate &b s = false) .
          match g with
          | Conjunction.introduction k e =>
              match k with Conjunction.introduction _ l => l e end
          end)
        (&IH2 &q &h2)
        (\fun (s : State) (g : &q s) . g).
    leibniz (erasure.case.recurrence.conditional &b &c1 &c2) in |- *.
    ipso (Derivable.conditional _ _ _ _ _ &consequent &alternative).
  - intros q h.
    match &h with | h1 h' end.
    match &h' with | h2 h3 end.
    let proof body
      := Derivable.consequence _ _ _ _ _ &h1 (&IH &i &h2) (\fun (s : State) (g : &i s) . g).
    let proof facto
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State) (g : &i s) . g) (Derivable.iteration _ _ _ &body) &h3.
    leibniz (erasure.case.recurrence.while &i &b &c1) in |- *.
    ipso facto.
Qed.

End conditions. (* Imp.Hoare.Annotated.Law.conditions *)

End Law. (* Imp.Hoare.Annotated.Law *)

End Annotated. (* Imp.Hoare.Annotated *)

#[export]
Abbreviation Annotated := Annotated.T.

Module Law. (* Imp.Hoare.Law *)

(* Every triple the rules give holds. *)
(* Imp.Hoare.Law.soundness *)
Theorem soundness
  : \forall (p : Assertion) (c : Imp) (q : Assertion), Derivable p c q -> {{ p }} c {{ q }}.
Proof.
  intros p c q h.
  (* A loop run from a state where [p] holds stops where [p] holds and the
   * test fails, if its body keeps [p].
   *)
  lemma loop
    : \forall (p : Assertion) (x : Imp) (s : State) (t : State),
        Execution x s t
        -> match x with
           | Imp.While b d =>
              (\forall (u : State) (v : State),
                p u \Conjunction Imp.Boolean.evaluate b u = true -> Execution d u v -> p v)
              -> p s -> p t \Conjunction Imp.Boolean.evaluate b t = false
           | _ => \Verum
           end.
  {
    intros r x s t k.
    let proof facto
      := Execution.induction
        (\fun (y : Imp) (u : State) (v : State) .
          match y with
          | Imp.While b d =>
              (\forall (u' : State) (v' : State),
                &r u' \Conjunction Imp.Boolean.evaluate b u' = true -> Execution d u' v' -> &r v')
              -> &r u -> &r v \Conjunction Imp.Boolean.evaluate b v = false
          | _ => \Verum
          end)
        (\fun (u : State) . \verum)
        (\fun (y : \Nat0) (a : Arithmetic) (u : State) . \verum)
        (\fun (c : Imp) (d : Imp) (u : State) (v : State) (w : State) _ _ _ _ . \verum)
        (\fun (b : Boolean) (c : Imp) (d : Imp) (u : State) (v : State) _ _ _ . \verum)
        (\fun (b : Boolean) (c : Imp) (d : Imp) (u : State) (v : State) _ _ _ . \verum)
        (\fun (b : Boolean) (d : Imp) (u : State) (e : Imp.Boolean.evaluate b u = false)
            _ (g : &r u) .
          g \conj e)
        (\fun (b : Boolean) (d : Imp) (u : State) (v : State) (w : State)
            (e : Imp.Boolean.evaluate b u = true) (j : Execution d u v) _ _
            (IH : (\forall (u' : State) (v' : State),
                    &r u' \Conjunction Imp.Boolean.evaluate b u' = true
                      -> Execution d u' v'
                      -> &r v')
                  -> &r v -> &r w \Conjunction Imp.Boolean.evaluate b w = false)
            (body : \forall (u' : State) (v' : State),
                      &r u' \Conjunction Imp.Boolean.evaluate b u' = true
                        -> Execution d u' v'
                        -> &r v')
            (g : &r u) .
          IH body (body u v (g \conj e) j))
        &x &s &t &k.
    ipso facto.
  }
  lemma at_skip : \forall (p : Assertion), {{ p }} Imp.Skip {{ p }}.
  {
    intros r s t g k.
    let proof e
      : &t = &s
      := Imp.Law.execution_inversion Imp.Skip &s &t &k.
    leibniz &e in |- *.
    ipso &g.
  }
  lemma at_assignment
    : \forall (q : Assertion) (x : \Nat0) (a : Arithmetic),
        {{ \fun (s : State) .
            q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)) }}
          (Imp.Assignment x a)
        {{ q }}.
  {
    intros r x a s t g k.
    let proof e
      : &t = Assignment.McCarthy.store &s (&x \assignment Imp.Arithmetic.evaluate &a &s)
      := Imp.Law.execution_inversion (Imp.Assignment &x &a) &s &t &k.
    leibniz &e in |- *.
    ipso &g.
  }
  lemma at_composition
    : \forall (p : Assertion) (q : Assertion) (r : Assertion) (c : Imp) (d : Imp),
        Derivable p c q -> {{ p }} c {{ q }} -> Derivable q d r -> {{ q }} d {{ r }}
        -> {{ p }} (Imp.Sequence c d) {{ r }}.
  {
    intros p' q' r c' d k IHc l IHd s t g j.
    let proof i := Imp.Law.execution_inversion (Imp.Sequence &c' &d) &s &t &j.
    match &i with | w m end.
    match &m with | m1 m2 end.
    ipso (&IHd &w &t (&IHc &s &w &g &m1) &m2).
  }
  lemma at_conditional
    : \forall (p : Assertion) (q : Assertion) (b : Boolean) (c : Imp) (d : Imp),
        Derivable (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c q
        -> {{ \fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true }} c {{ q }}
        -> Derivable (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false) d q
        -> {{ \fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false }} d {{ q }}
        -> {{ p }} (Imp.Conditional b c d) {{ q }}.
  {
    intros p' q' b c' d k IHc l IHd s t g j.
    let proof i := Imp.Law.execution_inversion (Imp.Conditional &b &c' &d) &s &t &j.
    match &i with | i1 | i2 end.
    - match &i1 with | e m end.
      ipso (&IHc &s &t (&g \conj &e) &m).
    - match &i2 with | e m end.
      ipso (&IHd &s &t (&g \conj &e) &m).
  }
  lemma at_iteration
    : \forall (p : Assertion) (b : Boolean) (c : Imp),
        Derivable (\fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true) c p
        -> {{ \fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = true }} c {{ p }}
        -> {{ p }} (Imp.While b c)
          {{ \fun (s : State) . p s \Conjunction Imp.Boolean.evaluate b s = false }}.
  {
    intros p' b c' k IH s t g j.
    ipso (&loop &p' (Imp.While &b &c') &s &t &j &IH &g).
  }
  lemma at_consequence
    : \forall (p : Assertion) (p' : Assertion) (q : Assertion) (q' : Assertion) (c : Imp),
        (\forall (s : State), p' s -> p s) -> Derivable p c q -> {{ p }} c {{ q }}
        -> (\forall (s : State), q s -> q' s) -> {{ p' }} c {{ q' }}.
  {
    intros p' p'' q' q'' c' f k IH l s t g j.
    ipso (&l &t (&IH &s &t (&f &s &g) &j)).
  }
  let proof facto
    := Derivable.induction
      (\fun (p' : Assertion) (c' : Imp) (q' : Assertion) . ({{ p' }} c' {{ q' }}))
      &at_skip &at_assignment &at_composition &at_conditional &at_iteration &at_consequence
      &p &c &q &h.
  ipso facto.
Qed.

Module precondition. (* Imp.Hoare.Law.precondition *)

Module weakest. (* Imp.Hoare.Law.precondition.weakest *)

(* A precondition makes a triple valid exactly when it implies the weakest one. *)
(* Imp.Hoare.Law.precondition.weakest.characterization *)
Theorem characterization
  : \forall (p : Assertion) (c : Imp) (q : Assertion),
      {{ p }} c {{ q }} \Biconditional (\forall (s : State), p s -> Precondition.Weakest c q s).
Proof.
  intros p c q.
  divide et impera.
  - intros h s g t k.
    ipso (&h &s &t &g &k).
  - intros h s t g k.
    ipso (&h &s &g &t &k).
Qed.

(* The rules give every program and postcondition the weakest precondition. *)
(* Imp.Hoare.Law.precondition.weakest.derivability *)
Theorem derivability
  : \forall (c : Imp) (q : Assertion), Derivable (Precondition.Weakest c q) c q.
Proof.
  intros c.
  match &c with
  | Skip
  | Assignment x a
  | Sequence (c1 by IH1) (c2 by IH2)
  | Conditional b (c1 by IH1) (c2 by IH2)
  | While b (c1 by IH)
  end per Imp.induction.
  - intros q.
    let proof facto
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State) (h : Precondition.Weakest Imp.Skip &q s) . h s (Execution.skip s))
        (Derivable.skip &q)
        (\fun (s : State) (h : &q s) . h).
    ipso facto.
  - intros q.
    let proof facto
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State) (h : Precondition.Weakest (Imp.Assignment &x &a) &q s) .
          h _ (Execution.assignment &x &a s))
        (Derivable.assignment &q &x &a)
        (\fun (s : State) (h : &q s) . h).
    ipso facto.
  - intros q.
    let proof facto
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State) (h : Precondition.Weakest (Imp.Sequence &c1 &c2) &q s)
            (t : State) (k : Execution &c1 s t) (u : State) (l : Execution &c2 t u) .
          h u (Execution.sequence &c1 &c2 s t u k l))
        (Derivable.composition _ _ _ _ _
          (&IH1 (Precondition.Weakest &c2 &q)) (&IH2 &q))
        (\fun (s : State) (h : &q s) . h).
    ipso facto.
  - intros q.
    let proof consequent
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State)
            (h : Precondition.Weakest (Imp.Conditional &b &c1 &c2) &q s
                \Conjunction Imp.Boolean.evaluate &b s = true) .
          match h with
          | Conjunction.introduction g e =>
              \fun (t : State) (k : Execution &c1 s t) .
                g t (Execution.consequent &b &c1 &c2 s t e k)
          end)
        (&IH1 &q)
        (\fun (s : State) (h : &q s) . h).
    let proof alternative
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State)
            (h : Precondition.Weakest (Imp.Conditional &b &c1 &c2) &q s
                \Conjunction Imp.Boolean.evaluate &b s = false) .
          match h with
          | Conjunction.introduction g e =>
              \fun (t : State) (k : Execution &c2 s t) .
                g t (Execution.alternative &b &c1 &c2 s t e k)
          end)
        (&IH2 &q)
        (\fun (s : State) (h : &q s) . h).
    ipso (Derivable.conditional _ _ _ _ _ &consequent &alternative).
  - intros q.
    let invariant := Precondition.Weakest (Imp.While &b &c1) &q.
    let proof body
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State) (h : &invariant s \Conjunction Imp.Boolean.evaluate &b s = true) .
          match h with
          | Conjunction.introduction g e =>
              \fun (t : State) (k : Execution &c1 s t) (u : State)
                  (l : Execution (Imp.While &b &c1) t u) .
                g u (Execution.iteration &b &c1 s t u e k l)
          end)
        (&IH &invariant)
        (\fun (s : State) (h : &invariant s) . h).
    let proof facto
      := Derivable.consequence _ _ _ _ _
        (\fun (s : State) (h : &invariant s) . h)
        (Derivable.iteration _ _ _ &body)
        (\fun (s : State) (h : &invariant s \Conjunction Imp.Boolean.evaluate &b s = false) .
          match h with
          | Conjunction.introduction g e => g s (Execution.exit &b &c1 s e)
          end).
    ipso facto.
Qed.

End weakest. (* Imp.Hoare.Law.precondition.weakest *)

End precondition. (* Imp.Hoare.Law.precondition *)

(* Every triple that holds is given by the rules. *)
(* Imp.Hoare.Law.completeness *)
Theorem completeness
  : \forall (p : Assertion) (c : Imp) (q : Assertion), {{ p }} c {{ q }} -> Derivable p c q.
Proof.
  intros p c q h.
  let proof w := modus aequans (precondition.weakest.characterization &p &c &q), &h.
  let proof facto
    := Derivable.consequence _ _ _ _ _
      &w (precondition.weakest.derivability &c &q) (\fun (s : State) (g : &q s) . g).
  ipso facto.
Qed.

End Law. (* Imp.Hoare.Law *)

End Hoare. (* Imp.Hoare *)

(* The notations stand after every definition that uses their words: [skip],
 * [while] and [do] become keywords. A location is a global name, [#X] where
 * it is read and where it is written: [\imp<{ #X := #X + 1 }>] is
 * [X \Assignment (Addition (Location X) (Number 1))].
 *)

#[global]
Notation "\imp<{ c }>" := c (c custom imp at level 99)
  : principia_type_scope.

#[global]
Notation "( e )" := e
  (in custom imp_expression at level 0, e custom imp_expression at level 99).

#[global]
Notation "n" := (Imp.Arithmetic.Number n%z) (in custom imp_expression at level 0, n bigint).

#[global]
Notation "# x" := (Imp.Arithmetic.Location x)
  (in custom imp_expression at level 1, x global, format "# x").

#[global]
Notation "a + b" := (Imp.Arithmetic.Addition a b)
  (in custom imp_expression at level 50, left associativity).

#[global]
Notation "a - b" := (Imp.Arithmetic.Subtraction a b)
  (in custom imp_expression at level 50, left associativity).

#[global]
Notation "a * b" := (Imp.Arithmetic.Multiplication a b)
  (in custom imp_expression at level 40, left associativity).

#[global]
Notation "'true'" := (Imp.Boolean.Constant true) (in custom imp_expression at level 0).

#[global]
Notation "'false'" := (Imp.Boolean.Constant false) (in custom imp_expression at level 0).

#[global]
Notation "a = b" := (Imp.Boolean.Equal a b)
  (in custom imp_expression at level 70, no associativity).

#[global]
Notation "a <= b" := (Imp.Boolean.LessOrEqual a b)
  (in custom imp_expression at level 70, no associativity).

#[global]
Notation "~ g" := (Imp.Boolean.Negation g)
  (in custom imp_expression at level 75, right associativity).

#[global]
Notation "g && h" := (Imp.Boolean.Conjunction g h)
  (in custom imp_expression at level 80, left associativity).

#[global]
Notation "g || h" := (Imp.Boolean.Disjunction g h)
  (in custom imp_expression at level 85, left associativity).

#[global]
Notation "'skip'" := Imp.Skip (in custom imp at level 0).

#[global]
Notation "# x := a" := (Imp.Assignment x a)
  (in custom imp at level 10, x global, a custom imp_expression at level 99,
  no associativity, format "# x  :=  a").

#[global]
Notation "c ; d" := (Imp.Sequence c d) (in custom imp at level 90, right associativity).

#[global]
Notation "'if' g 'then' c 'else' d 'end'" := (Imp.Conditional g c d)
  (in custom imp at level 0, g custom imp_expression at level 99, c custom imp at level 99,
  d custom imp at level 99).

#[global]
Notation "'while' g 'do' c 'end'" := (Imp.While g c)
  (in custom imp at level 0, g custom imp_expression at level 99, c custom imp at level 99).

End Imp. (* Imp *)

Export (notations) Imp.
Export (notations) Imp.Hoare.

#[export]
Abbreviation Imp := Imp.T.
