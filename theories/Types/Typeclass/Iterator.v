(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Relation.Induction.
From Principia Require Export Relation.WF.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.

Module Iterator. (* Iterator *)

(* A state of [S] yields elements of [A] one at a time: [next s] is the next element and the state
 * after it, or [None] when nothing is left.
 *)
(* Iterator.T *)
Class T (S : \Universe) (A : \Universe) : \Universe :=
  { next
    : S -> Option (A \Product S)
    (* [next] cannot step forever, so [fold] terminates by [WF.recursion]. *)
  ; wf
    : WF (\fun (s' : S) (s : S) . \forsome (a : A), next s = Some (a \product s')) }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Iterator := T.

Module fold. (* Iterator.fold *)

(* One step of a recursion along [next]: [base] where [next s] is [None], and [combine a r] where
 * [next s] is [Some (a \product s')] and [r] is the answer at [s'].
 *)
(* Iterator.fold.step *)
(* [\forall {S : \Universe} {A : \Universe} {I : Iterator S A} {P : \Universe},
 *    P -> (A -> P -> P) ->
 *    Induction.Step (fun (s' : S) (s : S) . \forsome (a : A), next s = Some (a, s'))
 *      (fun (_ : S) . P)]
 *)
Definition step
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {P : \Universe},
      P -> (A -> P -> P) ->
      Induction.Step (\fun (s' : S) (s : S) . \forsome (a : A), next s = Some (a \product s'))
        (\fun (_ : S) . P)
  := \fun {S : \Universe} {A : \Universe} {I : Iterator S A} {P : \Universe} (base : P)
    (combine : A -> P -> P)
      (s : S) (recurse : \forall (s' : S), (\forsome (a : A), next s = Some (a \product s')) -> P) .
      match next s as o return next s = o -> P with
      | None                 => \fun (_ : next s = None) . base
      | Some (a \product s') =>
          \fun (e : next s = Some (a \product s')) . combine a
            (recurse s' (Exists.introduction a e))
      end (Identity.reflexivity (next s)).

Module with'. (* Iterator.fold.with' *)

(* At most [bound] calls of [next], by recursion on the bits of [bound]: [Unity] makes one call,
 * [b :: 0] runs [b] twice, and [b :: 1] makes one call and then runs [b] twice. The answer is
 * [z' \product None] once [next] answers [None], and [z' \product (Some s')] when the calls
 * run out at [s'].
 *)
(* Iterator.fold.with'.fuel *)
(* [\forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe},
 *    \Nat.Fast -> (B -> A -> B) -> B -> S -> B \Product Option S]
 *)
Fixpoint fuel {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}
  (bound : \Nat.Fast) (f : B -> A -> B) (z : B) (s : S) {struct bound} : B \Product Option S :=
  match bound with
  | Nat.Fast.Unity =>
      match next s with
      | None         => (z \product None)
      | Some (a \product s') => ((f z a) \product (Some s'))
      end
  | Nat.Fast.AppendZero bound' =>
      match fuel bound' f z s with
      | (z' \product None)    => (z' \product None)
      | (z' \product (Some s')) => fuel bound' f z' s'
      end
  | Nat.Fast.AppendOne bound' =>
      match next s with
      | None         => (z \product None)
      | Some (a \product s') =>
          match fuel bound' f (f z a) s' with
          | (z' \product None)     => (z' \product None)
          | (z' \product (Some s'')) => fuel bound' f z' s''
          end
      end
  end.

End with'. (* Iterator.fold.with' *)

End fold. (* Iterator.fold *)

(* From the left, the accumulator first: the elements [a1], [a2] give [f (f z a1) a2]. *)
(* Iterator.fold *)
(* [\forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}, (B -> A -> B) -> B
 *   -> S -> B]
 *)
Definition fold :=
  \fun {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe} (f : B -> A -> B) (z : B)
    (s : S) .
    WF.recursion (W := wf)
      (fold.step (\fun (b : B) . b) (\fun (a : A) (k : B -> B) (b : B) . k (f b a))) s z.

Module Law. (* Iterator.Law *)

(* Iterator.Law.computation *)
Theorem computation
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {P : \Universe}
      (base : P) (combine : A -> P -> P) (s : S),
      WF.recursion (W := wf) (fold.step base combine) s
    = match next s with
      | None                 => base
      | Some (a \product s') => combine a (WF.recursion (W := wf) (fold.step base combine) s')
      end.
Proof.
  intros S A I P base combine s.
  lemma extensional : Induction.Step.Extensional (fold.step (S := &S) &base &combine).
  {
    unfold Induction.Step.Extensional in |- *.
    intros x f g h.
    unfold fold.step in |- *.
    lemma general
      : \forall (o : Option (&A \Product &S)) (e : next &x = o),
          match o as o' return next &x = o' -> &P with
          | None                 => \fun (_ : next &x = None) . &base
          | Some (a \product s') =>
              \fun (e' : next &x = Some (a \product s')) . &combine a
                (&f s' (Exists.introduction a e'))
          end e
        = match o as o' return next &x = o' -> &P with
          | None                 => \fun (_ : next &x = None) . &base
          | Some (a \product s') =>
              \fun (e' : next &x = Some (a \product s')) . &combine a
                (&g s' (Exists.introduction a e'))
          end e.
    {
      intros o.
      match &o with | | p end.
      - intros e.
        quod idem est.
      - match &p with | a s' end.
        intros e.
        leibniz (&h &s' (Exists.introduction &a &e)) in |- *.
        quod idem est.
    }
    ipso (&general (next &x) (Identity.reflexivity (next &x))).
  }
  leibniz (WF.Law.recursion.computation (W := wf) &extensional &s) in |- *.
  unfold fold.step at 1 in |- *.
  match (next &s) with | | p end.
  - quod idem est.
  - match &p with | a s' end.
    quod idem est.
Qed.

Module folding. (* Iterator.Law.folding *)

Module case. (* Iterator.Law.folding.case *)

(* Iterator.Law.folding.case.base *)
Theorem base
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe} (f : B -> A -> B)
    (z : B) (s : S),
      next s = None -> fold f z s = z.
Proof.
  intros S A I B f z s e.
  unfold fold in |- *.
  congru (\fun (k : &B -> &B) . k &z),
    (computation (\fun (b : &B) . b) (\fun (a : &A) (k : &B -> &B) (b : &B) . k (&f b a)) &s) |- u.
  simpl &u.
  leibniz
    -> &u,
    -> &e
    in |- *.
  quod idem est.
Qed.

(* Iterator.Law.folding.case.recurrence *)
Theorem recurrence
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}
      (f : B -> A -> B) (z : B) (s : S) (a : A) (s' : S),
      next s = Some (a \product s') -> fold f z s = fold f (f z a) s'.
Proof.
  intros S A I B f z s a s' e.
  unfold fold in |- *.
  congru (\fun (k : &B -> &B) . k &z),
    (computation (\fun (b : &B) . b) (\fun (a : &A) (k : &B -> &B) (b : &B) . k (&f b a)) &s) |- u.
  simpl &u.
  leibniz
    -> &u,
    -> &e
    in |- *.
  quod idem est.
Qed.

End case. (* Iterator.Law.folding.case *)

Module fuel. (* Iterator.Law.folding.fuel *)

(* Iterator.Law.folding.fuel.resumption *)
Theorem resumption
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}
      (fuel : \Nat.Fast) (f : B -> A -> B) (z : B) (s : S),
      fold f z s
    = match fold.with'.fuel fuel f z s with
      | (z' \product None)      => z'
      | (z' \product (Some s')) => fold f z' s'
      end.
Proof.
  intros S A I B fuel f.
  match &fuel with | Unity | AppendZero (b by IH) | AppendOne (b by IH) end per Nat.Fast.induction.
  - intros z s.
    simpl.
    match (next &s) with | | p end |- e.
    + ipso (folding.case.base &f &z &s &e).
    + match &p with | a s' end.
      ipso (folding.case.recurrence &f &z &s &a &s' &e).
  - intros z s.
    simpl.
    let proof h := &IH &z &s.
    match (fold.with'.fuel &b &f &z &s) with | z' o end.
    match &o with | | s' end.
    + ipso &h.
    + leibniz &h in |- *.
      ipso (&IH &z' &s').
  - intros z s.
    simpl.
    match (next &s) with | | p end |- n.
    + ipso (folding.case.base &f &z &s &n).
    + match &p with | a s1 end.
      leibniz (folding.case.recurrence &f &z &s &a &s1 &n) in |- *.
      let proof h := &IH (&f &z &a) &s1.
      match (fold.with'.fuel &b &f (&f &z &a) &s1) with | z' o end.
      match &o with | | s' end.
      * ipso &h.
      * leibniz &h in |- *.
        ipso (&IH &z' &s').
Qed.

End fuel. (* Iterator.Law.folding.fuel *)

End folding. (* Iterator.Law.folding *)

End Law. (* Iterator.Law *)

End Iterator. (* Iterator *)

#[export]
Abbreviation Iterator := Iterator.T.
