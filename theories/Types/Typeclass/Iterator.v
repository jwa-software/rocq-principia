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

(* A state of [S] yields elements of [A] one at a time: [curr s] is the element the state stands
 * at, or [None] when nothing is left, and [next s] is the state after it.
 *)
(* Iterator.T *)
Class T (S : \Universe) (A : \Universe) : \Universe :=
  { curr
    : S -> Option A
  ; next
    : S -> S
    (* [next] cannot step forever from states that stand at an element, so [fold] terminates by
     * [WF.recursion].
     *)
  ; wf
    : WF (\fun (s' : S) (s : S) . \forsome (a : A), curr s = Some a \Conjunction next s = s') }.

#[global]
Hint Mode T ! - : typeclass_instances.

#[export]
Abbreviation Iterator := T.

Module fold. (* Iterator.fold *)

(* One step of [fold] at [s], given the accumulator [b]: [b] where [curr s] is [None], and the walk
 * from [next s] given [f b a] where [curr s] is [Some a], so that the walk goes on by a tail call.
 *)
(* Iterator.fold.step *)
(* [\forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe},
 *    (B -> A -> B) ->
 *    Induction.Step
 *      (fun (s' : S) (s : S) . \forsome (a : A), curr s = Some a \Conjunction next s = s')
 *      (fun (_ : S) . B -> B)]
 *)
Definition step
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe},
      (B -> A -> B) ->
      Induction.Step
        (\fun (s' : S) (s : S) . \forsome (a : A), curr s = Some a \Conjunction next s = s')
        (\fun (_ : S) . B -> B)
  := \fun {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe} (f : B -> A -> B)
      (s : S)
      (recurse
        : \forall (s' : S), (\forsome (a : A), curr s = Some a \Conjunction next s = s') -> B -> B) .
      match curr s as o return curr s = o -> B -> B with
      | None   => \fun (_ : curr s = None) . (\identity)
      | Some a =>
          \fun (e : curr s = Some a) (b : B) .
            recurse (next s) (Exists.introduction a (e \conj (Identity.reflexivity (next s))))
              (f b a)
      end (Identity.reflexivity (curr s)).

Module avec. (* Iterator.fold.avec *)

(* At most [bound] steps, by recursion on the bits of [bound]: [Unity] makes one step, [b :: 0]
 * runs [b] twice, and [b :: 1] makes one step and then runs [b] twice. The answer is
 * [z' \product None] once [curr] answers [None], and [z' \product (Some s')] when the steps run
 * out at [s'].
 *)
(* Iterator.fold.avec.fuel *)
(* [\forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe},
 *    \Nat.Fast -> (B -> A -> B) -> B -> S -> B \Product Option S]
 *)
Fixpoint fuel {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}
  (bound : \Nat.Fast) (f : B -> A -> B) (z : B) (s : S) {struct bound} : B \Product Option S :=
  match bound with
  | Nat.Fast.Unity =>
      match curr s with
      | None   => (z \product None)
      | Some a => ((f z a) \product (Some (next s)))
      end
  | Nat.Fast.AppendZero bound' =>
      match fuel bound' f z s with
      | (z' \product None)      => (z' \product None)
      | (z' \product (Some s')) => fuel bound' f z' s'
      end
  | Nat.Fast.AppendOne bound' =>
      match curr s with
      | None   => (z \product None)
      | Some a =>
          match fuel bound' f (f z a) (next s) with
          | (z' \product None)      => (z' \product None)
          | (z' \product (Some s')) => fuel bound' f z' s'
          end
      end
  end.

End avec. (* Iterator.fold.avec *)

End fold. (* Iterator.fold *)

(* From the left, the accumulator first: the elements [a1], [a2] give [f (f z a1) a2]. *)
(* Iterator.fold *)
(* [\forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}, (B -> A -> B) -> B
 *   -> S -> B]
 *)
Definition fold :=
  \fun {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe} (f : B -> A -> B) .
    (\swap (WF.recursion (W := wf) (fold.step f)) : B -> S -> B).

Module Law. (* Iterator.Law *)

(* Iterator.Law.computation *)
Theorem computation
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}
      (f : B -> A -> B) (z : B) (s : S),
      fold f z s
    = match curr s with
      | None   => z
      | Some a => fold f (f z a) (next s)
      end.
Proof.
  intros S A I B f z s.
  lemma extensional : Induction.Step.Proposition.Extensional (fold.step (S := S) f).
  {
    unfold Induction.Step.Proposition.Extensional in |- *.
    intros x g h k.
    unfold fold.step in |- *.
    lemma general
      : \forall (o : Option A) (e : curr x = o),
          match o as o' return curr x = o' -> B -> B with
          | None   => \fun (_ : curr x = None) . (\identity)
          | Some a =>
              \fun (e' : curr x = Some a) (b : B) .
                g (next x) (Exists.introduction a (e' \conj (Identity.reflexivity (next x))))
                  (f b a)
          end e
        = match o as o' return curr x = o' -> B -> B with
          | None   => \fun (_ : curr x = None) . (\identity)
          | Some a =>
              \fun (e' : curr x = Some a) (b : B) .
                h (next x) (Exists.introduction a (e' \conj (Identity.reflexivity (next x))))
                  (f b a)
          end e.
    {
      intros o.
      match o with | | a end.
      - intros e.
        quod idem est.
      - intros e.
        ipso
          (congru (\fun (u : B -> B) (b : B) . u (f b a)),
            (k (next x) (Exists.introduction a (e \conj (Identity.reflexivity (next x)))))).
    }
    ipso (general (curr x) (Identity.reflexivity (curr x))).
  }
  unfold fold, (\swap _) in |- *.
  congru (\fun (u : B -> B) . u z),
    (WF.Law.recursion.computation (W := wf) extensional s) |- u.
  simpl u.
  leibniz u in |- *.
  rm u.
  unfold fold.step at 1 in |- *.
  match (curr s) with | | a end.
  - quod idem est.
  - quod idem est.
Qed.

Module folding. (* Iterator.Law.folding *)

Module case. (* Iterator.Law.folding.case *)

(* Iterator.Law.folding.case.base *)
Theorem base
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe} (f : B -> A -> B)
    (z : B) (s : S),
      curr s = None -> fold f z s = z.
Proof.
  intros S A I B f z s e.
  leibniz
    -> (computation f z s),
    -> e
    in |- *.
  quod idem est.
Qed.

(* Iterator.Law.folding.case.recurrence *)
Theorem recurrence
  : \forall {S : \Universe} {A : \Universe} {I : Iterator S A} {B : \Universe}
      (f : B -> A -> B) (z : B) (s : S) (a : A),
      curr s = Some a -> fold f z s = fold f (f z a) (next s).
Proof.
  intros S A I B f z s a e.
  leibniz
    -> (computation f z s),
    -> e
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
    = match fold.avec.fuel fuel f z s with
      | (z' \product None)      => z'
      | (z' \product (Some s')) => fold f z' s'
      end.
Proof.
  intros S A I B fuel f.
  match fuel with | Unity | AppendZero (b by IH) | AppendOne (b by IH) end by Nat.Fast.induction.
  - intros z s.
    simpl.
    match (curr s) with | | a end |- e.
    + ipso (folding.case.base f z s e).
    + ipso (folding.case.recurrence f z s a e).
  - intros z s.
    simpl.
    let proof h := IH z s.
    match (fold.avec.fuel b f z s) with | z' o end.
    match o with | | s' end.
    + ipso h.
    + leibniz h in |- *.
      ipso (IH z' s').
  - intros z s.
    simpl.
    match (curr s) with | | a end |- n.
    + ipso (folding.case.base f z s n).
    + leibniz (folding.case.recurrence f z s a n) in |- *.
      let proof h := IH (f z a) (next s).
      match (fold.avec.fuel b f (f z a) (next s)) with | z' o end.
      match o with | | s' end.
      * ipso h.
      * leibniz h in |- *.
        ipso (IH z' s').
Qed.

End fuel. (* Iterator.Law.folding.fuel *)

End folding. (* Iterator.Law.folding *)

End Law. (* Iterator.Law *)

End Iterator. (* Iterator *)

#[export]
Abbreviation Iterator := Iterator.T.
