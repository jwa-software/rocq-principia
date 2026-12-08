(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Types.Typeclass.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here.
 *)
From Principia Require Import Types.Typeclass.All.

Example types_typeclass_all_delivers_container_classes
  : forall (F : Type -> Type) (C : Type) (A : Type),
      Functor F -> Monad F -> Container C A -> Sized C -> Verum
  := fun (F : Type -> Type) (C : Type) (A : Type) (_ : Functor F) (_ : Monad F)
       (_ : Container C A) (_ : Sized C) . I.

Example types_typeclass_all_delivers_order_classes
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt -> Comparable A -> Verum
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
       (_ : Ordered compare lt) (_ : Comparable A) . I.

Example types_typeclass_all_delivers_comparison_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (m : A) (n : A),
      Ordered.equal_to compare m n = true <-> m = n
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
       (C : Ordered compare lt) . Ordered.Law.comparison.equality.reflection.

Example types_typeclass_all_computes_nat0_equal_to
  : Ordered.equal_to Nat0.compare Nat0.Zero Nat0.Zero = true
  := Identity.reflexivity _.

Example types_typeclass_all_delivers_bool_comparable
  : Bool
  := Comparable.equal_to true false.

Example types_typeclass_all_delivers_container_membership_notation
  : forall (C : Type) (A : Type) (T : Container C A) (a : A) (c : C),
      (c contains_member a)%container <-> (a belongs_to c)%container
  := fun (C : Type) (A : Type) (T : Container C A) (a : A) (c : C) .
      Biconditional.Law.reflexivity (Container.Contains a c).

Example types_typeclass_all_delivers_container_non_membership_notation
  : forall (C : Type) (A : Type) (T : Container C A) (a : A) (c : C),
      (c does_not_contain_member a)%container <-> (a does_not_belong_to c)%container
  := fun (C : Type) (A : Type) (T : Container C A) (a : A) (c : C) .
      Biconditional.Law.reflexivity (~ (Container.Contains a c)).

Example types_typeclass_all_delivers_sized_test_empty
  : forall (C : Type) (S : Sized C), C -> Bool
  := fun (C : Type) (S : Sized C) . @Sized.test.empty C S.

Example types_typeclass_all_delivers_sized_test_not_empty
  : forall (C : Type) (S : Sized C), C -> Bool
  := fun (C : Type) (S : Sized C) . @Sized.test.not.empty C S.

Example types_typeclass_all_delivers_sized_emptiness_reflection
  : forall (C : Type) (S : Sized C) (x : C),
      Assert (Sized.test.empty x) <-> Sized.cardinality x = Nat0.Fast.Zero
  := fun (C : Type) (S : Sized C) . @Sized.Law.emptiness.reflection C S.

Example types_typeclass_all_delivers_sized_inhabitation_reflection
  : forall (C : Type) (S : Sized C) (x : C),
      Assert (Sized.test.not.empty x) <-> ~ (Sized.cardinality x = Nat0.Fast.Zero)
  := fun (C : Type) (S : Sized C) . @Sized.Law.inhabitation.reflection C S.

Example types_typeclass_all_delivers_iterator_classes
  : forall (S : Type) (C : Type) (A : Type), Iterator S A -> Iterable C A -> Verum
  := fun (S : Type) (C : Type) (A : Type) (_ : Iterator S A) (_ : Iterable C A) . I.

Example types_typeclass_all_delivers_iterable_iterator
  : forall (C : Type) (A : Type) (T : Iterable C A) (c : C),
      Option (A * @Iterable.State C A T)
  := fun (C : Type) (A : Type) (T : Iterable C A) (c : C) . Iterator.next (Iterable.seed c).

Example types_typeclass_all_countdown_next
  : Nat0 -> Option (Nat0 * Nat0)
  := fun (n : Nat0) .
      match n with
      | Nat0.Zero                       => None
      | Nat0.Positive Nat.One           => Some (n, Nat0.Zero)%prod
      | Nat0.Positive (Nat.Successor m) => Some (n, Nat0.Positive m)%prod
      end.

Example types_typeclass_all_countdown_wf
  : WF (fun (s' : Nat0) (s : Nat0) .
          forsome (a : Nat0), types_typeclass_all_countdown_next s = Some (a, s')%prod).
Proof.
  let R := fun (s' : Nat0) (s : Nat0) .
    forsome (a : Nat0), types_typeclass_all_countdown_next s = Some (a, s')%prod.
  lemma zero : Accessible &R Nat0.Zero.
  {
    lemma below : forall (y : Nat0), &R y Nat0.Zero -> Accessible &R y.
    {
      intros y r.
      simpl &R in &r.
      match &r with | a e end.
      ex &e quodlibet.
    }
    ipso (Accessible.introduction &below).
  }
  lemma positive : forall (p : Nat), Accessible &R (Nat0.Positive p).
  {
    intros p.
    match &p with | One | Successor (m by IH) end per Nat.induction.
    - lemma below : forall (y : Nat0), &R y (Nat0.Positive Nat.One) -> Accessible &R y.
      {
        intros y r.
        simpl &R in &r.
        match &r with | a e end.
        simpl in &e.
        congru (fun (o : Option (Nat0 * Nat0)) .
                  match o with | Some q => Product.second q | None => Nat0.Zero end), &e |- e'.
        simpl in &e'.
        leibniz <- &e' in |- *.
        ipso &zero.
      }
      ipso (Accessible.introduction &below).
    - lemma below
        : forall (y : Nat0), &R y (Nat0.Positive (Nat.Successor &m)) -> Accessible &R y.
      {
        intros y r.
        simpl &R in &r.
        match &r with | a e end.
        simpl in &e.
        congru (fun (o : Option (Nat0 * Nat0)) .
                  match o with | Some q => Product.second q | None => Nat0.Zero end), &e |- e'.
        simpl in &e'.
        leibniz <- &e' in |- *.
        ipso &IH.
      }
      ipso (Accessible.introduction &below).
  }
  ipso {| WF.accessibility :=
            fun (n : Nat0) .
              match n with
              | Nat0.Zero       => &zero
              | Nat0.Positive p => &positive p
              end |}.
Defined.

Example types_typeclass_all_countdown
  : Iterator Nat0 Nat0
  := {| Iterator.next := types_typeclass_all_countdown_next;
        Iterator.wf := types_typeclass_all_countdown_wf |}.

Example types_typeclass_all_delivers_iterator_fold_step
  : forall (S : Type) (A : Type) (I : Iterator S A) (P : Type),
      P -> (A -> P -> P) -> forall (s : S),
      (forall (s' : S), (forsome (a : A), Iterator.next s = Some (a, s')%prod) -> P) -> P
  := @Iterator.fold.step.

Example types_typeclass_all_computes_iterator_fold
  : Iterator.fold (I := types_typeclass_all_countdown)
      (fun (acc : Nat0) (a : Nat0) . Nat0.add (Nat0.mul acc 10%n0) a) 0%n0 3%n0
    = 321%n0
  := Identity.reflexivity _.

Example types_typeclass_all_computes_iterator_fold_with_fuel
  : Iterator.fold.with'.fuel (I := types_typeclass_all_countdown) 4%nat_fast_decimal
      Nat0.add 0%n0 3%n0
    = (6%n0, None)%prod
    /\ Iterator.fold.with'.fuel (I := types_typeclass_all_countdown) 2%nat_fast_decimal
        Nat0.add 0%n0 3%n0
      = (5%n0, Some 1%n0)%prod
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example types_typeclass_all_delivers_iterator_unfolding
  : forall (S : Type) (A : Type) (I : Iterator S A) (P : Type)
      (base : P) (combine : A -> P -> P) (s : S),
      WF.recursion (W := Iterator.wf) (Iterator.fold.step base combine) s
      = match Iterator.next s with
        | None              => base
        | Some (a, s')%prod =>
            combine a (WF.recursion (W := Iterator.wf) (Iterator.fold.step base combine) s')
        end
  := @Iterator.Law.unfolding.

Example types_typeclass_all_delivers_iterator_folding_exhaustion
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type) (f : B -> A -> B) (z : B) (s : S),
      Iterator.next s = None -> Iterator.fold f z s = z
  := @Iterator.Law.folding.exhaustion.

Example types_typeclass_all_delivers_iterator_folding_recurrence
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type)
      (f : B -> A -> B) (z : B) (s : S) (a : A) (s' : S),
      Iterator.next s = Some (a, s')%prod -> Iterator.fold f z s = Iterator.fold f (f z a) s'
  := @Iterator.Law.folding.recurrence.

Example types_typeclass_all_delivers_iterator_folding_fuel_resumption
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type)
      (fuel : Nat.Fast) (f : B -> A -> B) (z : B) (s : S),
      Iterator.fold f z s
      = match Iterator.fold.with'.fuel fuel f z s with
        | (z', None)%prod    => z'
        | (z', Some s')%prod => Iterator.fold f z' s'
        end
  := @Iterator.Law.folding.fuel.resumption.
