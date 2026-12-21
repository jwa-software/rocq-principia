(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Types.Typeclass.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here.
 *)
From Principia Require Import Relation.Reflexive.
From Principia Require Import Relation.Symmetric.
From Principia Require Import Relation.Transitive.
From Principia Require Import Types.Typeclass.All.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Nand.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Xor.

Example types_typeclass_all_delivers_membership_classes
  : forall (F : Type -> Type) (C : Type) (A : Type),
      Functor F -> Monad F -> Membership C A -> Sized C -> Verum
  := fun (F : Type -> Type) (C : Type) (A : Type) (_ : Functor F) (_ : Monad F)
      (_ : Membership C A) (_ : Sized C) . \verum.

Example types_typeclass_all_delivers_bifunctor
  : forall (F : Type -> Type -> Type), Bifunctor F -> Verum
  := fun (F : Type -> Type -> Type) (_ : Bifunctor F) . \verum.

Example types_typeclass_all_delivers_order_classes
  : forall (A : Type) (E : Comparable A) (R : A -> A -> Prop), Ordered R -> Verum
  := fun (A : Type) (E : Comparable A) (R : A -> A -> Prop) (_ : Ordered R) . \verum.

Example types_typeclass_all_delivers_comparison_reflection
  : forall (A : Type) (E : Comparable A) (m : A) (n : A),
      (m == n) = true <-> m = n
  := fun (A : Type) (E : Comparable A) . Setoid.Decidable.reflection.

Example types_typeclass_all_computes_nat0_equal_to
  : (Nat0.Zero == Nat0.Zero) = true
  := Identity.reflexivity _.

Example types_typeclass_all_delivers_bool_comparable
  : Bool
  := (true == false).

Example types_typeclass_all_delivers_setoid_classes
  : forall (A : Type) (R : A -> A -> Prop), Setoid R -> Setoid.Decidable R -> Verum
  := fun (A : Type) (R : A -> A -> Prop) (_ : Setoid R) (_ : Setoid.Decidable R) . \verum.

Example types_typeclass_all_delivers_setoid_class_reflexivity
  : forall (A : Type) (R : A -> A -> Prop) (S : Setoid R) (x : A), R x x
  := fun (A : Type) (R : A -> A -> Prop) (S : Setoid R) . Reflexive.reflexivity.

Example types_typeclass_all_delivers_setoid_class_symmetry
  : forall (A : Type) (R : A -> A -> Prop) (S : Setoid R) (x : A) (y : A),
      R x y -> R y x
  := fun (A : Type) (R : A -> A -> Prop) (S : Setoid R) . Symmetric.symmetry.

Example types_typeclass_all_delivers_setoid_class_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (S : Setoid R) (x : A) (y : A) (z : A),
      R x y -> R y z -> R x z
  := fun (A : Type) (R : A -> A -> Prop) (S : Setoid R) . Transitive.transitivity.

Example types_typeclass_all_delivers_setoid_identity_instance
  : forall (A : Type) (x : A) (y : A), x = y -> y = x
  := fun (A : Type) (x : A) (y : A) . Symmetric.symmetry x y.

Example types_typeclass_all_delivers_setoid_biconditional_instance
  : forall (P : Prop) (Q : Prop) (S : Prop),
      (P <-> Q) -> (Q <-> S) -> (P <-> S)
  := fun (P : Prop) (Q : Prop) (S : Prop) . Transitive.transitivity P Q S.

Example types_typeclass_all_delivers_comparable_as_decidable_setoid
  : forall (A : Type), Comparable A -> Setoid.Decidable (@Identity A)
  := fun (A : Type) . (\identity).

Example types_typeclass_all_delivers_setoid_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (S : Setoid.Decidable R) (a : A) (b : A) (c : A),
      (a == b) = true -> (b == c) = true -> (a == c) = true
  := fun (A : Type) (R : A -> A -> Prop) (S : Setoid.Decidable R) .
    Setoid.Decidable.Law.equality.transitivity.

Example types_typeclass_all_delivers_setoid_respect
  : forall (A : Type) (R : A -> A -> Prop) (S : Setoid.Decidable R) (b : A) (c : A) (a : A),
      R b c -> (b == a) = (c == a)
  := fun (A : Type) (R : A -> A -> Prop) (S : Setoid.Decidable R) .
    Setoid.Decidable.Law.equality.respect.

Example types_typeclass_all_delivers_membership_membership_notation
  : forall (C : Type) (A : Type) (T : Membership C A) (a : A) (c : C),
      Membership.BelongsTo a c <-> Membership.BelongsTo a c
  := fun (C : Type) (A : Type) (T : Membership C A) (a : A) (c : C) .
      Biconditional.Law.reflexivity (Membership.BelongsTo a c).

Example types_typeclass_all_delivers_membership_non_membership_notation
  : forall (C : Type) (A : Type) (T : Membership C A) (a : A) (c : C),
      \neg (Membership.BelongsTo a c) <-> \neg (Membership.BelongsTo a c)
  := fun (C : Type) (A : Type) (T : Membership C A) (a : A) (c : C) .
      Biconditional.Law.reflexivity (~ (Membership.BelongsTo a c)).

Example types_typeclass_all_delivers_sized_test_empty
  : forall (C : Type) (S : Sized C), C -> Bool
  := fun (C : Type) (S : Sized C) . @Sized.test.empty C S.

Example types_typeclass_all_delivers_sized_test_not_empty
  : forall (C : Type) (S : Sized C), C -> Bool
  := fun (C : Type) (S : Sized C) . @Sized.test.not.empty C S.

Example types_typeclass_all_delivers_sized_emptiness_reflection
  : forall (C : Type) (S : Sized C) (x : C),
      Assert (Sized.test.empty x) <-> Sized.cardinality x = Nat0.Fast.Zero
  := fun (C : Type) (S : Sized C) . @Sized.Law.empty.reflection C S.

Example types_typeclass_all_delivers_sized_inhabitation_reflection
  : forall (C : Type) (S : Sized C) (x : C),
      Assert (Sized.test.not.empty x) <-> ~ (Sized.cardinality x = Nat0.Fast.Zero)
  := fun (C : Type) (S : Sized C) . @Sized.Law.inhabitation.reflection C S.

Example types_typeclass_all_delivers_iterator_classes
  : forall (S : Type) (C : Type) (A : Type), Iterator S A -> Iterable C A -> Verum
  := fun (S : Type) (C : Type) (A : Type) (_ : Iterator S A) (_ : Iterable C A) . \verum.

Example types_typeclass_all_delivers_iterable_iterator
  : forall (C : Type) (A : Type) (T : Iterable C A) (c : C),
      Option A \Product @Iterable.State C A T
  := fun (C : Type) (A : Type) (T : Iterable C A) (c : C) .
      (Iterator.curr (Iterable.seed c)) \product (Iterator.next (Iterable.seed c)).

Example types_typeclass_all_countdown_curr
  : Nat0 -> Option Nat0
  := fun (n : Nat0) .
      match n with
      | Nat0.Zero       => None
      | Nat0.Positive _ => Some n
      end.

Example types_typeclass_all_countdown_next
  : Nat0 -> Nat0
  := fun (n : Nat0) .
      match n with
      | Nat0.Zero                       => Nat0.Zero
      | Nat0.Positive Nat.One           => Nat0.Zero
      | Nat0.Positive (Nat.Successor m) => Nat0.Positive m
      end.

Example types_typeclass_all_countdown_wf
  : WF (fun (s' : Nat0) (s : Nat0) .
          forsome (a : Nat0),
            types_typeclass_all_countdown_curr s = Some a
            /\ types_typeclass_all_countdown_next s = s').
Proof.
  let R := fun (s' : Nat0) (s : Nat0) .
    forsome (a : Nat0),
      types_typeclass_all_countdown_curr s = Some a /\ types_typeclass_all_countdown_next s = s'.
  lemma zero : Accessible &R Nat0.Zero.
  {
    lemma below : forall (y : Nat0), &R y Nat0.Zero -> Accessible &R y.
    {
      intros y r.
      unfold &R in &r.
      match &r with | a e end.
      match &e with | found moved end.
      ex &found quodlibet.
    }
    ipso (Accessible.introduction &below).
  }
  lemma positive : forall (p : Nat), Accessible &R (Nat0.Positive p).
  {
    intros p.
    match &p with | One | Successor (m by IH) end by Nat.induction.
    - lemma below : forall (y : Nat0), &R y (Nat0.Positive Nat.One) -> Accessible &R y.
      {
        intros y r.
        unfold &R in &r.
        match &r with | a e end.
        match &e with | found moved end.
        simpl &moved.
        leibniz (symm &moved) in |- *.
        ipso &zero.
      }
      ipso (Accessible.introduction &below).
    - lemma below
        : forall (y : Nat0), &R y (Nat0.Positive (Nat.Successor &m)) -> Accessible &R y.
      {
        intros y r.
        unfold &R in &r.
        match &r with | a e end.
        match &e with | found moved end.
        simpl &moved.
        leibniz (symm &moved) in |- *.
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
  := {| Iterator.curr := types_typeclass_all_countdown_curr;
        Iterator.next := types_typeclass_all_countdown_next;
        Iterator.wf := types_typeclass_all_countdown_wf |}.

Example types_typeclass_all_delivers_iterator_fold_step
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type),
      (B -> A -> B) -> forall (s : S),
      (forall (s' : S),
        (forsome (a : A), Iterator.curr s = Some a /\ Iterator.next s = s') -> B -> B)
      -> B -> B
  := @Iterator.fold.step.

Example types_typeclass_all_computes_iterator_fold
  : Iterator.fold (I := types_typeclass_all_countdown)
      (fun (acc : Nat0) (a : Nat0) . Nat0.add (Nat0.mul acc 10%n0) a) 0%n0 3%n0
    = 321%n0
  := Identity.reflexivity _.

Example types_typeclass_all_computes_iterator_fold_with_fuel
  : Iterator.fold.avec.fuel (I := types_typeclass_all_countdown) 4%nat_fast_decimal
      Nat0.add 0%n0 3%n0
    = (6%n0 \product None)
    /\ Iterator.fold.avec.fuel (I := types_typeclass_all_countdown) 2%nat_fast_decimal
        Nat0.add 0%n0 3%n0
        = (5%n0 \product (Some 1%n0))
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_typeclass_all_delivers_iterator_computation
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type)
      (f : B -> A -> B) (z : B) (s : S),
      Iterator.fold f z s
      = match Iterator.curr s with
        | None   => z
        | Some a => Iterator.fold f (f z a) (Iterator.next s)
        end
  := @Iterator.Law.computation.

Example types_typeclass_all_delivers_iterator_folding_case_base
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type) (f : B -> A -> B) (z : B) (s : S),
      Iterator.curr s = None -> Iterator.fold f z s = z
  := @Iterator.Law.folding.case.base.

Example types_typeclass_all_delivers_iterator_folding_case_recurrence
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type)
      (f : B -> A -> B) (z : B) (s : S) (a : A),
      Iterator.curr s = Some a -> Iterator.fold f z s = Iterator.fold f (f z a) (Iterator.next s)
  := @Iterator.Law.folding.case.recurrence.

Example types_typeclass_all_delivers_iterator_folding_fuel_resumption
  : forall (S : Type) (A : Type) (I : Iterator S A) (B : Type)
      (fuel : Nat.Fast) (f : B -> A -> B) (z : B) (s : S),
      Iterator.fold f z s
      = match Iterator.fold.avec.fuel fuel f z s with
        | (z' \product None)      => z'
        | (z' \product (Some s')) => Iterator.fold f z' s'
        end
  := @Iterator.Law.folding.fuel.resumption.

Example types_typeclass_all_delivers_hash_classes
  : forall (A : Type) (S : Type) (Code : Type), Hash A -> Hasher S Code -> A -> Code
  := fun (A : Type) (S : Type) (Code : Type) (X : Hash A) (H : Hasher S Code) .
       Hash.digest S.

Example types_typeclass_all_computes_hash_bool
  : Hash.digest Hasher.Polynomial true = 1000004%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_typeclass_all_computes_hash_product
  : Hash.digest Hasher.Polynomial (true \product 3%n0) = 11010297038195748907%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_typeclass_all_computes_hash_option
  : Hash.digest Hasher.Polynomial (Some false) = 1000007000012%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_typeclass_all_delivers_hash_digest_congruence
  : forall (A : Type) (S : Type) (Code : Type) (X : Hash A) (H : Hasher S Code) (a : A) (b : A),
      a = b -> Hash.digest S a = Hash.digest S b
  := fun (A : Type) (S : Type) (Code : Type) (X : Hash A) (H : Hasher S Code) .
       Hash.Law.digest.congruence S.

Example types_typeclass_all_delivers_hash_digest_separation
  : forall (A : Type) (S : Type) (Code : Type) (X : Hash A) (H : Hasher S Code) (a : A) (b : A),
      ~ (Hash.digest S a = Hash.digest S b) -> ~ (a = b)
  := fun (A : Type) (S : Type) (Code : Type) (X : Hash A) (H : Hasher S Code) .
       Hash.Law.digest.separation S.

Example types_typeclass_all_delivers_hasher_polynomial_absorb_specification
  : forall (b : Bool) (h : Nat0.Fast),
      Hasher.Polynomial.hasher.absorb b (Hasher.Polynomial.introduction h)
      = Hasher.Polynomial.introduction
          ((h * Hasher.Polynomial.radix + Hasher.Polynomial.digit b) %.
            Hasher.Polynomial.modulus)%nat0_fast
  := Hasher.Polynomial.Law.absorbing.specification.

Example types_typeclass_all_computes_hash_bool_octet
  : Hash.digest Hasher.Polynomial.Octet true = 1000006%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_typeclass_all_delivers_hasher_polynomial_octet_absorb_completion
  : forall (b : Bool) (h : Nat0.Fast) (buffer : Nat0.Fast),
      Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast = true
      -> Hasher.Polynomial.Octet.hasher.absorb b (Hasher.Polynomial.Octet.introduction h buffer)
         = Hasher.Polynomial.Octet.introduction
             ((h * Hasher.Polynomial.radix + (Nat0.Fast.append.bit b buffer %. 100000000%nat_fast))
                %. Hasher.Polynomial.modulus)%nat0_fast
             1%nat0_fast
  := Hasher.Polynomial.Octet.Law.absorbing.completion.

Example types_typeclass_all_delivers_hasher_polynomial_octet_absorb_accumulation
  : forall (b : Bool) (h : Nat0.Fast) (buffer : Nat0.Fast),
      Nat0.Fast.test.bit (Nat0.Fast.append.bit b buffer) 1000%nat0_fast = false
      -> Hasher.Polynomial.Octet.hasher.absorb b (Hasher.Polynomial.Octet.introduction h buffer)
         = Hasher.Polynomial.Octet.introduction h (Nat0.Fast.append.bit b buffer)
  := Hasher.Polynomial.Octet.Law.absorbing.accumulation.

Example types_typeclass_all_delivers_hasher_polynomial_octet_squeeze_boundedness
  : forall (p : Hasher.Polynomial.Octet),
      (Hasher.Polynomial.Octet.hasher.squeeze p
        < Nat0.Fast.Positive Hasher.Polynomial.modulus)%nat0_fast
  := Hasher.Polynomial.Octet.Law.squeezing.boundedness.

Example types_typeclass_all_delivers_hasher_polynomial_squeeze_boundedness
  : forall (p : Hasher.Polynomial),
      (Hasher.Polynomial.hasher.squeeze p < Nat0.Fast.Positive Hasher.Polynomial.modulus)%nat0_fast
  := Hasher.Polynomial.Law.squeezing.boundedness.

Example types_typeclass_all_computes_hash_bool_mersenne
  : Hash.digest Hasher.Polynomial.Mersenne true = 1000004%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_typeclass_all_computes_hash_bool_mersenne_octet
  : Hash.digest Hasher.Polynomial.Mersenne.Octet true = 1000006%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_typeclass_all_computes_hash_product_mersenne
  : Hash.digest Hasher.Polynomial.Mersenne (true \product 3%n0)
    = 1786925435028781031%nat0_fast_decimal
  := Identity.reflexivity _.

Example types_typeclass_all_delivers_hasher_polynomial_prime_reduction_specification
  : forall (n : Nat0.Fast),
      Hasher.Polynomial.Prime.reduce n = (n %. Hasher.Polynomial.Prime.modulus)%nat0_fast
  := Hasher.Polynomial.Prime.Law.reduction.specification.

Example types_typeclass_all_delivers_hasher_polynomial_mersenne_absorb_specification
  : forall (b : Bool) (h : Nat0.Fast),
      Hasher.Polynomial.Mersenne.hasher.absorb b (Hasher.Polynomial.Mersenne.introduction h)
      = Hasher.Polynomial.Mersenne.introduction
          ((h * Hasher.Polynomial.Mersenne.radix + Hasher.Polynomial.Mersenne.digit b)
             %. Hasher.Polynomial.Mersenne.modulus)%nat0_fast
  := Hasher.Polynomial.Mersenne.Law.absorbing.specification.

Example types_typeclass_all_delivers_hasher_polynomial_mersenne_squeeze_boundedness
  : forall (p : Hasher.Polynomial.Mersenne),
      (Hasher.Polynomial.Mersenne.hasher.squeeze p
       < Nat0.Fast.Positive Hasher.Polynomial.Mersenne.modulus)%nat0_fast
  := Hasher.Polynomial.Mersenne.Law.squeezing.boundedness.

Example types_typeclass_all_delivers_and
  : true \and false = false
  := Identity.reflexivity _.

Fail Definition types_typeclass_all_refuses_and_of_unknown_type
  := fun x y . x \and y.

Fail Definition types_typeclass_all_refuses_not_of_unknown_type
  := fun x . \not x.

Fail Definition types_typeclass_all_refuses_or_of_unknown_type
  := fun x y . x \or y.

Fail Definition types_typeclass_all_refuses_xor_of_unknown_type
  := fun x y . x \xor y.

Fail Definition types_typeclass_all_refuses_nand_of_unknown_type
  := fun x y . x \nand y.

Fail Definition types_typeclass_all_refuses_implies_of_unknown_type
  := fun x y . x \implies y.

Fail Definition types_typeclass_all_refuses_increment_of_unknown_type
  := fun x . \increment x.

Fail Definition types_typeclass_all_refuses_add_of_unknown_type
  := fun x y . x \add y.

Fail Definition types_typeclass_all_refuses_sub_of_unknown_type
  := fun x y . x \sub y.

Fail Definition types_typeclass_all_refuses_mul_of_unknown_type
  := fun x y . x \mul y.

Fail Definition types_typeclass_all_refuses_div_of_unknown_type
  := fun x y . x \div y.

Fail Definition types_typeclass_all_refuses_modulo_of_unknown_type
  := fun x y . x \modulo y.

Fail Definition types_typeclass_all_refuses_pow_of_unknown_type
  := fun x y . x \pow y.

Fail Definition types_typeclass_all_refuses_negate_of_unknown_type
  := fun x . \negate x.

Fail Definition types_typeclass_all_refuses_add_of_two_types
  := fun (m : Nat0) (p : Nat) . m \add p.

Fail Definition types_typeclass_all_refuses_nor_of_unknown_type
  := fun x y . x \nor y.

Fail Definition types_typeclass_all_refuses_xnor_of_unknown_type
  := fun x y . x \xnor y.

Fail Definition types_typeclass_all_refuses_nimplies_of_unknown_type
  := fun x y . x \nimplies y.

Fail Definition types_typeclass_all_refuses_decrement_of_unknown_type
  := fun x . \decrement x.

Example types_typeclass_all_delivers_into_classes
  : forall (A : Type) (B : Type) (I : A \Into B) (J : B \Into A),
      Into.Injection A B -> Into.Retraction A B -> Into.Section A B -> A \Isomorphic B -> Verum
  := fun (A : Type) (B : Type) (I : A \Into B) (J : B \Into A) (_ : Into.Injection A B)
      (_ : Into.Retraction A B) (_ : Into.Section A B) (_ : A \Isomorphic B) . \verum.

Example types_typeclass_all_delivers_into_section
  : forall (A : Type) (B : Type) (I : A \Into B) (a : A), ( \into B) a = a \into B
  := fun (A : Type) (B : Type) (I : A \Into B) (a : A) . Identity.reflexivity _.

Example types_typeclass_all_delivers_into_injection_of_a_section
  : forall (A : Type) (B : Type) (I : A \Into B) (J : B \Into A) (S : Into.Section A B)
      (x : A) (y : A),
      x \into B = y \into B -> x = y
  := fun (A : Type) (B : Type) (I : A \Into B) (J : B \Into A) (S : Into.Section A B) .
    Into.Injection.injectivity.

Example types_typeclass_all_delivers_into_retraction_of_an_isomorphism
  : forall (A : Type) (B : Type) (I : A \Into B) (J : B \Into A) (H : A \Isomorphic B) (b : B),
      (b \into A) \into B = b
  := fun (A : Type) (B : Type) (I : A \Into B) (J : B \Into A) (H : A \Isomorphic B) .
    Into.Retraction.retraction.

Example types_typeclass_all_delivers_mutatis_mutandis_along_into
  : forall (A : Type) (B : Type) (I : A \Into B) (N : Into.Injection A B) (x : A) (y : A),
      x \into B = y \into B -> x = y.
Proof.
  intros A B I N x y e.
  mutatis mutandis (A -> B) in |- *.
  ipso &e.
Qed.

Fail Definition types_typeclass_all_refuses_into_without_instance
  := fun (x : Nat0) . x \into Bool.

Example types_typeclass_all_computes_transposition
  : forall (A : Type) (B : Type) (C : Type) (D : Type) (R : Type) (f : A -> B -> C -> D -> R)
      (a : A) (b : B) (c : C) (d : D),
      \tau_{1, 4} f d b c a = f a b c d
      /\ \tau_{4, 1} f d b c a = f a b c d
      /\ \tau_{2, 3} f a c b d = f a b c d
  := fun (A : Type) (B : Type) (C : Type) (D : Type) (R : Type) (f : A -> B -> C -> D -> R)
      (a : A) (b : B) (c : C) (d : D) .
    Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_typeclass_all_delivers_transposition_type
  : forall (A : Type) (B : Type) (C : Type) (D : Type) (R : Type),
      (A -> B -> C -> D -> R) -> D -> B -> C -> A -> R
  := fun (A : Type) (B : Type) (C : Type) (D : Type) (R : Type) . \tau_{1, 4}.

Example types_typeclass_all_computes_transposition_twice
  : forall (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D),
      \tau_{1, 3} (\tau_{1, 3} f) = f
  := fun (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D) .
    Identity.reflexivity _.

Example types_typeclass_all_delivers_transposition_adjacency
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B -> C), \tau_{1, 2} f = \swap f
  := fun (A : Type) (B : Type) (C : Type) . Transposition.Law.adjacency.

Fail Definition types_typeclass_all_refuses_transposition_past_the_arguments
  := fun (A : Type) (B : Type) (C : Type) (f : A -> B -> C) . \tau_{1, 3} f.

Example types_typeclass_all_delivers_transposition_identity
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B -> C),
      \tau_{1, 1} f = f /\ \tau_{2, 2} f = f
  := fun (A : Type) (B : Type) (C : Type) (f : A -> B -> C) .
    Transposition.Law.identity.one f \conj Transposition.Law.identity.successor f.

Fail Definition types_typeclass_all_refuses_transposition_of_an_argument_not_there
  := fun (A : Type) (B : Type) (C : Type) (f : A -> B -> C) . \tau_{3, 3} f.

Example types_typeclass_all_delivers_transposition_conjugation
  : forall (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D),
      \tau_{1, 3} f = \swap (\tau_{1, 2} \compose \swap f)
  := fun (A : Type) (B : Type) (C : Type) (D : Type) . Transposition.Law.conjugation.

Fail Definition types_typeclass_all_refuses_transposition_from_zero
  := fun (A : Type) (B : Type) (C : Type) (f : A -> B -> C) . \tau_{0, 2} f.

Example types_typeclass_all_computes_transposition_of_subtraction
  : Nat0.sub.saturating 10%n0 3%n0 = 7%n0
    /\ \tau_{1, 2} Nat0.sub.saturating 3%n0 10%n0 = 7%n0
  := Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_typeclass_all_computes_transposition_after_the_first_argument
  : forall (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D),
      \tau_{2, 3} f = \tau_{1, 2} \compose f
      /\ \tau_{3, 2} f = \tau_{2, 3} f
  := fun (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D) .
    Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_typeclass_all_computes_transposition_of_twelve_arguments
  : forall (A : Type) (R : Type)
      (f : A -> A -> A -> A -> A -> A -> A -> A -> A -> A -> A -> A -> R)
      (a1 : A) (a2 : A) (a3 : A) (a4 : A) (a5 : A) (a6 : A)
      (a7 : A) (a8 : A) (a9 : A) (a10 : A) (a11 : A) (a12 : A),
      \tau_{3, 12} f a1 a2 a12 a4 a5 a6 a7 a8 a9 a10 a11 a3
      = f a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  := fun (A : Type) (R : Type)
      (f : A -> A -> A -> A -> A -> A -> A -> A -> A -> A -> A -> A -> R)
      (a1 : A) (a2 : A) (a3 : A) (a4 : A) (a5 : A) (a6 : A)
      (a7 : A) (a8 : A) (a9 : A) (a10 : A) (a11 : A) (a12 : A) .
    Identity.reflexivity _.

Example types_typeclass_all_computes_transposition_three_times
  : forall (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D),
      \tau_{1, 2} (\tau_{2, 3} (\tau_{1, 2} f)) = \tau_{1, 3} f
  := fun (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D) .
    Identity.reflexivity _.

Example types_typeclass_all_delivers_transposition_symmetry
  : forall (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D),
      \tau_{3, 1} f = \tau_{1, 3} f
  := fun (A : Type) (B : Type) (C : Type) (D : Type) . Transposition.Law.symmetry.

Example types_typeclass_all_delivers_transposition_recurrence
  : forall (A : Type) (B : Type) (C : Type) (D : Type) (f : A -> B -> C -> D),
      \tau_{2, 3} f = \tau_{1, 2} \compose f
  := fun (A : Type) (B : Type) (C : Type) (D : Type) . Transposition.Law.recurrence.

Example types_typeclass_all_delivers_inclusion_words
  : forall (C : Type) (I : Inclusion C) (s : C) (t : C), (Inclusion.IncludedIn s t) = (Inclusion.IncludedIn s t)
  := fun (C : Type) (I : Inclusion C) (s : C) (t : C) . Identity.reflexivity _.

Example types_typeclass_all_delivers_inclusion_sections
  : forall (C : Type) (I : Inclusion C) (s : C) (t : C),
      (Inclusion.IncludedIn s t = (Inclusion.IncludedIn s t)) /\ ((\swap Inclusion.IncludedIn) t s = (Inclusion.IncludedIn s t))
  := fun (C : Type) (I : Inclusion C) (s : C) (t : C) .
       Identity.reflexivity _ \conj Identity.reflexivity _.

Example types_typeclass_all_delivers_membership_sections
  : forall (C : Type) (A : Type) (K : Membership C A) (a : A) (c : C),
      (Membership.BelongsTo a c = (Membership.BelongsTo a c)) /\ ((\swap Membership.BelongsTo) c a = (Membership.BelongsTo a c))
      /\ ((\fun a c . \neg (Membership.BelongsTo a c)) a c = (\neg (Membership.BelongsTo a c))) /\ ((\fun c a . \neg (Membership.BelongsTo a c)) c a = (\neg (Membership.BelongsTo a c)))
  := fun (C : Type) (A : Type) (K : Membership C A) (a : A) (c : C) .
       Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
       \conj Identity.reflexivity _.
