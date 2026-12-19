(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Algebra.All.

Example algebra_all_delivers
  : forall (A : Type) (op : A -> A -> A) (e : A),
      Semi.Group op -> Monoid op e -> Commutative op -> Monoid.Abelian op e
      -> Cancellative op -> ~ Falsum -> Verum
  := fun (A : Type) (op : A -> A -> A) (e : A)
      (_ : Semi.Group op) (_ : Monoid op e) (_ : Commutative op) (_ : Monoid.Abelian op e)
      (_ : Cancellative op) (_ : ~ Falsum) . \verum.

Example algebra_all_delivers_magma
  : forall (A : Type) (op : A -> A -> A), Magma op
  := fun (A : Type) (op : A -> A -> A) . Operation_magma op.

Example algebra_all_delivers_idempotent_semiring
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A),
      Semi.Ring.Idempotent add zero mul one -> forall (x : A), add x x = x
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (_ : Semi.Ring.Idempotent add zero mul one) (x : A) .
      Idempotent.idempotence x.

Example algebra_all_delivers_projections
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (x : A),
      op e x = x /\ op x e = x
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (x : A) .
      Monoid.identity x.

Example algebra_all_delivers_groups_and_rings
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A),
      Group add zero negate -> Group.Abelian add zero negate
      -> Semi.Ring add zero mul one -> Ring add zero negate mul one -> Verum
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A)
      (_ : Group add zero negate) (_ : Group.Abelian add zero negate)
      (_ : Semi.Ring add zero mul one) (_ : Ring add zero negate mul one) . \verum.

Example algebra_all_delivers_ring_projection
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one)
      (x : A) (y : A) (z : A),
      mul x (add y z) = add (mul x y) (mul x z) /\ mul (add y z) x = add (mul y x) (mul z x)
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one)
      (x : A) (y : A) (z : A) .
      Distributive.distributivity x y z.

Example algebra_all_delivers_monoid_associativity
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (x : A) (y : A) (z : A),
      op (op x y) z = op x (op y z)
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) . Associative.associativity.

Example algebra_all_delivers_combinator_compose_monoid
  : forall (A : Type), Monoid (A := A -> A) (\compose) (\identity)
  := fun (A : Type) . _.

Example algebra_all_delivers_semi_group_associative
  : forall (A : Type) (op : A -> A -> A), Semi.Group op -> Associative op
  := fun (A : Type) (op : A -> A -> A) (s : Semi.Group op) . Semi.Group.associativity.

Example algebra_all_delivers_semi_ring_distributive
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A),
      Semi.Ring add zero mul one -> Distributive mul add
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) . Semi.Ring.distributivity.

Example algebra_all_delivers_semi_ring_annihilative
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A),
      Semi.Ring add zero mul one -> Annihilative mul zero
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) . Semi.Ring.annihilativity.

Example algebra_all_delivers_ring_annihilative
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A) (mul : A -> A -> A)
        (one : A),
      Ring add zero negate mul one -> Annihilative mul zero
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A) (mul : A -> A -> A) (one : A)
      (r : Ring add zero negate mul one) . _.

Example algebra_all_delivers_ring_distributive
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A) (mul : A -> A -> A)
        (one : A),
      Ring add zero negate mul one -> Distributive mul add
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A) (mul : A -> A -> A) (one : A)
      (r : Ring add zero negate mul one) . Ring.distributivity.

Example algebra_all_delivers_group_identity
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A),
      op e x = x /\ op x e = x
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) . Monoid.identity.

Example algebra_all_delivers_abelian_monoid_identity
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid.Abelian op e) (x : A),
      op e x = x /\ op x e = x
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid.Abelian op e) . Monoid.identity.

Example algebra_all_delivers_abelian_monoid_commutativity
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid.Abelian op e) (x : A) (y : A),
      op x y = op y x
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid.Abelian op e) .
      Commutative.commutativity.

Example algebra_all_delivers_abelian_group_inverse
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group.Abelian op e i) (x : A),
      op (i x) x = e /\ op x (i x) = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group.Abelian op e i) .
      Group.inverse.

Example algebra_all_delivers_abelian_group_commutativity
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group.Abelian op e i)
      (x : A) (y : A),
      op x y = op y x
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group.Abelian op e i) .
      Commutative.commutativity.

Example algebra_all_delivers_ring_commutativity
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A) (y : A),
      add x y = add y x
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Commutative.commutativity.

Example algebra_all_delivers_ring_identity
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A),
      mul one x = x /\ mul x one = x
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Monoid.identity.

Example algebra_all_delivers_semiring_commutativity
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) (x : A) (y : A),
      add x y = add y x
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) .
      Commutative.commutativity.

Example algebra_all_delivers_semiring_identity
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) (x : A),
      mul one x = x /\ mul x one = x
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) .
      Monoid.identity.

Example algebra_all_delivers_semiring_distributivity
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) (x : A) (y : A) (z : A),
      mul x (add y z) = add (mul x y) (mul x z) /\ mul (add y z) x = add (mul y x) (mul z x)
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) .
      Distributive.distributivity.

Example algebra_all_delivers_semigroup_reassociation
  : forall (A : Type) (op : A -> A -> A) (s : Semi.Group op) (w : A) (x : A) (y : A) (z : A),
      op (op w x) (op y z) = op w (op (op x y) z)
  := fun (A : Type) (op : A -> A -> A) (s : Semi.Group op) . Semi.Group.Law.reassociation.

Example algebra_all_delivers_commutative_left_commutativity
  : forall (A : Type) (op : A -> A -> A) (s : Semi.Group op) (c : Commutative op)
      (x : A) (y : A) (z : A),
      op x (op y z) = op y (op x z)
  := fun (A : Type) (op : A -> A -> A) (s : Semi.Group op) (c : Commutative op) .
      Commutative.Law.left.commutativity.

Example algebra_all_delivers_commutative_right_commutativity
  : forall (A : Type) (op : A -> A -> A) (s : Semi.Group op) (c : Commutative op)
      (x : A) (y : A) (z : A),
      op (op x y) z = op (op x z) y
  := fun (A : Type) (op : A -> A -> A) (s : Semi.Group op) (c : Commutative op) .
      Commutative.Law.right.commutativity.

Example algebra_all_delivers_commutative_interchange
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid.Abelian op e)
      (w : A) (x : A) (y : A) (z : A),
      op (op w x) (op y z) = op (op w y) (op x z)
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid.Abelian op e) .
      Commutative.Law.interchange.

Example algebra_all_delivers_monoid_identity_uniqueness_left
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (e' : A),
      (forall (x : A), op e' x = x) -> e' = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) .
      Monoid.Law.identity.uniqueness.left.

Example algebra_all_delivers_monoid_identity_uniqueness_right
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (e' : A),
      (forall (x : A), op x e' = x) -> e' = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) .
      Monoid.Law.identity.uniqueness.right.

Example algebra_all_delivers_monoid_identity_criterion_left
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (c : Cancellative op)
      (x : A) (y : A),
      op y x = x -> y = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (c : Cancellative op)
      (x : A) (y : A) .
      Monoid.Law.identity.criterion.left.

Example algebra_all_delivers_monoid_identity_criterion_right
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (c : Cancellative op)
      (x : A) (y : A),
      op x y = x -> y = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (c : Cancellative op)
      (x : A) (y : A) .
      Monoid.Law.identity.criterion.right.

Example algebra_all_delivers_monoid_identity_criterion_idempotence
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (c : Cancellative op)
      (x : A),
      op x x = x -> x = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (c : Cancellative op)
      (x : A) .
      Monoid.Law.identity.criterion.idempotence.

Example algebra_all_delivers_monoid_inverse_agreement
  : forall (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (x : A) (y : A) (z : A),
      op y x = e -> op x z = e -> y = z
  := fun (A : Type) (op : A -> A -> A) (e : A) (m : Monoid op e) (x : A) (y : A) (z : A) .
      Monoid.Law.inverse.agreement.

Example algebra_all_delivers_group_inversion_left_outer
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      op (i x) (op x y) = y
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.left.outer.

Example algebra_all_delivers_group_inversion_left_inner
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      op x (op (i x) y) = y
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.left.inner.

Example algebra_all_delivers_group_inversion_right_outer
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      op (op y x) (i x) = y
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.right.outer.

Example algebra_all_delivers_group_inversion_right_inner
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      op (op y (i x)) x = y
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.right.inner.

Example algebra_all_delivers_group_cancellativity
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i)
      (x : A) (y : A) (z : A),
      (op x y = op x z -> y = z) /\ (op x y = op z y -> x = z)
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.cancellativity.

Example algebra_all_delivers_group_cancellative
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A),
      op x x = x -> x = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) .
      Monoid.Law.identity.criterion.idempotence.

Example algebra_all_delivers_group_solution_left
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i)
      (a : A) (x : A) (b : A),
      op a x = b <-> x = op (i a) b
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.solution.left.

Example algebra_all_delivers_group_solution_right
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i)
      (a : A) (x : A) (b : A),
      op x a = b <-> x = op b (i a)
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.solution.right.

Example algebra_all_delivers_group_inversion_uniqueness_left
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      op x y = e -> x = i y
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A) .
      Group.Law.inversion.uniqueness.left.

Example algebra_all_delivers_group_inversion_uniqueness_right
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      op x y = e -> y = i x
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A) .
      Group.Law.inversion.uniqueness.right.

Example algebra_all_delivers_group_inversion_symmetry
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      op x y = e <-> op y x = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.symmetry.

Example algebra_all_delivers_group_inversion_involution
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A),
      i (i x) = x
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.involution.

Example algebra_all_delivers_group_inversion_identity
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i),
      i e = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.identity.

Example algebra_all_delivers_group_inversion_injectivity
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      i x = i y -> x = y
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A) .
      Group.Law.inversion.injectivity.

Example algebra_all_delivers_group_inversion_triviality
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A),
      i x = e <-> x = e
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.triviality.

Example algebra_all_delivers_group_inversion_reversal
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) (x : A) (y : A),
      i (op x y) = op (i y) (i x)
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group op e i) .
      Group.Law.inversion.reversal.

Example algebra_all_delivers_abelian_group_inversion_homomorphism
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group.Abelian op e i)
      (x : A) (y : A),
      i (op x y) = op (i x) (i y)
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group.Abelian op e i) .
      Group.Abelian.Law.inversion.homomorphism.

Example algebra_all_delivers_abelian_group_abelian_monoid
  : forall (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group.Abelian op e i),
      Monoid.Abelian op e
  := fun (A : Type) (op : A -> A -> A) (e : A) (i : A -> A) (g : Group.Abelian op e i) . _.

Example algebra_all_delivers_semiring_expansion
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) (w : A) (x : A) (y : A) (z : A),
      mul (add w x) (add y z) = add (add (mul w y) (mul w z)) (add (mul x y) (mul x z))
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (s : Semi.Ring add zero mul one) .
      Semi.Ring.Law.expansion.

Example algebra_all_delivers_idempotent_idempotence
  : forall (A : Type) (op : A -> A -> A) (i : Idempotent op) (x : A), op x x = x
  := fun (A : Type) (op : A -> A -> A) (i : Idempotent op) . Idempotent.idempotence.

Example algebra_all_delivers_semiring_homomorphism_projections
  : forall (A : Type) (B : Type)
      (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (add' : B -> B -> B) (zero' : B) (mul' : B -> B -> B) (one' : B) (f : A -> B),
      Semi.Ring.Homomorphism add zero mul one add' zero' mul' one' f
      -> ((forall (x : A) (y : A), f (add x y) = add' (f x) (f y)) /\ f zero = zero')
        /\ ((forall (x : A) (y : A), f (mul x y) = mul' (f x) (f y)) /\ f one = one')
  := fun (A : Type) (B : Type)
      (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (add' : B -> B -> B) (zero' : B) (mul' : B -> B -> B) (one' : B) (f : A -> B)
      (h : Semi.Ring.Homomorphism add zero mul one add' zero' mul' one' f) .
      Additive.additivity \conj Multiplicative.multiplicativity.

Example algebra_all_delivers_additive_composition
  : forall (A : Type) (B : Type) (C : Type)
      (add : A -> A -> A) (zero : A) (add' : B -> B -> B) (zero' : B)
      (add'' : C -> C -> C) (zero'' : C) (f : A -> B) (g : B -> C),
      Additive add zero add' zero' f -> Additive add' zero' add'' zero'' g
      -> Additive add zero add'' zero'' (g \compose f)
  := fun (A : Type) (B : Type) (C : Type)
      (add : A -> A -> A) (zero : A) (add' : B -> B -> B) (zero' : B)
      (add'' : C -> C -> C) (zero'' : C) (f : A -> B) (g : B -> C) .
      Additive.Law.composition.

Example algebra_all_delivers_multiplicative_identity
  : forall (A : Type) (mul : A -> A -> A) (one : A),
      Multiplicative mul one mul one (\identity)
  := fun (A : Type) (mul : A -> A -> A) (one : A) . Multiplicative.Law.identity.

Example algebra_all_delivers_semi_group_homomorphism_composition
  : forall (A : Type) (B : Type) (C : Type)
      (op : A -> A -> A) (op' : B -> B -> B) (op'' : C -> C -> C) (f : A -> B) (g : B -> C),
      Semi.Group.Homomorphism op op' f -> Semi.Group.Homomorphism op' op'' g
      -> Semi.Group.Homomorphism op op'' (g \compose f)
  := fun (A : Type) (B : Type) (C : Type)
      (op : A -> A -> A) (op' : B -> B -> B) (op'' : C -> C -> C) (f : A -> B) (g : B -> C) .
      Semi.Group.Homomorphism.Law.composition.

Example algebra_all_delivers_monoid_homomorphism_identity
  : forall (A : Type) (op : A -> A -> A) (e : A),
      Monoid.Homomorphism op e op e (\identity)
  := fun (A : Type) (op : A -> A -> A) (e : A) . Monoid.Homomorphism.Law.identity.

Example algebra_all_delivers_group_homomorphism_inversion
  : forall (A : Type) (B : Type)
      (op : A -> A -> A) (e : A) (inv : A -> A) (op' : B -> B -> B) (e' : B) (inv' : B -> B)
      (f : A -> B),
      Group op e inv -> Group op' e' inv' -> Group.Homomorphism op e inv op' e' inv' f
      -> forall (x : A), f (inv x) = inv' (f x)
  := fun (A : Type) (B : Type)
      (op : A -> A -> A) (e : A) (inv : A -> A) (op' : B -> B -> B) (e' : B) (inv' : B -> B)
      (f : A -> B) (g : Group op e inv) (g' : Group op' e' inv')
      (h : Group.Homomorphism op e inv op' e' inv' f) .
      Group.Homomorphism.Law.inversion.

Example algebra_all_delivers_ring_homomorphism_negation
  : forall (A : Type) (B : Type)
      (add : A -> A -> A) (zero : A) (negate : A -> A) (mul : A -> A -> A) (one : A)
      (add' : B -> B -> B) (zero' : B) (negate' : B -> B) (mul' : B -> B -> B) (one' : B)
      (f : A -> B),
      Ring add zero negate mul one -> Ring add' zero' negate' mul' one'
      -> Ring.Homomorphism add zero negate mul one add' zero' negate' mul' one' f
      -> forall (x : A), f (negate x) = negate' (f x)
  := fun (A : Type) (B : Type)
      (add : A -> A -> A) (zero : A) (negate : A -> A) (mul : A -> A -> A) (one : A)
      (add' : B -> B -> B) (zero' : B) (negate' : B -> B) (mul' : B -> B -> B) (one' : B)
      (f : A -> B) (r : Ring add zero negate mul one) (r' : Ring add' zero' negate' mul' one')
      (h : Ring.Homomorphism add zero negate mul one add' zero' negate' mul' one' f) .
      Ring.Homomorphism.Law.negation.

Example algebra_all_delivers_field_semifield
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (inverse : A -> A),
      Field add zero negate mul one inverse -> Semi.Field add zero mul one inverse
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (inverse : A -> A)
      (f : Field add zero negate mul one inverse) . _.

Example algebra_all_delivers_semifield_inversion_symmetry
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (inverse : A -> A),
      Semi.Field add zero mul one inverse
      -> forall (x : A), ~ (x = zero) -> mul (inverse x) x = one
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (inverse : A -> A) (f : Semi.Field add zero mul one inverse) .
      Semi.Field.Law.inversion.symmetry.

Example algebra_all_delivers_semifield_integrality
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (inverse : A -> A),
      Semi.Field add zero mul one inverse
      -> (forall (x : A), x = zero \/ ~ (x = zero))
      -> forall (x : A) (y : A), mul x y = zero -> x = zero \/ y = zero
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (inverse : A -> A) (f : Semi.Field add zero mul one inverse) .
      Semi.Field.Law.integrality.

Example algebra_all_delivers_semiring_homomorphism_identity
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A),
      Semi.Ring.Homomorphism add zero mul one add zero mul one (\identity)
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A) .
      Semi.Ring.Homomorphism.Law.identity.

Example algebra_all_delivers_semiring_homomorphism_composition
  : forall (A : Type) (B : Type) (C : Type)
      (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (add' : B -> B -> B) (zero' : B) (mul' : B -> B -> B) (one' : B)
      (add'' : C -> C -> C) (zero'' : C) (mul'' : C -> C -> C) (one'' : C)
      (f : A -> B) (g : B -> C),
      Semi.Ring.Homomorphism add zero mul one add' zero' mul' one' f
      -> Semi.Ring.Homomorphism add' zero' mul' one' add'' zero'' mul'' one'' g
      -> Semi.Ring.Homomorphism add zero mul one add'' zero'' mul'' one'' (g \compose f)
  := fun (A : Type) (B : Type) (C : Type)
      (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (add' : B -> B -> B) (zero' : B) (mul' : B -> B -> B) (one' : B)
      (add'' : C -> C -> C) (zero'' : C) (mul'' : C -> C -> C) (one'' : C)
      (f : A -> B) (g : B -> C) .
      Semi.Ring.Homomorphism.Law.composition.

Example algebra_all_delivers_semiring_conical_semiring
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A),
      Semi.Ring.Conical add zero mul one -> Semi.Ring add zero mul one
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (c : Semi.Ring.Conical add zero mul one) .
      Semi.Ring.Conical.semi_ring.

Example algebra_all_delivers_semiring_conical_conicality
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A),
      Semi.Ring.Conical add zero mul one
      -> forall (x : A) (y : A), add x y = zero -> x = zero /\ y = zero
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (c : Semi.Ring.Conical add zero mul one) .
      Semi.Ring.Conical.conicality.

Example algebra_all_delivers_semiring_integral_semiring
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A),
      Semi.Ring.Integral add zero mul one -> Semi.Ring add zero mul one
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (i : Semi.Ring.Integral add zero mul one) .
      Semi.Ring.Integral.semi_ring.

Example algebra_all_delivers_semiring_integral_integrality
  : forall (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A),
      Semi.Ring.Integral add zero mul one
      -> forall (x : A) (y : A), mul x y = zero -> x = zero \/ y = zero
  := fun (A : Type) (add : A -> A -> A) (zero : A) (mul : A -> A -> A) (one : A)
      (i : Semi.Ring.Integral add zero mul one) .
      Semi.Ring.Integral.integrality.

Example algebra_all_delivers_ring_semiring
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one)
      (w : A) (x : A) (y : A) (z : A),
      mul (add w x) (add y z) = add (add (mul w y) (mul w z)) (add (mul x y) (mul x z))
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Semi.Ring.Law.expansion.

Example algebra_all_delivers_ring_annihilation
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A),
      mul zero x = zero /\ mul x zero = zero
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.annihilativity.

Example algebra_all_delivers_ring_triviality
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A),
      one = zero -> x = zero
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.triviality.

Example algebra_all_delivers_ring_multiplication_left_negation
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A) (y : A),
      mul (negate x) y = negate (mul x y)
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.multiplication.left.negation.

Example algebra_all_delivers_ring_multiplication_right_negation
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A) (y : A),
      mul x (negate y) = negate (mul x y)
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.multiplication.right.negation.

Example algebra_all_delivers_ring_multiplication_distributivity_over_difference
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one)
      (x : A) (y : A) (z : A),
      mul x (add y (negate z)) = add (mul x y) (negate (mul x z))
      /\ mul (add y (negate z)) x = add (mul y x) (negate (mul z x))
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.multiplication.distributivity.over.difference.

Example algebra_all_delivers_ring_multiplication_negation_double
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A) (y : A),
      mul (negate x) (negate y) = mul x y
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.multiplication.negation.double.

Example algebra_all_delivers_ring_multiplication_negation_identity
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one),
      mul (negate one) (negate one) = one
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.multiplication.negation.identity.

Example algebra_all_delivers_ring_negation_specification_left
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A),
      negate x = mul (negate one) x
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.negation.specification.left.

Example algebra_all_delivers_ring_negation_specification_right
  : forall (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) (x : A),
      negate x = mul x (negate one)
  := fun (A : Type) (add : A -> A -> A) (zero : A) (negate : A -> A)
      (mul : A -> A -> A) (one : A) (r : Ring add zero negate mul one) .
      Ring.Law.negation.specification.right.

Example algebra_all_delivers_tropical_semiring
  : forall (A : Type) (min : A -> A -> A) (plus : A -> A -> A) (zero : A),
      Semi.Group min -> Commutative min -> Monoid.Abelian plus zero -> Distributive plus min
      -> Semi.Ring (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity
          (Tropical.Semi.Ring.mul plus) (Tropical.Semi.Ring.Finite zero)
  := fun (A : Type) (min : A -> A -> A) (plus : A -> A -> A) (zero : A)
      (s : Semi.Group min) (c : Commutative min) (m : Monoid.Abelian plus zero)
      (d : Distributive plus min) .
      Tropical_Semi_Ring_semiring.

Example algebra_all_delivers_tropical_idempotent_semiring
  : forall (A : Type) (min : A -> A -> A) (plus : A -> A -> A) (zero : A),
      Semi.Group min -> Commutative min -> Idempotent min -> Monoid.Abelian plus zero
      -> Distributive plus min
      -> Semi.Ring.Idempotent (Tropical.Semi.Ring.add min) Tropical.Semi.Ring.Infinity
          (Tropical.Semi.Ring.mul plus) (Tropical.Semi.Ring.Finite zero)
  := fun (A : Type) (min : A -> A -> A) (plus : A -> A -> A) (zero : A)
      (s : Semi.Group min) (c : Commutative min) (i : Idempotent min)
      (m : Monoid.Abelian plus zero) (d : Distributive plus min) .
      Tropical_Semi_Ring_idempotent_semiring.

Example algebra_all_delivers_tropical_addition_conicality
  : forall (A : Type) (min : A -> A -> A) (x : Tropical.Semi.Ring A) (y : Tropical.Semi.Ring A),
      Tropical.Semi.Ring.add min x y = Tropical.Semi.Ring.Infinity
      -> x = Tropical.Semi.Ring.Infinity /\ y = Tropical.Semi.Ring.Infinity
  := fun (A : Type) (min : A -> A -> A) . Tropical.Semi.Ring.Law.addition.conicality.

Example algebra_all_delivers_tropical_multiplication_integrality
  : forall (A : Type) (plus : A -> A -> A) (x : Tropical.Semi.Ring A) (y : Tropical.Semi.Ring A),
      Tropical.Semi.Ring.mul plus x y = Tropical.Semi.Ring.Infinity
      -> x = Tropical.Semi.Ring.Infinity \/ y = Tropical.Semi.Ring.Infinity
  := fun (A : Type) (plus : A -> A -> A) . Tropical.Semi.Ring.Law.multiplication.integrality.

Example algebra_all_computes_projection_left_and_right
  : forall (A : Type) (a : A) (b : A), a \left b = a /\ a \right b = b
  := fun (A : Type) (a : A) (b : A) .
       Conjunction.introduction (Identity.reflexivity a) (Identity.reflexivity b).

Example algebra_all_delivers_projection_semi_groups
  : forall (A : Type), Semi.Group (@Projection.left A A) /\ Semi.Group (@Projection.right A A)
  := fun (A : Type) .
       Conjunction.introduction Projection.Law.left.semi.group Projection.Law.right.semi.group.

Example algebra_all_delivers_projection_left_idempotence
  : forall (A : Type) (a : A), a \left a = a
  := fun (A : Type) (a : A) . Projection.Law.left.idempotence a.
