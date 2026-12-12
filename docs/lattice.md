<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Lattice

A lattice is an order in which any two values have a greatest value below both, their **meet**, and a least value above both, their **join**. `theories/Relation/Lattice.v` states it as a class over a preorder, read under `Lattice`, with the bounded, the distributive and the complete lattices beside it.

- **The order, the meet and the join are parameters.** A class names them; it does not compute them. So one type can carry two lattices: `Nat0` is a lattice under `<=` with `Ordered.min` and `Ordered.max`, and under `Nat0.Divides` with `Nat0.gcd` and `Nat0.lcm`.
- **A class is a proposition, and its fields are its laws.** A field is written behind the name of its class: `Lattice.infimum`, `Lattice.Bounded.Below.bottom`.
- **The laws that follow from a class stand in that file**, in its module `Law`. `Search _ inside Lattice.` lists them, and `Print Instances Lattice.` lists the lattices the library declares.

`From Principia Require Import Relation.Lattice` brings the classes and their laws, and `Relation.All` exports it. The examples are in `Nat0`, under the key `%n0`, and in `Bool`.

---

## Lattice

- **The problem.** The smaller of two numbers, the `\and` of two booleans, the intersection of two sets and the greatest common divisor of two numbers are one idea: the greatest value below both. Each has the same laws, commutativity, associativity, absorption, and each would otherwise prove them again.
- **The class.** `Lattice le meet join` has three fields:
  - `Lattice.pre_order`, an `Order.Pre le`: `le` is reflexive and transitive. See [Order](order.md).
  - `Lattice.infimum`: `le c (meet a b) \Biconditional (le c a \Conjunction le c b)`. `meet a b` is below `a` and `b`, and above everything that is below both.
  - `Lattice.supremum`: `le (join a b) c \Biconditional (le a c \Conjunction le b c)`, the same for `join` from above.
- **Why a preorder.** A partial order also asks that two values each below the other be equal. That fails on sets known by a proposition: `Menge.Predicate.intersection s t` and `Menge.Predicate.intersection t s` hold the same members, so each is included in the other, but they are two functions and so two values. A class over a partial order could not take the inclusion of such sets at all.
- **Equivalence instead of equality.** `Lattice.Equivalent a b` says that each of `a` and `b` is below the other. Every law of a lattice that would be an equation is stated with it: `Lattice.Law.meeting.commutativity a b` proves `Lattice.Equivalent (meet a b) (meet b a)`, which holds on every lattice, sets included.
- **Back to an equation.** Where the order is a partial order, `Lattice.Law.equivalence.antisymmetry` turns `Lattice.Equivalent a b` into `a = b`. Over a partial order the meet and the join are also a `Semi.Group`, a `Commutative` and an `Idempotent` of [Algebra](algebra.md), and together an `Absorptive meet join`, by the instance `Lattice_meet_join_absorptive`.

---

## The notations

- **`[=` is the order.** `(a [= b)%lattice` is `le a b` of the lattice found for the type of `a`: on `Nat0` it is `a <= b`, and on `Bool` it is `a = true -> b = true`.
- **`[[` is the strict order.** `(a [[ b)%lattice` is `a [= b \Conjunction (\neg (b [= a))`.
- **The scope is delimited, not opened.** Both live under the key `%lattice`, so they never take the place of another notation.
- **`meet`, `join` and `Equivalent` have no notation.** They are written as the type writes them: `\min`, `\and`, `Lattice.Equivalent a b`.

---

## The lattice of a type

- **Every ordered type is a lattice**, with its `min` as the meet and its `max` as the join.
- **`Bool` is one**, with `\and` and `\or`.
- **The sets are lattices under inclusion**, with their intersection and their union.
- **A multiset's join is not its union.** `Multiset.union` adds the counts of an element, and `Multiset.supremum` takes the greater one, and so do `Multiset.Avl` and `Multiset.Ordered`. The supremum is the join of the inclusion of multisets.
- **Divisibility is a theorem, not an instance.** `Nat0.Law.lattice.divisibility` proves `Lattice Nat0.Divides Nat0.gcd Nat0.lcm`. It is never registered, so `[=` on `Nat0` always means `<=`, and a proof names the theorem where it wants divisibility.

---

## Passing the divisibility lattice

A law of a lattice takes the lattice as an implicit argument named `L`. To use divisibility:

1. **Name the theorem in the law.** `Lattice.Law.meeting.absorption (L := Nat0.Law.lattice.divisibility) a b` proves that `Nat0.gcd a (Nat0.lcm a b)` and `a` are equivalent under divisibility. A statement that leaves `L` out finds the lattice of `<=` instead.
2. **Name it again where the equivalence is used.** `Lattice.Law.equivalence.antisymmetry (L := Nat0.Law.lattice.divisibility)` takes that equivalence; its partial order is found by search.
3. **Read the equation.** The two together prove `Nat0.gcd a (Nat0.lcm a b) = a`.

```
From Principia Require Import Types.All.

Definition absorption_of_divisors
  : \forall (a : \Nat0) (b : \Nat0), Nat0.gcd a (Nat0.lcm a b) = a
  := \fun (a : \Nat0) (b : \Nat0) .
      Lattice.Law.equivalence.antisymmetry (L := Nat0.Law.lattice.divisibility)
        (Nat0.gcd a (Nat0.lcm a b)) a
        (Lattice.Law.meeting.absorption (L := Nat0.Law.lattice.divisibility) a b).

Definition absorption_of_numbers
  : \forall (m : \Nat0) (n : \Nat0), \min m (\max m n) = m
  := \fun (m : \Nat0) (n : \Nat0) .
      Lattice.Law.equivalence.antisymmetry (\min m (\max m n)) m
        (Lattice.Law.meeting.absorption m n).
```

`absorption_of_numbers` is the same law with nothing named: the lattice of `<=` is found by search.

---

## Lattice.Bounded

- **The problem.** Some lattices have a value below every other: `false` among the booleans, `0` among the numbers under `<=`, the empty set among the sets. Some have one above every other: `true`, or `0` under divisibility, since every number divides `0`. A proof about such a value needs its laws: `a \and false` is `false`, and `a \or false` is `a`.
- **The classes.**
  - `Lattice.Bounded.Below le meet join bottom` holds `Lattice le meet join` and adds `Lattice.Bounded.Below.bottom`: `le bottom a` for every `a`.
  - `Lattice.Bounded.Above le meet join top` holds `Lattice le meet join` and adds `Lattice.Bounded.Above.top`: `le a top` for every `a`.
  - `Lattice.Bounded le meet join bottom top` holds both.
- **What it does not say.** That a bound exists. `Nat0` under `<=` has no greatest number, and the sets have no greatest set, so they are bounded below only.

---

## Lattice.Distributive

- **The problem.** `a \and (b \or c)` is `(a \and b) \or (a \and c)`, and `\min a (\max b c)` is `\max (\min a b) (\min a c)`. Not every lattice has this law, so it is a class of its own.
- **The class.** `Lattice.Distributive le meet join` holds `Lattice le meet join` and adds `Lattice.Distributive.distributivity`: `Lattice.Equivalent (meet a (join b c)) (join (meet a b) (meet a c))`. That `join` distributes over `meet` is proved from it, so an instance gives one law and gets both.
- **What it does not say.** That the lattice is bounded. `Nat0` under `<=` is distributive and has no greatest number: the two kinds are independent.

---

## Sets given by a predicate

- **The problem.** `Menge.Ordered` keeps its elements in a tree, so it is finite. The even numbers, or the numbers a rule reaches, fit in no tree: such a set is known only by the proposition its members satisfy.
- **The type.** `Menge.Predicate A`, in `theories/Types/Collection/Menge/Predicate.v`, is `A -> \Prop`. It is a definition that unfolds, so a predicate is a set as it stands: `\fun (n : \Nat0) . n = 0%n0` is the set that holds `0`. `Menge.Predicate.Contains a s` is `s a`, and `Menge.Predicate.Included`, `Menge.Predicate.intersection` and `Menge.Predicate.union` are its order, its meet and its join.
- **Equivalent, not equal.** `Menge.Predicate.intersection s t` and `Menge.Predicate.intersection t s` have the same members, so they are `Lattice.Equivalent`. They are two functions, and the library proves no two functions equal from their values, so the order is a preorder.

---

## Lattice.Complete

- **The problem.** A lattice gives the meet and the join of two values, and so of any finite set. Some arguments need them for every set, infinite ones included: the least fixed point of the next section is the meet of an infinite set.
- **A bound of a set.** A set is written here as `A -> \Prop`.
  - `Lattice.Infimum S m`: for every `c`, `c [= m \Biconditional (\forall a, S a -> c [= a)`. `m` is a greatest lower bound of `S`.
  - `Lattice.Supremum S m`: for every `c`, `m [= c \Biconditional (\forall a, S a -> a [= c)`, a least upper bound.
  - Under a preorder, two infima of one set are equivalent but may be two values, hence "a" bound and not "the" bound.
- **The class.** `Lattice.Complete le meet join` holds `Lattice le meet join` and adds two fields:
  - `Lattice.Complete.infimum`: `\forall S, \forsome m, Lattice.Infimum S m`.
  - `Lattice.Complete.supremum`: `\forall S, \forsome m, Lattice.Supremum S m`.
- **Existence, not an operation.** The class says that the bounds exist; nothing computes them, since a set given by a predicate cannot be searched. A proof takes one out of the `forsome` and works with what `Lattice.Infimum` says of it.
- **Complete without an axiom.** The sets given by a predicate are a complete lattice: the infimum of a set of sets holds the elements in every member.
- **Complete only classically.** The infimum of a set of booleans is `false` exactly when `false` is in the set, and no constructive proof can ask that of an arbitrary set. `Bool`, and divisibility on `Nat0`, are complete lattices by the excluded middle, so they are theorems of the layer of axioms, `Classical.Law.completeness.bool` and `Classical.Law.completeness.nat0.divisibility`, and never instances. A proof passes them by name, as it passes `Nat0.Law.lattice.divisibility`.
- **What it does not say.** That the lattice is bounded or distributive: `Lattice.Complete` holds neither class.

---

## The Knaster-Tarski theorem

- **The problem.** A set defined by a rule, such as "`0` is in it, and so is the successor of each member", is the smallest set that the rule adds nothing to: the least fixed point of the map that applies the rule once. The Knaster-Tarski fixed-point theorem says that such a point exists whenever the map keeps the order.
- **The definitions.** Both are read through the lattice found for the type, as `[=` is.
  - `Lattice.Monotone f`: `a [= b -> f a [= f b` for every `a` and `b`.
  - `Lattice.Fixed f x`: `Lattice.Equivalent (f x) x`. Under a preorder a fixed point is one up to equivalence.
- **The theorems.** Each takes a monotone `f` on a complete lattice, its class argument named `C`:
  - `Lattice.Complete.Law.Knaster.Tarski.minimum`: `\forsome x, Lattice.Fixed f x \Conjunction (\forall y, Lattice.Fixed f y -> x [= y)`, a least fixed point.
  - `Lattice.Complete.Law.Knaster.Tarski.maximum`: `\forsome x, Lattice.Fixed f x \Conjunction (\forall y, Lattice.Fixed f y -> y [= x)`, a greatest fixed point.
- **Constructive.** The proofs use the order and the bound the class gives, nothing more, so on `Menge.Predicate` the least fixed point comes without an axiom.
- **In a proof.** The rule above, on sets of `Nat0`:

```
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Collection.All.
From Principia Require Import Types.Typeclass.All.

Definition rule
  : Menge.Predicate \Nat0 -> Menge.Predicate \Nat0
  := \fun (s : Menge.Predicate \Nat0) .
      Menge.Predicate.union
        (\fun (n : \Nat0) . n = 0%n0)
        (\fun (n : \Nat0) . \forsome (m : \Nat0), Menge.Predicate.Contains m s \Conjunction n = (\increment m)).
```

1. **Prove `Lattice.Monotone rule`.** If `s` is included in `t`, a successor of a member of `s` is a successor of a member of `t`.
2. **Apply the theorem.** `Lattice.Complete.Law.Knaster.Tarski.minimum rule` takes that proof and gives an `x` with `Lattice.Fixed rule x`, least among the fixed points; the complete lattice of `Menge.Predicate Nat0` is found by search.
3. **Use the fixed point.** `Lattice.Fixed rule x` holds `rule x [= x`: `0` is in `x`, and so is the successor of each member. Induction on the number then shows that `x` holds every number, and the infimum is never computed.

---

*Last revision: 2026-12-12*
