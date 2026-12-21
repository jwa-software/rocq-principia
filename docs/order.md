<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Order

An order is a relation that says which of two values comes first. `theories/Relation/Order.v` names the kinds of order as classes, read under `Order`, each built from the properties of [Relations](relations.md). `theories/Types/Typeclass/Ordered.v` holds `Ordered`, the class through which the data types get their orders.

- **An order comes in two forms.** `<=` admits equal values and `<` does not. `Order.Pre`, `Order.Partial` and `Order.Total` describe the one form, `Order.Partial.Strict` and `Order.Total.Strict` the other.
- **A name is the order and its adjectives.** `Order.Partial` is a partial order, and the strict form sits inside the other: `Order.Partial.Strict` is a strict partial order.
- **An order class adds no law.** Each is a name for properties held together, so each gives the fields of those properties: `Transitive.transitivity`, `Total.totality`.
- **`Ordered` is where the orders of the library come from.** One instance of it gives a type its `<`, its `<=`, and every order class.
- **The laws that follow from a class stand in its file**, in its module `Law`. `Search _ inside Order.` lists those of the order classes.

`From Principia Require Import Relation.Order` brings the order classes, and `Types.Typeclass.Ordered` brings `Ordered`. Each section below gives the problem a class answers, what it holds, and what it does not give. The examples are in `Nat0`, under the key `%n0`.

---

## Using an order in a proof

A law stated over an order class is proved once and holds of every order of that kind:

```
From Principia Require Import Coding.All.
From Principia Require Import Relation.All.

Theorem asymmetry
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Order.Partial.Strict R} (x : A) (y : A),
      R x y -> \neg R y x.
Proof.
  intros A R S x y forward.
  unfold (\neg _) in |- *.
  intro backward.
  ex (Irreflexive.irreflexivity x (Transitive.transitivity x y x forward backward))
    quodlibet.
Qed.

Definition asymmetry_of_numbers
  : \forall (m : \Nat0) (n : \Nat0), (m < n -> \neg (n < m))%n0
  := \fun (m : \Nat0) (n : \Nat0) . asymmetry m n.

Definition asymmetry_of_strings
  : \forall (s : Ascii.String) (t : Ascii.String), (s < t -> \neg (t < s))%a
  := \fun (s : Ascii.String) (t : Ascii.String) . asymmetry s t.
```

`asymmetry` names no type: from `x < y` and `y < x`, transitivity gives `x < x`, which irreflexivity refuses. `asymmetry_of_numbers` and `asymmetry_of_strings` are that proof at `Nat0` and at `Ascii.String`, the strict partial order of each found through its `Ordered` instance. The library states the same fact as `Order.Partial.Strict.Law.asymmetry`.

---

## Order.Pre

- **The problem.** Two values can each be below the other and still be two values. A `Menge` keeps its elements in a list in the order they came: `Menge.insert 1 (Menge.insert 2 \empty)` holds the list `1 :: 2 :: []` and `Menge.insert 2 (Menge.insert 1 \empty)` the list `2 :: 1 :: []`. They hold the same members, so each is included in the other, but they are two values. Inclusion is reflexive and transitive, and not antisymmetric.
- **The class.** `Order.Pre R` holds `Reflexive R` and `Transitive R`. Every `Order.Partial` holds one, and so does every [lattice](lattice.md), whose order is a preorder.
- **What it does not say.** That two values each below the other are equal; that is `Order.Partial`.

---

## Order.Partial

- **The problem.** Some values are comparable and some are not. `2` divides `6`, and neither of `2` and `3` divides the other. A proof about such a relation still chains facts and still closes `x = y` from two bounds; it needs a name for exactly that much.
- **The class.** `Order.Partial R` holds `Order.Pre R` and `Antisymmetric R`, so `Reflexive R` and `Transitive R` come through the preorder. "Divides" on `Nat0`, `Nat0.Proposition.Divides`, is one.
- **What it does not say.** That two values compare. `Nat0.Proposition.Divides` has no `Total` instance, so a proof by the two cases "`x` divides `y`, or `y` divides `x`" is not available.

---

## Order.Total

- **The problem.** On numbers, any two values compare: `x <= y`, or `y <= x`. Sorting a list and taking the greater of two values both rest on that, beside the laws of a partial order.
- **The class.** `Order.Total R` holds `Order.Partial R` and `Total R`. The `<=` of every type with an `Ordered` instance is one.
- **What it does not say.** Which of the two cases holds. That is a computation, and it is `Ordered`'s.

---

## Order.Partial.Strict

- **The problem.** "Before" leaves equal values out: nothing is before itself, and "before" still chains. An order stated in this form needs its own laws, since `<` is not reflexive.
- **The class.** `Order.Partial.Strict R` holds `Irreflexive R` and `Transitive R`. The `<` of every type with an `Ordered` instance is one.
- **What it does not say.** That two different values compare; that is `Order.Total.Strict`.

---

## Order.Total.Strict

- **The problem.** Two numbers stand in one of three ways: `x < y`, `x = y`, or `y < x`. A proof by those cases needs them to cover every pair.
- **The class.** `Order.Total.Strict R` holds `Order.Partial.Strict R` and `Trichotomous R`. The `<` of every type with an `Ordered` instance is one.
- **What it does not say.** Which of the cases holds; that again is `Ordered`'s.

---

## Closure.Reflexive

- **The problem.** A strict order gives `<`, and a proof keeps needing `<=` beside it: `n <= n` holds where `n < n` does not. Defining `<=` for each order and proving its laws there repeats one argument once per order.
- **The definition.** `Closure.Reflexive R x y`, in `theories/Relation/Closure/Reflexive.v`, is `R` with every value put below itself. It is an inductive proposition with two constructors: `Closure.Reflexive.Same e` from `e : x = y`, and `Closure.Reflexive.Step r` from `r : R x y`. A proof takes one apart by `match h with | Same e | Step r end`, and `Closure.Reflexive.Law.specification` states it as `x = y \Disjunction R x y`. Every ordered type defines its `<=` so: `Nat0.Proposition.LessThanOrEqualTo` is `Closure.Reflexive Nat0.Proposition.LessThan`.
- **What it gives.** The closure of a strict partial order is an `Order.Partial`, and the closure of a strict total order is an `Order.Total`, each by an instance. The laws that mix `<` and `<=`, such as `Closure.Reflexive.Law.left.absorption`, which gives `l < n` from `l <= m` and `m < n`, stand in the same file and serve every ordered type.
- **What it does not say.** That `R` is an order. Each law asks only for the properties of `R` it uses.

---

## Closure.Transitive

- **The definition.** `Closure.Transitive R x y`, in `theories/Relation/Closure/Transitive.v`, holds when `y` is reached from `x` in one step of `R` or more. It is an inductive proposition: `Closure.Transitive.Step` is one step, and `Closure.Transitive.Extension` a step followed by more.
- **With the reflexive closure.** `Closure.Reflexive (Closure.Transitive R)` takes zero steps or more: `Graph.Directed.Proposition.Reachable` is this closure of the edges of a graph.

---

## Ordered

- **The problem.** The order classes are propositions: they state that two values compare, and compute nothing. A program has to decide: `3 \precedes 5` answers `true`. The answer and the proposition must agree, or a proof about `<` says nothing about what the program does.
- **The class.** `Ordered R` stands on the type's `Comparable` instance and adds a test for the relation `R`. It has five fields:
  - `Ordered.precedes : A -> A -> \Bool`, the test;
  - `Ordered.reflection`: `precedes m n = true \Biconditional R m n`, the test and the relation agree;
  - `Ordered.irreflexivity` and `Ordered.transitivity` of `R`;
  - `Ordered.trichotomy`: `R m n \Disjunction m = n \Disjunction R n m`, so every two values compare.
- **What an instance gives.** The `<=` of the type, which is `Closure.Reflexive R`; the tests built once on `precedes` for every ordered type: `Ordered.precedes_or_equal_to`, `Ordered.succeeds`, `Ordered.succeeds_or_equal_to`, and `Ordered.compare`, which answers `Comparison.Less`, `Comparison.Equal` or `Comparison.Greater` from `==` and `precedes`; and the `Ordered.min` and the `Ordered.max` of two values.
- **In a proof.** A computed answer becomes a proposition through the laws: `Ordered.reflection 3 5` states `(3 \precedes 5) = true \Biconditional 3 < 5`, and the left side holds by computation. `Ordered.Law.order.reflection` does the same for `precedes_or_equal_to` and `<=`.
- **Written as operations.** For every ordered type, `m <=> n` is `Ordered.compare m n`; `m \precedes n`, `m \precedes_or_equal_to n`, `m \succeeds n` and `m \succeeds_or_equal_to n` are the four tests, words because `<` and `<=` are the propositions; and `\max l m n` and `\min l m n` take the greatest and the least of two or more values. Each operation by itself is in parentheses, `(<=>)`, `(\precedes)`, `(\max)`. Rocq prints them so, and outside `Ordered.v` they are written only so: `(2 <=> 3)%n0` is `Comparison.Less`, `(\max 4 9 2)%n0` is `9%n0`.
- **What it does not say.** Anything of an order that is not total: `Nat0.Proposition.Divides` has no `Ordered` instance, since `2` and `3` do not compare. And a type built from others is ordered only through theirs: a list is ordered where its elements are, and so is `Menge.Ordered`, as the list of its elements; the other sorted containers, such as `Map.Avl`, have no order.

---

## Setoid and Comparable

- **The problem.** Not every type has an order, yet almost every type can say whether two of its values are the same. `Ordered` cannot serve a type with no order, so the test of equality has an interface of its own. And some types can say only whether two values are equivalent: a set kept as a list holds `{1, 2}` as `[1; 2]` or as `[2; 1]`, two values with the same elements.
- **`Setoid R`**, in `theories/Types/Typeclass/Setoid.v`, says that `R` is an equivalence: a relation that behaves as `=` does without having to be it, as `P \Biconditional Q` does on propositions. It holds `Reflexive R`, `Symmetric R` and `Transitive R`, so from the one instance a proof reads `Reflexive.reflexivity`, `Symmetric.symmetry` and `Transitive.transitivity`. The library declares it for `=` at every type, for `<->`, etc. It does not let a value stand for an equivalent one inside a term: `leibniz` rewrites with `=` alone.
- **`Setoid.Decidable R`**, in `theories/Types/Typeclass/Setoid/Decidable.v`, adds a test: `Setoid.Decidable.equal_to : A -> A -> \Bool` and `Setoid.Decidable.reflection`, `equal_to a b = true \Biconditional R a b`. Its laws are under `Setoid.Decidable.Law`: `equality.reflexivity`, `equality.symmetry`, `equality.transitivity`, `equality.refutation` and `inequality.reflection`.
- **`Comparable A`**, in `theories/Types/Typeclass/Comparable.v`, is `Setoid.Decidable (@Identity A)`: the decidable setoid whose equivalence is `=`. It is a name, not a class of its own, so an instance is written as a `Setoid.Decidable` record. Its laws are `Comparable.Law.equality.reflection`, `(a == b) = true \Biconditional a = b` with `=` written out, which `per reflexionem` takes for an equation, and `Comparable.Law.equality.injection`: an injective function keeps the answer of `==`.
- **One function for every type.** `a == b` is `Setoid.Decidable.equal_to a b` and finds the instance from the type of `a` and `b`: `true == true` is `true`, and `(3 == 5)%n0` is `false`. `a =/= b` is `Setoid.Decidable.not_equal_to a b`, its negation, with `Setoid.Decidable.Law.inequality.reflection`, `a =/= b = true \Biconditional \neg R a b`; `a = b` stays the proposition. By themselves they are `(==)` and `(=/=)`.
- **Equivalent or equal.** Only a `Comparable` instance turns `(a == b) = true` into `a = b`. For any other decidable setoid it gives `R a b` and nothing more, so a value cannot be replaced by an equivalent one.
- **`Ordered` stands on `Comparable`**: a type is ordered only once its equality is decided. A type with no order, such as `Bool` or `Json`, has `Comparable` alone.
- **A container asks its elements.** `List.equal_to tester` takes the test of the elements, and a container is comparable where its elements are.
- **What it does not say.** That equal means "the same to the reader". A `Map.Avl` is a decidable setoid but not `Comparable`: `m1 == m2` compares the pairs, yet one mapping can sit in two AVL trees of two shapes, which are two values; and a number literal is compared as it is written, so `007` and `7` differ as literals while the numbers they are read into are equal.

---

*Last revision: 2026-12-21*
