<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Relations

`Principia.Relation` holds the classes that name what a relation does, such as `Reflexive` and `Transitive`, and the means to define a function by going down a well-founded relation, `WF`.

- **A relation is a function into `Prop`.** `R : A -> A -> \Prop` takes two values, and `R x y` is the proposition that they are related: `Nat0.LessThan 3 5`, written `(3 < 5)%n0`.
- **A class is about a relation, not about a type.** `<` and `<=` on `Nat0` are two relations, with different properties.
- **A class is a proposition, and its field is its law.** A field is written behind the name of its class and gives the law for the relation of the goal: `Transitive.transitivity l m n`, `Total.totality m n`.
- **A single property has no instance of its own.** Each is held by a larger class: `Equivalence` for `=` and `<->`, the classes of [Order](order.md) for the `<` and `<=` of an ordered type, and the preorder of a [Lattice](lattice.md) for its order. A proof still asks for one property alone: `Transitive.transitivity` at `<` on `Nat0` is found through them.
- **The laws that follow from a class stand in its file**, in its module `Law`: those of `WF`, the well-founded relations, in `theories/Relation/WF.v`. `Search _ inside WF.Law.` lists them.

`From Principia Require Import Relation.All` brings the classes, and with them the orders of [Order](order.md) and the lattices of [Lattice](lattice.md), which are built from them. Each section below gives the problem a class answers, its field, and what it does not give. The examples are in `Nat0`, under the key `%n0`.

---

## Using a property in a proof

At a concrete relation, the instance is found from the goal. A law stated over the classes is proved once and holds of every relation that has them:

```
From Principia Require Import Relation.All.
From Principia Require Import Types.All.

Definition chain
  : \forall (l : \Nat0) (m : \Nat0) (n : \Nat0), (l < m -> m < n -> l < n)%n0
  := \fun (l : \Nat0) (m : \Nat0) (n : \Nat0) . Transitive.transitivity l m n.

Theorem meeting
  : \forall {A : \Universe} {R : A -> A -> \Prop} {S : Symmetric R} {T : Transitive R}
      (x : A) (y : A) (z : A),
      R x z -> R y z -> R x y.
Proof.
  intros A R S T x y z h1 h2.
  ipso (Transitive.transitivity &x &z &y &h1 (Symmetric.symmetry &y &z &h2)).
Qed.

Definition meeting_of_propositions
  : \forall (P : \Prop) (Q : \Prop) (C : \Prop), (P \Biconditional C) -> (Q \Biconditional C) -> (P \Biconditional Q)
  := \fun (P : \Prop) (Q : \Prop) (C : \Prop) . meeting P Q C.
```

`meeting` names no relation: two values related to a third are related to each other, under any relation that is symmetric and transitive. `meeting_of_propositions` is that proof at `<->`, both properties found through `Biconditional_equivalence`.

---

## Reflexive

- **The problem.** A proof often needs a value related to itself: `5 <= 5`, `x = x`. Not every relation gives that: `5 < 5` does not hold.
- **The class.** `Reflexive R` has one field, `Reflexive.reflexivity x`: `R x x`.
- **What it does not say.** Anything of two different values.

---

## Symmetric

- **The problem.** An equation is used in either direction: `a = b` gives `b = a`. A relation with a direction does not allow it: `3 <= 5` holds, and `5 <= 3` does not.
- **The class.** `Symmetric R` has one field, `Symmetric.symmetry x y`: `R x y -> R y x`.
- **What it does not say.** That a value is related to itself.

---

## Transitive

- **The problem.** Facts are chained: from `3 < 5` and `5 < 9` follows `3 < 9`, with no second look at `5`. Not every relation chains: `4` is one more than `3`, `5` is one more than `4`, and `5` is not one more than `3`.
- **The class.** `Transitive R` has one field, `Transitive.transitivity x y z`: `R x y -> R y z -> R x z`.
- **What it does not say.** That the chain can be read backward; that is `Symmetric`.

---

## Antisymmetric

- **The problem.** Two numbers are shown equal by two bounds: from `x <= y` and `y <= x` follows `x = y`. Not every relation allows it: `13` and `23` end in the same digit, each way round, and are two numbers.
- **The class.** `Antisymmetric R` has one field, `Antisymmetric.antisymmetry x y`: `R x y -> R y x -> x = y`.
- **What it does not say.** That two values are related at all; that is `Total`.

---

## Irreflexive

- **The problem.** Under a strict order nothing is below itself: `5 < 5` never holds. A proof that reaches `x < x` has reached a contradiction, and needs the law that says so.
- **The class.** `Irreflexive R` has one field, `Irreflexive.irreflexivity x`: `\neg R x x`.
- **In a proof.** With `h : n < n` in the context, `ex (Irreflexive.irreflexivity n h) quodlibet` closes any goal.
- **What it does not say.** A relation that is not reflexive is not thereby irreflexive. `m \add n = 4` relates `2` to itself and does not relate `1` to itself, so it is neither.

---

## Total

- **The problem.** A proof splits in two cases on how two numbers compare: `x <= y`, or `y <= x`. The split is complete only when one of the two always holds. For "divides" it does not: `2` does not divide `3`, and `3` does not divide `2`.
- **The class.** `Total R` has one field, `Total.totality x y`: `R x y \Disjunction R y x`.
- **In a proof.** `match (Total.totality m n) with | h | h end` gives the two cases, each with its `h`.
- **What it does not say.** Which of the two holds. The field is a proposition and decides nothing; `Ordered.precedes` is the test that computes the answer. Both sides hold when `x` is `y`.

---

## Trichotomous

- **The problem.** Under a strict order two numbers compare in one of three ways: `x < y`, `x = y`, or `y < x`. A proof by cases needs the three to cover every pair.
- **The class.** `Trichotomous R` has one field, `Trichotomous.trichotomy x y`: `R x y \Disjunction x = y \Disjunction R y x`.
- **In a proof.** `match (Trichotomous.trichotomy m n) with | below | rest end` gives the first case and the two others together, and a second `match` on `rest` separates them.
- **What it does not say.** That only one of the three holds. For a strict order that follows from `Irreflexive` and `Transitive`, not from this class.

---

## Equivalence

- **The problem.** Some relations behave as `=` does without being it: `P \Biconditional Q` says two propositions hold together. A proof uses such a relation in either direction and chains it, so it needs the three laws at once.
- **The class.** `Equivalence R` holds `Reflexive R`, `Symmetric R` and `Transitive R`, and adds no field: from the one instance a proof reads `Reflexive.reflexivity`, `Symmetric.symmetry` and `Transitive.transitivity`. The library declares it for `=` at every type, for `<->`, etc.
- **What it does not say.** That a value may stand for an equivalent one inside a term. `leibniz` rewrites with `=` alone.

---

## WF (well-founded)

- **The problem.** Rocq accepts a recursive function only when each call goes to a part of its argument. Euclid's algorithm goes from `(a, b)` to `(b, a \modulo b)`: the remainder is smaller than `b`, and is no part of it. "Smaller" has to be a reason to stop, and it is one exactly when no descent goes on for ever. From any `Nat0`, every descent `... < 2 < 5 < 9` ends at `0` or before; on `Integer`, `... < -3 < -2 < -1` never ends.
- **The class.** `WF` stands for well-founded. `WF R`, read "`R` is well-founded", has one field, `WF.accessibility`: every `x` is `Accessible R x`. Here `R y x` reads "`y` is below `x`", and `x` is accessible when every `y` below it is, which a value with nothing below it is for free. The library declares it for `<` on the natural numbers, and for the order of magnitudes on the signed ones.
- **In a definition.** `WF.recursion step x` builds a function from one step. The step, of type `Induction.Step R P`, answers at `x` from the answers below `x`: `\forall x, (\forall y, R y x -> P y) -> P x`. For Euclid's algorithm the step would answer `a` where `b` is `0`, and ask at `(b, a \modulo b)` otherwise.
- **In a proof.** `WF.Law.recursion.computation` turns a recursion into one step and the recursion below it, for a step that is `Induction.Step.Extensional`: one that gives the same answer whenever the answers below are the same.
- **What it does not say.** That a recursion on it computes. That depends on how the proof of accessibility is written, as below.

### Carrying a relation along a function

`Induced R f` puts `y` below `x` when `f y` is below `f x` under `R`, and `WF.induced.preservation` makes it well founded when `R` is. That is how `Integer` descends by magnitude: under `Induced (<)%n0 Integer.abs`, `2` is below `-3`, since `2 < 3`. Antisymmetry is not carried along: where `f x` is `f y`, a reflexive `R` relates `x` and `y` both ways though they differ.

### When a recursion computes

The recursion runs on the proof of accessibility, so it reduces only where that proof is transparent. The proofs for `<` on the natural numbers are written so, as is `WF.induced.preservation`, and all end in `Defined`: a descent on any of them, or on an order carried into one by `Induced`, reduces to its value. The facts about the order that a step passes down may stay opaque, since the recursion only hands them along.

- **The gcds run on fuel instead.** `Nat0.gcd` and `Nat0.Fast.gcd` recurse on fuel, an argument that shrinks at every call, so `Nat0.gcd 12 18` reduces to `6`.

### Well-founded recursion or fuel

Both define a function whose calls do not go to a part of its argument. They differ in what the definition carries and in how fast it computes.

| | Well-founded recursion | Fuel |
|:---|:---|:---|
| How it reads | `WF.recursion step x`: the step answers at `x` from the answers below `x` | an extra argument that shrinks at every call, beside the input |
| What a call needs | a proof that the new argument is below the old | nothing: the fuel is one less |
| When the fuel runs out | cannot happen | the function answers something, an error or a default, so a law has to say that the fuel given is enough (`Json.Law.interpretation.utf8.string.inexhaustibility`) |
| Its laws | `WF.Law.recursion.computation`, for a step that is extensional | each case of the function, by computation, and one law that more fuel gives the same answer |
| Computing in Rocq | slow: a descent over a degenerate tree of a thousand nodes takes about two minutes | in proportion to the number of calls |
| Running in OCaml | the proof is erased, and the function is a plain recursion | the same, with one more test at each call |

---

## Orders and lattices

The orders and the lattices are relations with several of these properties at once, and each has a guide of its own:

- **[Order](order.md)**: the kinds of order, from the preorder to the strict total order, the reflexive and the transitive closure of a relation, and `Ordered` and `Comparable`, through which a type gets its `<`, its `<=` and its test of equality.
- **[Lattice](lattice.md)**: an order with a meet and a join, the bounded, the distributive and the complete lattices, and the Knaster-Tarski theorem.

---

*Last revision: 2026-12-14*
