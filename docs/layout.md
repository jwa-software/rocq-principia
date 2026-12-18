<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Layout

Where the parts of the library are. The library lives under `theories/`, **one directory per layer**. Each layer:

- is one dune theory under the logical root `Principia`: `theories/Types/` is `Principia.Types`;
- has an umbrella module `All` that brings the whole layer: `From Principia Require Import Types.All`;
- lists `Ltac2` among its dependencies.

---

## The layers

| Layer | Holds | Depends on |
|:---|:---|:---|
| `Principia.Tactic` | The tactic language: the tactics that name no definition of the library | -- |
| `Principia.Core` | The notations, the connectives, equality, and the tactics that apply their laws | Tactic |
| `Principia.Algebra` | The algebraic structures, such as monoids and rings | Tactic, Core |
| `Principia.Relation` | The properties of relations, orders, lattices and well-founded relations | Tactic, Core, Algebra |
| `Principia.Types` | The types and their laws: numbers, collections, type formers, etc. | Tactic, Core, Algebra, Relation |
| `Principia.Coding` | The encodings of values: numbers of fixed width, text, dates, JSON, etc. | Tactic, Core, Algebra, Relation, Types |
| `Principia.Language` | Languages as data: the lambda calculus, its terms, their substitution, how they compute and their types; Imp, a small imperative language, how its programs run and its Hoare logic; Imp with pointers and its separation logic | Tactic, Core, Algebra, Relation, Types |
| `Principia.Axioms` | Classical logic | Tactic, Core, Algebra, Relation, Types |
| `Principia` | The module `All`, which brings every layer but `Axioms`: `From Principia Require Import All` | Every layer but Axioms |

---

## The layer of axioms

**`Axioms` is the only layer that may hold an axiom**, and no other layer depends on it. Everything else is therefore closed under `Print Assumptions`. `make test` checks both halves: what the compiled files assume has to be nothing outside `Axioms`, and the excluded middle alone inside it.

- **Import it by name** when a development needs classical logic: `From Principia Require Import Axioms.All`.
- **It holds the excluded middle**, `Classical.excluded.middle`, and the laws proved from it, such as `Classical.Law.Peirce` and `Classical.Law.negation.double.elimination`.
- **The tactic `dne`** applies the last of these, and exists only where `Axioms` is imported.
- **A proof says whether it is classical.** `Print Assumptions Classical.Law.Peirce` lists `Classical.excluded.middle`, and `Print Assumptions Negation.Law.triple.reduction` answers `Closed under the global context`.

---

## Groups inside a layer

A subdirectory of a layer groups related modules and **becomes a segment of the module path**: `theories/Core/Deduction/Conjunction.v` is `Principia.Core.Deduction.Conjunction`. A group may have an umbrella of its own, such as `From Principia Require Import Core.Deduction.All`, and may hold groups in turn.

| Group | Holds |
|:---|:---|
| `Core/Deduction/` | The connectives, such as `Conjunction` and `Negation`, with `Verum`, `Falsum` and `forsome` |
| `Core/Tactic/` | The tactics that apply the laws of `Core`, such as `symm` and `trans` |
| `Algebra/Semi/` | The semigroup and the semiring, `Semi.Group` and `Semi.Ring` |
| `Types/Base/` | The types whose values can be listed, such as `Bool` and `Comparison` |
| `Types/Collection/` | The containers: lists, trees, sets, maps, etc. |
| `Types/Derived/` | The operations derived from an algebraic structure, such as `Power` |
| `Types/Former/` | The types built from other types, such as `Option` and `Product` |
| `Types/Literal/` | What a number literal or a string literal is read into |
| `Types/Number/` | The number types, such as `Nat0` and `Integer`, with the binary ones under `Binary/` |
| `Types/Typeclass/` | The classes the types are instances of, such as `Ordered` and `Membership` |
| `Coding/Calendar/` | The months and the weekdays, with the dates under `Gregorian/` |
| `Coding/Machine/` | The units of fixed width: bits and bytes, with the words, the integers and the floating-point numbers in groups of their own |
| `Coding/Serialization/` | The formats a value is written in as text, such as JSON |
| `Coding/Structure/` | The structures a program knows by name, such as `Stack` and `Queue` |
| `Coding/Text/` | The characters and the strings, in ASCII and UTF-8 |

---

## Beside the layers

These directories stand beside `theories/` and are not part of the library: an opam installation leaves them out.

| Directory | Holds |
|:---|:---|
| `test/` | The guards of the library, one file per umbrella; see [Development](development.md#tests) |
| `extraction/` | The extraction of the library to OCaml and the test that runs it; see [Extraction](extraction.md) |

---

*Last revision: 2026-12-18*
