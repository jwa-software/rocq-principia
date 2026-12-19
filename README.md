<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Principia
Library for Rocq

A general-purpose Rocq library in layers, under the logical root `Principia`.

---

## Why

- **A clean room.** Every definition, notation and proof is written from first principles. No definition or proof is taken from Rocq's standard library.
- **Names that say what they mean.** In Rocq's own library a law is called `plus_n_Sm` or `le_n_S`, and a reader has to learn each name before a proof can be read. In Principia a law is named in full English words that state it: `Nat0.addition.commutativity`, `List.Law.concatenation.right.identity`.
- **Proofs that read as logic is taught.** Rocq's usual tactics work backward: `apply` strips the goal layer by layer into the premises of a lemma, the reverse of a derivation in a logic course. Principia's tactics go forward, from what is known to what follows, under the names logic gives them: `modus ponens`, `modus tollens`, the syllogisms. `apply` does not exist in Principia.

---

## Features

- **Layers.** The library is a stack of theories, each depending only on the ones below it: `Tactic`, `Core`, `Algebra`, etc. Import one with `From Principia Require Import <Layer>.All`, or all but `Axioms` with `From Principia Require Import All`.
- **No prelude.** Every theory is built with `-noinit`, so a file sees only what it requires by name. The compiled plugins it uses are Rocq's own: Ltac2, and the reader of number and string literals.
- **A tactic language of its own.** Rocq's own tactics are not loaded: a proof is written with the tactics the library declares in their place. No step turns the goal into the premises of a lemma. A tactic refuses a step that would change nothing.
- **Constructive by default.** The excluded middle lives in `Axioms`, which no other layer depends on. Everything else is closed under `Print Assumptions`, and `make test` checks it for every module.
- **Numbers that prove and numbers that compute.** The unary types, such as `Nat0` and `Integer`, carry the laws; the binary types, such as `Nat0.Fast` and `Bin.Signed`, compute. The tactic `mutatis mutandis` moves a law from the first to the second.
- **Extraction to OCaml.** The library is extracted, and `make test` runs the extracted code.

A derivation by modus ponens, a law of the library used by its name, and a derivation written out as a chain:

```
From Principia Require Import All.

Theorem chaining
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B) -> (B -> C) -> A -> C.
Proof.
  intros A B C f g a.
  modus ponens &f, &a |- b.
  modus ponens &g, &b |- c.
  ipso &c.
Qed.

Theorem regrouping
  : forall (a : Nat0) (b : Nat0) (c : Nat0), ((a + b) + c = (b + a) + c)%n0.
Proof.
  intros a b c.
  leibniz (Nat0.addition.commutativity &a &b) in |- *.
  quod idem est.
Qed.

Theorem rotating
  : forall (a : Nat0) (b : Nat0) (c : Nat0), ((a + b) + c = c + (b + a))%n0.
Proof.
  intros a b c.
  euclid ((&a + &b) + &c)%n0
    = ((&b + &a) + &c)%n0   per Nat0.addition.commutativity &a &b
    = (&c + (&b + &a))%n0   per Nat0.addition.commutativity (&b + &a)%n0 &c.
Qed.
```

---

## Requirements

Rocq 9.3 (the opam package `rocq-core`), dune 3.21 or later, and opam 2.2 or later.

---

## Usage

1. **Add the opam repository** of the releases to your switch, once:

   ```
   opam repository add jwa-software git+https://github.com/jwa-software/opam-repository.git
   ```

2. **Install the library**, the newest version or one named by its number as `rocq-principia.<version>`:

   ```
   opam install rocq-principia
   ```

3. **Import a layer** in a file compiled with `-noinit`:

   ```
   From Principia Require Import Types.All.
   ```

[Usage](docs/usage.md) shows the dune stanza of a project that depends on Principia.

---

## Verification

To build Principia from this repository and run its tests, in an opam switch that holds Rocq 9.3:

```
make deps
make
make test
```

| Command | What it does |
|:---|:---|
| `make deps` | Installs the dependencies into the active switch. |
| `make` | Compiles every layer, the test suite and the extraction to OCaml. Silent on success. |
| `make test` | Runs the extracted OCaml on known values. Has `rocqchk`, the checker that Rocq ships apart from its compiler, check every compiled proof again, and checks that no layer but `Axioms` holds an axiom. |
| `make clean` | Deletes `_build/`. |

[Development](docs/development.md) starts from a fresh opam installation, lists the remaining commands and describes the test suite.

---

## Versions

Below 1.0, a change of the second number marks a breaking change. [Changelog](CHANGELOG.md) lists what each version adds, changes and removes.

---

## License

Principia is licensed under the **PolyForm Noncommercial License 1.0.0** ([`LICENSE`](LICENSE)), and is available under a **commercial license** ([`COMMERCIAL.md`](COMMERCIAL.md)).

- **Free for any noncommercial purpose:** research, teaching, study and personal projects, and any use by an educational institution or a public research organization, whatever its funding. You may change Principia and build on it, and your own work may take any license; the part of Principia in it keeps these terms and the `Required Notice:` line at the top of [`LICENSE`](LICENSE).
- **Commercial use needs a commercial license.** Write to [licensing@junzhewang.de](mailto:licensing@junzhewang.de).
- **Contributions are accepted under the [Contributor License Agreement](CLA.md)**, agreed to by ticking its box in the pull request, so that they can be part of both licenses. [Contributing](CONTRIBUTING.md) gives the steps of a contribution.

---

## Documentation

- [Usage](docs/usage.md): the library in a project of your own.
- [Layout](docs/layout.md): the layers and what each depends on.
- [Notation](docs/notation.md): why the code writes `\Conjunction` and `\forall` for `/\` and `forall`, and how an editor shows them as symbols.
- [Style](STYLE.md): how a definition, a proof and a comment are written.
- [The tactic language](docs/tactic.md): the tactics that take the place of Rocq's own.
- [Algebra](docs/algebra.md): the algebraic classes, `Magma`, `Monoid`, `Ring`, etc.
- [Relations](docs/relations.md): the properties of a relation, well-founded relations, and from there the orders and the lattices.
- [Base types](docs/base.md): the types whose values can be listed, `Bool`, `Comparison`, etc.
- [Numbers](docs/numbers.md): the number types, their arithmetic and their literals.
- [Collections](docs/collections.md): lists, trees, sets, maps, etc.
- [Type formers](docs/former.md): the types built from other types, such as pairs and choices, and from there `Option` and `Result`.
- [Hash](docs/hash.md): a code for each value, read by `Hash` into a `Hasher`, and the polynomial hasher.
- [Coding](docs/coding.md): the encodings of values, and from there the machine units, text, the calendar and JSON.
- [Language](docs/language.md): languages as data, and from there the lambda calculus, Imp and Imp with pointers.
- [Extraction](docs/extraction.md): the library extracted to OCaml.
- [Development](docs/development.md): the maintenance commands and the test suite.

---

*Last revision: 2026-12-18*
