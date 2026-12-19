<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Usage

How to install Principia, compile a file against it, write a first proof, and find the law a proof needs.

---

## 1. Install

The opam package is **`rocq-principia`**; its logical root is `Principia`. The releases are in the opam repository [`jwa-software/opam-repository`](https://github.com/jwa-software/opam-repository), not in the default one. Add it to your switch once, then install the library:

```
opam repository add jwa-software git+https://github.com/jwa-software/opam-repository.git
opam install rocq-principia
```

- **A version of your choice** is installed by its number, as `rocq-principia.<version>`.
- **An opam package of your own** depends on a version with `depends: [ "rocq-principia" {= "<version>"} ]`.
- **The versions**, each with its commit and license, are listed in that repository's README.
- **To follow `main`** instead of a release, pin it: `opam pin add rocq-principia git+https://github.com/jwa-software/rocq-principia.git`.

---

## 2. Compile a file

**Without dune**, the installed library needs one flag:

```
rocq compile -noinit <file>.v
```

**With dune**, in a project whose `dune-project` declares `(using rocq 0.11)`, the theory lists `Ltac2`, the layer it imports and every layer below that one, and passes the same flag:

```
(rocq.theory
 (name my_theory)
 (theories
  Ltac2
  Principia
  Principia.Tactic
  Principia.Core
  Principia.Algebra
  Principia.Relation
  Principia.Types
  Principia.Coding)
 (flags :standard -noinit))
```

- **This list serves `From Principia Require Import All`.** A theory that imports less lists less: for `Types.All`, the list ends at `Principia.Types` and leaves out `Principia`. [Layout](layout.md) gives what each layer depends on.
- **Classical logic is a layer of its own**, `Principia.Axioms`, which no other layer depends on. A theory that uses it lists `Principia.Axioms` beside the layers it depends on.
- **Keep `-noinit`.** Without it Rocq's prelude is loaded beside the library, and the two declare overlapping notations.

---

## 3. Write a first proof

This file proves the commutativity of `Nat0` addition from the library's own law, and checks that `U8` addition wraps:

```
From Principia Require Import Coding.All.

Theorem commutation
  : \forall (m : \Nat0) (n : \Nat0), m \add n = n \add m.
Proof.
  intros m n.
  ipso (Nat0.Law.addition.commutativity m n).
Qed.

Theorem wrapping
  : (200 \add 100 = 44)%u8.
Proof.
  quod idem est.
Qed.
```

What differs from a file written against Rocq's own library:

- **The tactics are the library's.** `ipso` closes a goal with a term that proves it, where Rocq writes `exact`; Rocq's own tactics are not loaded. See [The tactic language](tactic.md).
- **Principia writes context names bare unless they also name globals.** Here `m` and `n` are the names that `intros` introduced. If a global named `m` were in scope, the proof would write `&m` for the local variable. The tactics accept either spelling by default.
- **A key says whose notation is meant.** Under `%n0` the numbers and `+` are those of `Nat0`, under `%u8` those of `U8`. See [Numbers](numbers.md) and [Machine units](machine.md).

---

## 4. Find a law

**A law's name says what it states**, from the type down: `Nat0.Law.addition.commutativity`, `List.Law.concatenation.right.identity`. The first part is the type, the next the operation as a noun (`add` gives `addition`), and the last the property.

Rocq's own commands search the library:

```
Search "commutativity" inside Nat0.Law.addition.
Search (_ \add _ = _ \add _).
Check Nat0.Law.addition.commutativity.
Print Assumptions commutation.
```

- **`Search "<word>" inside <module>`** lists the laws of a module whose name holds the word.
- **`Search (<pattern>)`** lists the laws whose statement holds the pattern, each `_` standing for any term. An answer prints the operation by its name, `Nat0.add m n` for `m + n`.
- **`Check <name>`** prints the statement of one law.
- **`Print Assumptions <name>`** lists the axioms a proof rests on, and answers `Closed under the global context` when there are none.

The guides listed in the [README](../README.md#documentation) describe each part of the library.

---

## 5. Common errors

| Message | Cause | What to do |
|:---|:---|:---|
| `Error: Unbound value exact` | A tactic of Rocq, which the library does not load | Write the library's tactic, here `ipso`: see [The tactic language](tactic.md) |
| `Warning: Hiding binding of key list to list_scope` | The file is compiled without `-noinit` | Pass `-noinit`, as in step 2 |
| `Error: Cannot load Principia.Algebra.All: no physical path bound to Principia.Algebra` | The dune theory leaves out a layer below the one it imports | List that layer under `(theories ...)`, as in step 2 |

---

*Last revision: 2026-12-19*
