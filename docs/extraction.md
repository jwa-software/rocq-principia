<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Extraction

A definition proved correct in Rocq can be run outside it. Rocq's extraction turns the definitions into OCaml source, erases every proof, and leaves code that computes what the definitions compute. `extraction/` does this for the library and checks the result on every build.

- **The problem.** A proof is about a definition, and a program is run. Where the program is written again by hand in another language, the proof says nothing about what runs.
- **The library itself is unchanged.** `extraction/` stands outside `theories/`, and no theory imports it.
- **The output is generated, never committed.** `make` writes it under `_build/default/extraction/`, as it writes the `.vo` files.
- **The plugin comes with Rocq**, so the library keeps its builds without a prelude.

---

## What is extracted

`extraction/Extract.v` extracts the modules of `Types` and `Coding` that compute, such as `Nat0`, `List`, `Menge` and `Json`, into one OCaml module, `Principia`, in `Principia.ml` and `Principia.mli`. That file lists them.

- **What is left out** has no computation of its own: `Assert` is a proposition and erases entirely, and a class such as `Functor` or `Container` only names operations.

---

## What the output looks like

- **Each type keeps its module.** `Menge.Ordered.insert` is `Principia.Menge.Ordered.insert`.
- **Some names take a prefix.** The extractor escapes a name that OCaml reserves, or that would clash, with `coq_` or `Coq_`: `Bool.and` is `Principia.Bool.coq_and`, and a type `T` is `coq_T`. A lowercase module takes `Coq_` too, since an OCaml module is capitalized: `U8.convert.into.nat0.fast` is `Principia.U8.Coq_convert.Coq_into.Coq_nat0.fast`. Modules of one name are told apart by a numbered prefix: the `Map` that holds `Map.Avl` is `Principia.Map`, the one that holds `Map.Ordered` `Principia.Coq_Map`, and the one that holds `Map.Avl.Annotated` `Principia.Coq0_Map`.
- **Proofs disappear.** `Menge.Ordered` holds a tree and a proof that the tree is canonical; in OCaml it is the tree alone, and `Menge.Ordered.insert` takes the element type's `Comparable` and `Ordered` instances, the element and the set, the relation `R` gone.
- **A descent becomes plain recursion.** A function defined by well-founded recursion extracts to a `let rec`, the proof of accessibility gone.
- **A walk does not deepen the stack.** The functions on lists walk them from the head, carrying what they have built so far, and the walks through trees, lambda terms and JSON values hand what is left to do to the next call as a function, its continuation. Each recursive call is then the last thing its caller does, which OCaml runs without a new frame, so a long list or a deep nesting is walked without `Stack_overflow`. Plain recursion stays in a few places, such as the balanced trees `Tree.Avl` and `Map.Avl`, whose depth is the logarithm of their size, and the arithmetic of the unary numbers, written for proofs.
- **A case that a proof ruled out becomes `assert false`.** A division by a number proved nonzero has a zero branch that cannot run, and it extracts so.
- **The numbers keep their own form.** The unary types are written for proofs, so `1000` as a `Nat` is a chain of a thousand constructors, and arithmetic on large values is slow. Code that needs speed computes on the binary types, such as `Nat0.Fast` and `Bin.Signed`.

---

## The types that are OCaml's own

`Extract.v` declares, with Rocq's `Extract Inductive`, that these types become the types OCaml already has, so that the extracted code works with OCaml's own libraries:

| Type | OCaml type | Constructors, in the order the `Inductive` declares them |
|:---|:---|:---|
| `Bool` | `bool` | `true`, `false` |
| `Option` | `option` | `None`, `Some` |
| `Product` | `( * )`, a pair | `(,)` |
| `Result` | `result`, through `Principia_result.t`, which swaps its parameters | `Ok`, `Error` |
| `List` | `list` | `[]`, `(::)` |

- **Each mapping is trusted.** The extractor pairs the constructors with the OCaml ones by position and checks nothing more, so a mapping is correct only if that order is. `Option` declares `None` first, and its mapping follows the declaration.
- **A wrong order is caught.** Where the constructors take different numbers of arguments, a swap fails to compile. Where they do not, as for `Bool`, a swap compiles and turns `true` into `false` everywhere, and the test catches it.
- **Every other type keeps its own**: `Kleene3` is `Principia.Kleene3.coq_T`, with `Coq_true`, `Coq_unknown` and `Coq_false`.

---

## The test

`extraction/extraction_test.ml` runs the extracted code on known values and fails on a wrong one: it builds sets, maps and other values, and checks what their operations answer against the answers written in the test.

- **`make`** extracts the code and compiles it, with the test.
- **`make test`** runs the test. CI runs it after the build.

---

## What it does not do

- **No number is mapped to an OCaml integer.** OCaml's integers would make the arithmetic fast, but such a mapping puts a primitive type in place of a recursive one, and is far more to trust than the mappings above.
- **The OCaml library is not installed.** It has no public name, so an opam installation of `rocq-principia` leaves it out; only code inside the repository can use it.

---

*Last revision: 2026-12-13*
