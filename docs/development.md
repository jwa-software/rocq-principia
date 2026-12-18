<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Development

How to build Principia from its repository, which commands maintain it, and how its tests work. To use the library in a project of your own, see [Usage](usage.md).

---

## Setup

The build needs opam 2.2 or later, and a switch that holds these packages from the default opam repository:

| Package | Version | What it is for |
|:---|:---|:---|
| `rocq-core` | 9.3 | The prover, with Ltac2, the language of the tactics |
| `dune` | 3.21 or later | The build |
| `ocaml` | the one `rocq-core` requires | The compiler of both |
| `ocamlformat` | 0.30.0 | The format of the OCaml files |

The versions tested are `rocq-core` 9.3.0, `dune` 3.23.1 and `ocaml` 5.4.1. `make` also needs the utility `time`, with which it times each step; a minimal Debian or Ubuntu leaves it out, and `apt install time` adds it. From a fresh opam installation:

1. **Create a switch** and make it the active one:

   ```
   opam switch create Principia ocaml-base-compiler.5.4.1
   eval $(opam env --switch=Principia)
   ```

2. **Install the dependencies:**

   ```
   make deps
   ```

3. **Build the library and run its tests:**

   ```
   make
   ```

---

## Commands

**Every day**

| Command | What it does |
|:---|:---|
| `make` | Runs every check in turn: `make clean`, `make build`, `make fmt-check`, `make test` and `make revision-check BASE=main`. It stops at the first that fails, with its output; when all of them pass, it prints the real and the user seconds of each step, the tests split into `rocqchk`, the extraction and the rest. |
| `make build` | Compiles the library, the tests and the extraction to OCaml. It prints nothing on success. |
| `make test` | Runs the extracted OCaml code on known values, has `rocqchk` check every proof again, and checks that no layer but `Axioms` holds an axiom. |
| `opam exec -- dune build theories/Types` | Compiles one layer and the layers below it. |
| `make clean` | Deletes `_build/`. |

**Before a commit**

| Command | What it does |
|:---|:---|
| `make fmt-check` | Shows what `make fmt` would change, and changes nothing. |
| `make fmt` | Reformats the `dune` and OCaml files in place. |
| `make revision-check` | Checks that `README.md`, `COMMERCIAL.md`, `CLA.md`, `CONTRIBUTING.md`, `STYLE.md` and each file of `docs/` end with a footer. |
| `make revision-check BASE=main` | Checks also that a document whose text differs from `main` has the day of its last change in its footer. |

**Before a release**

| Command | What it does |
|:---|:---|
| `make opam` | Writes `opam/rocq-principia.opam` again from `dune-project`. |
| `opam exec -- dune build @install` | Builds what an opam installation of the package builds. |

- **`make deps` reads `opam/rocq-principia.opam`.** Run it once on a new switch, and again when another project has changed the version of a dependency.
- **`make opam` follows a change of `dune-project`**, such as a new version or a new dependency.
- **`make fmt` never touches a `.v` file.**
- **No `make` target needs `opam env`**, except `make deps`: each runs its command inside the switch through `opam exec`. `make revision-check` reads git and the documents only, and needs no switch.
- **A document ends with a footer**: an empty line, the rule `---`, an empty line, and `*Last revision: YYYY-MM-DD*`, which shows in italics. A change to the text of a document changes the date in the same commit, to the day of that commit. The text is what stands above the footer.
- **A pull request has to pass** `make`, and `make opam` with no change to the opam file.

---

## Plugins

The library loads no prelude, and the compiled plugins it uses are Rocq's own:

- **Ltac2**, the tactic engine, loaded by `theories/Tactic/Ltac.v`;
- **the literal reader** behind `Number Notation` and `String Notation`, loaded by `theories/Types/Literal/Literal.v`.

---

## Tests

`test/` holds the theory `principia_test`. `make` builds it, and an opam installation leaves it out.

**A test is a guard:** an `Example` whose type is a statement and whose body is the law that proves it, or a computation. The file compiles only while that law exists and states exactly that.

```
Example coding_all_delivers_bit
  : \forall (b : Bit), (b \xor b)%bit = 0%bit
  := Bit.Law.xor.irreflexivity.

Example types_base_all_computes_kleene3_test_true_unknown
  : Kleene3.test.true Kleene3.unknown = false
  := Identity.reflexivity _.
```

- **Each file guards one umbrella.** `TypesAll.v` imports `Types.All` and nothing else, so it also shows that this one import brings every name its guards use.
- **A guard is named after its file**, then `delivers` for a law, `computes` for a computation or `refuses` for a term that must not compile, which stands after `Fail`, then what it guards.
- **The laws of `=` are written in full** in a guard, as `Identity.reflexivity`. The short forms `refl` and `trans` come with the tactics, which an umbrella of types does not bring.
- **The tactics have files of their own.** `TacticAll.v` and `CoreTacticAll.v` use the tactics in proofs. A step that a tactic has to refuse is written `refuses "<message>" <tactic>`, with the helper of `test/Refusal.v`: the line passes only when the tactic fails with that message of its own. `Fail` stays where the error is not a message of the tactic, such as the type error that `ipso` passes on.

**To add a guard**, write it in the file of the umbrella that has to deliver the name, then run `make`.

### A second check, and what the library assumes

`make test` also runs `rocqchk`, the checker that Rocq ships apart from its compiler, on the compiled files. It does two things:

- **It checks every proof again**, with a kernel of its own, module by module.
- **It says what the files assume**, and `make test` compares the answer with two files of `test/`:
  - `assumptions.expected` for every layer but `Axioms`: no axiom, and no constant or type accepted with a check of the kernel turned off;
  - `assumptions-axioms.expected` for the layer `Axioms`: the excluded middle and nothing else.

A new axiom or a proof left `Admitted` makes `make test` fail and show the difference. `test/rocqchk.sh` holds the command.

**A law of a parameterized module (the Rocq manual calls it a functor) is checked again at each width that includes it**, such as `Signed.Model` at `I64`, where the modulus is a number and no longer a parameter. A step that leaves the kernel to compare two closed numbers of that size, written in unary, then takes longer than anyone waits. State such a step for every number in a `lemma` of its own and apply it, as `Signed.Model.Law.sign.set` does with its `vanishing`.

---

*Last revision: 2026-12-18*
