<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Contributing

How a change reaches Principia, from a branch to its merge.

- **The license of a contribution.** A contribution is accepted under the [Contributor License Agreement](CLA.md), so that it can be part of both the [noncommercial license](LICENSE) and the [commercial license](COMMERCIAL.md). The pull request template holds a box for it; ticking the box agrees to the agreement.
- **A branch and a pull request.** A change is made on a branch of its own and reaches `main`, which is protected, through a pull request.
- **The checks.** `make check` runs the whole chain: a clean build, the format check, the tests and the check of the documents' footers. CI runs these checks on every pull request. [Development](docs/development.md) lists each command and describes the test suite.
- **The code and the comments.** [Style](STYLE.md) gives how a definition, a proof and a comment are written, and [Notation](docs/notation.md) the words the code writes for Rocq's symbols.
- **The documents.** `README.md`, `CONTRIBUTING.md`, `STYLE.md`, each file of `docs/`, etc. end with a footer, and a change to the text above it changes the footer's date; `make revision-check BASE=main` checks it.
- **The pull request.** The template asks what changes and why, which names or notations a change removes, and in which activities AI took part.

---

*Last revision: 2026-12-18*
