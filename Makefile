# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

# Build entry points for Principia.
#
#   make            build every theory and the test suite (default target)
#   make test       run the tests that execute: the extracted OCaml, and
#                   rocqchk, which checks every compiled proof again and
#                   says what the library assumes
#   make fmt        format the dune files
#   make fmt-check  report the dune files that are not formatted, changing none
#   make clean      remove the build directory
#   make opam       regenerate opam/rocq-principia.opam from dune-project
#   make deps       install the build dependencies and ocamlformat into the
#                   current opam switch
#   make revision-check
#                   check that every document ends with its "Last revision"
#                   footer; with BASE=<branch>, also that a document whose
#                   text differs from that branch carries the day of its
#                   last change
#
# Each command but the last runs under `opam exec`, so that the dune and Rocq
# of the active switch are used whether or not the shell has been initialised
# with `opam env`.
OPAM_EXEC := opam exec --

.PHONY: build test fmt fmt-check clean opam deps revision-check

build:
	$(OPAM_EXEC) dune build

# rocqchk comes with rocq-core, in its dependency rocq-runtime.
test:
	$(OPAM_EXEC) dune test

fmt:
	$(OPAM_EXEC) dune fmt || $(OPAM_EXEC) dune build @fmt

fmt-check:
	$(OPAM_EXEC) dune build @fmt

clean:
	$(OPAM_EXEC) dune clean

# dune 3.21 provides no @opam alias; the file is built by its path.
opam:
	$(OPAM_EXEC) dune build opam/rocq-principia.opam

# The dependencies are those declared in the generated opam file: dune,
# rocq-core, which also provides Ltac2, and ocamlformat at the version that
# .ocamlformat pins. ocamlformat is a development dependency, so only
# --with-dev-setup installs it, and that flag needs opam 2.2 or later.
deps:
	opam install --deps-only --with-dev-setup --yes ./opam/rocq-principia.opam

# The script reads git and the documents only, so it needs no switch.
revision-check:
	sh scripts/last-revision.sh $(BASE)
