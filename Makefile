# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

# The make of POSIX, which GNU make and BSD make both run.
.POSIX:

# Build entry points for Principia.
#
#   make            run the whole check chain, as make check: clean, build,
#                   fmt-check, test and revision-check against main; it stops
#                   at the first step that fails and prints one line when all
#                   of them pass (default target)
#   make build      build every theory and the test suite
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
OPAM_EXEC = opam exec --

.PHONY: check build test fmt fmt-check clean opam deps revision-check

# The first target, so the default one. The commands are not echoed, so a run
# that passes prints only the last line; the output of a step that fails is
# shown as it comes. The revision check is made against main here; CI calls
# each target by itself.
check:
	@$(OPAM_EXEC) dune clean
	@$(OPAM_EXEC) dune build
	@$(OPAM_EXEC) dune build @fmt
	@$(OPAM_EXEC) dune test
	@sh scripts/last-revision.sh main
	@echo "make: clean, build, fmt-check, test and revision-check against main passed"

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
