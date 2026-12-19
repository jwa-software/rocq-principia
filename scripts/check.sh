#!/bin/sh
# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

# Run the whole check chain of `make check`: clean, build, fmt-check, the
# rocqchk test, the extraction test, every other test, and the revision check
# against <base>. It stops at the first step that fails, with that step's
# output; when all pass it prints the real and the user seconds of each step.
#
#   sh scripts/check.sh <base>
#
# Every dune command runs under `opam exec`, so that the dune and Rocq of the
# active switch are used whether or not the shell has been initialised with
# `opam env`.

# Each step is timed by the utility `time -p`, reached through `command` so
# that no shell's reserved word `time` stands in for it. Its report on its
# standard error alone is caught: descriptors 3 and 4 keep the terminal's
# standard error and output for the step, and the step's shell closes them
# before it runs the command.
step() {
  name=$1
  shift
  times=$(command time -p sh -c 'exec "$@" >&4 2>&3 3>&- 4>&-' sh "$@" 2>&1) || exit
  report="$report$name $(printf '%s\n' "$times" | awk '$1 == "real" { r = $2 } $1 == "user" { u = $2 } END { print r, u }')
"
} 3>&2 4>&1

# `step` catches what `time` prints, so a system without the utility would end
# the script with no message.
command time -p true 2>/dev/null || {
  echo "scripts/check.sh: the utility time is not installed; on Debian: apt install time" >&2
  exit 127
}

base=$1
report=
step clean opam exec -- dune clean
step build opam exec -- dune build
step fmt-check opam exec -- dune build @fmt
step rocqchk opam exec -- dune build @test/runtest
step extraction opam exec -- dune build @extraction/runtest
# The whole runtest alias, so that a test outside test/ and extraction/ is
# run too; with those two done it has nothing left to run.
step runtest opam exec -- dune test
step revision-check sh scripts/last-revision.sh "$base"

echo "make: clean, build, fmt-check, test and revision-check against $base passed"
printf '%s' "$report" | awk '
  { printf "  %-14s %8.2f s   user %8.2f s\n", $1, $2, $3; total += $2 }
  END { printf "  %-14s %8.2f s\n", "total", total }'
