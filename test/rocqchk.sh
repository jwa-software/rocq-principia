#!/bin/sh
# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

# Has rocqchk, the checker that Rocq ships apart from its compiler, check
# compiled theories again and say what they assume.
#
#   rocqchk.sh <expected> <theories> <layer> ...
#
# <theories> is the directory that holds the compiled layers, and each
# <layer> one of its folders: Tactic, Core, Algebra, Relation, Types, Coding,
# Axioms, All.
#
# Every module of the layers named is checked again, proof by proof, with a
# kernel that is not the compiler's. What they depend on outside those layers
# is loaded and not checked. The summary of rocqchk then says what all that
# was loaded assumes: the axioms, and the constants and types accepted with
# a check of the kernel turned off. It has to be the text of the file
# <expected>; the script fails, and shows both, when it is not.
set -eu

expected=$1
theories=$2
shift 2

# The logical path of a layer: the folder All holds the root itself.
logical() {
  if [ "$1" = All ]; then echo Principia; else echo "Principia.$1"; fi
}

paths=
for layer in Tactic Core Algebra Relation Types Coding Language Axioms All; do
  paths="$paths -R $theories/$layer $(logical "$layer")"
done

# -norec checks the module it names and leaves its dependencies unchecked;
# a dependency inside the layers named is itself in the list.
modules=
for layer in "$@"; do
  prefix=$(logical "$layer")
  for file in $(cd "$theories/$layer" && find . -name '*.vo' | sort); do
    name=$(echo "$file" | sed 's|^\./||; s|\.vo$||; s|/|.|g')
    modules="$modules -norec $prefix.$name"
  done
done

# rocqchk writes its summary where it writes its warnings, so both streams
# are read; what stands before the summary is shown only on a failure.
# shellcheck disable=SC2086
if ! output=$(rocqchk -silent -o $paths $modules 2>&1); then
  echo "$output" >&2
  exit 1
fi

found=$(echo "$output" | sed -n '/^\* /,$p' | sed '/^ *$/d')
if [ "$found" != "$(cat "$expected")" ]; then
  {
    echo "rocqchk.sh: the layers $* assume what $expected does not allow."
    echo "--- allowed"
    cat "$expected"
    echo "--- found"
    echo "$found"
  } >&2
  exit 1
fi
