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
#
# The modules are shared among one run of rocqchk per core, eight at most,
# which go at once: each module, largest first, goes to the run with the
# least to check. A run loads the other modules unchecked, so every module is
# checked once and the summary of every run covers all that is loaded.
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

# The cores: POSIX names them NPROCESSORS_ONLN, older systems
# _NPROCESSORS_ONLN; one run when neither gives a number.
runs=1
for name in NPROCESSORS_ONLN _NPROCESSORS_ONLN; do
  value=$(getconf "$name" 2> /dev/null || true)
  case $value in
    '' | *[!0-9]* | 0) ;;
    *) runs=$value; break ;;
  esac
done
if [ "$runs" -gt 8 ]; then runs=8; fi

work=${TMPDIR:-/tmp}/rocqchk.$$
mkdir -m 700 "$work"
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# -norec checks the module it names and leaves its dependencies unchecked;
# a dependency inside the layers named is itself in a run. The size of a
# compiled file stands for the time its check takes.
for layer in "$@"; do
  prefix=$(logical "$layer")
  for file in $(cd "$theories/$layer" && find . -name '*.vo' | sort); do
    name=$(echo "$file" | sed 's|^\./||; s|\.vo$||; s|/|.|g')
    echo "$(wc -c < "$theories/$layer/$file") $prefix.$name"
  done
done | sort -rn | awk -v runs="$runs" -v work="$work" '
  {
    best = 0
    for (i = 1; i < runs; i++) if (load[i] < load[best]) best = i
    load[best] += $1
    print "-norec " $2 > (work "/run" best)
  }'

# rocqchk writes its summary where it writes its warnings, so both streams
# are kept; what stands before the summary is shown only on a failure.
for run in "$work"/run*; do
  # shellcheck disable=SC2046,SC2086
  rocqchk -silent -o $paths $(cat "$run") > "$run.out" 2>&1 &
  echo $! > "$run.pid"
done

# A sound run of the whole library stays under half a gigabyte of virtual
# memory. A proof of a parameterized module whose step makes the kernel
# compute with a closed number of a width's size (2^32 written in unary)
# climbs past any bound within seconds; such a run is stopped at 4 GB and
# named, rather than left to fill the machine.
limit=4194304
while :; do
  alive=0
  for run in "$work"/run*; do
    case "$run" in *.out | *.status | *.pid | *.over) continue ;; esac
    size=$(ps -o vsz= -p "$(cat "$run.pid")" 2> /dev/null | tr -d ' ')
    if [ -z "$size" ]; then continue; fi
    alive=1
    if [ "$size" -gt "$limit" ]; then
      kill "$(cat "$run.pid")" 2> /dev/null || true
      {
        echo "rocqchk.sh: the check of these modules passed 4 GB and was stopped:"
        tr ' ' '\n' < "$run" | grep -v -e '^-norec$' -e '^$'
        echo "A proof there makes the kernel compute with a number of a width's size."
      } > "$run.over"
    fi
  done
  if [ "$alive" = 0 ]; then break; fi
  sleep 1
done

failed=0
for run in "$work"/run*; do
  case "$run" in *.out | *.status | *.pid | *.over) continue ;; esac
  if wait "$(cat "$run.pid")"; then status=0; else status=1; fi
  if [ -f "$run.over" ]; then
    cat "$run.over" >&2
    failed=1
  elif [ "$status" != 0 ]; then
    cat "$run.out" >&2
    failed=1
  fi
done
if [ "$failed" != 0 ]; then exit 1; fi

# Every run loads the same modules, so one summary that differs is shown.
for run in "$work"/run*; do
  case "$run" in *.out | *.status | *.pid | *.over) continue ;; esac
  found=$(sed -n '/^\* /,$p' "$run.out" | sed '/^ *$/d')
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
done
