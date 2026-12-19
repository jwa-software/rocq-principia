#!/bin/sh
# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

# Check the footer of the documents: README.md, COMMERCIAL.md, CLA.md,
# CONTRIBUTING.md, STYLE.md and every Markdown file under docs/ as it stands
# on the disk, a new one that git does not track yet included.
#
#   sh scripts/last-revision.sh           every document ends with a footer
#   sh scripts/last-revision.sh <base>    and a document whose text differs
#                                         from <base> carries the day of its
#                                         last change
#
# A footer is the last four lines of a document: an empty line, the rule
# "---", an empty line, and "*Last revision: YYYY-MM-DD*". The text of a
# document is what stands above its footer, so a new footer alone is no
# change of the text.
#
# The day of the last change is the author date of the last commit after
# <base> that touches the document, or today for a document with a change
# that is not committed, a new document included.

set -eu

cd "$(git rev-parse --show-toplevel)"

base="${1:-}"
footer='^[*]Last revision: [0-9][0-9][0-9][0-9]-[0-9][0-9]-[0-9][0-9][*]$'
status=0

# The lines on standard input without a footer at their end.
text() {
  awk -v footer="$footer" '
    { line[NR] = $0 }
    END {
      n = NR
      if (n >= 4 && line[n] ~ footer && line[n - 1] == "" && line[n - 2] == "---" && line[n - 3] == "")
        n = n - 4
      for (i = 1; i <= n; i++) print line[i]
    }'
}

if [ -n "$base" ]; then
  fork="$(git merge-base "$base" HEAD)"
fi

for file in README.md COMMERCIAL.md CLA.md CONTRIBUTING.md STYLE.md \
    $(git ls-files --cached --others --exclude-standard -- 'docs/*.md'); do
  # git still lists a document deleted from the disk until the deletion is staged.
  case "$file" in
    docs/*) [ -f "$file" ] || continue ;;
  esac
  if [ "$(text < "$file" | wc -l)" -eq "$(wc -l < "$file")" ]; then
    echo "last-revision: $file does not end with a footer"
    status=1
    continue
  fi
  [ -n "$base" ] || continue

  if [ "$(git show "$fork:$file" 2> /dev/null | text)" = "$(text < "$file")" ]; then
    continue
  fi
  if git cat-file -e "HEAD:$file" 2> /dev/null && git diff --quiet HEAD -- "$file"; then
    changed="$(git log -1 --format=%as "$fork..HEAD" -- "$file")"
  else
    changed="$(date +%Y-%m-%d)"
  fi
  written="$(tail -n 1 "$file" | cut -d ' ' -f 3 | tr -d '*')"
  if [ "$written" != "$changed" ]; then
    echo "last-revision: $file says $written, and its text changed on $changed"
    status=1
  fi
done

exit "$status"
