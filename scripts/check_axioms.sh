#!/usr/bin/env bash
# Build the library, check the sources for forbidden keywords, and verify that every declaration
# depends only on the standard axioms [propext, Classical.choice, Quot.sound].
set -euo pipefail
cd "$(dirname "$0")/.."

lake build

# 1. No forbidden keywords (`sorry`, `admit`, `native_decide`, `implemented_by`, `extern`,
#    `unsafe`, `opaque`, `skipKernelTC`, `ofReduceBool`) and no `axiom` declarations in sources.
if grep -rnwE 'sorry|sorryAx|admit|native_decide|implemented_by|extern|unsafe|opaque|skipKernelTC|ofReduceBool' \
     PauliFierzUV.lean PauliFierzUV --include='*.lean' \
     | grep -v '^PauliFierzUV/Axioms.lean:'; then
  echo "error: forbidden keyword found (see above)" >&2
  exit 1
fi
if grep -rnwE 'admit|native_decide|implemented_by|extern|unsafe|opaque|skipKernelTC|ofReduceBool' \
     PauliFierzUV/Axioms.lean; then
  echo "error: forbidden keyword found in Axioms.lean (see above)" >&2
  exit 1
fi
if grep -rnE '^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' \
     PauliFierzUV.lean PauliFierzUV --include='*.lean'; then
  echo "error: axiom declaration found (see above)" >&2
  exit 1
fi

# 2. #print axioms for every public theorem, and a programmatic check of all declarations
#    (PauliFierzUV/Axioms.lean raises an error on any non-standard axiom).
#    Join wrapped multi-line `#print axioms` output before checking.
out=$(lake env lean PauliFierzUV/Axioms.lean 2>&1) || { echo "$out" >&2; exit 1; }
joined=$(printf '%s\n' "$out" | awk '
  /depends on axioms:/ {
    line = $0
    while (line !~ /\]$/ && (getline nxt) > 0) {
      gsub(/^[[:space:]]+/, "", nxt)
      line = line " " nxt
    }
    print line
  }
')
printf '%s\n' "$joined" | sed 's/.*depends on axioms: //' | sort | uniq -c
if printf '%s\n' "$joined" \
     | grep -vq "depends on axioms: \[propext, Classical.choice, Quot.sound\]"; then
  echo "$out" >&2
  echo "error: unexpected axioms" >&2
  exit 1
fi
echo "$out" | grep "^OK:"
