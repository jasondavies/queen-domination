#!/usr/bin/env bash
# Pure Lean 4 core check of the half-board formalisation (lean/HalfBound):
# the grid lemma, all nine equality covers, Section 3 finite monochromatic
# elimination (up to n ≤ 400000 including the order-870 dual certificate),
# the Section 4 interpolation/binomial/boundary toolbox, Section 5.1 Q_30
# deficit and span exclusions, Lemma hb:unequal-split, the n ≡ 10 (mod 16)
# exclusion, Lemma lem:quarter-profiles, Lemma lem:even-square-variance, and
# the case skeleton assembling Theorems 1–3.
# No Mathlib, no `sorry`, no `native_decide`.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

TMPDIR_LEAN="$(mktemp -d "${TMPDIR:-/tmp}/half_bound_lean_check.XXXXXX")"
trap 'rm -rf "$TMPDIR_LEAN"' EXIT
mkdir -p "$TMPDIR_LEAN/QueenDom" "$TMPDIR_LEAN/HalfBound"

LOG="$TMPDIR_LEAN/build.log"
: > "$LOG"

compile_mod() {
  local dir="$1" mod="$2"
  echo "  [lean] $dir.$mod"
  LEAN_PATH="$TMPDIR_LEAN" lean -R . -o "$TMPDIR_LEAN/$dir/${mod}.olean" "$dir/${mod}.lean" \
    > "$TMPDIR_LEAN/${mod}.out" 2>&1 || { cat "$TMPDIR_LEAN/${mod}.out" >&2; return 1; }
  cat "$TMPDIR_LEAN/${mod}.out" >> "$LOG"
}

echo "Checking the half-board pure Lean 4 core suite..."
echo "Lean version: $(lean --version)"

compile_mod QueenDom BoardCore
compile_mod QueenDom GridNullstellensatz
for mod in GridMean Board SmallCovers UnequalSplit OddTen Cover238 \
           Binomial Moments Boundary Q30Deficit \
           MonoWeight Q870Dual MonoFinite \
           EvenSquareVariance QuarterProfiles SequenceWitnesses Skeleton; do
  compile_mod HalfBound "$mod"
done

if grep -qE "warning:|error:" "$LOG"; then
  echo "ERROR: Unexpected warning or error in build log!" >&2
  grep -nE "warning:|error:" "$LOG" >&2
  exit 1
fi
if grep -q "sorryAx" "$LOG"; then
  echo "ERROR: sorryAx found!" >&2
  exit 1
fi
if grep -rhE "native_decide|^\s*axiom " HalfBound | grep -vq 'no `native_decide`'; then
  echo "ERROR: native_decide or a new axiom in HalfBound/!" >&2
  exit 1
fi

echo ""
echo "=== Verified theorems & axioms ==="
grep "depends on axioms:" "$LOG"
echo ""
echo "PASS: 19 pure Lean 4 core modules compiled with 0 warnings, 0 sorryAx, 0 native_decide."
