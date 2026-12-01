#!/usr/bin/env bash
# End-to-end pure Lean 4 core verification of all Q_47..Q_74 pre-SAT pruning
# modules (no Mathlib, no `sorry`, no `native_decide`).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

TMPDIR_LEAN="$(mktemp -d "${TMPDIR:-/tmp}/q74_lean_check.XXXXXX")"
trap 'rm -rf "$TMPDIR_LEAN"' EXIT
mkdir -p "$TMPDIR_LEAN/QueenDom"

LOG="$TMPDIR_LEAN/build.log"
: > "$LOG"

compile_mod() {
  local mod="$1"
  echo "  [lean] $mod"
  LEAN_PATH="$TMPDIR_LEAN" lean -R . -o "$TMPDIR_LEAN/QueenDom/${mod}.olean" "QueenDom/${mod}.lean" \
    > "$TMPDIR_LEAN/${mod}.out" 2>&1
  cat "$TMPDIR_LEAN/${mod}.out" >> "$LOG"
}

echo "Checking Paper 3 (Q_47..Q_74) pure Lean 4 core suite..."
echo "Lean version: $(lean --version)"

# Sequential core & library modules
for mod in \
  Q67Orthodox \
  BoardCore \
  CensusTight \
  GridNullstellensatz \
  ColourAndDiagRep \
  EvenOddlineMoments \
  OddOrthodoxProfiles \
  OddOrthodoxArith \
  OddOrthodoxPureCheckers \
  OddOrthodoxHoleCheckers
do
  compile_mod "$mod"
done

# Parallel board certificates for Q_47, Q_51, Q_59, Q_63, Q_67
echo "  [lean] OddOrthodoxQ47, Q51, Q59, Q63, Q67 (parallel)"
PIDS=()
for mod in OddOrthodoxQ47 OddOrthodoxQ51 OddOrthodoxQ59 OddOrthodoxQ63 OddOrthodoxQ67; do
  (
    LEAN_PATH="$TMPDIR_LEAN" lean -R . -o "$TMPDIR_LEAN/QueenDom/${mod}.olean" "QueenDom/${mod}.lean" \
      > "$TMPDIR_LEAN/${mod}.out" 2>&1
  ) &
  PIDS+=($!)
done

FAIL=0
for pid in "${PIDS[@]}"; do
  if ! wait "$pid"; then
    FAIL=1
  fi
done
for mod in OddOrthodoxQ47 OddOrthodoxQ51 OddOrthodoxQ59 OddOrthodoxQ63 OddOrthodoxQ67; do
  cat "$TMPDIR_LEAN/${mod}.out" >> "$LOG"
done
if [ "$FAIL" -ne 0 ]; then
  echo "ERROR: One or more board certificate modules failed!" >&2
  cat "$LOG" >&2
  exit 1
fi

# Final umbrella module
compile_mod OddOrthodoxComplete

# Axiom audit: forbid sorryAx, ofReduceBool (native_decide), trustCompiler, warnings
if grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "$LOG"; then
  echo "ERROR: Forbidden axiom detected in #print axioms output!" >&2
  grep -nE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "$LOG" >&2
  exit 1
fi

if grep -qE "warning:|error:" "$LOG"; then
  echo "ERROR: Unexpected warning or error in build log!" >&2
  grep -nE "warning:|error:" "$LOG" >&2
  exit 1
fi

echo ""
echo "=== Verified theorems & axioms ==="
grep "depends on axioms:" "$LOG"
echo ""
echo "PASS: All 16 pure Lean 4 core modules compiled with 0 warnings, 0 sorryAx, 0 native_decide."
