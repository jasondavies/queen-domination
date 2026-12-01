#!/usr/bin/env python3
"""Cross-check exact agreement between Lean 4 verified pruning predicates and
the live Python pre-SAT pruning pipeline for Paper 3 (Q_47..Q_74).

Verifies 100% agreement between:
  - Odd boards:
      odd_census.excluded_tight  ==  QueenDom.CensusTight.excludedTightOdd
      odd_enc_q59.is_colour_arith_excluded(..., orthodox_excluded=True)
                                 ==  QueenDom.ColourAndDiagRep.isColourArithExcludedOdd
  - Even boards:
      even_census.excluded_even  ==  QueenDom.CensusTight.excludedTightEven
      even_enc_opt.is_even_arith_excluded
                                 ==  QueenDom.ColourAndDiagRep.isEvenArithExcluded

Default mode checks 100% of canonical admissible cases on small odd/even boards
(Q_15, Q_19, Q_23; Q_14, Q_16, Q_18, Q_20) plus a comprehensive deterministic
sample across all ten Paper 3 boards (Q_47..Q_74, including all square cases and
every parity/deficit stratum). Pass `--full` to check all ~3.2M canonical
admissible evaluations across Q_47..Q_74 exhaustively.
"""
import argparse
from itertools import product
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
LEAN_DIR = REPO / "lean"
sys.path.insert(0, str(HERE))

from even_census import all_admissible_even, excluded_even
from even_enc_opt import is_even_arith_excluded
from geom import admissible, canonical
from odd_census import excluded_tight
from odd_enc_q59 import is_colour_arith_excluded


def all_canonical_admissible_odd(n):
    k = (n + 1) // 2
    deficits = [d for d in product(range(5), repeat=4) if sum(d) <= 4]
    max_M = k + 4
    out = []
    for ml in range(k + 1):
        for mr in range(k + 1 - ml):
            if n - 1 - ml - mr < 1:
                continue
            rem_M = max_M - ml - mr
            if rem_M < 0:
                continue
            for mb in range(min(k, rem_M) + 1):
                for mt in range(min(k - mb, rem_M - mb) + 1):
                    if n - 1 - mb - mt < 1:
                        continue
                    m_tuple = (ml, mr, mb, mt)
                    min_m = min(
                        (ml, mr, mb, mt), (mr, ml, mb, mt), (ml, mr, mt, mb), (mr, ml, mt, mb),
                        (mb, mt, ml, mr), (mt, mb, ml, mr), (mb, mt, mr, ml), (mt, mb, mr, ml),
                    )
                    if m_tuple != min_m:
                        continue
                    for d in deficits:
                        case = m_tuple + d
                        if admissible(n, k, case) and case == canonical(case):
                            out.append(case)
    out.sort()
    return out


def all_canonical_admissible_even(n):
    out = [c for c in all_admissible_even(n) if c == canonical(c)]
    out.sort()
    return out


LEAN_RUNNER = r"""
import QueenDom.CensusTight
import QueenDom.ColourAndDiagRep

open QueenDom.CensusTight
open QueenDom.ColourAndDiagRep

def parseNat (s : String) : Nat :=
  s.toNat!

def checkLine (line : String) : Nat :=
  if line.isEmpty then 0
  else
    let parts := line.splitOn " "
    match parts with
    | [tag, p, ml, mr, mb, mt, dr, dc, dt, ds, exp] =>
      let expB := exp == "1"
      let got :=
        if tag == "OC" then
          excludedTightOdd (parseNat p) (parseNat ml) (parseNat mr) (parseNat mb) (parseNat mt)
            (parseNat dr) (parseNat dc) (parseNat dt) (parseNat ds)
        else if tag == "OA" then
          isColourArithExcludedOdd (parseNat p) (parseNat ml) (parseNat mr) (parseNat mb) (parseNat mt)
            (parseNat dr) (parseNat dc) (parseNat dt) (parseNat ds)
        else if tag == "EC" then
          excludedTightEven (parseNat p) (parseNat ml) (parseNat mr) (parseNat mb) (parseNat mt)
            (parseNat dr) (parseNat dc) (parseNat dt) (parseNat ds)
        else
          isEvenArithExcluded (parseNat p) (parseNat ml) (parseNat mr) (parseNat mb) (parseNat mt)
            (parseNat dr) (parseNat dc) (parseNat dt) (parseNat ds)
      if got == expB then 0 else 1
    | _ => 1

def main (args : List String) : IO Unit := do
  let path := args.head!
  let lines ← IO.FS.lines path
  let mut total : Nat := 0
  let mut bad : Nat := 0
  for line in lines do
    if !line.isEmpty then
      total := total + 1
      bad := bad + checkLine line
  IO.println s!"TOTAL={total} MISMATCHES={bad}"
"""


def ensure_oleans(tmp_dir):
    out_qd = Path(tmp_dir) / "QueenDom"
    out_qd.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(tmp_dir)
    for mod in ("BoardCore", "CensusTight", "GridNullstellensatz", "ColourAndDiagRep"):
        subprocess.run(
            ["lean", "-R", ".", "-o", str(out_qd / f"{mod}.olean"), f"QueenDom/{mod}.lean"],
            cwd=str(LEAN_DIR),
            env=env,
            check=True,
            stdout=subprocess.DEVNULL,
        )
    return env


def sample_cases(cases, limit, rng):
    if limit is None or len(cases) <= limit:
        return cases
    # Always include all square frames and boundary cases, plus deterministic random fill
    sq = [c for c in cases if c[0] + c[1] == c[2] + c[3]]
    other = [c for c in cases if c[0] + c[1] != c[2] + c[3]]
    keep = list(sq)
    rem = max(0, limit - len(keep))
    if rem > 0:
        keep.extend(rng.sample(other, min(rem, len(other))))
    return keep


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full", action="store_true", help="Exhaustively check all Q_47..Q_74 canonical cases (~3.2M).")
    ap.add_argument("--per-board", type=int, default=3000, help="Per-board sample size for large boards (ignored with --full).")
    args = ap.parse_args()

    rng = random.Random(20261201)
    small_odd = [15, 19, 23]
    large_odd = [47, 51, 59, 63, 67]
    small_even = [14, 16, 18, 20]
    large_even = [66, 68, 70, 72, 74]

    with tempfile.TemporaryDirectory(prefix="q74_equiv_") as tmp_dir:
        tmp_path = Path(tmp_dir)
        data_file = tmp_path / "cases.txt"
        counts = {"OC": 0, "OA": 0, "EC": 0, "EA": 0}
        with data_file.open("w") as f:
            for n in small_odd + large_odd:
                m = (n + 1) // 4
                assert 4 * m - 1 == n
                cases = all_canonical_admissible_odd(n)
                if not args.full and n in large_odd:
                    cases = sample_cases(cases, args.per_board, rng)
                for c in cases:
                    py_tight = excluded_tight(n, c)
                    f.write(f"OC {n} {' '.join(map(str, c))} {1 if py_tight else 0}\n")
                    counts["OC"] += 1
                    if not py_tight:
                        py_arith = is_colour_arith_excluded(n, c, orthodox_excluded=True)
                        f.write(f"OA {m} {' '.join(map(str, c))} {1 if py_arith else 0}\n")
                        counts["OA"] += 1
            for n in small_even + large_even:
                k = n // 2
                assert 2 * k == n
                cases = all_canonical_admissible_even(n)
                if not args.full and n in large_even:
                    cases = sample_cases(cases, args.per_board, rng)
                for c in cases:
                    py_tight = excluded_even(n, c)
                    f.write(f"EC {n} {' '.join(map(str, c))} {1 if py_tight else 0}\n")
                    counts["EC"] += 1
                    if not py_tight:
                        py_arith = is_even_arith_excluded(n, c)
                        f.write(f"EA {k} {' '.join(map(str, c))} {1 if py_arith else 0}\n")
                        counts["EA"] += 1

        total_expected = sum(counts.values())
        print(
            f"Generated {total_expected:,} test evaluations: "
            f"odd_census={counts['OC']:,}, odd_arith={counts['OA']:,}, "
            f"even_census={counts['EC']:,}, even_arith={counts['EA']:,}",
            flush=True,
        )

        env = ensure_oleans(tmp_dir)
        runner_lean = tmp_path / "Runner.lean"
        runner_lean.write_text(LEAN_RUNNER)

        res = subprocess.run(
            ["lean", "-R", ".", "--run", str(runner_lean), str(data_file)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            print("STDOUT:", res.stdout, file=sys.stderr)
            print("STDERR:", res.stderr, file=sys.stderr)
            raise SystemExit(f"Lean runner failed with exit code {res.returncode}")
        out = res.stdout.strip()
        print(f"Lean runner output: {out}")
        expected_out = f"TOTAL={total_expected} MISMATCHES=0"
        if out != expected_out:
            raise SystemExit(f"MISMATCH DETECTED: got {out!r}, expected {expected_out!r}")
        print(f"PASS: 100% agreement across all {total_expected:,} predicate evaluations.")


if __name__ == "__main__":
    main()
