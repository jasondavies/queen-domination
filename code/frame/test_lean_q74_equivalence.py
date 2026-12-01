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

Default mode checks:
  - 100% of canonical admissible cases on small odd/even boards
    (Q_15, Q_19, Q_23; Q_14, Q_16, Q_18, Q_20);
  - ALL square canonical admissible cases on all ten production boards
    (Q_47, Q_51, Q_59, Q_63, Q_67; Q_66, Q_68, Q_70, Q_72, Q_74); AND
  - a separate stratified quota of nonsquare canonical admissible cases
    (`--nonsquare-per-board`, default 2,000 per production board) covering
    every nonempty (span-parity, orientation, gap-class, deficit-sum,
    boundary-margin, outcome) stratum, explicitly asserting positive nonsquare
    coverage and (where arithmetic exclusions exist) positive arithmetic
    exclusion outcomes on every production board.

Pass `--full` to check all ~3.2M canonical admissible evaluations across
Q_47..Q_74 exhaustively.
"""
import argparse
from collections import defaultdict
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


def sample_board_cases(n, is_odd, cases, nonsquare_limit, rng):
    """Preserve all square cases and allocate a separate stratified quota for nonsquare cases.

    Returns (selected_cases_with_evals, board_stats) where each entry in
    selected_cases_with_evals is (case, py_tight, py_arith_or_None).
    """
    census_fn = excluded_tight if is_odd else excluded_even
    arith_fn = (
        (lambda c: is_colour_arith_excluded(n, c, orthodox_excluded=True))
        if is_odd
        else (lambda c: is_even_arith_excluded(n, c))
    )

    sq_evals = []
    strata = defaultdict(list)
    total_nonsq = 0
    total_nonsq_arith_pos = 0

    for c in cases:
        ml, mr, mb, mt, dr, dc, dt, ds = c
        w = n - 1 - ml - mr
        h = n - 1 - mb - mt
        py_tight = census_fn(n, c)
        py_arith = None if py_tight else arith_fn(c)

        if w == h:
            sq_evals.append((c, py_tight, py_arith))
        else:
            total_nonsq += 1
            if py_arith:
                total_nonsq_arith_pos += 1
            if nonsquare_limit is None:
                strata[("all",)].append((c, py_tight, py_arith))
            else:
                outcome = 0 if py_tight else (2 if py_arith else 1)
                key = (
                    w % 2,
                    h % 2,
                    1 if w > h else -1,
                    min(abs(w - h), 2),
                    dr + dc + dt + ds,
                    1 if min(ml, mr, mb, mt) == 0 else 0,
                    outcome,
                )
                strata[key].append((c, py_tight, py_arith))

    if nonsquare_limit is None or total_nonsq <= nonsquare_limit:
        nonsq_evals = [item for bucket in strata.values() for item in bucket]
    else:
        # Stratified round-robin selection so every nonempty stratum contributes
        keys = sorted(strata.keys())
        buckets = {}
        for k in keys:
            b = list(strata[k])
            rng.shuffle(b)
            buckets[k] = b
        nonsq_evals = []
        active = list(keys)
        while active and len(nonsq_evals) < nonsquare_limit:
            next_active = []
            for k in active:
                if len(nonsq_evals) >= nonsquare_limit:
                    break
                b = buckets[k]
                if b:
                    nonsq_evals.append(b.pop())
                    if b:
                        next_active.append(k)
            active = next_active

    stats = {
        "n": n,
        "sq": len(sq_evals),
        "nonsq": len(nonsq_evals),
        "nonsq_strata": len(strata),
        "nonsq_census_pos": sum(1 for _, t, _ in nonsq_evals if t),
        "nonsq_census_neg": sum(1 for _, t, _ in nonsq_evals if not t),
        "nonsq_arith_pos": sum(1 for _, _, a in nonsq_evals if a is True),
        "nonsq_arith_neg": sum(1 for _, _, a in nonsq_evals if a is False),
        "total_nonsq_arith_pos": total_nonsq_arith_pos,
    }
    return sq_evals + nonsq_evals, stats


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--full",
        action="store_true",
        help="Exhaustively check all canonical admissible cases across Q_47..Q_74 (~3.2M evaluations).",
    )
    ap.add_argument(
        "--nonsquare-per-board",
        type=int,
        default=2000,
        help="Separate stratified nonsquare sample quota per production board (ignored with --full).",
    )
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
        board_summaries = []

        with data_file.open("w") as f:
            for n in small_odd + large_odd:
                m = (n + 1) // 4
                assert 4 * m - 1 == n
                cases = all_canonical_admissible_odd(n)
                nsq_lim = None if (args.full or n in small_odd) else args.nonsquare_per_board
                selected, stats = sample_board_cases(n, True, cases, nsq_lim, rng)
                if n in large_odd:
                    available_nonsquare = len(cases) - stats["sq"]
                    expected_nonsquare = (
                        available_nonsquare
                        if nsq_lim is None
                        else min(nsq_lim, available_nonsquare)
                    )
                    assert stats["nonsq"] == expected_nonsquare, stats
                    if expected_nonsquare > 0:
                        assert stats["nonsq_census_pos"] > 0 and stats["nonsq_census_neg"] > 0, stats
                        if stats["total_nonsq_arith_pos"] > 0:
                            assert stats["nonsq_arith_pos"] > 0, stats
                        assert stats["nonsq_arith_neg"] > 0, stats
                board_summaries.append(stats)
                for c, py_tight, py_arith in selected:
                    f.write(f"OC {n} {' '.join(map(str, c))} {1 if py_tight else 0}\n")
                    counts["OC"] += 1
                    if not py_tight:
                        f.write(f"OA {m} {' '.join(map(str, c))} {1 if py_arith else 0}\n")
                        counts["OA"] += 1

            for n in small_even + large_even:
                k = n // 2
                assert 2 * k == n
                cases = all_canonical_admissible_even(n)
                nsq_lim = None if (args.full or n in small_even) else args.nonsquare_per_board
                selected, stats = sample_board_cases(n, False, cases, nsq_lim, rng)
                if n in large_even:
                    available_nonsquare = len(cases) - stats["sq"]
                    expected_nonsquare = (
                        available_nonsquare
                        if nsq_lim is None
                        else min(nsq_lim, available_nonsquare)
                    )
                    assert stats["nonsq"] == expected_nonsquare, stats
                    if expected_nonsquare > 0:
                        assert stats["nonsq_census_pos"] > 0 and stats["nonsq_census_neg"] > 0, stats
                        if stats["total_nonsq_arith_pos"] > 0:
                            assert stats["nonsq_arith_pos"] > 0, stats
                        assert stats["nonsq_arith_neg"] > 0, stats
                board_summaries.append(stats)
                for c, py_tight, py_arith in selected:
                    f.write(f"EC {n} {' '.join(map(str, c))} {1 if py_tight else 0}\n")
                    counts["EC"] += 1
                    if not py_tight:
                        f.write(f"EA {k} {' '.join(map(str, c))} {1 if py_arith else 0}\n")
                        counts["EA"] += 1

        total_expected = sum(counts.values())
        print("Per-board coverage (production boards):", flush=True)
        for st in board_summaries:
            if st["n"] in large_odd or st["n"] in large_even:
                print(
                    f"  Q_{st['n']:2d}: sq={st['sq']:6,d}  nonsq={st['nonsq']:6,d} "
                    f"(strata={st['nonsq_strata']:3d}, census+={st['nonsq_census_pos']:4d}, "
                    f"census-={st['nonsq_census_neg']:4d}, arith+={st['nonsq_arith_pos']:4d}, "
                    f"arith-={st['nonsq_arith_neg']:4d})",
                    flush=True,
                )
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
