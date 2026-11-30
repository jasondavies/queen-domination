"""Independent end-to-end audit of the Q51 lower and upper bound proof records.

Verifies:
  1. Upper bound: data/frame/q51_independent_27.json is an independent 27-queen dominating set of Q51.
  2. Orthodox exclusion: odd_orthodox_moments.check_order(51) excludes all 6 exhaustive orthodox profiles.
  3. Census completeness: every admissible case in geom.cases_by_frame(51, 26) is either excluded by
     odd_census.excluded_tight or maps under geom.canonical to one of the 107,902 closed roots.
  4. Partition completeness: every canonical root is exactly partitioned by DRAT-verified UNSAT leaves
     from build/q51-local/{cases,closeout}.jsonl, with zero SAT or unverified leaves.
  5. Provenance & spot-replay: verifies source-hashes.json against files on disk, rebuilds and checks
     CNF SHA-256 digests on a seeded sample of leaves (including the deepest leaves), and optionally
     re-solves and re-checks them with CaDiCaL + drat-trim.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile

import geom
from odd_census import canonical_surviving_cases, excluded_tight
from odd_enc_opt import build_opt
from odd_margin_bounds import cases as margin_cases, excluded as margin_excluded
from odd_orthodox_moments import check_order
from run_hard import layer_vars

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"
CUBES = tuple(format(i, "04b") for i in range(16))


def check_witness():
    p = ROOT / "data/frame/q51_independent_27.json"
    data = json.loads(p.read_text())
    D = [tuple(q) for q in data["set_col_row"]]
    assert len(D) == 27 and len(set(D)) == 27
    assert all(0 <= x < 51 and 0 <= y < 51 for x, y in D)
    R, C, T, S = geom.lines(D)
    assert min(len(R), len(C), len(T), len(S)) == 27, "witness is not independent"
    assert geom.dominated(51, D), "witness does not dominate Q51"
    return len(D)


def check_census_completeness(expected_set):
    total_admissible = 0
    prop21_excluded = 0
    tight_excluded = 0
    sym_mapped = 0
    for c in margin_cases(51):
        total_admissible += 1
        if margin_excluded(51, c):
            prop21_excluded += 1
            tight_excluded += 1
            continue
        if excluded_tight(51, c):
            tight_excluded += 1
            continue
        rep = geom.canonical(c)
        assert not excluded_tight(51, rep), f"excluded_tight not symmetry-invariant on {c} -> {rep}"
        assert rep in expected_set, f"missing canonical representative {rep} for {c}"
        if rep != c:
            sym_mapped += 1
    return dict(
        total_admissible_on_canonical_frames=total_admissible,
        prop21_excluded=prop21_excluded,
        tight_excluded=tight_excluded,
        symmetry_mapped_noncanonical=sym_mapped,
        canonical_surviving=len(expected_set),
    )


def select_partition(case, verified_map):
    """Extract an exact minimal non-overlapping verified partition of '' for `case`."""
    selected = []

    def visit(b):
        if b in verified_map:
            selected.append((b, verified_map[b]))
            return
        if len(b) >= 40:
            raise ValueError(f"incomplete partition for {case} at {b!r}")
        for ch in CUBES:
            visit(b + ch)

    visit("")
    bits = sorted(b for b, _ in selected)
    assert bits and not any(b.startswith(a) for a, b in zip(bits, bits[1:]))
    depth = max(len(b) for b in bits)
    assert sum(1 << (depth - len(b)) for b in bits) == 1 << depth
    return selected


def audit(out_dir, replay_sample=24, rehash_sample=200, seed=512026):
    witness_size = check_witness()
    ortho = check_order(51, workers=8)
    assert ortho["orthodox_excluded"], f"Q51 orthodox not excluded: {ortho}"

    expected = canonical_surviving_cases(51)
    expected_set = set(expected)
    assert len(expected) == 107902
    census_stats = check_census_completeness(expected_set)

    # Verify source-hashes.json against current files
    recorded_hashes = json.loads((out_dir / "source-hashes.json").read_text())
    for name, want in recorded_hashes.items():
        path = (TOOLS / name) if name in ("cadical", "drat-trim") else (ROOT / "code/frame" / name)
        got = hashlib.sha256(path.read_bytes()).hexdigest()
        assert got == want, f"source hash mismatch for {name}: {got} != {want}"

    # Load all records from cases.jsonl and closeout.jsonl
    verified_by_case = defaultdict(dict)
    total_solve_s = 0.0
    total_check_s = 0.0
    total_records = Counter()
    for fname in ("cases.jsonl", "closeout.jsonl"):
        p = out_dir / fname
        if not p.exists():
            continue
        with p.open() as f:
            for line in f:
                if not line.endswith("\n"):
                    continue
                r = json.loads(line)
                assert r["result"] != "SAT", f"SAT record found: {r}"
                total_records[r["result"]] += 1
                total_solve_s += r.get("t_solve", 0.0)
                total_check_s += r.get("t_check", 0.0)
                if r["result"] == "UNSAT" and r.get("drat") == "VERIFIED":
                    c = tuple(r["case"])
                    cb = r.get("cube", "")
                    # Prefer first verified record (keep source tag for colour flag reconstruction)
                    if cb not in verified_by_case[c]:
                        r_copy = dict(r)
                        r_copy["_source"] = fname
                        verified_by_case[c][cb] = r_copy

    # Verify exact partition of every canonical root
    selected_leaves = []
    depth_hist = Counter()
    sel_solve_s = 0.0
    sel_check_s = 0.0
    sel_proof_bytes = 0
    for c in expected:
        part = select_partition(c, verified_by_case[c])
        for b, r in part:
            depth_hist[len(b) // 4] += 1
            sel_solve_s += r.get("t_solve", 0.0)
            sel_check_s += r.get("t_check", 0.0)
            sel_proof_bytes += r.get("proof_bytes", 0)
            selected_leaves.append((c, b, r))

    # Re-hash a seeded sample + all deepest leaves (>= depth 4)
    rng = random.Random(seed)
    deep_leaves = [item for item in selected_leaves if len(item[1]) // 4 >= 4]
    rehash_picks = list(deep_leaves)
    other_pool = [item for item in selected_leaves if len(item[1]) // 4 < 4]
    rehash_picks.extend(rng.sample(other_pool, min(rehash_sample, len(other_pool))))

    for c, b, r in rehash_picks:
        use_col = True if r["_source"] == "closeout.jsonl" else "auto"
        base, data, sha = build_opt(51, c, b, orthodox_excluded=True, use_colour=use_col)
        assert sha == r["cnf_sha256"], f"CNF hash mismatch on {c} {b!r}: {sha} != {r['cnf_sha256']}"
        if b:
            assert layer_vars(base, c, len(b) // 4) is not None

    # Re-solve and DRAT-verify a seeded sample + 4 deepest leaves
    replay_picks = deep_leaves[:4] + rng.sample(other_pool, min(replay_sample, len(other_pool)))
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        for c, b, r in replay_picks:
            use_col = True if r["_source"] == "closeout.jsonl" else "auto"
            _, data, sha = build_opt(51, c, b, orthodox_excluded=True, use_colour=use_col)
            assert sha == r["cnf_sha256"]
            cnf = td / "c.cnf"
            prf = td / "c.drat"
            cnf.write_bytes(data)
            res = subprocess.run([TOOLS / "cadical", "-q", cnf, prf], capture_output=True)
            assert res.returncode == 20, f"replay SAT/err on {c} {b!r}: rc={res.returncode}"
            ck = subprocess.run([TOOLS / "drat-trim", cnf, prf, "-w"], capture_output=True)
            assert b"s VERIFIED" in ck.stdout.splitlines(), f"replay DRAT failed on {c} {b!r}"

    summary = dict(
        board=51,
        domination_number=27,
        independent_domination_number=27,
        upper_bound_witness_size=witness_size,
        orthodox_excluded=True,
        orthodox_check_seconds=ortho["total_seconds"],
        census=census_stats,
        canonical_roots_closed=len(expected),
        canonical_roots_open=0,
        selected_verified_leaves=len(selected_leaves),
        max_cube_depth=max(depth_hist),
        leaf_depth_histogram={str(k): v for k, v in sorted(depth_hist.items())},
        selected_solve_cpu_hours=round(sel_solve_s / 3600.0, 2),
        selected_check_cpu_hours=round(sel_check_s / 3600.0, 2),
        selected_total_cpu_hours=round((sel_solve_s + sel_check_s) / 3600.0, 2),
        selected_proof_gb=round(sel_proof_bytes / 1e9, 2),
        all_attempts_total_cpu_hours=round((total_solve_s + total_check_s) / 3600.0, 2),
        all_attempt_counts=dict(total_records),
        rehashed_leaves_verified=len(rehash_picks),
        replayed_drat_leaves_verified=len(replay_picks),
    )
    return summary


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=Path("build/q51-local"))
    ap.add_argument("--replay-sample", type=int, default=24)
    ap.add_argument("--rehash-sample", type=int, default=200)
    ap.add_argument("--save", type=Path, default=Path("data/frame/q51_closeout.json"))
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("run without -O so assertions are enabled")
    summary = audit(args.out, replay_sample=args.replay_sample, rehash_sample=args.rehash_sample)
    if args.save:
        args.save.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
