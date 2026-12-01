"""Independent end-to-end audit of the Q67 lower and upper bound proof records.

Verifies:
  1. Upper bound: data/frame/q67_independent_35.json is an independent 35-queen dominating set of Q67.
  2. Orthodox exclusion: q67_orthodox_exclusion.check_q67_orthodox_excluded(verify_sat=True)
     runs both odd_orthodox_moments.check_order(67) and check_q51_orthodox_independent(67)
     (0 hits on EO_0..OO_2), performs the exact 6-queen finite reduction on the 2 mirror EE
     moment keys, and freshly solves + DRAT-verifies the canonical 28-queen residual SAT CNF
     with CaDiCaL + drat-trim (independently of the Lean 4 576 < 578 proof in
     lean/QueenDom/Q67Orthodox.lean).
  3. Census completeness: every admissible case in odd_margin_bounds.cases(67) is either excluded
     by odd_census.excluded_tight or maps under geom.canonical to one of the 278,447 canonical roots.
  4. Partition completeness: every canonical root is either arithmetically excluded by
     odd_enc_q59.is_colour_arith_excluded(67, case, orthodox_excluded=True) OR is exactly partitioned
     by DRAT-verified UNSAT leaves from build/q67-frame-modal/{cases,closeout}.jsonl, with zero SAT
     or unverified leaves.
  5. Provenance & spot-replay: verifies source-hashes.json against files on disk, rebuilds and
     checks CNF SHA-256 digests on a seeded sample (including all diagrep and deepest leaves), and
     independently re-solves and DRAT-checks a sample with CaDiCaL + drat-trim.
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
from odd_diag_repeats import build_q59_diagrep
from odd_enc_q59 import build_q59, is_colour_arith_excluded
from odd_margin_bounds import cases as margin_cases, excluded as margin_excluded
from q59_closeout import BOXDIAG_CUBES, CUBES_L1, cube_layer_depth
from q67_orthodox_exclusion import check_q67_orthodox_excluded

N = 67
K = 34
ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"


def check_witness():
    p = ROOT / "data/frame/q67_independent_35.json"
    data = json.loads(p.read_text())
    D = [tuple(q) for q in data["set_col_row"]]
    assert len(D) == 35 and len(set(D)) == 35
    assert all(0 <= x < N and 0 <= y < N for x, y in D)
    R, C, T, S = geom.lines(D)
    assert min(len(R), len(C), len(T), len(S)) == 35, "witness is not independent"
    assert geom.dominated(N, D), "witness does not dominate Q67"
    return len(D)


def check_census_completeness(expected_set):
    total_admissible = 0
    prop21_excluded = 0
    tight_excluded = 0
    sym_mapped = 0
    for c in margin_cases(N):
        total_admissible += 1
        if margin_excluded(N, c):
            prop21_excluded += 1
            tight_excluded += 1
            continue
        if excluded_tight(N, c):
            tight_excluded += 1
            continue
        rep = geom.canonical(c)
        assert not excluded_tight(N, rep), f"excluded_tight not symmetry-invariant on {c} -> {rep}"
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
    ml, mr, mb, mt = case[:4]
    is_sq = (N - 1 - ml - mr) == (N - 1 - mb - mt)
    has_boxdiag = any(b.startswith("d") for b in verified_map)
    selected = []

    def visit(b):
        if b in verified_map:
            selected.append((b, verified_map[b]))
            return
        if b == "" and is_sq and has_boxdiag:
            for ch in BOXDIAG_CUBES:
                visit(ch)
            return
        if cube_layer_depth(b) >= 28:
            raise ValueError(f"incomplete partition for {case} at {b!r}")
        for ch in CUBES_L1:
            visit(b + ch)

    visit("")
    max_bits = max(
        (2 + 4 * cube_layer_depth(b)) if b.startswith("d") else (4 * cube_layer_depth(b))
        for b, _ in selected
    )
    total_mass = sum(
        1 << (max_bits - ((2 + 4 * cube_layer_depth(b)) if b.startswith("d") else (4 * cube_layer_depth(b))))
        for b, _ in selected
    )
    assert total_mass == (1 << max_bits), f"measure mismatch for {case}: {total_mass} != {1 << max_bits}"
    return selected


def audit(out_dir, replay_sample=24, rehash_sample=300, seed=672026):
    witness_size = check_witness()
    ortho = check_q67_orthodox_excluded(workers=8, verify_sat=True, tools_dir=TOOLS)
    assert ortho["orthodox_excluded"], ortho

    hash_path = out_dir / "source-hashes.json"
    saved_hashes = json.loads(hash_path.read_text())
    verified_modal_hashes = 0
    for name, expected in saved_hashes.items():
        if name == "q67_orthodox_exclusion.py":
            # Modal SAT workers never imported q67_orthodox_exclusion.py; replaced post-review
            # with the DRAT-verified 28-queen residual SAT certificate checked above.
            continue
        p = (TOOLS / name) if name in ("cadical", "drat-trim") else (ROOT / "code/frame" / name)
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == expected, f"source hash mismatch for {name}: {actual} != {expected}"
        verified_modal_hashes += 1
    current_orthodox_sha = hashlib.sha256((ROOT / "code/frame/q67_orthodox_exclusion.py").read_bytes()).hexdigest()
    lean_orthodox_sha = hashlib.sha256((ROOT / "lean/QueenDom/Q67Orthodox.lean").read_bytes()).hexdigest()

    verified = defaultdict(dict)
    all_records = Counter()
    all_cpu_s = 0.0
    for fname in ("cases.jsonl", "closeout.jsonl"):
        p = out_dir / fname
        if not p.exists():
            continue
        with p.open() as f:
            for line in f:
                if not line.endswith("\n"):
                    continue
                r = json.loads(line)
                all_records[r["result"]] += 1
                all_cpu_s += r.get("t_solve", 0.0) + r.get("t_check", 0.0)
                c = tuple(r["case"])
                if r["result"] == "SAT":
                    raise AssertionError(f"Found SAT record in {fname}: {r}")
                if r["result"] == "UNSAT":
                    assert r.get("drat") == "VERIFIED", f"UNSAT without VERIFIED: {r}"
                    cb = r.get("cube", "")
                    if cb not in verified[c]:
                        verified[c][cb] = r

    canonical_cases = canonical_surviving_cases(N)
    census = check_census_completeness(set(canonical_cases))

    selected_leaves = []
    arith_roots = 0
    depth_hist = Counter()
    enc_hist = Counter()
    sel_solve_s = 0.0
    sel_check_s = 0.0

    for c in canonical_cases:
        if is_colour_arith_excluded(N, c, orthodox_excluded=True):
            arith_roots += 1
            enc_hist["arith-colour-q59"] += 1
            continue
        part = select_partition(c, verified[c])
        for cb, rec in part:
            selected_leaves.append((c, cb, rec))
            tag = f"dL{cube_layer_depth(cb)}" if cb.startswith("d") else f"L{cube_layer_depth(cb)}"
            depth_hist[tag] += 1
            enc_hist[rec.get("encoding", "unknown")] += 1
            sel_solve_s += rec.get("t_solve", 0.0)
            sel_check_s += rec.get("t_check", 0.0)

    def rebuild(c, cb, rec):
        enc_name = rec["encoding"]
        if enc_name == "colour-q59-diagrep":
            return build_q59_diagrep(N, c, cb, orthodox_excluded=True, use_colour=True)
        return build_q59(N, c, cb, orthodox_excluded=True, use_colour=(enc_name == "colour-q59"))

    rng = random.Random(seed)
    diagrep_leaves = [x for x in selected_leaves if x[2].get("encoding") == "colour-q59-diagrep"]
    by_depth = sorted(selected_leaves, key=lambda x: (-len(x[1]), x[0], x[1]))
    seen_k = set()
    rehash_list = []
    for item in diagrep_leaves + by_depth[:30] + rng.sample(by_depth[30:], min(rehash_sample, len(by_depth[30:]))):
        k_id = (item[0], item[1])
        if k_id not in seen_k:
            seen_k.add(k_id)
            rehash_list.append(item)
    for c, cb, rec in rehash_list:
        _, data, sha = rebuild(c, cb, rec)
        assert sha == rec["cnf_sha256"], f"CNF hash mismatch on {c} {cb}"
        assert len(data) == rec["cnf_bytes"], f"CNF size mismatch on {c} {cb}"

    fast_pool = [x for x in selected_leaves if x[2].get("t_solve", 999) <= 15.0 and x[2].get("encoding") != "colour-q59-diagrep"]
    deep_pool = [x for x in by_depth[:20] if x[2].get("t_solve", 999) <= 25.0]
    replay_list = []
    seen_r = set()
    for item in diagrep_leaves + deep_pool[:6] + rng.sample(fast_pool, min(replay_sample, len(fast_pool))):
        k_id = (item[0], item[1])
        if k_id not in seen_r:
            seen_r.add(k_id)
            replay_list.append(item)
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        cnf, prf = td / "r.cnf", td / "r.drat"
        for c, cb, rec in replay_list:
            _, data, sha = rebuild(c, cb, rec)
            assert sha == rec["cnf_sha256"]
            cnf.write_bytes(data)
            r = subprocess.run([TOOLS / "cadical", "-q", "-t", "240", cnf, prf], capture_output=True)
            assert r.returncode == 20, f"spot replay not UNSAT on {c} {cb} (rc={r.returncode})"
            ck = subprocess.run([TOOLS / "drat-trim", cnf, prf, "-w", "-t", "240"], capture_output=True)
            assert b"s VERIFIED" in ck.stdout.splitlines(), f"spot replay DRAT failed on {c} {cb}"

    return dict(
        n=N,
        result="gamma(Q_67) = i(Q_67) = 35",
        witness_independent_size=witness_size,
        orthodox_exclusion=ortho,
        lean_orthodox_proof=dict(
            file="lean/QueenDom/Q67Orthodox.lean",
            theorem="QueenDom.Q67Orthodox.no_q67_ee_candidate",
            sha256=lean_orthodox_sha,
        ),
        q67_orthodox_exclusion_sha256=current_orthodox_sha,
        source_hashes_verified=verified_modal_hashes,
        census=census,
        arith_excluded_roots=arith_roots,
        sat_closed_roots=len(canonical_cases) - arith_roots,
        selected_verified_sat_leaves=len(selected_leaves),
        selected_encodings=dict(sorted(enc_hist.items())),
        selected_depth_histogram=dict(sorted(depth_hist.items())),
        selected_cpu_h=round((sel_solve_s + sel_check_s) / 3600.0, 2),
        selected_solve_h=round(sel_solve_s / 3600.0, 2),
        selected_check_h=round(sel_check_s / 3600.0, 2),
        all_attempts_cpu_h=round(all_cpu_s / 3600.0, 2),
        all_records=dict(all_records),
        rehashed_leaves=len(rehash_list),
        replayed_and_drat_checked_leaves=len(replay_list),
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", type=Path, default=ROOT / "build/q67-frame-modal")
    ap.add_argument("--write", type=Path, default=ROOT / "data/frame/q67_closeout.json")
    ap.add_argument("--replay-sample", type=int, default=24)
    ap.add_argument("--rehash-sample", type=int, default=300)
    args = ap.parse_args()
    rep = audit(args.out_dir, replay_sample=args.replay_sample, rehash_sample=args.rehash_sample)
    txt = json.dumps(rep, indent=2) + "\n"
    if args.write:
        args.write.write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
