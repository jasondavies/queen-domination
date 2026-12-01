"""Independent end-to-end audit for even-board frame proofs (Q_68, Q_70, ...).

Verifies:
  1. Upper bound witness (q<N>_independent_<k+1>.json or q<N>_<k+1>.json) dominates Q_N.
  2. Dual odd-line monochromatic moment exclusion (even_oddline_moments.py primary + brute-force).
  3. Source & binary SHA-256 hashes against build/q<N>-local/source-hashes.json.
  4. Complete census of all admissible 8-tuples on canonical frames -> excluded_even + symmetry
     mapping + canonical survivors.
  5. Complete partition of every canonical survivor into arith-colour-even or DRAT-verified
     UNSAT SAT leaves (with zero SAT or unverified leaves).
  6. CNF SHA-256 re-hashing (all colour-even-no-odd-perm leaves + 30 slowest + seeded sample)
     and independent CaDiCaL + drat-trim spot-replays.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile

from even_census import all_admissible_even, canonical_surviving_even, excluded_even
from even_enc_opt import build_even_opt, is_even_arith_excluded
from even_oddline_moments import (
    build_even_no_odd_perm_any,
    verify_odd_line_excluded_bruteforce,
    verify_odd_line_excluded_even,
)
import geom
from q59_closeout import BOXDIAG_CUBES, CUBES_L1, cube_layer_depth

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"


def check_witness(n):
    target_size = n // 2 + 1
    indep_p = ROOT / f"data/frame/q{n}_independent_{target_size}.json"
    plain_p = ROOT / f"data/frame/q{n}_{target_size}.json"
    p = indep_p if indep_p.exists() else plain_p
    data = json.loads(p.read_text())
    D = [tuple(q) for q in data["set_col_row"]]
    assert len(D) == target_size and len(set(D)) == target_size
    assert all(0 <= x < n and 0 <= y < n for x, y in D)
    assert geom.dominated(n, D), f"witness does not dominate Q{n}"
    R, C, T, S = geom.lines(D)
    indep = min(len(R), len(C), len(T), len(S)) == target_size
    return str(p.relative_to(ROOT)), len(D), indep


def check_census_completeness(n, expected_set):
    total_admissible = 0
    excluded_cnt = 0
    sym_mapped = 0
    for c in all_admissible_even(n):
        total_admissible += 1
        if excluded_even(n, c):
            excluded_cnt += 1
            continue
        rep = geom.canonical(c)
        assert not excluded_even(n, rep), f"excluded_even not symmetry-invariant on {c} -> {rep}"
        assert rep in expected_set, f"missing canonical representative {rep} for {c}"
        if rep != c:
            sym_mapped += 1
    return dict(
        total_admissible_on_canonical_frames=total_admissible,
        excluded_corner_cap=excluded_cnt,
        symmetry_mapped_noncanonical=sym_mapped,
        canonical_surviving=len(expected_set),
    )


def select_partition(n, case, verified_map):
    ml, mr, mb, mt = case[:4]
    is_sq = (n - 1 - ml - mr) == (n - 1 - mb - mt)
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
        if cube_layer_depth(b) >= 12:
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
    assert total_mass == (1 << max_bits), f"measure mismatch for {case}"
    return selected


def _build_for_record(n, case, cube, encoding):
    if encoding == "colour-even-no-odd-perm":
        return build_even_no_odd_perm_any(n, case, cube, use_colour=True)
    if encoding == "colour-even":
        return build_even_opt(n, case, cube, use_colour=True)
    if encoding == "frame-even":
        return build_even_opt(n, case, cube, use_colour=False)
    raise ValueError(f"unknown encoding {encoding!r}")


def audit(n, out_dir, replay_sample=24, rehash_sample=300, seed=None):
    if seed is None:
        seed = n * 10000 + 2026
    witness_file, witness_size, witness_indep = check_witness(n)
    odd_line_excluded = verify_odd_line_excluded_even(n) and verify_odd_line_excluded_bruteforce(n)

    hash_path = out_dir / "source-hashes.json"
    saved_hashes = json.loads(hash_path.read_text())
    for name, expected in saved_hashes.items():
        p = (TOOLS / name) if name in ("cadical", "drat-trim") else (ROOT / "code/frame" / name)
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == expected, f"source hash mismatch for {name}"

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

    canonical_cases = canonical_surviving_even(n)
    census = check_census_completeness(n, set(canonical_cases))

    selected_leaves = []
    arith_roots = 0
    depth_hist = Counter()
    enc_hist = Counter()
    sel_solve_s = 0.0
    sel_check_s = 0.0

    for c in canonical_cases:
        if is_even_arith_excluded(n, c):
            arith_roots += 1
            enc_hist["arith-colour-even"] += 1
            continue
        part = select_partition(n, c, verified[c])
        for cb, rec in part:
            selected_leaves.append((c, cb, rec))
            tag = f"dL{cube_layer_depth(cb)}" if cb.startswith("d") else f"L{cube_layer_depth(cb)}"
            depth_hist[tag] += 1
            enc_hist[rec.get("encoding", "unknown")] += 1
            sel_solve_s += rec.get("t_solve", 0.0)
            sel_check_s += rec.get("t_check", 0.0)

    rng = random.Random(seed)
    by_time = sorted(selected_leaves, key=lambda x: (-x[2].get("t_solve", 0.0), x[0], x[1]))
    mono_leaves = [x for x in selected_leaves if x[2].get("encoding") == "colour-even-no-odd-perm"]
    seen_rehash = set()
    rehash_list = []
    for item in mono_leaves + by_time[:30] + rng.sample(by_time[30:], min(rehash_sample, len(by_time[30:]))):
        key = (item[0], item[1])
        if key not in seen_rehash:
            seen_rehash.add(key)
            rehash_list.append(item)
    for c, cb, rec in rehash_list:
        _, data, sha = _build_for_record(n, c, cb, rec["encoding"])
        assert sha == rec["cnf_sha256"], f"CNF hash mismatch on {c} {cb}"
        assert len(data) == rec["cnf_bytes"], f"CNF size mismatch on {c} {cb}"

    fast_pool = [
        x for x in selected_leaves
        if x[2].get("t_solve", 999) <= 20.0 and x[2].get("encoding") != "colour-even-no-odd-perm"
    ]
    replay_list = mono_leaves + rng.sample(fast_pool, min(replay_sample, len(fast_pool)))
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        cnf, prf = td / "r.cnf", td / "r.drat"
        for c, cb, rec in replay_list:
            _, data, sha = _build_for_record(n, c, cb, rec["encoding"])
            assert sha == rec["cnf_sha256"]
            cnf.write_bytes(data)
            r = subprocess.run([TOOLS / "cadical", "-q", "-t", "90", cnf, prf], capture_output=True)
            assert r.returncode == 20, f"spot replay not UNSAT on {c} {cb} (rc={r.returncode})"
            ck = subprocess.run([TOOLS / "drat-trim", cnf, prf, "-w", "-t", "180"], capture_output=True)
            assert b"s VERIFIED" in ck.stdout.splitlines(), f"spot replay DRAT failed on {c} {cb}"

    target = n // 2 + 1
    result_str = f"gamma(Q_{n}) = i(Q_{n}) = {target}" if witness_indep else f"gamma(Q_{n}) = {target}"
    return dict(
        n=n,
        result=result_str,
        witness_file=witness_file,
        witness_size=witness_size,
        witness_independent=witness_indep,
        odd_line_monochromatic_moment_excluded=odd_line_excluded,
        source_hashes_verified=len(saved_hashes),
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
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--out-dir", type=Path)
    ap.add_argument("--write", type=Path)
    ap.add_argument("--replay-sample", type=int, default=24)
    ap.add_argument("--rehash-sample", type=int, default=300)
    args = ap.parse_args()
    out_dir = args.out_dir or (ROOT / f"build/q{args.n}-local")
    write_path = args.write or (ROOT / f"data/frame/q{args.n}_closeout.json")
    rep = audit(args.n, out_dir, replay_sample=args.replay_sample, rehash_sample=args.rehash_sample)
    txt = json.dumps(rep, indent=2) + "\n"
    write_path.write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
