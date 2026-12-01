"""Build a portable even-board proof release under data/frame/q<N>_release/ (Q_68, Q_70, ...).

Reads verified UNSAT receipts from build/q<N>-local/{cases,closeout}.jsonl, selects
an exact minimal non-overlapping verified partition for every SAT-needed canonical
surviving root, records arithmetically excluded canonical roots and whole-root
symmetry references, sorts by deficit vector for cache-warm replay, and writes
proof-index.jsonl.zst plus release-summary.json.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess

from even_census import all_admissible_even, canonical_surviving_even, excluded_even
from even_enc_opt import is_even_arith_excluded
from even_oddline_moments import (
    verify_odd_line_excluded_bruteforce,
    verify_odd_line_excluded_even,
)
import geom
from q59_closeout import BOXDIAG_CUBES, CUBES_L1, cube_layer_depth

ROOT = Path(__file__).resolve().parents[2]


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


def sha256_file(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def find_witness(n):
    k1 = n // 2 + 1
    p_ind = ROOT / f"data/frame/q{n}_independent_{k1}.json"
    p_plain = ROOT / f"data/frame/q{n}_{k1}.json"
    p = p_ind if p_ind.exists() else p_plain
    data = json.loads(p.read_text())
    D = [tuple(q) for q in data["set_col_row"]]
    assert len(D) == k1 and len(set(D)) == k1 and geom.dominated(n, D)
    R, C, T, S = geom.lines(D)
    indep = min(len(R), len(C), len(T), len(S)) == k1
    return p, indep


def build_release(n, src_dir, dst_dir):
    dst_dir.mkdir(parents=True, exist_ok=True)
    assert verify_odd_line_excluded_even(n) and verify_odd_line_excluded_bruteforce(n)
    witness_path, witness_indep = find_witness(n)

    canonical_list = canonical_surviving_even(n)
    canonical_set = set(canonical_list)

    sym_rows = []
    total_admissible = 0
    excl_cnt = 0
    for c in all_admissible_even(n):
        total_admissible += 1
        if excluded_even(n, c):
            excl_cnt += 1
            continue
        rep = geom.canonical(c)
        assert rep in canonical_set
        if rep != c:
            sym_rows.append((c, rep))

    verified = defaultdict(dict)
    for fname in ("cases.jsonl", "closeout.jsonl"):
        p = src_dir / fname
        if not p.exists():
            continue
        with p.open() as f:
            for line in f:
                if not line.endswith("\n"):
                    continue
                r = json.loads(line)
                if r["result"] == "SAT":
                    raise ValueError(f"unexpected SAT record: {r}")
                if r["result"] == "UNSAT" and r.get("drat") == "VERIFIED":
                    c = tuple(r["case"])
                    cb = r.get("cube", "")
                    if cb not in verified[c]:
                        verified[c][cb] = {
                            "rule": r["encoding"],
                            "cnf": r["cnf_sha256"],
                            "proof": r["proof_sha256"],
                            "proof_bytes": r["proof_bytes"],
                            "t_solve": r["t_solve"],
                            "t_check": r["t_check"],
                        }

    rep_entries = []
    arith_entries = []
    rule_counts = Counter()
    depth_hist = Counter()
    total_solve_s = 0.0
    total_check_s = 0.0
    total_proof_bytes = 0

    for c in canonical_list:
        if is_even_arith_excluded(n, c):
            rule_counts["arith-colour-even"] += 1
            arith_entries.append(c)
            continue
        part = select_partition(n, c, verified[c])
        leaves = []
        for b, rec in part:
            rule_counts[rec["rule"]] += 1
            tag = f"dL{cube_layer_depth(b)}" if b.startswith("d") else f"L{cube_layer_depth(b)}"
            depth_hist[tag] += 1
            total_solve_s += rec["t_solve"]
            total_check_s += rec["t_check"]
            total_proof_bytes += rec["proof_bytes"]
            leaves.append([
                b,
                {
                    "rule": rec["rule"],
                    "cnf": rec["cnf"],
                    "proof": rec["proof"],
                    "proof_bytes": rec["proof_bytes"],
                },
            ])
        rep_entries.append((c, leaves))

    rep_entries.sort(key=lambda item: (item[0][4:], -len(item[1]), item[0][:4]))
    arith_entries.sort(key=lambda c: (c[4:], c[:4]))
    sym_rows.sort(key=lambda item: (item[0][4:], item[0][:4]))

    index_path = dst_dir / "proof-index.jsonl.zst"
    tmp_jsonl = dst_dir / ".proof-index.jsonl.tmp"
    with tmp_jsonl.open("w") as out:
        for c, leaves in rep_entries:
            out.write(json.dumps({"case": list(c), "leaves": leaves}, separators=(",", ":")) + "\n")
        for c in arith_entries:
            out.write(json.dumps({"case": list(c), "rule": "arith-colour-even"}, separators=(",", ":")) + "\n")
        for c, rep in sym_rows:
            out.write(json.dumps({"case": list(c), "representative": list(rep)}, separators=(",", ":")) + "\n")

    subprocess.run(
        ["zstd", "-q", "-f", "-19", str(tmp_jsonl), "-o", str(index_path)],
        check=True,
    )
    raw_bytes = tmp_jsonl.stat().st_size
    tmp_jsonl.unlink()

    source_hashes = json.loads((src_dir / "source-hashes.json").read_text())
    source_hashes["even_oddline_moments.py"] = sha256_file(
        ROOT / "code/frame/even_oddline_moments.py"
    )

    selected_sat_leaves = sum(v for k, v in rule_counts.items() if k != "arith-colour-even")
    summary = {
        "board": n,
        "domination_number": n // 2 + 1,
        "independent_domination_number": (n // 2 + 1) if witness_indep else None,
        "witness_file": str(witness_path.relative_to(ROOT)),
        "witness_sha256": sha256_file(witness_path),
        "witness_independent": witness_indep,
        "odd_line_monochromatic_excluded": True,
        "census": {
            "admissible_on_canonical_frames": total_admissible,
            "excluded_corner_cap": excl_cnt,
            "surviving_on_canonical_frames": len(canonical_list) + len(sym_rows),
            "canonical_representatives": len(canonical_list),
            "arith_excluded_representatives": len(arith_entries),
            "sat_representatives": len(rep_entries),
            "symmetry_references": len(sym_rows),
        },
        "index": {
            "file": "proof-index.jsonl.zst",
            "compressed_bytes": index_path.stat().st_size,
            "uncompressed_bytes": raw_bytes,
            "sha256": sha256_file(index_path),
            "total_rows": len(canonical_list) + len(sym_rows),
            "selected_sat_leaves": selected_sat_leaves,
            "leaves_by_rule": dict(sorted(rule_counts.items())),
            "depth_histogram": dict(sorted(depth_hist.items())),
        },
        "recorded_compute": {
            "selected_solve_cpu_hours": round(total_solve_s / 3600.0, 2),
            "selected_check_cpu_hours": round(total_check_s / 3600.0, 2),
            "selected_total_cpu_hours": round((total_solve_s + total_check_s) / 3600.0, 2),
            "selected_drat_proof_gb": round(total_proof_bytes / 1e9, 2),
        },
        "source_hashes": dict(sorted(source_hashes.items())),
    }
    summary_path = dst_dir / "release-summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--src", type=Path)
    ap.add_argument("--dst", type=Path)
    args = ap.parse_args()
    src = args.src or (ROOT / f"build/q{args.n}-local")
    dst = args.dst or (ROOT / f"data/frame/q{args.n}_release")
    build_release(args.n, src, dst)


if __name__ == "__main__":
    main()
