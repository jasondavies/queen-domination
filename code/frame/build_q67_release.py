"""Build the portable Q67 proof release under data/frame/q67_release/.

Reads verified UNSAT receipts from build/q67-frame-modal/{cases,closeout}.jsonl,
selects an exact minimal non-overlapping verified partition for every SAT-needed
canonical surviving root, records arithmetically excluded canonical roots and
whole-root symmetry references, sorts by deficit vector for cache-warm replay,
and writes proof-index.jsonl.zst plus release-summary.json.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess

import geom
from odd_census import canonical_surviving_cases, excluded_tight
from odd_enc_q59 import is_colour_arith_excluded
from odd_margin_bounds import cases as margin_cases, excluded as margin_excluded
from q59_closeout import BOXDIAG_CUBES, CUBES_L1, cube_layer_depth
from q67_orthodox_exclusion import check_q67_orthodox_excluded

N = 67
ROOT = Path(__file__).resolve().parents[2]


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
    assert total_mass == (1 << max_bits), f"measure mismatch for {case}"
    return selected


def sha256_file(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def build_release(src_dir, dst_dir):
    dst_dir.mkdir(parents=True, exist_ok=True)
    ortho = check_q67_orthodox_excluded(workers=8, verify_sat=True, tools_dir=ROOT / "tools")
    assert ortho["orthodox_excluded"], f"Q67 orthodox not excluded: {ortho}"

    canonical_list = canonical_surviving_cases(N)
    canonical_set = set(canonical_list)
    assert len(canonical_list) == 278447

    sym_rows = []
    total_admissible = 0
    prop21_excl = 0
    tight_excl = 0
    for c in margin_cases(N):
        total_admissible += 1
        if margin_excluded(N, c):
            prop21_excl += 1
            tight_excl += 1
            continue
        if excluded_tight(N, c):
            tight_excl += 1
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
        if is_colour_arith_excluded(N, c, orthodox_excluded=True):
            rule_counts["arith-colour-q59"] += 1
            arith_entries.append(c)
            continue
        part = select_partition(c, verified[c])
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
            out.write(json.dumps({"case": list(c), "rule": "arith-colour-q59"}, separators=(",", ":")) + "\n")
        for c, rep in sym_rows:
            out.write(json.dumps({"case": list(c), "representative": list(rep)}, separators=(",", ":")) + "\n")

    subprocess.run(
        ["zstd", "-q", "-f", "-19", str(tmp_jsonl), "-o", str(index_path)],
        check=True,
    )
    raw_bytes = tmp_jsonl.stat().st_size
    tmp_jsonl.unlink()

    selected_sat_leaves = sum(v for k, v in rule_counts.items() if k != "arith-colour-q59")
    source_hashes = json.loads((src_dir / "source-hashes.json").read_text())
    source_hashes["q67_orthodox_exclusion.py"] = sha256_file(ROOT / "code/frame/q67_orthodox_exclusion.py")
    summary = {
        "board": N,
        "domination_number": 35,
        "independent_domination_number": 35,
        "witness_file": "data/frame/q67_independent_35.json",
        "witness_sha256": sha256_file(ROOT / "data/frame/q67_independent_35.json"),
        "orthodox_exclusion": ortho,
        "lean_orthodox_proof": {
            "file": "lean/QueenDom/Q67Orthodox.lean",
            "theorem": "QueenDom.Q67Orthodox.no_q67_ee_candidate",
            "sha256": sha256_file(ROOT / "lean/QueenDom/Q67Orthodox.lean"),
        },
        "census": {
            "admissible_on_canonical_frames": total_admissible,
            "excluded_prop21": prop21_excl,
            "excluded_tight_total": tight_excl,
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
        "source_hashes": source_hashes,
    }
    summary_path = dst_dir / "release-summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--src", type=Path, default=ROOT / "build/q67-frame-modal")
    ap.add_argument("--dst", type=Path, default=ROOT / "data/frame/q67_release")
    args = ap.parse_args()
    build_release(args.src, args.dst)


if __name__ == "__main__":
    main()
