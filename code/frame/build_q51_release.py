"""Build the portable Q51 proof release under data/frame/q51_release/.

Reads verified UNSAT receipts from build/q51-local/{cases,closeout}.jsonl, selects an
exact minimal non-overlapping verified partition for every one of the 107,902 canonical
surviving roots, records the 7,914 whole-root symmetry references, sorts by deficit vector
for cache-warm replay, and writes proof-index.jsonl.zst plus release-summary.json.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess

import geom
from odd_census import canonical_surviving_cases, excluded_tight
from odd_enc_opt import should_use_colour
from odd_margin_bounds import cases as margin_cases, excluded as margin_excluded
from odd_orthodox_moments import check_order

ROOT = Path(__file__).resolve().parents[2]
CUBES = tuple(format(i, "04b") for i in range(16))


def select_partition(case, verified_map):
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


def sha256_file(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def build_release(src_dir, dst_dir):
    dst_dir.mkdir(parents=True, exist_ok=True)
    ortho = check_order(51, workers=8)
    assert ortho["orthodox_excluded"], f"Q51 orthodox not excluded: {ortho}"

    canonical_list = canonical_surviving_cases(51)
    canonical_set = set(canonical_list)
    assert len(canonical_list) == 107902

    # Reconstruct all non-canonical surviving cases on canonical frames for symmetry rows
    sym_rows = []
    total_admissible = 0
    prop21_excl = 0
    tight_excl = 0
    for c in margin_cases(51):
        total_admissible += 1
        if margin_excluded(51, c):
            prop21_excl += 1
            tight_excl += 1
            continue
        if excluded_tight(51, c):
            tight_excl += 1
            continue
        rep = geom.canonical(c)
        assert rep in canonical_set
        if rep != c:
            sym_rows.append((c, rep))
    assert len(sym_rows) == 7914

    # Load all verified UNSAT records from Pass 1 + Pass 2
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
                        use_col = True if fname == "closeout.jsonl" else should_use_colour(51, c)
                        verified[c][cb] = {
                            "rule": "colour-opt" if use_col else "frame-opt",
                            "cnf": r["cnf_sha256"],
                            "proof": r["proof_sha256"],
                            "proof_bytes": r["proof_bytes"],
                            "t_solve": r["t_solve"],
                            "t_check": r["t_check"],
                        }

    # Sort representatives by (deficits, margins) so replay workers reuse base_prod_amo
    # without cache misses, and put heavy split roots first within each deficit class!
    rep_entries = []
    rule_counts = Counter()
    depth_hist = Counter()
    total_solve_s = 0.0
    total_check_s = 0.0
    total_proof_bytes = 0

    for c in canonical_list:
        part = select_partition(c, verified[c])
        leaves = []
        for b, rec in part:
            rule_counts[rec["rule"]] += 1
            depth_hist[len(b) // 4] += 1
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
    sym_rows.sort(key=lambda item: (item[0][4:], item[0][:4]))

    index_path = dst_dir / "proof-index.jsonl.zst"
    tmp_jsonl = dst_dir / ".proof-index.jsonl.tmp"
    with tmp_jsonl.open("w") as out:
        for c, leaves in rep_entries:
            row = {"case": list(c), "leaves": leaves}
            out.write(json.dumps(row, separators=(",", ":")) + "\n")
        for c, rep in sym_rows:
            row = {"case": list(c), "representative": list(rep)}
            out.write(json.dumps(row, separators=(",", ":")) + "\n")

    subprocess.run(
        ["zstd", "-q", "-f", "-19", str(tmp_jsonl), "-o", str(index_path)],
        check=True,
    )
    raw_bytes = tmp_jsonl.stat().st_size
    tmp_jsonl.unlink()

    summary = {
        "board": 51,
        "domination_number": 27,
        "independent_domination_number": 27,
        "witness_file": "data/frame/q51_independent_27.json",
        "witness_sha256": sha256_file(ROOT / "data/frame/q51_independent_27.json"),
        "orthodox_exclusion": ortho,
        "census": {
            "admissible_on_canonical_frames": total_admissible,
            "excluded_prop21": prop21_excl,
            "excluded_tight_total": tight_excl,
            "surviving_on_canonical_frames": len(canonical_list) + len(sym_rows),
            "canonical_representatives": len(canonical_list),
            "symmetry_references": len(sym_rows),
        },
        "index": {
            "file": "proof-index.jsonl.zst",
            "compressed_bytes": index_path.stat().st_size,
            "uncompressed_bytes": raw_bytes,
            "sha256": sha256_file(index_path),
            "total_rows": len(canonical_list) + len(sym_rows),
            "selected_leaves": sum(rule_counts.values()),
            "leaves_by_rule": dict(sorted(rule_counts.items())),
            "max_cube_depth": max(depth_hist),
            "depth_histogram": {str(k): v for k, v in sorted(depth_hist.items())},
        },
        "recorded_compute": {
            "selected_solve_cpu_hours": round(total_solve_s / 3600.0, 2),
            "selected_check_cpu_hours": round(total_check_s / 3600.0, 2),
            "selected_total_cpu_hours": round((total_solve_s + total_check_s) / 3600.0, 2),
            "selected_drat_proof_gb": round(total_proof_bytes / 1e9, 2),
        },
        "source_hashes": json.loads((src_dir / "source-hashes.json").read_text()),
    }
    summary_path = dst_dir / "release-summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--src", type=Path, default=ROOT / "build/q51-local")
    ap.add_argument("--dst", type=Path, default=ROOT / "data/frame/q51_release")
    args = ap.parse_args()
    build_release(args.src, args.dst)


if __name__ == "__main__":
    main()
