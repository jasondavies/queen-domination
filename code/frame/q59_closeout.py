"""Partition auditor and adaptive closeout runner for Q59 (and general Q_(4m-1)) using odd_enc_q59.

Supports hybrid cube trees:
  - Arithmetically excluded roots (is_colour_arith_excluded) require 0 SAT leaves.
  - Square roots (w == h) split first into 4 box-diagonal cubes (d00, d01, d10, d11),
    and then each surviving d?? cube splits adaptively into 16 layer_vars children
    (d?? + 0000..1111, etc.).
  - Non-square roots split adaptively into 16 layer_vars children (0000..1111, etc.).
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
import fcntl
import json
from pathlib import Path
import time

from odd_census import canonical_surviving_cases, group_label
from odd_enc_q59 import is_colour_arith_excluded
from odd_orthodox_moments import check_order
from q59_batch import (
    BOXDIAG_CUBES,
    CUBES_L1,
    NEAR_L1_GROUPS,
    SQ_BOXDIAG_GROUPS,
    solve_case_q59,
)


def max_layers(n, case):
    ml, mr, mb, mt = case[:4]
    w = n - 1 - ml - mr
    h = n - 1 - mb - mt
    return (min(w, h) - 1) // 2


def cube_layer_depth(cube):
    rest = cube[3:] if cube.startswith("d") else cube
    return len(rest) // 4


def cube_children(n, case, cube, prefer_boxdiag=True):
    """Return the exhaustive child partition of `cube` (4 box-diag cubes or 16 layer_vars cubes)."""
    ml, mr, mb, mt = case[:4]
    is_sq = (n - 1 - ml - mr) == (n - 1 - mb - mt)
    if cube == "" and is_sq and prefer_boxdiag:
        return BOXDIAG_CUBES
    if cube_layer_depth(cube) >= max_layers(n, case):
        return ()
    return tuple(cube + ch for ch in CUBES_L1)


def cube_ancestors(cube):
    """Strict ancestor prefixes of `cube` from root "" downward."""
    if not cube:
        return ()
    out = [""]
    if cube.startswith("d"):
        if len(cube) > 3:
            out.append(cube[:3])
            for i in range(7, len(cube), 4):
                out.append(cube[:i])
    else:
        for i in range(4, len(cube), 4):
            out.append(cube[:i])
    return tuple(out)


def initial_pass1_cubes(n, case, split_hard=True):
    """Pass-1 leaf cubes for a non-arithmetically-excluded root."""
    if not split_hard:
        return ("",)
    g = group_label(n, case)
    if g == "sq_0":
        return ("d00", "d01", "d10") + tuple("d11" + ch for ch in CUBES_L1)
    if g in SQ_BOXDIAG_GROUPS:
        return BOXDIAG_CUBES
    if g in NEAR_L1_GROUPS:
        return CUBES_L1
    return ("",)


def open_frontier(
    n,
    case,
    verified_cubes,
    attempted_max,
    retry_seconds=120,
    split_boxdiag_at=60,
    split_hard=True,
    arith_excluded=False,
):
    """Compute exact remaining open leaf cubes needed to close `case`."""
    if arith_excluded or "" in verified_cubes:
        return []

    ml, mr, mb, mt = case[:4]
    is_sq = (n - 1 - ml - mr) == (n - 1 - mb - mt)
    all_seen = verified_cubes | set(attempted_max.keys())

    # Determine which internal nodes already have descendants (or initial split seeds)
    touched = set()
    has_boxdiag = False
    for b in all_seen:
        if b.startswith("d"):
            has_boxdiag = True
        for anc in cube_ancestors(b):
            touched.add(anc)

    if split_hard and not all_seen:
        return list(initial_pass1_cubes(n, case, split_hard=True))

    if split_hard and group_label(n, case) == "sq_0" and "d11" not in verified_cubes:
        if is_sq:
            touched.add("")
            touched.add("d11")
            has_boxdiag = True

    lim_depth = max_layers(n, case)
    out = []

    def visit(b):
        if b in verified_cubes:
            return
        if b in touched:
            use_bd = (b == "" and is_sq and (has_boxdiag or not any(x and not x.startswith("d") for x in all_seen)))
            children = cube_children(n, case, b, prefer_boxdiag=use_bd)
            if children:
                for ch in children:
                    visit(ch)
                return
        prev_lim = attempted_max.get(b, 0)
        # Split d?? box-diagonal leaves directly once they hit split_boxdiag_at (saves retrying L0 d11!)
        thresh = split_boxdiag_at if (b.startswith("d") and len(b) == 3) else retry_seconds
        if prev_lim >= thresh:
            children = cube_children(n, case, b, prefer_boxdiag=is_sq)
            if children and cube_layer_depth(b) < lim_depth:
                for ch in children:
                    visit(ch)
                return
        out.append(b)

    visit("")
    return out


def load_state(out_dir, files=("cases.jsonl", "closeout.jsonl")):
    verified = defaultdict(set)
    arith = set()
    attempted_max = defaultdict(dict)
    counts = Counter()
    total_cpu_s = 0.0
    for name in files:
        p = Path(out_dir) / name
        if not p.exists():
            continue
        with p.open() as f:
            for line in f:
                if not line.endswith("\n"):
                    continue
                r = json.loads(line)
                c = tuple(r["case"])
                cb = r.get("cube", "")
                res = r["result"]
                total_cpu_s += r.get("t_solve", 0.0) + r.get("t_check", 0.0)
                if res == "ARITH_EXCLUDED":
                    arith.add(c)
                    counts["ARITH_EXCLUDED"] += 1
                elif res == "UNSAT" and r.get("drat") == "VERIFIED":
                    verified[c].add(cb)
                    counts["UNSAT_records"] += 1
                elif res == "SAT":
                    counts["SAT_records"] += 1
                else:
                    lim = r.get("limit", 0)
                    if lim > attempted_max[c].get(cb, 0):
                        attempted_max[c][cb] = lim
                    counts[f"{res}_records"] += 1
    return verified, arith, attempted_max, counts, total_cpu_s


def audit(n, out_dir, retry_seconds=120, split_boxdiag_at=60, split_hard=True):
    all_cs = canonical_surviving_cases(n)
    verified, arith, attempted_max, counts, total_cpu_s = load_state(out_dir)
    open_roots = 0
    arith_roots = 0
    frontier = []
    by_grp_tag = Counter()
    for c in all_cs:
        is_ar = (c in arith) or is_colour_arith_excluded(n, c, orthodox_excluded=True)
        if is_ar:
            arith_roots += 1
            continue
        rem = open_frontier(
            n,
            c,
            verified[c],
            attempted_max[c],
            retry_seconds=retry_seconds,
            split_boxdiag_at=split_boxdiag_at,
            split_hard=split_hard,
            arith_excluded=False,
        )
        if rem:
            open_roots += 1
            g = group_label(n, c)
            for cb in rem:
                frontier.append((c, cb))
                tag = f"dL{cube_layer_depth(cb)}" if cb.startswith("d") else f"L{cube_layer_depth(cb)}"
                by_grp_tag[(g, tag)] += 1
    summary = dict(
        n=n,
        canonical_roots=len(all_cs),
        arith_excluded_roots=arith_roots,
        closed_roots=len(all_cs) - open_roots,
        open_roots=open_roots,
        open_frontier_leaves=len(frontier),
        total_cpu_h=round(total_cpu_s / 3600.0, 2),
        records=dict(counts),
        open_by_group_depth={f"{g}_{t}": v for (g, t), v in sorted(by_grp_tag.items())},
    )
    return summary, frontier


def run_local_closeout(
    n=59,
    out_dir=Path("build/q59-local"),
    retry_seconds=120,
    split_seconds=60,
    check_seconds=240,
    workers=12,
    max_rounds=8,
):
    ortho = check_order(n, workers=workers)
    if not ortho["orthodox_excluded"]:
        raise RuntimeError(f"Orthodox covers not excluded for n={n}")
    out_dir.mkdir(parents=True, exist_ok=True)
    lock = (out_dir / "closeout.lock").open("a+")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)

    closeout_file = out_dir / "closeout.jsonl"
    t_start = time.monotonic()

    for round_idx in range(1, max_rounds + 1):
        sec = retry_seconds if round_idx == 1 else split_seconds
        summary, frontier = audit(
            n,
            out_dir,
            retry_seconds=sec,
            split_boxdiag_at=min(60, sec),
            split_hard=True,
        )
        print(f"=== Round {round_idx} (limit={sec}s): {json.dumps(summary)} ===", flush=True)
        if not frontier:
            print(f"ALL {summary['canonical_roots']} CANONICAL ROOTS OF Q{n} ARE 100% CLOSED AND VERIFIED!", flush=True)
            return summary

        frontier.sort(key=lambda item: (len(item[1]), item[0][4:], item[0][:4], item[1]))
        done_round = ok_round = to_round = 0
        cpu_round = 0.0
        last_log = last_flush = time.monotonic()

        with closeout_file.open("a") as f_out, ProcessPoolExecutor(max_workers=workers) as pool:
            it = iter(frontier)
            pending = {}

            def refill():
                while len(pending) < 2 * workers:
                    item = next(it, None)
                    if item is None:
                        return
                    c, cb = item
                    fut = pool.submit(
                        solve_case_q59,
                        n,
                        c,
                        cb,
                        seconds=sec,
                        check_seconds=check_seconds,
                        orthodox_excluded=True,
                        use_colour=True,
                    )
                    pending[fut] = item

            refill()
            while pending:
                finished, _ = wait(pending, return_when=FIRST_COMPLETED)
                for fut in finished:
                    pending.pop(fut)
                    r = fut.result()
                    r["round"] = round_idx
                    f_out.write(json.dumps(r, separators=(",", ":")) + "\n")
                    done_round += 1
                    cpu_round += r.get("t_solve", 0.0) + r.get("t_check", 0.0)
                    if r["result"] == "UNSAT" and r.get("drat") == "VERIFIED":
                        ok_round += 1
                    elif r["result"] == "SAT":
                        f_out.flush()
                        (out_dir / "witness.json").write_text(json.dumps(r, indent=2) + "\n")
                        print("*** FOUND SAT WITNESS ***", json.dumps(r), flush=True)
                        return None
                    else:
                        to_round += 1
                now = time.monotonic()
                if now - last_flush >= 5.0:
                    f_out.flush()
                    last_flush = now
                if now - last_log >= 30.0:
                    print(
                        f"  [R{round_idx} {now - t_start:6.0f}s] {done_round}/{len(frontier)} "
                        f"(UNSAT={ok_round}, TO={to_round}, +{cpu_round/3600:.2f} CPU-h)",
                        flush=True,
                    )
                    last_log = now
                refill()
            f_out.flush()
    final_summary, _ = audit(n, out_dir, retry_seconds=split_seconds)
    print("FINAL AUDIT:", json.dumps(final_summary, indent=2), flush=True)
    return final_summary


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=59)
    ap.add_argument("--out", type=Path, default=Path("build/q59-frame-modal"))
    ap.add_argument("--status", action="store_true")
    ap.add_argument("--retry-seconds", type=int, default=120)
    ap.add_argument("--split-seconds", type=int, default=60)
    ap.add_argument("--check-seconds", type=int, default=240)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--max-rounds", type=int, default=8)
    args = ap.parse_args()
    if args.status:
        summary, _ = audit(args.n, args.out, retry_seconds=args.retry_seconds)
        print(json.dumps(summary, indent=2))
    else:
        run_local_closeout(
            args.n,
            args.out,
            retry_seconds=args.retry_seconds,
            split_seconds=args.split_seconds,
            check_seconds=args.check_seconds,
            workers=args.workers,
            max_rounds=args.max_rounds,
        )


if __name__ == "__main__":
    main()
