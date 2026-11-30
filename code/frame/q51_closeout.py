"""Adaptive closeout runner and partition auditor for Q51 (and general Q_(4m-1)).

Reads all DRAT-verified UNSAT records from Pass 1 (cases.jsonl) and closeout.jsonl,
computes the exact remaining open cube frontier across all canonical surviving roots,
and closes it by:
  1. Retrying timed-out leaves at a higher timeout (with use_colour=True forced so even
     d >= 3 orthodox-capable roots enforce z0 in [m-1, m+1]), and
  2. Adaptively splitting any leaf that still times out into its 16 next-layer children
     (layer_vars) until every canonical root has a complete verified partition.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
import fcntl
import json
from pathlib import Path
import time

from odd_census import canonical_surviving_cases, group_label
from odd_orthodox_moments import check_order
from q51_batch import solve_case

CUBES = tuple(format(i, "04b") for i in range(16))


def max_layers(n, case):
    ml, mr, mb, mt = case[:4]
    w = n - 1 - ml - mr
    h = n - 1 - mb - mt
    # layer_vars requires c + j < d - j and a + j < b - j => 2*j < min(w, h)
    return (min(w, h) - 1) // 2


def open_frontier(n, case, verified_cubes, attempted_limits, retry_seconds, split_hard_l1=False):
    """Return list of (cube, action) needed to cover `case`.

    action is 'retry' (try cube itself at retry_seconds) or 'split' (replace by 16 children).
    Actually expands 'split' directly so every returned item is a concrete leaf cube to solve.
    """
    if "" in verified_cubes:
        return []
    lim_depth = max_layers(n, case)
    # Build set of prefixes that already have descendants in verified_cubes or attempted_limits
    touched = set()
    for b in verified_cubes | attempted_limits.keys():
        for i in range(0, len(b), 4):
            touched.add(b[:i])
    if split_hard_l1 and group_label(n, case) in {"sq_0", "sq_d1", "near1_0"}:
        touched.add("")

    out = []

    def visit(b):
        if b in verified_cubes:
            return
        depth = len(b) // 4
        # If any descendant was already tried/verified, descend!
        if b in touched and depth < lim_depth:
            for ch in CUBES:
                visit(b + ch)
            return
        # Otherwise b is a frontier leaf: either never tried, or timed out before.
        prev_lim = attempted_limits.get(b, 0)
        if prev_lim >= retry_seconds and depth < lim_depth:
            for ch in CUBES:
                visit(b + ch)
        else:
            out.append(b)

    visit("")
    return out


def load_state(out_dir):
    verified = defaultdict(set)
    attempted_max = defaultdict(dict)  # case -> {cube: max_limit_attempted_with_colour}
    counts = Counter()
    total_cpu_s = 0.0
    for name in ("cases.jsonl", "closeout.jsonl"):
        p = out_dir / name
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
                if res == "UNSAT" and r.get("drat") == "VERIFIED":
                    verified[c].add(cb)
                    counts["UNSAT_records"] += 1
                elif res == "SAT":
                    counts["SAT_records"] += 1
                else:
                    # Only count previous attempt toward retry_seconds if it used colour budgets
                    # (or came from closeout.jsonl which always forces use_colour=True).
                    eff_lim = r.get("limit", 0) if (name == "closeout.jsonl" or r.get("group") not in {"sq_d3", "sq_d4", "wide_d3", "wide_d4", "near1_d3", "near1_d4"}) else 0
                    prev = attempted_max[c].get(cb, 0)
                    if eff_lim > prev:
                        attempted_max[c][cb] = eff_lim
                    counts["TIMEOUT_records"] += 1
    return verified, attempted_max, counts, total_cpu_s


def audit(n, out_dir, retry_seconds=120, split_hard_l1=True):
    all_cs = canonical_surviving_cases(n)
    verified, attempted_max, counts, total_cpu_s = load_state(out_dir)
    open_roots = 0
    frontier = []
    by_grp_depth = Counter()
    for c in all_cs:
        rem = open_frontier(n, c, verified[c], attempted_max[c], retry_seconds, split_hard_l1=split_hard_l1)
        if rem:
            open_roots += 1
            g = group_label(n, c)
            for cb in rem:
                frontier.append((c, cb))
                by_grp_depth[(g, len(cb) // 4)] += 1
    summary = dict(
        n=n,
        canonical_roots=len(all_cs),
        closed_roots=len(all_cs) - open_roots,
        open_roots=open_roots,
        open_frontier_leaves=len(frontier),
        total_cpu_h=round(total_cpu_s / 3600.0, 2),
        records=dict(counts),
        open_by_group_depth={f"{g}_L{d}": v for (g, d), v in sorted(by_grp_depth.items())},
    )
    return summary, frontier


def run_closeout(n, out_dir, retry_seconds=120, split_seconds=60, check_seconds=240,
                 workers=12, max_rounds=6):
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
        summary, frontier = audit(n, out_dir, retry_seconds=retry_seconds if round_idx == 1 else split_seconds)
        print(f"=== Round {round_idx} (limit={sec}s): {json.dumps(summary)} ===", flush=True)
        if not frontier:
            print(f"ALL {summary['canonical_roots']} CANONICAL ROOTS OF Q{n} ARE 100% CLOSED AND VERIFIED!", flush=True)
            return summary

        # Sort by (depth, deficits, case, cube) so base_prod_amo cache stays hot
        frontier.sort(key=lambda item: (len(item[1]), item[0][4:], item[0][:4], item[1]))
        done_round = 0
        ok_round = 0
        to_round = 0
        cpu_round = 0.0
        last_log = time.monotonic()
        last_flush = last_log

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
                        solve_case,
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
                    r["use_colour"] = True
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
        print(
            f"=== Round {round_idx} done: UNSAT={ok_round}, TO={to_round}, +{cpu_round/3600:.2f} CPU-h ===",
            flush=True,
        )

    final_summary, _ = audit(n, out_dir, retry_seconds=split_seconds)
    print("FINAL AUDIT:", json.dumps(final_summary, indent=2), flush=True)
    return final_summary


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=51)
    ap.add_argument("--out", type=Path, default=Path("build/q51-local"))
    ap.add_argument("--status", action="store_true")
    ap.add_argument("--retry-seconds", type=int, default=120)
    ap.add_argument("--split-seconds", type=int, default=60)
    ap.add_argument("--check-seconds", type=int, default=240)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--max-rounds", type=int, default=6)
    args = ap.parse_args()
    if args.status:
        summary, _ = audit(args.n, args.out, retry_seconds=args.retry_seconds)
        print(json.dumps(summary, indent=2))
    else:
        run_closeout(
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
