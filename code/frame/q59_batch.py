"""Build, solve, and DRAT-check Q59 (and general Q_(4m-1)) frame cases using odd_enc_q59.

Uses:
  - odd_orthodox_moments: global arithmetic exclusion of orthodox covers (~0.9 s on Q59)
  - odd_census: canonical 8-tuple enumeration with D_miss / corner-capacity filter (178,255 on Q59)
  - odd_enc_q59:
      * 2D product AMO + sound atmost-only ITotalizer base counters (~45% smaller CNFs)
      * colour-specific ITotalizer perimeter budgets (dropping duplicate Sinz waste counters)
      * colour-split square profile + forced corner-waste bounds on square frames
      * collapsed redundant d0 branches + arithmetic exclusion for empty colour-split cases
      * 4-way box-diagonal splitting (d00..d11) first on square frames
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
import fcntl
import hashlib
import json
from pathlib import Path
import random
import resource
import subprocess
import tempfile
import time

import geom
from odd_census import canonical_surviving_cases, group_label
from odd_enc_q59 import (
    build_q59,
    is_colour_arith_excluded,
    should_use_colour_q59,
)
from odd_orthodox_moments import check_order

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"

BOXDIAG_CUBES = ("d00", "d01", "d10", "d11")
CUBES_L1 = tuple(format(i, "04b") for i in range(16))
SQ_BOXDIAG_GROUPS = {"sq_0", "sq_d1", "sq_d2"}
NEAR_L1_GROUPS = {"near1_0"}


def child_cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def solve_case_q59(
    n,
    case,
    cube="",
    *,
    tools=TOOLS,
    seconds=60,
    check_seconds=180,
    orthodox_excluded=True,
    use_colour="auto",
    keep_proof_dir=None,
):
    """Build CNF via odd_enc_q59, solve with CaDiCaL, verify UNSAT with drat-trim."""
    k = (n + 1) // 2
    case = tuple(case)
    t_wall0 = time.monotonic()

    if not cube and is_colour_arith_excluded(n, case, orthodox_excluded=orthodox_excluded):
        return dict(
            n=n,
            case=list(case),
            cube="",
            group=group_label(n, case),
            encoding="arith-colour-q59",
            result="ARITH_EXCLUDED",
            t_build=0.0,
            t_solve=0.0,
            t_check=0.0,
            elapsed=round(time.monotonic() - t_wall0, 4),
        )

    want_colour = should_use_colour_q59(n, case) if use_colour == "auto" else bool(use_colour)
    t_b0 = time.monotonic()
    base, formula, cnf_sha = build_q59(
        n, case, cube, orthodox_excluded=orthodox_excluded, use_colour=want_colour
    )
    t_build = time.monotonic() - t_b0
    result = dict(
        n=n,
        case=list(case),
        cube=cube,
        group=group_label(n, case),
        encoding="colour-q59" if want_colour else "frame-q59",
        limit=seconds,
        cnf_sha256=cnf_sha,
        cnf_bytes=len(formula),
        t_build=round(t_build, 3),
    )
    with tempfile.TemporaryDirectory() as tmp:
        cnf = Path(tmp) / "case.cnf"
        proof = Path(tmp) / "case.drat"
        cnf.write_bytes(formula)

        def cpu_limit():
            resource.setrlimit(resource.RLIMIT_CPU, (seconds, seconds + 1))

        t0 = child_cpu()
        # Use RLIMIT_CPU for deterministic CPU-second caps even under shared-host load;
        # pass a generous wall-clock -t only as a hang guard.
        run = subprocess.run(
            [tools / "cadical", "-q", "-t", str(max(seconds * 4, 180)), cnf, proof],
            capture_output=True,
            preexec_fn=cpu_limit,
        )
        result["t_solve"] = round(child_cpu() - t0, 3)

        if run.returncode == 20:
            t1 = child_cpu()
            check = subprocess.run(
                [tools / "drat-trim", cnf, proof, "-w", "-t", str(check_seconds)],
                capture_output=True,
            )
            ok = b"s VERIFIED" in check.stdout.splitlines()
            with proof.open("rb") as pf:
                proof_sha = hashlib.file_digest(pf, "sha256").hexdigest()
            result.update(
                result="UNSAT" if ok else "UNCHECKED",
                drat="VERIFIED" if ok else "UNCHECKED",
                proof_sha256=proof_sha,
                proof_bytes=proof.stat().st_size,
                t_check=round(child_cpu() - t1, 3),
            )
            if ok and keep_proof_dir is not None:
                dst = Path(keep_proof_dir) / proof_sha[:2] / f"{proof_sha}.drat.zst"
                dst.parent.mkdir(parents=True, exist_ok=True)
                if not dst.exists():
                    subprocess.run(
                        ["zstd", "-q", "--single-thread", "-3", proof, "-o", dst],
                        check=True,
                    )
        elif run.returncode == 10:
            positive = {
                int(t)
                for line in run.stdout.splitlines()
                if line.startswith(b"v ")
                for t in line.split()[1:]
                if int(t) > 0
            }
            queens = [
                (x, y) for x in range(n) for y in range(n) if base.q[x][y] in positive
            ]
            if (
                len(queens) != k
                or geom.case_of(n, queens) != case
                or not geom.dominated(n, queens)
            ):
                raise ValueError("invalid SAT placement")
            result.update(result="SAT", set_col_row=queens)
        elif run.returncode in (0, -24, -9):
            result["result"] = "TIMEOUT"
        else:
            raise RuntimeError((run.returncode, run.stderr[-500:]))

    result["elapsed"] = round(time.monotonic() - t_wall0, 3)
    return result


def _pilot_worker(args):
    n, case, cube, seconds, check_seconds = args
    return solve_case_q59(
        n,
        case,
        cube,
        seconds=seconds,
        check_seconds=check_seconds,
        orthodox_excluded=True,
        use_colour="auto",
    )


def run_pilot(n=59, seconds=60, check_seconds=180, workers=12, seed=59002):
    """Stratified pilot mirroring the Pass-1 Q59 strategy (d00..d11 on sq_0/sq_d1/sq_d2, L1 on near1_0)."""
    ortho = check_order(n, workers=workers)
    if not ortho["orthodox_excluded"]:
        raise RuntimeError(f"Orthodox covers NOT excluded for n={n}: {ortho}")

    all_cs = canonical_surviving_cases(n)
    sat_by_grp = defaultdict(list)
    arith_by_grp = Counter()
    for c in all_cs:
        g = group_label(n, c)
        if is_colour_arith_excluded(n, c, orthodox_excluded=True):
            arith_by_grp[g] += 1
        else:
            sat_by_grp[g].append(c)

    rng = random.Random(seed)
    tasks = []
    leaves_per_root = {}
    for g in sorted(set(sat_by_grp) | set(arith_by_grp)):
        cs = sat_by_grp[g]
        if not cs:
            continue
        if g in SQ_BOXDIAG_GROUPS:
            n_roots = min(6, len(cs))
            cubes = BOXDIAG_CUBES
        elif g in NEAR_L1_GROUPS:
            n_roots = min(2, len(cs))
            cubes = CUBES_L1
        else:
            n_roots = min(10, len(cs))
            cubes = ("",)
        leaves_per_root[g] = len(cubes)
        sample = rng.sample(cs, n_roots)
        sample.sort(key=lambda c: c[4:])
        for c in sample:
            for cb in cubes:
                tasks.append((n, c, cb, seconds, check_seconds))

    tot_arith = sum(arith_by_grp.values())
    print(
        f"Q{n} pilot (odd_enc_q59): {len(all_cs)} canonical cases "
        f"({tot_arith} arith-excluded, {len(all_cs) - tot_arith} SAT-needed); "
        f"running {len(tasks)} leaves (limit={seconds}s, workers={workers})...",
        flush=True,
    )
    t0 = time.monotonic()
    results = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for r in pool.map(_pilot_worker, tasks):
            results.append(r)
            if r["result"] == "SAT":
                print("*** FOUND SAT WITNESS ***", json.dumps(r), flush=True)
                break

    wall = time.monotonic() - t0
    by_grp = defaultdict(list)
    for r in results:
        by_grp[r["group"]].append(r)

    print(
        f"\n{'Group':10s} | {'SATPop':>6s} | {'Arith':>5s} | {'Mode':>4s} | {'Leaves':>6s} | "
        f"{'OK':>3s} | {'TO':>2s} | {'AvgLeaf':>8s} | {'EstCPU_h':>9s}"
    )
    print("-" * 82)
    est_total_h = 0.0
    summary = {
        "n": n,
        "canonical_total": len(all_cs),
        "arith_excluded": tot_arith,
        "sat_needed": len(all_cs) - tot_arith,
        "wall_s": round(wall, 1),
        "limit_s": seconds,
        "groups": {},
    }
    for g in sorted(set(sat_by_grp) | set(arith_by_grp)):
        pop = len(sat_by_grp[g])
        ar = arith_by_grp[g]
        rs = by_grp[g]
        lpr = leaves_per_root.get(g, 1)
        mode = "d0-3" if g in SQ_BOXDIAG_GROUPS else ("L1" if g in NEAR_L1_GROUPS else "L0")
        if not rs:
            print(f"{g:10s} | {pop:6d} | {ar:5d} | {mode:>4s} | {0:6d} | {0:3d} | {0:2d} | {'0.00s':>8s} | {0.0:8.2f}h")
            continue
        ok = sum(r["result"] == "UNSAT" for r in rs)
        to = sum(r["result"] == "TIMEOUT" for r in rs)
        avg_leaf = sum(r["t_solve"] + r.get("t_check", 0.0) for r in rs) / len(rs)
        est_h = pop * lpr * avg_leaf / 3600.0
        est_total_h += est_h
        bd_stats = {}
        if g in SQ_BOXDIAG_GROUPS:
            for cb in BOXDIAG_CUBES:
                sub = [r for r in rs if r["cube"] == cb]
                bd_stats[cb] = dict(
                    ok=sum(r["result"] == "UNSAT" for r in sub),
                    to=sum(r["result"] == "TIMEOUT" for r in sub),
                    avg_s=round(sum(r["t_solve"] + r.get("t_check", 0.0) for r in sub) / max(1, len(sub)), 2),
                )
        summary["groups"][g] = dict(
            sat_pop=pop,
            arith_excluded=ar,
            mode=mode,
            leaves_sampled=len(rs),
            ok=ok,
            to=to,
            avg_leaf_s=round(avg_leaf, 3),
            est_cpu_h_lower=round(est_h, 2),
            boxdiag_breakdown=bd_stats or None,
        )
        print(
            f"{g:10s} | {pop:6d} | {ar:5d} | {mode:>4s} | {len(rs):6d} | "
            f"{ok:3d} | {to:2d} | {avg_leaf:7.2f}s | {est_h:8.2f}h"
        )
        if bd_stats:
            detail = "  ".join(
                f"{cb}:{v['ok']}/{v['ok']+v['to']}({v['avg_s']:.1f}s)"
                for cb, v in bd_stats.items()
            )
            print(f"   └─ {detail}")
    print("-" * 82)
    print(
        f"Lower-bound EstCPU_h (TO leaves capped at {seconds}s): {est_total_h:.1f}h "
        f"(pilot wall={wall:.1f}s)"
    )
    summary["est_total_cpu_h_lower"] = round(est_total_h, 2)
    return summary


def run_local(
    n=59,
    out=Path("build/q59-local"),
    seconds=60,
    check_seconds=180,
    workers=12,
    groups_filter=None,
    keep_proofs=False,
    split_hard=True,
):
    """Resumable local multicore pass over canonical surviving cases using odd_enc_q59."""
    ortho = check_order(n, workers=workers)
    if not ortho["orthodox_excluded"]:
        raise RuntimeError(f"Orthodox covers NOT excluded for n={n}: {ortho}")
    out.mkdir(parents=True, exist_ok=True)
    lock_file = (out / "run.lock").open("a+")
    fcntl.flock(lock_file, fcntl.LOCK_EX | fcntl.LOCK_NB)

    modules = (
        "enc.py", "geom.py", "hard_test.py", "odd_census.py", "odd_enc_opt.py",
        "odd_enc_q59.py", "odd_margin_bounds.py", "odd_orthodox_moments.py",
        "odd_square_profile.py", "q47_batch.py", "q59_batch.py", "run_hard.py",
    )
    hashes = {
        name: hashlib.sha256((ROOT / "code/frame" / name).read_bytes()).hexdigest()
        for name in modules
    }
    for binary in ("cadical", "drat-trim"):
        hashes[binary] = hashlib.sha256((TOOLS / binary).read_bytes()).hexdigest()
    ver_path = out / "source-hashes.json"
    if ver_path.exists() and json.loads(ver_path.read_text()) != hashes:
        raise RuntimeError("source version differs from saved local run")
    ver_path.write_text(json.dumps(hashes, indent=2) + "\n")
    (out / "orthodox.json").write_text(json.dumps(ortho, indent=2) + "\n")

    casefile = out / "cases.jsonl"
    unresolved = out / "unresolved.jsonl"
    proof_dir = (out / "proofs") if keep_proofs else None

    done = set()
    counts = Counter()
    if casefile.exists():
        with casefile.open() as f:
            for line in f:
                if line.endswith("\n"):
                    r = json.loads(line)
                    done.add((tuple(r["case"]), r.get("cube", "")))
                    counts[r["result"]] += 1

    all_cs = canonical_surviving_cases(n)
    if groups_filter:
        allowed = set(groups_filter)
        all_cs = [c for c in all_cs if group_label(n, c) in allowed]

    items = []
    arith_records = []
    for c in all_cs:
        if is_colour_arith_excluded(n, c, orthodox_excluded=True):
            if (c, "") not in done:
                arith_records.append(
                    dict(
                        n=n,
                        case=list(c),
                        cube="",
                        group=group_label(n, c),
                        encoding="arith-colour-q59",
                        result="ARITH_EXCLUDED",
                        t_build=0.0,
                        t_solve=0.0,
                        t_check=0.0,
                    )
                )
            continue
        g = group_label(n, c)
        if split_hard and g in SQ_BOXDIAG_GROUPS:
            items.extend((c, cb) for cb in BOXDIAG_CUBES)
        elif split_hard and g in NEAR_L1_GROUPS:
            items.extend((c, cb) for cb in CUBES_L1)
        else:
            items.append((c, ""))

    if arith_records:
        with casefile.open("a") as f_ok:
            for r in arith_records:
                f_ok.write(json.dumps(r, separators=(",", ":")) + "\n")
                counts["ARITH_EXCLUDED"] += 1
        print(f"Recorded {len(arith_records)} arithmetically excluded cases.", flush=True)

    todo = [item for item in items if item not in done]
    prio = {
        "wide_d4": 0, "sq_d4": 0, "near1_d4": 0,
        "wide_d3": 1, "sq_d3": 1, "near1_d3": 1,
        "wide_d1": 2, "wide_d2": 3, "near1_d2": 4,
        "sq_d2": 5, "near1_d1": 5, "wide_0": 6,
        "near1_0": 7, "sq_d1": 8, "sq_0": 9,
    }
    todo.sort(key=lambda item: (prio.get(group_label(n, item[0]), 9), item[0][4:], item[0][:4], item[1]))
    print(
        f"Q{n} local pass (odd_enc_q59): {len(items)} SAT leaves ({len(all_cs)} roots), "
        f"{len(done)} already done, {len(todo)} remaining (limit={seconds}s, workers={workers})",
        flush=True,
    )
    if not todo:
        return dict(counts)

    t0 = time.monotonic()
    last_sync = t0
    last_log = t0
    session_cpu_s = 0.0
    session_done = 0
    with casefile.open("a") as f_ok, unresolved.open("a") as f_un, ProcessPoolExecutor(
        max_workers=workers
    ) as pool:
        pending = {}
        it = iter(todo)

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
                    seconds=seconds,
                    check_seconds=check_seconds,
                    orthodox_excluded=True,
                    use_colour="auto",
                    keep_proof_dir=proof_dir,
                )
                pending[fut] = item

        refill()
        while pending:
            finished, _ = wait(pending, return_when=FIRST_COMPLETED)
            for fut in finished:
                pending.pop(fut)
                r = fut.result()
                line = json.dumps(r, separators=(",", ":")) + "\n"
                f_ok.write(line)
                if r["result"] in ("TIMEOUT", "UNCHECKED"):
                    f_un.write(line)
                counts[r["result"]] += 1
                session_done += 1
                session_cpu_s += r.get("t_solve", 0.0) + r.get("t_check", 0.0)
                if r["result"] == "SAT":
                    f_ok.flush()
                    (out / "witness.json").write_text(json.dumps(r, indent=2) + "\n")
                    print("*** FOUND SAT WITNESS ***", json.dumps(r), flush=True)
                    return dict(counts)
            now = time.monotonic()
            if now - last_sync >= 5.0:
                f_ok.flush()
                f_un.flush()
                last_sync = now
            if now - last_log >= 30.0:
                print(
                    f"[{now - t0:6.0f}s] {dict(counts)} / {len(items) + counts['ARITH_EXCLUDED']} "
                    f"(+{session_done} this session, {session_cpu_s/3600:.2f} CPU-h)",
                    flush=True,
                )
                last_log = now
            refill()
        f_ok.flush()
        f_un.flush()
    print(
        f"Finished in {time.monotonic() - t0:.1f}s ({session_cpu_s/3600:.2f} CPU-h): {dict(counts)}",
        flush=True,
    )
    return dict(counts)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=59)
    ap.add_argument("--pilot", action="store_true")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--seconds", type=int, default=60)
    ap.add_argument("--check-seconds", type=int, default=180)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--groups", nargs="+")
    ap.add_argument("--keep-proofs", action="store_true")
    ap.add_argument("--no-split-hard", action="store_true")
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    if args.pilot:
        summary = run_pilot(
            n=args.n,
            seconds=args.seconds,
            check_seconds=args.check_seconds,
            workers=args.workers,
        )
        if args.out:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(json.dumps(summary, indent=2) + "\n")
    elif args.run:
        run_local(
            n=args.n,
            out=args.out or Path(f"build/q{args.n}-local"),
            seconds=args.seconds,
            check_seconds=args.check_seconds,
            workers=args.workers,
            groups_filter=args.groups,
            keep_proofs=args.keep_proofs,
            split_hard=not args.no_split_hard,
        )


if __name__ == "__main__":
    main()
