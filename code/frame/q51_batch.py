"""Build, solve, and DRAT-check Q51 (and general Q_(4m-1)) frame cases using the optimized encoder.

Uses:
  - odd_orthodox_moments: global arithmetic exclusion of all orthodox 26-queen covers (0.54 s)
  - odd_census: canonical 8-tuple enumeration with D_miss / corner-capacity margin filter (107,902 cases)
  - odd_enc_opt: 2D product AMO + generalized colour-specific perimeter budgets + SBP + square profile
"""
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
import argparse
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
from odd_enc_opt import build_opt
from odd_orthodox_moments import check_order

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"


def child_cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def solve_case(n, case, cube="", *, tools=TOOLS, seconds=15, check_seconds=120,
               orthodox_excluded=True, use_colour="auto", keep_proof_dir=None):
    """Build CNF, solve with CaDiCaL, verify UNSAT with drat-trim (or validate SAT witness)."""
    k = (n + 1) // 2
    case = tuple(case)
    t_wall0 = time.monotonic()
    t_b0 = time.monotonic()
    base, formula, cnf_sha = build_opt(
        n, case, cube, orthodox_excluded=orthodox_excluded, use_colour=use_colour
    )
    t_build = time.monotonic() - t_b0
    result = dict(
        n=n,
        case=list(case),
        cube=cube,
        group=group_label(n, case),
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
        run = subprocess.run(
            [tools / "cadical", "-q", "-t", str(seconds), cnf, proof],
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
    n, case, seconds, use_colour = args
    return solve_case(n, case, "", seconds=seconds, orthodox_excluded=True, use_colour=use_colour)


def run_pilot(n=51, per_group=12, seconds=20, workers=8, seed=51001):
    """Stratified timing pilot across all frame groups to estimate total CPU hours."""
    ortho = check_order(n, workers=workers)
    if not ortho["orthodox_excluded"]:
        raise RuntimeError(f"Orthodox covers NOT excluded for n={n}: {ortho}")
    all_cs = canonical_surviving_cases(n)
    by_grp = defaultdict(list)
    for c in all_cs:
        by_grp[group_label(n, c)].append(c)

    rng = random.Random(seed)
    tasks = []
    for grp, cs in sorted(by_grp.items()):
        sample = rng.sample(cs, min(per_group, len(cs)))
        # Keep same-deficit cases adjacent for cache warmth
        sample.sort(key=lambda c: c[4:])
        for c in sample:
            tasks.append((n, c, seconds, "auto"))

    print(
        f"Q{n} pilot: {len(all_cs)} canonical cases across {len(by_grp)} groups; "
        f"sampling {len(tasks)} roots (limit={seconds}s, workers={workers})...",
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
    res_by_grp = defaultdict(list)
    for r in results:
        res_by_grp[r["group"]].append(r)

    print(
        f"\n{'Group':10s} | {'Pop':>6s} | {'N':>3s} | {'UNSAT':>5s} | {'TO':>3s} | "
        f"{'AvgSolve':>8s} | {'AvgChk':>7s} | {'EstCPU_h (excl TO)':>18s}"
    )
    print("-" * 82)
    est_total_h = 0.0
    summary = {"n": n, "population": len(all_cs), "wall_s": round(wall, 1), "groups": {}}
    for grp in sorted(by_grp):
        pop = len(by_grp[grp])
        rs = res_by_grp[grp]
        if not rs:
            continue
        unsat = [r for r in rs if r["result"] == "UNSAT"]
        to = [r for r in rs if r["result"] == "TIMEOUT"]
        avg_s = sum(r["t_solve"] for r in rs) / len(rs)
        avg_c = sum(r.get("t_check", 0.0) for r in rs) / len(rs)
        est_h = pop * (avg_s + avg_c) / 3600.0
        est_total_h += est_h
        summary["groups"][grp] = dict(
            pop=pop,
            sampled=len(rs),
            unsat=len(unsat),
            timeout=len(to),
            avg_solve_s=round(avg_s, 3),
            avg_check_s=round(avg_c, 3),
            est_cpu_h_lower=round(est_h, 2),
        )
        print(
            f"{grp:10s} | {pop:6d} | {len(rs):3d} | {len(unsat):5d} | {len(to):3d} | "
            f"{avg_s:7.2f}s | {avg_c:6.2f}s | {est_h:17.2f}h"
        )
    print("-" * 82)
    print(f"Lower-bound estimated total CPU hours (timed-out roots capped at {seconds}s): {est_total_h:.1f}h (pilot wall={wall:.1f}s)")
    summary["est_total_cpu_h_lower"] = round(est_total_h, 2)
    return summary


HARD_SPLIT_GROUPS = {"sq_0", "sq_d1", "near1_0"}
CUBES_L1 = tuple(format(i, "04b") for i in range(16))


def run_local(n=51, out=Path("build/q51-local"), seconds=15, check_seconds=120,
              workers=8, groups_filter=None, keep_proofs=False, split_hard=False):
    """Resumable local multicore pass over canonical surviving cases, grouped by deficits."""
    ortho = check_order(n, workers=workers)
    if not ortho["orthodox_excluded"]:
        raise RuntimeError(f"Orthodox covers NOT excluded for n={n}: {ortho}")
    out.mkdir(parents=True, exist_ok=True)
    lock_file = (out / "run.lock").open("a+")
    fcntl.flock(lock_file, fcntl.LOCK_EX | fcntl.LOCK_NB)

    modules = (
        "enc.py", "geom.py", "hard_test.py", "odd_census.py", "odd_enc_opt.py",
        "odd_margin_bounds.py", "odd_orthodox_moments.py", "odd_square_profile.py",
        "q47_batch.py", "q51_batch.py", "run_hard.py",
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
    for c in all_cs:
        if split_hard and group_label(n, c) in HARD_SPLIT_GROUPS:
            items.extend((c, cb) for cb in CUBES_L1)
        else:
            items.append((c, ""))
    todo = [item for item in items if item not in done]
    # Easy-first by group priority, keeping same deficits adjacent so worker caches stay hot
    prio = {
        "wide_d4": 0, "sq_d4": 0, "near1_d4": 0,
        "wide_d3": 1, "sq_d3": 1, "near1_d3": 1,
        "wide_d1": 2, "wide_d2": 3, "near1_d2": 4,
        "sq_d2": 5, "near1_d1": 5, "wide_0": 6,
        "near1_0": 7, "sq_d1": 8, "sq_0": 9,
    }
    todo.sort(key=lambda item: (prio.get(group_label(n, item[0]), 9), item[0][4:], item[0][:4], item[1]))
    print(
        f"Q{n} local pass: {len(items)} leaves ({len(all_cs)} roots), {len(done)} already done, "
        f"{len(todo)} remaining (limit={seconds}s, workers={workers})",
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
                    solve_case,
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
                    f"[{now - t0:6.0f}s] {dict(counts)} / {len(items)} "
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
    ap.add_argument("--n", type=int, default=51)
    ap.add_argument("--pilot", action="store_true")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--per-group", type=int, default=12)
    ap.add_argument("--seconds", type=int, default=20)
    ap.add_argument("--check-seconds", type=int, default=120)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--groups", nargs="+", help="Restrict --run to these group labels")
    ap.add_argument("--keep-proofs", action="store_true")
    ap.add_argument("--split-hard", action="store_true",
                    help="Start sq_0, sq_d1, and near1_0 directly at depth-1 (16 cubes) to skip depth-0 timeouts")
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    if args.pilot:
        summary = run_pilot(
            n=args.n, per_group=args.per_group, seconds=args.seconds, workers=args.workers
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
            split_hard=args.split_hard,
        )


if __name__ == "__main__":
    main()
