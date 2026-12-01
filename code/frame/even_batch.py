"""Resumable local multicore solver + automatic retry/closeout for even boards Q_(2k) with k = n/2.

Uses:
  - even_census.py: canonical 8-tuple enumeration with D_miss / corner-capacity margin filter
  - even_enc_opt.py: 2D product AMO + atmost-only ITotalizer base + colour-specific perimeter
                     budgets + colour-split square profile + arithmetic colour-parity exclusions
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
import fcntl
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time

from even_census import canonical_surviving_even, group_label_even
from even_enc_opt import (
    build_even_opt,
    is_even_arith_excluded,
    should_use_colour_even,
)
import geom

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"
BOXDIAG_CUBES = ("d00", "d01", "d10", "d11")
CUBES_L1 = tuple(format(i, "04b") for i in range(16))


def child_cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def solve_case_even(
    n,
    case,
    cube="",
    *,
    tools=TOOLS,
    seconds=60,
    check_seconds=180,
    use_colour="auto",
):
    """Build CNF via even_enc_opt, solve with CaDiCaL, verify UNSAT with drat-trim."""
    k = n // 2
    case = tuple(case)
    t_wall0 = time.monotonic()

    if not cube and is_even_arith_excluded(n, case):
        return dict(
            n=n,
            case=list(case),
            cube="",
            group=group_label_even(n, case),
            encoding="arith-colour-even",
            result="ARITH_EXCLUDED",
            t_build=0.0,
            t_solve=0.0,
            t_check=0.0,
            elapsed=round(time.monotonic() - t_wall0, 4),
        )

    want_colour = should_use_colour_even(n, case) if use_colour == "auto" else bool(use_colour)
    t_b0 = time.monotonic()
    base, formula, cnf_sha = build_even_opt(n, case, cube, use_colour=want_colour)
    t_build = time.monotonic() - t_b0
    result = dict(
        n=n,
        case=list(case),
        cube=cube,
        group=group_label_even(n, case),
        encoding="colour-even" if want_colour else "frame-even",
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
        elif run.returncode == 10:
            positive = {
                int(t)
                for line in run.stdout.splitlines()
                if line.startswith(b"v ")
                for t in line.split()[1:]
                if int(t) > 0
            }
            queens = [(x, y) for x in range(n) for y in range(n) if base.q[x][y] in positive]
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


def run_local(n=66, out=None, seconds=90, retry_seconds=240, check_seconds=240, workers=12):
    out = out or Path(f"build/q{n}-local")
    out.mkdir(parents=True, exist_ok=True)
    lock_file = (out / "run.lock").open("a+")
    fcntl.flock(lock_file, fcntl.LOCK_EX | fcntl.LOCK_NB)

    modules = (
        "enc.py", "even_batch.py", "even_census.py", "even_enc_opt.py",
        "geom.py", "hard_test.py", "odd_census.py", "odd_enc_opt.py",
        "odd_enc_q59.py", "odd_square_profile.py", "q47_batch.py", "run_hard.py",
    )
    hashes = {
        name: hashlib.sha256((ROOT / "code/frame" / name).read_bytes()).hexdigest()
        for name in modules
    }
    for binary in ("cadical", "drat-trim"):
        hashes[binary] = hashlib.sha256((TOOLS / binary).read_bytes()).hexdigest()
    ver_path = out / "source-hashes.json"
    if ver_path.exists() and json.loads(ver_path.read_text()) != hashes:
        raise RuntimeError(f"source version differs from saved run in {out}")
    ver_path.write_text(json.dumps(hashes, indent=2) + "\n")

    casefile = out / "cases.jsonl"
    closeout_file = out / "closeout.jsonl"

    done_p1 = set()
    verified = defaultdict(set)
    counts = Counter()
    for path in (casefile, closeout_file):
        if not path.exists():
            continue
        with path.open() as f:
            for line in f:
                if not line.endswith("\n"):
                    continue
                r = json.loads(line)
                c = tuple(r["case"])
                cb = r.get("cube", "")
                if path == casefile:
                    done_p1.add((c, cb))
                if r["result"] == "ARITH_EXCLUDED":
                    verified[c].add("")
                elif r["result"] == "UNSAT" and r.get("drat") == "VERIFIED":
                    verified[c].add(cb)
                counts[r["result"]] += 1

    all_cs = canonical_surviving_even(n)
    arith_new = []
    todo = []
    for c in all_cs:
        if is_even_arith_excluded(n, c):
            if (c, "") not in done_p1:
                arith_new.append(
                    dict(
                        n=n,
                        case=list(c),
                        cube="",
                        group=group_label_even(n, c),
                        encoding="arith-colour-even",
                        result="ARITH_EXCLUDED",
                        t_build=0.0,
                        t_solve=0.0,
                        t_check=0.0,
                    )
                )
                verified[c].add("")
            continue
        if (c, "") not in done_p1:
            todo.append((c, ""))

    if arith_new:
        with casefile.open("a") as f:
            for r in arith_new:
                f.write(json.dumps(r, separators=(",", ":")) + "\n")
                counts["ARITH_EXCLUDED"] += 1
        print(f"Recorded {len(arith_new)} arithmetically excluded roots.", flush=True)

    prio = {
        "wide_d2": 0, "sq_d2": 1, "wide_d1": 2, "wide_d0": 3,
        "near1_d1": 4, "sq_d1": 5, "near1_d0": 6, "sq_d0": 7,
    }
    todo.sort(key=lambda item: (prio.get(group_label_even(n, item[0]), 9), item[0][4:], item[0][:4]))

    def run_pass(stage, target_file, items, sec, force_colour=False):
        if not items:
            return []
        print(
            f"=== {stage} Q{n}: {len(items)} leaves (limit={sec}s, workers={workers}) ===",
            flush=True,
        )
        t0 = time.monotonic()
        last_sync = last_log = t0
        cpu_s = 0.0
        ok_n = to_n = 0
        timeouts = []
        with target_file.open("a") as f_out, ProcessPoolExecutor(max_workers=workers) as pool:
            it = iter(items)
            pending = {}

            def refill():
                while len(pending) < 2 * workers:
                    item = next(it, None)
                    if item is None:
                        return
                    c, cb = item
                    fut = pool.submit(
                        solve_case_even,
                        n,
                        c,
                        cb,
                        seconds=sec,
                        check_seconds=check_seconds,
                        use_colour=True if force_colour else "auto",
                    )
                    pending[fut] = item

            refill()
            while pending:
                finished, _ = wait(pending, return_when=FIRST_COMPLETED)
                for fut in finished:
                    c, cb = pending.pop(fut)
                    r = fut.result()
                    f_out.write(json.dumps(r, separators=(",", ":")) + "\n")
                    cpu_s += r.get("t_solve", 0.0) + r.get("t_check", 0.0)
                    if r["result"] == "UNSAT" and r.get("drat") == "VERIFIED":
                        verified[c].add(cb)
                        ok_n += 1
                    elif r["result"] == "SAT":
                        f_out.flush()
                        (out / "witness.json").write_text(json.dumps(r, indent=2) + "\n")
                        print("*** FOUND SAT WITNESS ***", json.dumps(r), flush=True)
                        return None
                    else:
                        to_n += 1
                        timeouts.append((c, cb))
                now = time.monotonic()
                if now - last_sync >= 5.0:
                    f_out.flush()
                    last_sync = now
                if now - last_log >= 30.0 or not pending:
                    print(
                        f"  [{stage} {now - t0:6.0f}s] {ok_n + to_n}/{len(items)} "
                        f"UNSAT={ok_n} TO={to_n} cpu={cpu_s/3600:.2f}h",
                        flush=True,
                    )
                    last_log = now
                refill()
            f_out.flush()
        return timeouts

    res = run_pass("Pass1", casefile, todo, seconds, force_colour=False)
    if res is None:
        return

    # Automatic closeout for any timed-out roots: retry once with colour=True at retry_seconds,
    # then split into d00..d11 (squares) or L1 (non-squares) if anything still times out!
    open_roots = [c for c in all_cs if "" not in verified[c]]
    if open_roots:
        rem = run_pass("Closeout-Retry", closeout_file, [(c, "") for c in open_roots], retry_seconds, force_colour=True)
        if rem is None:
            return
        if rem:
            split_items = []
            for c, _ in rem:
                w, h = n - 1 - c[0] - c[1], n - 1 - c[2] - c[3]
                children = BOXDIAG_CUBES if w == h else CUBES_L1
                for ch in children:
                    if ch not in verified[c]:
                        split_items.append((c, ch))
            rem2 = run_pass("Closeout-Split", closeout_file, split_items, retry_seconds, force_colour=True)
            if rem2 is None:
                return
            if rem2:
                print(f"Remaining open leaves after split: {len(rem2)}", flush=True)
                return

    print(f"ALL {len(all_cs)} CANONICAL ROOTS OF Q{n} ARE 100% CLOSED AND DRAT-VERIFIED!", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=66)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--seconds", type=int, default=90)
    ap.add_argument("--retry-seconds", type=int, default=240)
    ap.add_argument("--check-seconds", type=int, default=240)
    ap.add_argument("--workers", type=int, default=12)
    args = ap.parse_args()
    run_local(
        n=args.n,
        out=args.out,
        seconds=args.seconds,
        retry_seconds=args.retry_seconds,
        check_seconds=args.check_seconds,
        workers=args.workers,
    )


if __name__ == "__main__":
    main()
