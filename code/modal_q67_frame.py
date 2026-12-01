"""Budgeted, resumable Q67 optimized frame proof + adaptive closeout on Modal.

Run with the Modal client Python (with MODAL_PROFILE=jasondaviesltd):
  MODAL_PROFILE=jasondaviesltd /home/ttuser/.tenstorrent-venv/bin/python code/modal_q67_frame.py --smoke-test
  MODAL_PROFILE=jasondaviesltd /home/ttuser/.tenstorrent-venv/bin/python code/modal_q67_frame.py --budget 28 --workers 250

To resume after a budget pause (e.g. on a second workspace), rerun with a higher cumulative --budget:
  MODAL_PROFILE=<other-profile> /home/ttuser/.tenstorrent-venv/bin/python code/modal_q67_frame.py --budget 52 --workers 250

Uses the Q59+ stack without modifying any pinned Q35-Q66 release files:
  - q67_orthodox_exclusion.py (dual moment checkers + exact EE parity-split obstruction, ~10 s)
  - odd_census.py (278,447 canonical surviving cases)
  - odd_enc_q59.py (2D product AMO + atmost-only ITotalizer base + colour-split square profile
                    + corner-waste bounds + collapsed d0 branches + 27,291 arithmetic d4 exclusions)
  - odd_diag_repeats.py (automatic fallback for timed-out sq_d2 d11 leaves with dT > 0 or dS > 0)
  - q59_closeout.py (hybrid d00..d11 -> layer_vars partition auditor)
"""
import argparse
from collections import Counter, defaultdict
import concurrent.futures as cf
import fcntl
import hashlib
import json
import os
from pathlib import Path
import random
import resource
import sys
import time

import modal

N = 67
K = 34
ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "build/q67-frame-modal"
MODULES = (
    "check_q51_orthodox_independent",
    "enc",
    "geom",
    "hard_test",
    "odd_census",
    "odd_diag_repeats",
    "odd_enc_opt",
    "odd_enc_q59",
    "odd_margin_bounds",
    "odd_orthodox_moments",
    "odd_square_profile",
    "q47_batch",
    "q59_batch",
    "q59_closeout",
    "q67_orthodox_exclusion",
    "run_hard",
)
BINARIES = ("cadical", "drat-trim")

app = modal.App("q67-certified-frame")
image = (
    modal.Image.from_registry("ubuntu:24.04", add_python="3.12")
    .pip_install("python-sat==1.9.dev24")
)
for name in MODULES:
    image = image.add_local_file(
        ROOT / "code/frame" / (name + ".py"), "/opt/frame/" + name + ".py"
    )
for name in BINARIES:
    image = image.add_local_file(ROOT / "tools" / name, "/opt/frame/bin/" + name)

# Calibrated to observed Q63 Modal burn (~$0.0765/CPU-h -> $0.080/h conservative headroom)
RATE = 0.080 / 3600
CALL_LIMIT = 600
RESERVE = (CALL_LIMIT + 30) * RATE


@app.function(
    image=image,
    cpu=(1.0, 1.0),
    memory=(1024, 1536),
    max_containers=250,
    timeout=CALL_LIMIT,
    retries=0,
    scaledown_window=2,
)
def batch(items, seconds=60, check_seconds=180, force_colour=False, use_diagrep=False):
    import shutil
    import subprocess
    import tempfile

    sys.path.insert(0, "/opt/frame")
    import geom
    from odd_census import group_label
    from odd_diag_repeats import build_q59_diagrep
    from q59_batch import child_cpu, solve_case_q59

    start = time.monotonic()
    records = []
    cutoff = CALL_LIMIT - seconds - min(check_seconds, 180) - 30
    with tempfile.TemporaryDirectory() as tmp:
        tools = Path(tmp)
        for name in BINARIES:
            shutil.copyfile("/opt/frame/bin/" + name, tools / name)
            os.chmod(tools / name, 0o755)
        for case, cube in items:
            if records and (time.monotonic() - start) > cutoff:
                break
            if use_diagrep:
                case_t = tuple(case)
                t_w0 = time.monotonic()
                t_b0 = time.monotonic()
                base, formula, cnf_sha = build_q59_diagrep(
                    N, case_t, cube, orthodox_excluded=True, use_colour=True
                )
                t_build = time.monotonic() - t_b0
                rec = dict(
                    n=N,
                    case=list(case_t),
                    cube=cube,
                    group=group_label(N, case_t),
                    encoding="colour-q59-diagrep",
                    limit=seconds,
                    cnf_sha256=cnf_sha,
                    cnf_bytes=len(formula),
                    t_build=round(t_build, 3),
                )
                with tempfile.TemporaryDirectory() as td:
                    cnf = Path(td) / "case.cnf"
                    prf = Path(td) / "case.drat"
                    cnf.write_bytes(formula)

                    def cpu_limit():
                        resource.setrlimit(resource.RLIMIT_CPU, (seconds, seconds + 1))

                    t0 = child_cpu()
                    run = subprocess.run(
                        [tools / "cadical", "-q", "-t", str(max(seconds * 4, 180)), cnf, prf],
                        capture_output=True,
                        preexec_fn=cpu_limit,
                    )
                    rec["t_solve"] = round(child_cpu() - t0, 3)
                    if run.returncode == 20:
                        t1 = child_cpu()
                        ck = subprocess.run(
                            [tools / "drat-trim", cnf, prf, "-w", "-t", str(check_seconds)],
                            capture_output=True,
                        )
                        ok = b"s VERIFIED" in ck.stdout.splitlines()
                        with prf.open("rb") as pf:
                            proof_sha = hashlib.file_digest(pf, "sha256").hexdigest()
                        rec.update(
                            result="UNSAT" if ok else "UNCHECKED",
                            drat="VERIFIED" if ok else "UNCHECKED",
                            proof_sha256=proof_sha,
                            proof_bytes=prf.stat().st_size,
                            t_check=round(child_cpu() - t1, 3),
                        )
                    elif run.returncode == 10:
                        pos = {
                            int(t)
                            for line in run.stdout.splitlines()
                            if line.startswith(b"v ")
                            for t in line.split()[1:]
                            if int(t) > 0
                        }
                        queens = [(x, y) for x in range(N) for y in range(N) if base.q[x][y] in pos]
                        if (
                            len(queens) != K
                            or geom.case_of(N, queens) != case_t
                            or not geom.dominated(N, queens)
                        ):
                            raise ValueError("invalid SAT placement")
                        rec.update(result="SAT", set_col_row=queens)
                    elif run.returncode in (0, -24, -9):
                        rec["result"] = "TIMEOUT"
                    else:
                        raise RuntimeError((run.returncode, run.stderr[-500:]))
                rec["elapsed"] = round(time.monotonic() - t_w0, 3)
            else:
                rec = solve_case_q59(
                    N,
                    case,
                    cube,
                    tools=tools,
                    seconds=seconds,
                    check_seconds=check_seconds,
                    orthodox_excluded=True,
                    use_colour=True if force_colour else "auto",
                )
            records.append(rec)
            if rec["result"] == "SAT":
                break
    return records, time.monotonic() - start


def append_jsonl(path, record):
    with path.open("a") as f:
        f.write(json.dumps(record, separators=(",", ":")) + "\n")


def read_jsonl(path):
    if path.exists():
        with path.open() as f:
            for line in f:
                if line.endswith("\n"):
                    yield json.loads(line)


def batch_size_for(group, cube, is_closeout=False):
    if is_closeout:
        return 4
    if group in ("wide_d4", "sq_d4", "near1_d4"):
        return 128
    if group in ("wide_d3", "wide_d2"):
        return 96
    if group in ("sq_d3", "near1_d3", "sq_d2"):
        return 48
    if group == "wide_d1":
        return 40
    if group in ("near1_d2", "wide_0"):
        return 20
    if group in ("near1_d1", "near1_0"):
        return 8
    if group == "sq_d1":
        return 6 if cube.startswith("d11") else 32
    if group == "sq_0":
        return 4 if cube.startswith("d11") else 24
    return 8


def make_batches(n, items, is_closeout=False, seed=670107):
    from odd_census import group_label

    prio = {
        "wide_d4": 0, "sq_d4": 0, "near1_d4": 0,
        "wide_d3": 1, "sq_d3": 1, "near1_d3": 1,
        "wide_d2": 2, "sq_d2": 2, "near1_d2": 2,
        "wide_d1": 3, "wide_0": 4, "near1_d1": 5,
        "near1_0": 6, "sq_d1": 7, "sq_0": 8,
    }
    buckets = defaultdict(list)
    for c, cb in items:
        g = group_label(n, c)
        sub = "d11" if cb.startswith("d11") else ("d01" if cb.startswith("d") else "L")
        buckets[(prio.get(g, 9), g, sub, c[4:])].append((c, cb))

    rng = random.Random(seed)
    batches = []
    for key in sorted(buckets):
        _, g, sub, _ = key
        grp_items = buckets[key]
        rng.shuffle(grp_items)
        bsize = batch_size_for(g, grp_items[0][1], is_closeout=is_closeout)
        for i in range(0, len(grp_items), bsize):
            batches.append(grp_items[i : i + bsize])
    batches.reverse()
    return batches


def verify_and_record_source_hashes(out_dir):
    hashes = {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in [ROOT / "code/frame" / (n + ".py") for n in MODULES]
        + [ROOT / "tools" / n for n in BINARIES]
    }
    version = out_dir / "source-hashes.json"
    if version.exists() and json.loads(version.read_text()) != hashes:
        raise RuntimeError(f"source version differs from saved run in {out_dir}")
    version.write_text(json.dumps(hashes, indent=2) + "\n")
    return hashes


def load_spend(ledger_path):
    reserved = {}
    for row in read_jsonl(ledger_path):
        if row["kind"] == "start":
            reserved[row["id"]] = RESERVE
        else:
            reserved[row["id"]] = row["cost"]
    return sum(reserved.values()), max(reserved, default=-1) + 1


def run_smoke_test():
    profile = os.environ.get("MODAL_PROFILE", "(default)")
    print(f"Running Q67 Modal smoke test (MODAL_PROFILE={profile})...", flush=True)
    smoke_items = [
        ((0, 4, 2, 5, 0, 3, 0, 0), ""),
        ((2, 8, 4, 6, 0, 1, 0, 0), "d00"),
        ((1, 8, 4, 5, 0, 0, 0, 1), "d00"),
        ((1, 6, 3, 4, 0, 0, 0, 0), "d00"),
    ]
    with app.run():
        recs, wall = batch.remote(smoke_items, 30, 120, False, False)
    assert len(recs) == len(smoke_items), f"expected {len(smoke_items)} recs, got {len(recs)}"
    for r in recs:
        assert r["result"] == "UNSAT" and r.get("drat") == "VERIFIED", r
        print(
            f"  OK {r['group']:8s} case={r['case']} cube={r['cube']!r:4s} "
            f"solve={r['t_solve']:.2f}s check={r['t_check']:.2f}s cnf={r['cnf_bytes']/1e6:.2f}MB",
            flush=True,
        )
    print(f"SMOKE TEST PASSED in {wall:.2f}s (est cost ${(wall + 12) * RATE:.5f})", flush=True)


def run_full(args):
    sys.path.insert(0, str(ROOT / "code/frame"))
    import geom
    from odd_census import canonical_surviving_cases, group_label
    from odd_enc_q59 import is_colour_arith_excluded
    from q59_closeout import audit, initial_pass1_cubes, load_state
    from q67_orthodox_exclusion import check_q67_orthodox_excluded

    profile = os.environ.get("MODAL_PROFILE", "(default)")
    print(f"Q67 Modal run: profile={profile}, budget=${args.budget:.2f}, workers={args.workers}", flush=True)

    ortho = check_q67_orthodox_excluded(workers=8)
    if not ortho["orthodox_excluded"]:
        raise RuntimeError(f"Q67 orthodox covers not excluded: {ortho}")
    (OUT / "orthodox.json").write_text(json.dumps(ortho, indent=2) + "\n")
    verify_and_record_source_hashes(OUT)

    casefile = OUT / "cases.jsonl"
    closeout_file = OUT / "closeout.jsonl"
    unresolved_file = OUT / "unresolved.jsonl"
    ledger = OUT / "calls.jsonl"
    witness_file = OUT / "witness.json"

    all_cs = canonical_surviving_cases(N)
    assert len(all_cs) == 278447, len(all_cs)
    existing_pass1 = {
        (tuple(r["case"]), r.get("cube", "")): r["result"]
        for r in read_jsonl(casefile)
    }
    arith_added = 0
    for c in all_cs:
        if is_colour_arith_excluded(N, c, orthodox_excluded=True):
            if (c, "") not in existing_pass1:
                rec = dict(
                    n=N,
                    case=list(c),
                    cube="",
                    group=group_label(N, c),
                    encoding="arith-colour-q59",
                    result="ARITH_EXCLUDED",
                    t_build=0.0,
                    t_solve=0.0,
                    t_check=0.0,
                )
                append_jsonl(casefile, rec)
                existing_pass1[(c, "")] = "ARITH_EXCLUDED"
                arith_added += 1
    if arith_added:
        print(f"Recorded {arith_added} arithmetically excluded roots ($0.00).", flush=True)

    spend, next_id = load_spend(ledger)
    t_run0 = time.monotonic()

    def execute_stage(stage_name, target_file, items, seconds, check_seconds, is_closeout, round_tag, use_diagrep=False):
        nonlocal spend, next_id
        if not items or witness_file.exists():
            return False
        batches = make_batches(N, items, is_closeout=is_closeout, seed=670107 + round_tag)
        total_items = len(items)
        done_items = 0
        counts = Counter()
        cpu_s = 0.0
        failures = 0
        stop = False
        budget_hit = False
        print(
            f"\n=== {stage_name}: {total_items} leaves in {len(batches)} batches "
            f"(limit={seconds}s, check={check_seconds}s, diagrep={use_diagrep}, "
            f"spend=${spend:.3f}/${args.budget:.2f}) ===",
            flush=True,
        )
        t_st = time.monotonic()
        last_log = t_st
        with app.run(), cf.ThreadPoolExecutor(max_workers=args.workers) as pool:
            pending = {}
            while batches or pending:
                while (
                    batches
                    and not stop
                    and len(pending) < args.workers
                    and spend + (len(pending) + 1) * RESERVE <= args.budget
                ):
                    block = batches.pop()
                    append_jsonl(ledger, dict(kind="start", id=next_id, stage=stage_name, n=len(block)))
                    pending[
                        pool.submit(
                            batch.remote,
                            block,
                            seconds,
                            check_seconds,
                            is_closeout,
                            use_diagrep,
                        )
                    ] = (next_id, block)
                    next_id += 1
                if not pending:
                    if batches and not stop:
                        budget_hit = True
                    break
                finished, _ = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
                for task in finished:
                    cid, block = pending.pop(task)
                    try:
                        records, wall = task.result()
                        if (
                            not records
                            or [(tuple(r["case"]), r["cube"]) for r in records]
                            != block[: len(records)]
                        ):
                            raise RuntimeError("incomplete or out-of-order batch response")
                        for r in records:
                            key = (tuple(r["case"]), r["cube"])
                            if is_closeout:
                                r["round"] = round_tag
                            if r["result"] == "SAT":
                                q = r["set_col_row"]
                                if (
                                    len(set(map(tuple, q))) != K
                                    or not all(0 <= i < N for p in q for i in p)
                                    or not geom.dominated(N, q)
                                    or geom.case_of(N, q) != key[0]
                                ):
                                    raise RuntimeError("invalid remote SAT witness")
                                witness_file.write_text(json.dumps(r, indent=2) + "\n")
                                print("*** FOUND Q67 34-QUEEN SAT WITNESS ***", json.dumps(r), flush=True)
                                stop = True
                            if r["result"] == "UNSAT" and r.get("drat") != "VERIFIED":
                                raise RuntimeError("missing DRAT verification")
                            append_jsonl(target_file, r)
                            if r["result"] in ("TIMEOUT", "UNCHECKED"):
                                append_jsonl(unresolved_file, r)
                            counts[r["result"]] += 1
                            done_items += 1
                            cpu_s += r.get("t_solve", 0.0) + r.get("t_check", 0.0)
                        if len(records) < len(block) and not stop:
                            batches.append(block[len(records) :])
                        cost = (wall + 12) * RATE
                    except Exception as exc:
                        failures += 1
                        print(f"  call {cid} failed: {exc!r}", flush=True)
                        cost = RESERVE
                        batches.insert(0, block)
                        if failures >= 15:
                            stop = True
                    append_jsonl(ledger, dict(kind="done", id=cid, cost=cost, stage=stage_name))
                    spend += cost
                now = time.monotonic()
                if now - last_log >= 30.0 or not (batches or pending):
                    print(
                        f"  [{stage_name} {now - t_st:6.0f}s] {done_items}/{total_items} "
                        f"UNSAT={counts['UNSAT']} TO={counts['TIMEOUT']} "
                        f"cpu={cpu_s/3600:.2f}h spend=${spend:.3f}/${args.budget:.2f} "
                        f"(in_flight={len(pending)}, q={len(batches)}, fail={failures})",
                        flush=True,
                    )
                    last_log = now
                stop = stop or witness_file.exists()
        return budget_hit

    # Stage 0: Pass 1
    pass1_todo = []
    for c in all_cs:
        if existing_pass1.get((c, "")) == "ARITH_EXCLUDED":
            continue
        for cb in initial_pass1_cubes(N, c, split_hard=True):
            if (c, cb) not in existing_pass1:
                pass1_todo.append((c, cb))

    budget_hit = execute_stage(
        "Pass1",
        casefile,
        pass1_todo,
        seconds=args.seconds,
        check_seconds=args.check_seconds,
        is_closeout=False,
        round_tag=0,
    )

    # Stage 0.5: Close timed-out sq_d2 d11 leaves (with dT>0 or dS>0) via diagrep before splitting!
    if not budget_hit and not witness_file.exists():
        verified, _, attempted_max, _, _ = load_state(OUT)
        diagrep_tried = {
            (tuple(r["case"]), r.get("cube", ""))
            for r in read_jsonl(closeout_file)
            if r.get("encoding") == "colour-q59-diagrep"
        }
        diagrep_todo = [
            (c, "d11")
            for c, att in attempted_max.items()
            if "d11" in att
            and "d11" not in verified[c]
            and group_label(N, c) == "sq_d2"
            and (c[6] > 0 or c[7] > 0)
            and (c, "d11") not in diagrep_tried
        ]
        if diagrep_todo:
            budget_hit = execute_stage(
                "Closeout-DiagRep",
                closeout_file,
                diagrep_todo,
                seconds=90,
                check_seconds=240,
                is_closeout=True,
                round_tag=0,
                use_diagrep=True,
            )

    # Stages 1..max_rounds: Adaptive closeout
    if not budget_hit and not witness_file.exists():
        for round_idx in range(1, args.max_rounds + 1):
            sec = args.retry_seconds if round_idx <= 2 else args.split_seconds
            summary, frontier = audit(
                N,
                OUT,
                retry_seconds=sec,
                split_boxdiag_at=min(args.seconds, sec),
                split_hard=True,
            )
            print(
                f"\n--- Audit before Closeout R{round_idx}: "
                f"closed={summary['closed_roots']}/{summary['canonical_roots']} "
                f"open_roots={summary['open_roots']} frontier={len(frontier)} "
                f"cpu={summary['total_cpu_h']}h spend=${spend:.3f} ---\n"
                f"    open_by_group: {summary['open_by_group_depth']}",
                flush=True,
            )
            if not frontier:
                print(
                    f"\n*** ALL {summary['canonical_roots']} CANONICAL ROOTS OF Q67 ARE "
                    f"100% CLOSED AND DRAT-VERIFIED! (total wall={time.monotonic()-t_run0:.1f}s, "
                    f"est spend=${spend:.3f}) ***",
                    flush=True,
                )
                return
            budget_hit = execute_stage(
                f"Closeout-R{round_idx}",
                closeout_file,
                frontier,
                seconds=sec,
                check_seconds=max(args.check_seconds, 240),
                is_closeout=True,
                round_tag=round_idx,
            )
            if budget_hit or witness_file.exists():
                break

    final_summary, _ = audit(N, OUT, retry_seconds=args.split_seconds, split_boxdiag_at=60, split_hard=True)
    print(
        f"\nFINAL STATUS (budget_hit={budget_hit}, spend=${spend:.3f}/${args.budget:.2f}):\n"
        + json.dumps(final_summary, indent=2),
        flush=True,
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--smoke-test", action="store_true")
    ap.add_argument("--budget", type=float, default=28.0)
    ap.add_argument("--workers", type=int, default=250, choices=range(1, 251), metavar="1..250")
    ap.add_argument("--seconds", type=int, default=60)
    ap.add_argument("--retry-seconds", type=int, default=90)
    ap.add_argument("--split-seconds", type=int, default=60)
    ap.add_argument("--check-seconds", type=int, default=180)
    ap.add_argument("--max-rounds", type=int, default=8)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()

    if args.smoke_test:
        run_smoke_test()
    else:
        if args.out:
            OUT = args.out
        OUT.mkdir(parents=True, exist_ok=True)
        with (OUT / "run.lock").open("a+") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            run_full(args)
