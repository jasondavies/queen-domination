"""Budgeted Q51 optimized frame pass on Modal. Run with Python in the Modal client environment.

Uses the optimized odd-board stack:
  - odd_orthodox_moments.py (global arithmetic exclusion of orthodox 26-queen covers)
  - odd_census.py (107,902 canonical 8-tuple cases with D_miss / corner-capacity filter)
  - odd_enc_opt.py (2D product AMO + generalized colour-specific perimeter budgets)

Progress under build/q51-frame-modal/ includes per-case replay records, unresolved cases,
and a per-call cost ledger. Pass --budget, --workers, --seconds to configure limits.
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
import sys
import time

import modal

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "build/q51-frame-modal"
MODULES = (
    "enc",
    "geom",
    "hard_test",
    "odd_census",
    "odd_enc_opt",
    "odd_margin_bounds",
    "odd_orthodox_moments",
    "odd_square_profile",
    "q47_batch",
    "q51_batch",
    "run_hard",
)
BINARIES = ("cadical", "drat-trim")

app = modal.App("q51-certified-frame")
image = (
    modal.Image.from_registry("ubuntu:24.04", add_python="3.12")
    .pip_install("python-sat==1.9.dev24")
)
for name in MODULES:
    image = image.add_local_file(ROOT / "code/frame" / (name + ".py"), "/opt/frame/" + name + ".py")
for name in BINARIES:
    image = image.add_local_file(ROOT / "tools" / name, "/opt/frame/bin/" + name)

# Headroom over one core and 1 GiB list pricing when reserving in-flight calls.
RATE = 0.065 / 3600
CALL_LIMIT = 300
RESERVE = (CALL_LIMIT + 30) * RATE
BATCH_SIZE = 32


@app.function(
    image=image,
    cpu=(1.0, 1.0),
    memory=(1024, 1536),
    max_containers=100,
    timeout=CALL_LIMIT,
    retries=0,
    scaledown_window=2,
)
def batch(cases, seconds=10, check_seconds=60):
    import shutil
    import tempfile

    sys.path.insert(0, "/opt/frame")
    from q51_batch import solve_case

    start = time.monotonic()
    records = []
    with tempfile.TemporaryDirectory() as tmp:
        tools = Path(tmp)
        for name in BINARIES:
            shutil.copyfile("/opt/frame/bin/" + name, tools / name)
            os.chmod(tools / name, 0o755)
        for case, cube in cases:
            if time.monotonic() - start > CALL_LIMIT - seconds - 50:
                break
            record = solve_case(
                51,
                case,
                cube,
                tools=tools,
                seconds=seconds,
                check_seconds=check_seconds,
                orthodox_excluded=True,
                use_colour="auto",
            )
            records.append(record)
            if record["result"] == "SAT":
                break
    return records, time.monotonic() - start


def append(path, record):
    with path.open("a") as out:
        out.write(json.dumps(record, separators=(",", ":")) + "\n")


def read(path):
    if path.exists():
        with path.open() as stream:
            for line in stream:
                yield json.loads(line)


def run(args):
    sys.path.insert(0, str(ROOT / "code/frame"))
    import geom
    from odd_census import canonical_surviving_cases, group_label
    from odd_orthodox_moments import check_order

    ortho = check_order(51, workers=8)
    if not ortho["orthodox_excluded"]:
        raise RuntimeError(f"Q51 orthodox covers not excluded: {ortho}")

    if args.retry_manifest:
        population = [(tuple(r["case"]), r.get("cube", "")) for r in read(args.retry_manifest)]
        if not population:
            raise ValueError("empty retry manifest")
    else:
        hard_groups = {"sq_0", "sq_d1", "near1_0"}
        cubes_l1 = tuple(format(i, "04b") for i in range(16))
        cs = canonical_surviving_cases(51)
        assert len(cs) == 107902
        population = []
        for c in cs:
            if args.split_hard and group_label(51, c) in hard_groups:
                population.extend((c, cb) for cb in cubes_l1)
            else:
                population.append((c, ""))

    casefile = OUT / "cases.jsonl"
    ledger = OUT / "calls.jsonl"
    hashes = {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in [ROOT / "code/frame" / (n + ".py") for n in MODULES]
        + [ROOT / "tools" / n for n in BINARIES]
    }
    version = OUT / "source-hashes.json"
    if version.exists() and json.loads(version.read_text()) != hashes:
        raise RuntimeError("source version differs from saved Q51 frame run")
    version.write_text(json.dumps(hashes, indent=2) + "\n")

    complete = {(tuple(r["case"]), r.get("cube", "")): r["result"] for r in read(casefile)}
    remaining = [item for item in population if item not in complete]

    # Group by (group_priority, deficits) so containers warm their base_prod_amo cache!
    prio = {
        "wide_d4": 0, "sq_d4": 0, "near1_d4": 0,
        "wide_d3": 1, "sq_d3": 1, "near1_d3": 1,
        "wide_d1": 2, "wide_d2": 3, "near1_d2": 4,
        "sq_d2": 5, "near1_d1": 5, "wide_0": 6,
        "near1_0": 7, "sq_d1": 8, "sq_0": 9,
    }
    groups = defaultdict(list)
    for c, cube in remaining:
        groups[(prio.get(group_label(51, c), 9), c[4:])].append((c, cube))
    rng = random.Random(510107)
    batches = []
    bsize = args.batch_size
    for key in sorted(groups):
        items = groups[key]
        rng.shuffle(items)
        batches.extend(items[i : i + bsize] for i in range(0, len(items), bsize))
    batches.reverse()  # pop() takes easy-first!

    reserved = {}
    for row in read(ledger):
        if row["kind"] == "start":
            reserved[row["id"]] = RESERVE
        else:
            reserved[row["id"]] = row["cost"]
    spend = sum(reserved.values())
    next_id = max(reserved, default=-1) + 1
    counts = Counter(complete.values())

    def report():
        print(
            f"cases {sum(counts.values())}/{len(population)} | verified {counts['UNSAT']} | "
            f"timeout {counts['TIMEOUT']} | unchecked {counts['UNCHECKED']} | "
            f"spend est ${spend:.3f}",
            flush=True,
        )

    report()
    if counts["SAT"] or (ROOT / "build/q51-full-cover.json").exists():
        return
    stop = False
    failures = 0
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
                append(ledger, dict(kind="start", id=next_id))
                pending[pool.submit(batch.remote, block, args.seconds, args.check_seconds)] = (
                    next_id,
                    block,
                )
                next_id += 1
            if not pending:
                break
            finished, _ = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for task in finished:
                cid, block = pending.pop(task)
                try:
                    records, wall = task.result()
                    if not records or [(tuple(r["case"]), r["cube"]) for r in records] != block[: len(records)]:
                        raise RuntimeError("incomplete or out-of-order batch response")
                    for r in records:
                        key = (tuple(r["case"]), r["cube"])
                        if key in complete:
                            raise RuntimeError("duplicate result")
                        if r["result"] == "SAT":
                            q = r["set_col_row"]
                            if (
                                len(set(map(tuple, q))) != 26
                                or not all(0 <= i < 51 for p in q for i in p)
                                or not geom.dominated(51, q)
                                or geom.case_of(51, q) != key[0]
                            ):
                                raise RuntimeError("invalid remote witness")
                            (ROOT / "build/q51-full-cover.json").write_text(json.dumps(r) + "\n")
                            stop = True
                        if r["result"] == "UNSAT" and r.get("drat") != "VERIFIED":
                            raise RuntimeError("missing proof verification")
                        append(casefile, r)
                        if r["result"] in ("TIMEOUT", "UNCHECKED"):
                            append(OUT / "unresolved.jsonl", r)
                        complete[key] = r["result"]
                        counts[r["result"]] += 1
                    if len(records) < len(block) and not stop:
                        batches.append(block[len(records) :])
                    cost = (wall + 12) * RATE
                except Exception as exc:
                    failures += 1
                    print(f"call {cid} failed: {exc!r}", flush=True)
                    cost = RESERVE
                    batches.insert(0, [item for item in block if item not in complete])
                    if failures >= 5:
                        stop = True
                append(ledger, dict(kind="done", id=cid, cost=cost))
                spend += cost
                if cid % 30 == 0 or counts["SAT"]:
                    report()
            stop = stop or (ROOT / "build/q51-full-cover.json").exists()
    report()
    print(f"pass ended; unattempted {len(population) - len(complete)}; call failures {failures}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--budget", type=float, default=10.0)
    parser.add_argument("--workers", type=int, default=100, choices=range(1, 101), metavar="1..100")
    parser.add_argument("--seconds", type=int, default=10)
    parser.add_argument("--check-seconds", type=int, default=60)
    parser.add_argument("--batch-size", type=int, default=BATCH_SIZE)
    parser.add_argument("--split-hard", action="store_true",
                        help="Start sq_0, sq_d1, and near1_0 directly at depth-1 (16 cubes)")
    parser.add_argument("--retry-manifest", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.out:
        OUT = args.out
    elif args.retry_manifest:
        OUT = ROOT / "build/q51-frame-modal-pass2"
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / "run.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        run(args)
