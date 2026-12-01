"""Verify the Q67 proof release from its portable proof index.

Run with --index-only to verify the independent 35-queen placement, the global
orthodox exclusion (dual moment checkers + 6-queen finite reduction + pinned 28-queen
EE residual CNF SHA-256), the full census, all symmetry references, all 27,291
arithmetic colour-perimeter exclusions, and all 251,156 exact hybrid cube partitions (~30 s).

Run with --check-orthodox-sat to also freshly solve and DRAT-verify the 28-queen EE
orthodox residual CNF with CaDiCaL + drat-trim (~61 s), independently of the formal
Lean 4 proof in lean/QueenDom/Q67Orthodox.lean.

Run with --regenerate to reconstruct every SAT leaf CNF, check its SHA-256 digest
against the index, generate a fresh DRAT proof with CaDiCaL, and verify it with
drat-trim (and, when no --case filter is given, also freshly DRAT-verify the 28-queen
EE orthodox residual CNF). Supports --case, --cube, --workers, and resumable --record checkpoints.
"""
import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from geom import canonical, dominated, lines
from odd_census import canonical_surviving_cases, excluded_tight
from odd_diag_repeats import build_q59_diagrep
from odd_enc_q59 import build_q59, is_colour_arith_excluded
from odd_margin_bounds import cases as margin_cases, excluded as margin_excluded
from q59_closeout import cube_ancestors, cube_layer_depth, max_layers
from q67_orthodox_exclusion import check_q67_orthodox_excluded

N = 67
REPO = Path(__file__).resolve().parents[2]
TOOLS = REPO / "tools"


@contextmanager
def index_rows(index):
    proc = subprocess.Popen(["zstd", "-dc", str(index)], stdout=subprocess.PIPE)
    try:
        with proc.stdout as stream:
            yield map(json.loads, stream)
        if proc.wait() != 0:
            raise ValueError("zstd index read failed")
    finally:
        if proc.poll() is None:
            proc.terminate()
            proc.wait()


def check_witness():
    path = REPO / "data/frame/q67_independent_35.json"
    data = json.loads(path.read_text())
    witness = [tuple(p) for p in data["set_col_row"]]
    if len(witness) != 35 or len(set(witness)) != 35 or any(
        x not in range(N) or y not in range(N) for x, y in witness
    ):
        raise ValueError("invalid Q67 witness coordinates")
    rows, cols, diffs, sums = lines(witness)
    if min(map(len, (rows, cols, diffs, sums))) != 35:
        raise ValueError("Q67 witness is not independent")
    if not dominated(N, witness):
        raise ValueError("Q67 witness misses a square")


EXPECTED_EE_CNF_SHA256 = "0e281f988655929f578e960db257cff8ad356a8b67bb3d4e6d0381e2374b4b37"


def _expected_ee_cnf_sha256(index_path):
    summary_path = index_path.with_name("release-summary.json")
    if summary_path.is_file():
        summary = json.loads(summary_path.read_text())
        sat_cert = summary.get("orthodox_exclusion", {}).get("ee_sat_certificate", {})
        if "cnf_sha256" in sat_cert:
            return sat_cert["cnf_sha256"]
    return EXPECTED_EE_CNF_SHA256


def check_orthodox(index_path, workers=4, verify_sat=False):
    expected_sha = _expected_ee_cnf_sha256(index_path)
    res = check_q67_orthodox_excluded(
        workers=workers,
        verify_sat=verify_sat,
        tools_dir=TOOLS,
        expected_cnf_sha256=expected_sha,
    )
    if not res["orthodox_excluded"]:
        raise ValueError("Q67 orthodox exclusion check failed")
    return res


def check_partition(case, leaves):
    if not leaves:
        raise ValueError("empty leaf list")
    ml, mr, mb, mt = case[:4]
    is_sq = (N - 1 - ml - mr) == (N - 1 - mb - mt)
    lim_depth = max_layers(N, case)
    cubes = [b for b, _ in leaves]
    seen = set()
    has_bd = any(b.startswith("d") for b in cubes)
    has_plain = any(b and not b.startswith("d") for b in cubes)
    if has_bd and (not is_sq or has_plain):
        raise ValueError(f"invalid mixed or non-square box-diag cubes on {case}")
    for b in cubes:
        if b in seen:
            raise ValueError(f"duplicate cube {b!r} on {case}")
        seen.add(b)
        rest = b
        if rest.startswith("d"):
            if len(rest) < 3 or set(rest[1:3]) - {"0", "1"}:
                raise ValueError(f"invalid box-diag cube {b!r}")
            rest = rest[3:]
        if len(rest) % 4 or set(rest) - {"0", "1"}:
            raise ValueError(f"invalid layer bits in cube {b!r}")
        if cube_layer_depth(b) > lim_depth:
            raise ValueError(f"cube {b!r} extends past max_layers={lim_depth} on {case}")
    for b in cubes:
        for anc in cube_ancestors(b):
            if anc in seen:
                raise ValueError(f"overlapping cubes {anc!r} and {b!r} on {case}")
    bit_lens = [(2 + 4 * cube_layer_depth(b)) if b.startswith("d") else (4 * cube_layer_depth(b)) for b in cubes]
    max_bits = max(bit_lens)
    if sum(1 << (max_bits - bl) for bl in bit_lens) != (1 << max_bits):
        raise ValueError(f"incomplete cube partition on {case}")


def replay_leaf(case, bits, rec):
    rule = rec["rule"]
    if rule == "colour-q59-diagrep":
        _, data, digest = build_q59_diagrep(N, case, bits, orthodox_excluded=True, use_colour=True)
    elif rule in ("frame-q59", "colour-q59"):
        _, data, digest = build_q59(
            N, case, bits, orthodox_excluded=True, use_colour=(rule == "colour-q59")
        )
    else:
        raise ValueError(f"unknown Q67 rule {rule!r}")
    if digest != rec["cnf"]:
        raise ValueError(f"CNF digest mismatch for {case} {bits!r}: {digest} != {rec['cnf']}")
    with TemporaryDirectory() as tmp:
        cnf = Path(tmp) / "case.cnf"
        proof = Path(tmp) / "proof.drat"
        cnf.write_bytes(data)
        solver = subprocess.run([TOOLS / "cadical", "-q", cnf, proof], stdout=subprocess.DEVNULL)
        if solver.returncode != 20 or not proof.is_file():
            raise RuntimeError(f"CaDiCaL failed on {case} {bits!r} (rc={solver.returncode})")
        ck = subprocess.run([TOOLS / "drat-trim", cnf, proof, "-w"], capture_output=True, check=True)
        if b"s VERIFIED" not in ck.stdout.splitlines():
            raise ValueError(f"DRAT replay failed on {case} {bits!r}")


def replay_case(case, leaves):
    for bits, rec in leaves:
        replay_leaf(case, bits, rec)
    return len(leaves)


def _digest_file(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def _encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def build_manifest(index, mode, cases, cube):
    paths = {
        Path(m.__file__).resolve()
        for m in tuple(sys.modules.values())
        if getattr(m, "__file__", None) and str(m.__file__).endswith(".py")
    }
    sources = sorted(p for p in paths if p.parent == REPO / "code/frame")
    files = [*sources, REPO / "data/frame/q67_independent_35.json", TOOLS / "drat-trim"]
    if mode == "regenerate":
        files.append(TOOLS / "cadical")
    return dict(
        format=1,
        board=N,
        mode=mode,
        cases=sorted(map(list, cases)),
        cube=cube,
        python=sys.version,
        index_sha256=_digest_file(index),
        pysat={
            name: _digest_file(Path(mod.__file__))
            for name, mod in sys.modules.items()
            if name == "pycard" or name == "pysat" or name.startswith("pysat.")
        },
        zstd_sha256=_digest_file(Path(shutil.which("zstd"))),
        files={str(p.relative_to(REPO)): _digest_file(p) for p in files},
    )


class ReplayRecord:
    def __init__(self, stream, inputs):
        self.stream = stream
        fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        self.completed = {}
        self.last = None
        self.inputs_hash = hashlib.sha256(_encode(inputs)).hexdigest()
        self._last_sync = time.monotonic()
        stream.seek(0)
        while True:
            offset = stream.tell()
            line = stream.readline()
            if not line:
                break
            if not line.endswith(b"\n"):
                if not offset:
                    header = {"inputs": inputs}
                    if not _encode([header, self.checksum(header)]).startswith(line):
                        raise ValueError("existing file is not a replay record for these inputs")
                stream.truncate(offset)
                break
            data, checksum = json.loads(line)
            if self.checksum(data) != checksum:
                raise ValueError("checkpoint inputs differ or record is corrupt")
            if offset == 0:
                if data != {"inputs": inputs}:
                    raise ValueError("checkpoint manifest mismatch")
            elif "case" in data:
                case = tuple(data["case"])
                if case in self.completed:
                    raise ValueError("duplicate root receipt")
                self.completed[case] = data["leaves"]
            elif "result" not in data:
                raise ValueError("unexpected checkpoint entry")
            self.last = data
        if self.last is None:
            self.append({"inputs": inputs}, force_sync=True)

    def checksum(self, data):
        return hashlib.sha256(self.inputs_hash.encode() + _encode(data)).hexdigest()

    def append(self, data, force_sync=False):
        self.stream.write(_encode([data, self.checksum(data)]) + b"\n")
        self.stream.flush()
        now = time.monotonic()
        if force_sync or now - self._last_sync >= 5.0:
            os.fsync(self.stream.fileno())
            self._last_sync = now
        self.last = data


def audited_rows(index, selected_cases, cube, index_only, counts):
    expected_canonical = set(canonical_surviving_cases(N))
    assert len(expected_canonical) == 278447
    expected_all = set()
    for c in margin_cases(N):
        if margin_excluded(N, c) or excluded_tight(N, c):
            continue
        expected_all.add(c)

    if not selected_cases.issubset(expected_all):
        raise ValueError("unknown Q67 frame case")

    selected = set()
    for c in selected_cases:
        rep = canonical(c)
        if cube is not None and rep != c:
            raise ValueError(f"this root uses symmetry; select a cube of {rep}")
        selected.add(rep)

    proof_roots = set()
    representatives = set()
    remaining = set(expected_all)

    with index_rows(index) as stream:
        for row in stream:
            case = tuple(row["case"])
            remaining.remove(case)
            counts["indexed_roots"] += 1
            if "representative" in row:
                target = tuple(row["representative"])
                if set(row) != {"case", "representative"} or target == case or target != canonical(case):
                    raise ValueError(f"invalid whole-root symmetry for {case}")
                representatives.add(target)
                counts["symmetry_roots"] += 1
                continue
            if case != canonical(case) or case not in expected_canonical:
                raise ValueError(f"unexpected non-canonical proof root {case}")
            proof_roots.add(case)
            if row.get("rule") == "arith-colour-q59":
                if set(row) != {"case", "rule"}:
                    raise ValueError(f"unexpected keys in arith row for {case}")
                if not is_colour_arith_excluded(N, case, orthodox_excluded=True):
                    raise ValueError(f"false arithmetic exclusion claim for {case}")
                counts["arith_excluded_roots"] += 1
                if not index_only and selected and case in selected:
                    if cube is not None:
                        raise ValueError(f"{case} is arithmetically excluded and has no SAT cubes")
                    counts["checked_arith_roots"] += 1
                continue
            leaves = row["leaves"]
            check_partition(case, leaves)
            counts["indexed_leaves"] += len(leaves)
            if index_only or (selected and case not in selected):
                continue
            if cube is not None:
                leaves = [(b, r) for b, r in leaves if b == cube]
                if not leaves:
                    raise ValueError("cube is not an indexed leaf of this root")
            yield case, leaves

    if remaining or counts["indexed_roots"] != len(expected_all):
        raise ValueError("missing Q67 frame cases")
    if proof_roots != expected_canonical or not representatives <= proof_roots:
        raise ValueError("representative coverage mismatch")


def run(args, selected_cases, record):
    check_witness()
    verify_orthodox_sat = args.check_orthodox_sat or (args.regenerate and not selected_cases)
    ortho = check_orthodox(args.index, workers=min(args.workers, 8), verify_sat=verify_orthodox_sat)
    if args.check_orthodox_sat:
        print(json.dumps(ortho, indent=2, sort_keys=True))
        return
    counts = Counter()
    frames = audited_rows(args.index, selected_cases, args.cube, args.index_only, counts)
    previous = dict(record.completed) if record else {}
    last_progress = time.monotonic()

    def progress():
        nonlocal last_progress
        if time.monotonic() - last_progress >= 60:
            print(json.dumps({"progress": dict(counts)}), file=sys.stderr, flush=True)
            last_progress = time.monotonic()

    def count(cnt):
        counts["checked_leaves"] += cnt
        if args.cube is None:
            counts["checked_roots"] += 1

    def jobs():
        for case, leaves in frames:
            progress()
            if case in previous:
                if previous.pop(case) != len(leaves):
                    raise ValueError("root receipt differs from index")
                count(len(leaves))
                continue
            yield case, leaves

    def success(case, cnt):
        if record:
            record.append({"case": list(case), "leaves": cnt})
        count(cnt)

    if args.workers == 1 or args.index_only or len(selected_cases) == 1:
        for case, leaves in jobs():
            success(case, replay_case(case, leaves))
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            pending = {}

            def collect():
                done = set()
                while not done:
                    done, _ = wait(pending, timeout=60, return_when=FIRST_COMPLETED)
                    progress()
                for fut in done:
                    success(pending.pop(fut), fut.result())

            for case, leaves in jobs():
                pending[pool.submit(replay_case, case, leaves)] = case
                if len(pending) >= 2 * args.workers:
                    collect()
            while pending:
                collect()

    if previous:
        raise ValueError("checkpoint contains roots outside this selection")
    out = dict(counts)
    out["orthodox_ee_cnf_sha256"] = ortho["ee_sat_certificate"]["cnf_sha256"]
    out["orthodox_ee_sat_replayed"] = (ortho["ee_sat_certificate"].get("drat") == "VERIFIED")
    if record:
        scope = "selected-proofs" if selected_cases else "full"
        final = {"result": scope, "inputs_sha256": record.inputs_hash, "counts": out}
        if record.last != final:
            record.append(final, force_sync=True)
    print(json.dumps(out, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--index-only", action="store_true")
    mode.add_argument("--check-orthodox-sat", action="store_true")
    mode.add_argument("--regenerate", action="store_true")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--case", action="append", type=lambda x: tuple(map(int, x.split(","))))
    parser.add_argument("--cube")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    if not __debug__:
        parser.error("proof checks require Python assertions")
    selected_cases = set(args.case or ())
    if args.check_orthodox_sat and (selected_cases or args.cube is not None):
        parser.error("--check-orthodox-sat cannot be combined with --case or --cube")
    if args.cube is not None and (len(selected_cases) != 1 or args.index_only):
        parser.error("--cube requires --case and --regenerate")
    if args.record is None:
        run(args, selected_cases, None)
        return
    if not args.regenerate:
        parser.error("--record requires --regenerate")
    inputs = build_manifest(args.index, "regenerate", selected_cases, args.cube)
    args.record.parent.mkdir(parents=True, exist_ok=True)
    with args.record.open("a+b") as stream:
        run(args, selected_cases, ReplayRecord(stream, inputs))


if __name__ == "__main__":
    main()
