#!/usr/bin/env python3
"""Replay the checks for Dominating even n × n chessboards with n/2 queens.

The default run checks placements, enumerations, interpolation and the symbolic
identities. Add --sat to generate and verify all 1,677 DRAT proofs. Results are
written to verification/half-bound.json, including any failed or skipped checks.
"""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
from importlib import metadata
import json
import os
from pathlib import Path
import platform
import re
import shlex
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
FRAME = Path("code/frame")
SYMBOLIC = (
    "odd_half_moments", "odd_half_quarters", "odd_half_symmetry",
    "wide_block_moments", "single_repeat_moments", "reflection_coefficients",
    "eight_grid_means", "eight_grid_reflection", "eight_symmetric_rectangle",
    "even_square_one_repeat", "aligned_anti_reflection", "aligned_frame_hole",
)

# Each aggregate hashes the ordered sequence of binary CNF digests. Proof byte
# totals are measurements of the local solver build and are recorded separately.
SAT_EXPECTED = {
    "q30_bichromatic": (366, "fd5bac46922cec09ae2990c5723ce579c11074ed0bd1e34c39975d85c45abd2e"),
    "q30_independent": (161, "75d6ab9f2ed8e79701263e3cdc624d3a39ebcf88fdabcea61912c3d244169f26"),
    "radius_88": (276, "ffa43cfe157711c7a297ee0516c730bd35ef05f58193ac2981fb63fd3a4b217d"),
    "radius_104": (378, "eb6631cb50215ad1c9819356cd5185518a42819296d0c523fa5ff1b62901c0ee"),
    "radius_120": (496, "62f82940ef2032720477f644b615c686347451f499920851eb19ed0f52699a25"),
}

# These three enumerations print one row for each of the exceptional orders.
CENSUS_EXPECTED = {
    "neuhaus_mod6_gaps": (
        r"Q(\d+): required >= (\d+), available <= (\d+)",
        ("order", "required", "available"),
        [(78, 34, 33), (86, 38, 36), (94, 42, 39)],
    ),
    "compact_minority": (
        r"n=(\d+) profiles=(\d+) central=(\d+) incidence_exclusions=(\d+)",
        ("order", "profiles", "central", "incidence_exclusions"),
        [(78, 48, 20, 1), (86, 53, 22, 1), (94, 58, 24, 1)],
    ),
    "compact_even_frames": (
        r"n=(\d+) frames=(\d+) leaves=(\d+) compatible=(\d+)",
        ("order", "frames", "leaves", "moment_compatible"),
        [(78, 48520, 19892, 0), (86, 69839, 25974, 0), (94, 97512, 33184, 0)],
    ),
}


def measurements(name, output):
    if name in CENSUS_EXPECTED:
        pattern, columns, expected = CENSUS_EXPECTED[name]
        rows = [tuple(map(int, row)) for row in re.findall(pattern, output)]
        if rows != expected:
            raise ValueError(f"Unexpected finite census: {rows!r}")
        return [dict(zip(columns, row)) for row in rows]

    if name in SAT_EXPECTED:
        if name.startswith("q30_"):
            pattern = (r"(\d+) frames DRAT verified, (\d+) proof bytes\.\s+"
                       r"SHA-256 of concatenated binary CNF digests: ([0-9a-f]{64})")
            match = re.search(pattern, output)
            if not match:
                raise ValueError("Missing Q30 DRAT summary")
            count, size, digest = match.groups()
        else:
            order = name.split("_")[1]
            pattern = (rf"Q{order}: (\d+) proofs DRAT verified; aggregate CNF SHA-256 "
                       r"([0-9a-f]{64}); (\d+) proof bytes\.")
            match = re.search(pattern, output)
            if not match:
                raise ValueError("Missing radius DRAT summary")
            count, digest, size = match.groups()
        if (int(count), digest) != SAT_EXPECTED[name]:
            raise ValueError(f"Unexpected number of formulas or aggregate CNF digest: {count}, {digest}")
        return {"verified_formulas": int(count), "aggregate_cnf_sha256": digest, "proof_bytes": int(size)}

    if name == "even_monochromatic_orders":
        match = re.search(r"(\d+) arithmetic profiles\. Line-weight survivors: ([\d ]+)", output)
        if not match:
            raise ValueError("Missing arithmetic profile summary")
        return {"profiles": int(match[1]), "weight_survivors": list(map(int, match[2].split()))}

    if name == "even_frame_interpolation":
        match = re.search(r"(\d+) transformed archived placements verified\.\s+"
                          r"Q30: (\d+) coefficient exclusions and (\d+) additional "
                          r"span exclusions out of (\d+) canonical roots\.", output)
        if not match or tuple(map(int, match.groups())) != (72, 1240, 464, 2070):
            raise ValueError("Unexpected Q30 interpolation census")
        return dict(zip(("placements", "coefficient_exclusions", "span_exclusions", "roots"),
                        map(int, match.groups())))


def version(command):
    try:
        run = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=True)
        return run.stdout.splitlines()[0]
    except (OSError, subprocess.CalledProcessError, IndexError):
        return None


def environment(compiler):
    packages = {}
    for package in ("sympy", "python-sat"):
        try:
            packages[package] = metadata.version(package)
        except metadata.PackageNotFoundError:
            packages[package] = None
    binaries = {}
    for name in ("cadical", "drat-trim"):
        path = ROOT / "tools" / name
        binaries[name] = sha256(path.read_bytes()).hexdigest() if path.is_file() else None
    drat_pin = re.search(r"^DT_COMMIT=([0-9a-f]{40})$", (ROOT / "scripts/get_tools.sh").read_text(), re.M)
    return {
        "platform": platform.platform(),
        "python": sys.version,
        "packages": packages,
        "cxx": version([*compiler, "--version"]),
        "cadical": version([ROOT / "tools/cadical", "--version"]),
        "drat_trim_source_pin": drat_pin[1],
        "solver_binary_sha256": binaries,
    }


def commands(args, compiler, directory):
    """Yield each check with its commands and, where applicable, a reason to skip it."""
    def python(script, *options):
        return [sys.executable, str(FRAME / f"check_{script}.py"), *options]

    yield "q238_witness", [python("q238_witness", "--neighbors")], None
    yield "even_sequence_witnesses", [python("even_sequence_witnesses")], None
    for flag, path in (("neuhaus-dir", args.neuhaus_dir), ("kong-json", args.kong_json)):
        name = "sequence_" + flag.split("-")[0]
        if path is None:
            yield name, [], f"Supply published coordinates with --{flag}"
        else:
            yield name, [python("even_sequence_witnesses", "--" + flag, str(path.resolve()))], None
    for script in ("even_monochromatic_orders", "neuhaus_mod6_gaps", "compact_minority"):
        yield script, [python(script)], None
    binary = str(Path(directory) / "qframe")
    yield "compact_even_frames", [
        [*compiler, "-std=c++20", "-O3", str(FRAME / "check_compact_even_frames.cpp"), "-o", binary],
        [binary],
    ], None
    yield "even_frame_interpolation", [python("even_frame_interpolation", "30")], None
    for script in SYMBOLIC:
        yield script, [python(script)], None
    yield "radius_residues", [python("odd_eighth_frames", "--residues-only")], None
    sat_skip = None if args.sat else "Enable proof generation with --sat"
    workers = ["--workers", str(args.workers)]
    yield "q30_bichromatic", [python("q30_independent", "--bichromatic", *workers)], sat_skip
    yield "q30_independent", [python("q30_independent", *workers)], sat_skip
    for order in (88, 104, 120):
        yield f"radius_{order}", [python("odd_eighth_frames", "--orders", str(order), *workers)], sat_skip


def run_check(name, steps, skip, display_paths):
    if skip:
        return {"status": "skipped", "reason": skip}
    print(f"Running {name}", flush=True)
    result = {"commands": [[display_paths.get(arg, arg) for arg in command] for command in steps],
              "output": ""}
    try:
        for command in steps:
            run = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, env={**os.environ, "PYTHONOPTIMIZE": "0"})
            result["output"] += run.stdout
            run.check_returncode()
        values = measurements(name, result["output"])
        if values is not None:
            result["measurements"] = values
        result["status"] = "passed"
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        result.update(status="failed", error=str(error))
        print(f'{name} failed: {error}\n{result["output"]}', file=sys.stderr, flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sat", action="store_true", help="also regenerate and verify 1,677 DRAT proofs")
    parser.add_argument("--workers", type=int, default=4, help="workers per SAT replay (default: 4)")
    parser.add_argument("--manifest", type=Path, default=ROOT / "verification/half-bound.json")
    parser.add_argument("--neuhaus-dir", type=Path, help="Neuhaus's published phd_thesis_appendix directory")
    parser.add_argument("--kong-json", type=Path, help="Kong's published q221_111_queens.json file")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")

    compiler = shlex.split(os.environ.get("CXX", "c++"))
    changes = subprocess.run(["git", "status", "--porcelain"], cwd=ROOT, capture_output=True, text=True)
    report = {
        "revision": version(["git", "rev-parse", "HEAD"]),
        "working_tree_dirty": bool(changes.stdout) if changes.returncode == 0 else None,
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "environment": environment(compiler),
        "checks": {},
    }
    with TemporaryDirectory() as directory:
        display_paths = {sys.executable: "python", str(Path(directory) / "qframe"): "<tmp>/qframe"}
        if args.neuhaus_dir is not None:
            display_paths[str(args.neuhaus_dir.resolve())] = "<neuhaus-dir>"
        if args.kong_json is not None:
            display_paths[str(args.kong_json.resolve())] = "<kong-json>"
        for name, steps, skip in commands(args, compiler, directory):
            report["checks"][name] = run_check(name, steps, skip, display_paths)
    passed = all(item["status"] != "failed" for item in report["checks"].values())
    report["status"] = "passed" if passed else "failed"
    report["verified_drat_formulas"] = sum(
        report["checks"][name].get("measurements", {}).get("verified_formulas", 0) for name in SAT_EXPECTED
    )
    args.manifest.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(mode="w", dir=args.manifest.parent, delete=False) as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    Path(stream.name).replace(args.manifest)
    print(f'{report["status"]}: {args.manifest}')
    return int(not passed)


if __name__ == "__main__":
    sys.exit(main())
