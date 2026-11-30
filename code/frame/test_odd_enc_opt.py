"""Soundness and end-to-end validation for odd_orthodox_moments, odd_census, and odd_enc_opt.

Checks:
  1. Positive covers on Q5, Q7, Q9 (across 7 deficit vectors) and Neuhaus's Q43 pass
     excluded_tight() and satisfy build_opt(..., use_colour=True).
  2. Complete end-to-end refutation of Q15 (k=8, same n=4m-1 regime as Q47/Q51):
     orthodox_moments excludes all orthodox covers, and every surviving canonical case
     from odd_census is refuted by CaDiCaL and verified by drat-trim.
"""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import re
import subprocess
import tempfile

from pysat.solvers import Solver

import enc
import geom
from odd_census import canonical_surviving_cases, excluded_tight
from odd_enc_opt import build_opt
from odd_orthodox_moments import check_order

ROOT = Path(__file__).resolve().parents[2]
CAD = ROOT / "tools/cadical"
DRAT = ROOT / "tools/drat-trim"


def test_positives():
    tested = 0
    for n, k in ((5, 3), (7, 4), (9, 5)):
        for dv in (
            (0, 0, 0, 0),
            (0, 0, 0, 1),
            (0, 0, 1, 0),
            (0, 1, 0, 0),
            (1, 0, 0, 0),
            (0, 0, 1, 1),
            (1, 1, 0, 0),
        ):
            base = enc.Base(n, k, dv)
            with Solver(name="cadical195", bootstrap_with=base.cls) as sv:
                sols = []
                for _ in range(20):
                    if not sv.solve():
                        break
                    m = set(sv.get_model())
                    D = [(x, y) for x in range(n) for y in range(n) if base.q[x][y] in m]
                    if geom.frame_of(n, D) is not None:
                        sols.append(D)
                    sv.add_clause([-base.q[x][y] for x, y in D])
            for D in sols:
                # Transform D to its canonical 8-tuple orientation so SBP/canonical checks match!
                imgs = [(geom.case_of(n, [g(x, y) for x, y in D]), [g(x, y) for x, y in D]) for g in geom.sym_maps(n)]
                best_case = min(c for c, _ in imgs)
                assert not excluded_tight(n, best_case), f"excluded_tight rejected true cover {n} {best_case}"
                # Check that at least one stabilizer image satisfies build_opt (which includes SBP!)
                base_opt, dimacs, _ = build_opt(n, best_case, orthodox_excluded=False, use_colour=True)
                clauses = [
                    [int(t) for t in line.split()[:-1]]
                    for line in dimacs.decode().splitlines()
                    if line and not line.startswith(("p", "c"))
                ]
                ok = False
                for c_img, D_img in imgs:
                    if c_img != best_case:
                        continue
                    D_set = set(D_img)
                    assump = [
                        base_opt.q[x][y] if (x, y) in D_set else -base_opt.q[x][y]
                        for x in range(n)
                        for y in range(n)
                    ]
                    with Solver(name="cadical195", bootstrap_with=clauses) as sv2:
                        if sv2.solve(assumptions=assump):
                            ok = True
                            break
                assert ok, f"build_opt rejected true cover on n={n}, case={best_case}"
                tested += 1

    # Neuhaus Q43 (22 queens)
    txt = (ROOT / "data/frame/neuhaus/appendix_01_q43_01cover.txt").read_text()
    D43 = [(int(x), int(y)) for x, y in re.findall(r"^\((\d+),\s*(\d+)\)$", txt, re.M)]
    assert len(D43) == 22 and geom.dominated(43, D43)
    imgs43 = [(geom.case_of(43, [g(x, y) for x, y in D43]), [g(x, y) for x, y in D43]) for g in geom.sym_maps(43)]
    best43 = min(c for c, _ in imgs43)
    assert not excluded_tight(43, best43)
    base43, dimacs43, _ = build_opt(43, best43, orthodox_excluded=False, use_colour=True)
    clauses43 = [
        [int(t) for t in line.split()[:-1]]
        for line in dimacs43.decode().splitlines()
        if line and not line.startswith(("p", "c"))
    ]
    ok43 = False
    for c_img, D_img in imgs43:
        if c_img != best43:
            continue
        D_set = set(D_img)
        assump = [
            base43.q[x][y] if (x, y) in D_set else -base43.q[x][y]
            for x in range(43)
            for y in range(43)
        ]
        with Solver(name="cadical195", bootstrap_with=clauses43) as sv43:
            if sv43.solve(assumptions=assump):
                ok43 = True
                break
    assert ok43, f"build_opt rejected Neuhaus Q43 cover {best43}"
    tested += 1
    print(f"PASS positive soundness: {tested} true dominating sets (Q5, Q7, Q9, Neuhaus Q43)", flush=True)


def _check_q15_chunk(chunk):
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        cnf = td / "c.cnf"
        prf = td / "c.drat"
        for case in chunk:
            _, data, _ = build_opt(15, case, orthodox_excluded=True, use_colour="auto")
            cnf.write_bytes(data)
            r = subprocess.run([CAD, "-q", cnf, prf], capture_output=True)
            if r.returncode != 20:
                raise AssertionError(f"Q15 case {case} did not return UNSAT (rc={r.returncode})")
            ck = subprocess.run([DRAT, cnf, prf, "-w"], capture_output=True)
            if b"s VERIFIED" not in ck.stdout.splitlines():
                raise AssertionError(f"Q15 DRAT failed on {case}")
    return len(chunk)


def test_q15_complete(workers=8):
    ortho = check_order(15, workers=workers)
    assert ortho["orthodox_excluded"], f"expected Q15 orthodox excluded, got {ortho}"
    cases = sorted(canonical_surviving_cases(15), key=lambda c: c[4:])
    chunks = [cases[i::workers] for i in range(workers)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        total = sum(pool.map(_check_q15_chunk, chunks))
    assert total == len(cases)
    print(f"PASS Q15 complete DRAT-verified refutation: {len(cases)} canonical cases, all UNSAT & VERIFIED", flush=True)


if __name__ == "__main__":
    test_positives()
    test_q15_complete()
