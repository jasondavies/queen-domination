"""Soundness and end-to-end DRAT validation for odd_enc_q59.py.

Checks:
  1. _waste_conds matches enc.case_extra(..., debug=debug) identically across shapes.
  2. All 187 positive covers (Q5, Q7, Q9 across 7 deficit vectors + Neuhaus Q43) pass
     is_colour_arith_excluded(orthodox_excluded=False) and satisfy build_q59 under both
     use_colour=True and use_colour='auto' (plus matching box-diagonal cubes on squares).
  3. Complete end-to-end refutation of Q15 (2,702 canonical cases): arithmetically
     excluded cases are double-checked via SAT+DRAT too, and square sq_0/sq_d1 cases
     are verified under 4-way box-diagonal cubes d00..d11.
"""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import re
import subprocess
import tempfile
import time

from pysat.solvers import Solver

import enc
import geom
from odd_census import canonical_surviving_cases, excluded_tight, group_label
from odd_enc_q59 import (
    _waste_conds,
    base_atmost_itot,
    build_q59,
    is_colour_arith_excluded,
)
from odd_orthodox_moments import check_order

ROOT = Path(__file__).resolve().parents[2]
CAD = ROOT / "tools/cadical"
DRAT = ROOT / "tools/drat-trim"


def test_waste_conds_match():
    for n, case in (
        (15, (0, 2, 1, 1, 0, 0, 0, 0)),  # sq even
        (15, (0, 1, 0, 1, 0, 0, 0, 1)),  # sq odd
        (15, (0, 2, 1, 3, 0, 1, 0, 0)),  # w > h
        (15, (1, 3, 0, 2, 1, 0, 0, 0)),  # h > w
        (59, (1, 8, 4, 5, 0, 0, 0, 1)),  # Q59 sq odd
        (59, (0, 5, 3, 6, 0, 0, 0, 0)),  # Q59 wide
    ):
        base = base_atmost_itot(n, (n + 1) // 2, case[4:])
        debug = {}
        enc.case_extra(base, case, debug=debug)
        fast = _waste_conds(base, case)
        for key in ("F", "V", "H"):
            assert (key in fast) == (key in debug), (n, case, key)
            if key in fast:
                assert fast[key] == debug[key][0], f"mismatch on {n} {case} {key}"
    print("PASS _waste_conds matches enc.case_extra bit-for-bit", flush=True)


def _check_positive_cover(n, D):
    imgs = [
        (geom.case_of(n, [g(x, y) for x, y in D]), [g(x, y) for x, y in D])
        for g in geom.sym_maps(n)
    ]
    best_case = min(c for c, _ in imgs)
    assert not excluded_tight(n, best_case), f"excluded_tight rejected {n} {best_case}"
    assert not is_colour_arith_excluded(n, best_case, orthodox_excluded=False), (
        f"is_colour_arith_excluded rejected true cover {n} {best_case}"
    )

    for mode in (True, "auto"):
        base_opt, dimacs, _ = build_q59(n, best_case, orthodox_excluded=False, use_colour=mode)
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
            with Solver(name="cadical195", bootstrap_with=clauses) as sv:
                if sv.solve(assumptions=assump):
                    # On square frames, also check matching box-diagonal cube!
                    ml, mr, mb, mt = best_case[:4]
                    a, b, c, d = ml, n - 1 - mr, mb, n - 1 - mt
                    if b - a == d - c and mode is True:
                        u0 = int(any(y - x == c - a for x, y in D_img))
                        v0 = int(any(x + y == a + d for x, y in D_img))
                        b_cb, dim_cb, _ = build_q59(
                            n, best_case, f"d{u0}{v0}", orthodox_excluded=False, use_colour=True
                        )
                        cls_cb = [
                            [int(t) for t in line.split()[:-1]]
                            for line in dim_cb.decode().splitlines()
                            if line and not line.startswith(("p", "c"))
                        ]
                        assump_cb = [
                            b_cb.q[x][y] if (x, y) in D_set else -b_cb.q[x][y]
                            for x in range(n)
                            for y in range(n)
                        ]
                        with Solver(name="cadical195", bootstrap_with=cls_cb) as sv_cb:
                            assert sv_cb.solve(assumptions=assump_cb), (
                                f"box-diag cube d{u0}{v0} rejected true cover {n} {best_case}"
                            )
                    ok = True
                    break
        assert ok, f"build_q59(use_colour={mode}) rejected true cover {n} {best_case}"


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
                _check_positive_cover(n, D)
                tested += 1

    txt = (ROOT / "data/frame/neuhaus/appendix_01_q43_01cover.txt").read_text()
    D43 = [(int(x), int(y)) for x, y in re.findall(r"^\((\d+),\s*(\d+)\)$", txt, re.M)]
    assert len(D43) == 22 and geom.dominated(43, D43)
    _check_positive_cover(43, D43)
    tested += 1
    print(f"PASS positive soundness: {tested} true dominating sets (Q5, Q7, Q9, Neuhaus Q43)", flush=True)


def _check_q15_chunk(chunk):
    arith_hits = 0
    leaves = 0
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        cnf = td / "c.cnf"
        prf = td / "c.drat"
        for case in chunk:
            if is_colour_arith_excluded(15, case, orthodox_excluded=True):
                arith_hits += 1
                # Cross-check that the SAT formula with use_colour=False is also UNSAT!
                _, data, _ = build_q59(15, case, orthodox_excluded=True, use_colour=False)
                cnf.write_bytes(data)
                r = subprocess.run([CAD, "-q", cnf, prf], capture_output=True)
                if r.returncode != 20:
                    raise AssertionError(f"Q15 arith-excluded case {case} was NOT UNSAT (rc={r.returncode})")
                ck = subprocess.run([DRAT, cnf, prf, "-w"], capture_output=True)
                if b"s VERIFIED" not in ck.stdout.splitlines():
                    raise AssertionError(f"Q15 arith-excluded DRAT failed on {case}")
                leaves += 1
                continue

            g = group_label(15, case)
            cubes = ("d00", "d01", "d10", "d11") if g in ("sq_0", "sq_d1") else ("",)
            for cb in cubes:
                _, data, _ = build_q59(15, case, cb, orthodox_excluded=True, use_colour="auto")
                cnf.write_bytes(data)
                r = subprocess.run([CAD, "-q", cnf, prf], capture_output=True)
                if r.returncode != 20:
                    raise AssertionError(f"Q15 {case} {cb} rc={r.returncode}")
                ck = subprocess.run([DRAT, cnf, prf, "-w"], capture_output=True)
                if b"s VERIFIED" not in ck.stdout.splitlines():
                    raise AssertionError(f"Q15 DRAT failed on {case} {cb}")
                leaves += 1
    return len(chunk), arith_hits, leaves


def test_q15_complete(workers=8):
    t0 = time.monotonic()
    ortho = check_order(15, workers=workers)
    assert ortho["orthodox_excluded"], f"expected Q15 orthodox excluded, got {ortho}"
    cases = sorted(canonical_surviving_cases(15), key=lambda c: c[4:])
    chunks = [cases[i::workers] for i in range(workers)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        res = list(pool.map(_check_q15_chunk, chunks))
    tot = sum(r[0] for r in res)
    arith = sum(r[1] for r in res)
    leaves = sum(r[2] for r in res)
    assert tot == len(cases)
    print(
        f"PASS Q15 complete DRAT-verified refutation: {tot} canonical cases "
        f"({arith} arith-excluded cross-checked, {leaves} verified leaves) in {time.monotonic()-t0:.2f}s",
        flush=True,
    )


if __name__ == "__main__":
    test_waste_conds_match()
    test_positives()
    test_q15_complete()
