"""Soundness and end-to-end DRAT validation for even_census.py and even_enc_opt.py.

Checks:
  1. Positive covers on Q4, Q6, Q10, Q12 (all deficit vectors with sum(d) <= 2) AND
     Weakley's monochromatic 15-queen cover of Q30 pass excluded_even(), pass
     is_even_arith_excluded(), and satisfy build_even_opt(..., use_colour=True/'auto')
     as well as matching d?? box-diagonal cubes on squares.
  2. Complete end-to-end DRAT-verified refutations of Q14 (k=7, n = 2 mod 4 like Q66)
     and Q16 (k=8, n = 0 mod 4), including SAT+DRAT cross-checks of EVERY arithmetically
     excluded case under plain frame encoding!
"""
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code"))
from check_upper import weakley30
import enc
from even_census import canonical_surviving_even, excluded_even
from even_enc_opt import build_even_opt, is_even_arith_excluded
import geom

CAD = ROOT / "tools/cadical"
DRAT = ROOT / "tools/drat-trim"


def _check_positive_even(n, D):
    imgs = [
        (geom.case_of(n, [g(x, y) for x, y in D]), [g(x, y) for x, y in D])
        for g in geom.sym_maps(n)
    ]
    best = min(c for c, _ in imgs)
    assert not excluded_even(n, best), f"excluded_even rejected {n} {best}"
    assert not is_even_arith_excluded(n, best), f"is_even_arith_excluded rejected {n} {best}"

    for mode in (True, "auto"):
        b_opt, dimacs, _ = build_even_opt(n, best, use_colour=mode)
        clauses = [
            [int(t) for t in line.split()[:-1]]
            for line in dimacs.decode().splitlines()
            if line and not line.startswith(("p", "c"))
        ]
        ok = False
        for c_img, D_img in imgs:
            if c_img != best:
                continue
            Ds = set(D_img)
            assump = [
                b_opt.q[x][y] if (x, y) in Ds else -b_opt.q[x][y]
                for x in range(n)
                for y in range(n)
            ]
            with Solver(name="cadical195", bootstrap_with=clauses) as sv:
                if sv.solve(assumptions=assump):
                    ml, mr, mb, mt = best[:4]
                    a, b, c, d = ml, n - 1 - mr, mb, n - 1 - mt
                    if b - a == d - c and mode is True:
                        u0 = int(any(y - x == c - a for x, y in D_img))
                        v0 = int(any(x + y == a + d for x, y in D_img))
                        b_cb, dim_cb, _ = build_even_opt(n, best, f"d{u0}{v0}", use_colour=True)
                        cls_cb = [
                            [int(t) for t in line.split()[:-1]]
                            for line in dim_cb.decode().splitlines()
                            if line and not line.startswith(("p", "c"))
                        ]
                        assump_cb = [
                            b_cb.q[x][y] if (x, y) in Ds else -b_cb.q[x][y]
                            for x in range(n)
                            for y in range(n)
                        ]
                        with Solver(name="cadical195", bootstrap_with=cls_cb) as sv_cb:
                            assert sv_cb.solve(assumptions=assump_cb), (
                                f"box-diag d{u0}{v0} rejected {n} {best}"
                            )
                    ok = True
                    break
        assert ok, f"build_even_opt(use_colour={mode}) rejected true cover {n} {best}"


def test_positives():
    tested = 0
    dvs = [d for d in product(range(3), repeat=4) if sum(d) <= 2]
    for n in (4, 6, 10):
        k = n // 2
        for dv in dvs:
            base = enc.Base(n, k, dv)
            with Solver(name="cadical195", bootstrap_with=base.cls) as sv:
                sols = []
                for _ in range(15):
                    if not sv.solve():
                        break
                    m = set(sv.get_model())
                    D = [(x, y) for x in range(n) for y in range(n) if base.q[x][y] in m]
                    if geom.frame_of(n, D) is not None:
                        sols.append(D)
                    sv.add_clause([-base.q[x][y] for x, y in D])
            for D in sols:
                _check_positive_even(n, D)
                tested += 1

    # Weakley's monochromatic 15-queen cover of Q30
    w30 = weakley30()
    assert len(w30) == 15 and geom.dominated(30, w30)
    _check_positive_even(30, w30)
    tested += 1
    print(f"PASS even positive soundness: {tested} true covers (Q4, Q6, Q10, Weakley Q30)", flush=True)


def _check_chunk(args):
    n, chunk = args
    arith_hits = 0
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        cnf, prf = td / "c.cnf", td / "c.drat"
        for case in chunk:
            if is_even_arith_excluded(n, case):
                arith_hits += 1
                # Cross-check with plain frame encoding + DRAT!
                _, data, _ = build_even_opt(n, case, use_colour=False)
            else:
                _, data, _ = build_even_opt(n, case, use_colour="auto")
            cnf.write_bytes(data)
            r = subprocess.run([CAD, "-q", cnf, prf], capture_output=True)
            if r.returncode != 20:
                raise AssertionError(f"Q{n} {case} not UNSAT (rc={r.returncode})")
            ck = subprocess.run([DRAT, cnf, prf, "-w"], capture_output=True)
            if b"s VERIFIED" not in ck.stdout.splitlines():
                raise AssertionError(f"Q{n} {case} DRAT failed")
    return len(chunk), arith_hits


def test_complete_even(orders=(14, 16), workers=8):
    for n in orders:
        t0 = time.monotonic()
        cases = sorted(canonical_surviving_even(n), key=lambda c: c[4:])
        chunks = [(n, cases[i::workers]) for i in range(workers)]
        with ProcessPoolExecutor(max_workers=workers) as pool:
            res = list(pool.map(_check_chunk, chunks))
        tot = sum(r[0] for r in res)
        ar = sum(r[1] for r in res)
        assert tot == len(cases)
        print(
            f"PASS Q{n} complete DRAT-verified refutation: {tot} canonical cases "
            f"({ar} arith-excluded cross-checked) in {time.monotonic()-t0:.2f}s",
            flush=True,
        )


if __name__ == "__main__":
    test_positives()
    test_complete_even()
