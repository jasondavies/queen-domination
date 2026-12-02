"""Positive-control and regression tests for q67_orthodox_exclusion.py and Q67Orthodox.lean.

Verifies that the EE finite reduction, exact-multiplicity SAT encoder, and Lean 4
multiset definitions never falsely reject realized diagonal multisets:
  1. Reviewer's Q_11 6-queen EE cover (p = [2, 5, 3, 1, 4, 0], extent = 5 == 1 mod 4):
     dominates all 121 squares, appears in enumerate_ee_multisets(11), and is SAT under
     both full and component-reduced CNFs.
  2. Exhaustive ALL 24 permutations at k = 4 (including reviewer's [2, 1, 0, 3]):
     every permutation is SAT under both full and component-reduced CNFs.
  3. Exhaustive ALL 720 permutations at k = 6:
     every permutation satisfies the exact sum-of-maxima identity and yields a realized
     (A1, B1) pair in enumerate_small_component_matchings; 30 sampled permutations are
     also verified SAT under both full and component-reduced CNFs.
  4. Reviewer's k = 34 swap (b(4) = 6, b(6) = 4, identity elsewhere) and 21 random
     realized permutations across k in {6, 10, 14, 18, 22, 26, 34}: all SAT.
  5. Neuhaus's Q_43 0-1-cover (EO_0): dominates Q_43 and is found by odd_orthodox_moments.
  6. Q_67 finite reduction invariants + exact equality between enumerate_ee_multisets(67)
     and q67D0 / q67S0 in lean/QueenDom/Q67Orthodox.lean.
"""
from collections import Counter
import itertools
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
from unittest import TestCase, mock

import geom
import odd_orthodox_moments
from q67_orthodox_exclusion import (
    build_ee_exact_cnf,
    build_q67_ee_residual_cnf,
    enumerate_ee_multisets,
    enumerate_small_component_matchings,
    verify_q67_ee_sat_certificate,
)

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"
EXPECTED_Q67_EE_CNF_SHA256 = "0e281f988655929f578e960db257cff8ad356a8b67bb3d4e6d0381e2374b4b37"


def _solve_and_decode(data, var_of):
    """Run CaDiCaL on DIMACS bytes and return decoded list of (a, b) cells if SAT, else None."""
    inv = {v: cell for cell, v in var_of.items()}
    with tempfile.TemporaryDirectory() as td:
        cnf = Path(td) / "test.cnf"
        cnf.write_bytes(data)
        r = subprocess.run([TOOLS / "cadical", "-q", "-t", "30", cnf], capture_output=True, text=True)
        if r.returncode != 10:
            assert r.returncode == 20, f"Unexpected CaDiCaL rc={r.returncode}"
            return None
        chosen = []
        for line in r.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v > 0 and v in inv:
                        chosen.append(inv[v])
        return sorted(chosen)


def _check_realized_perm(perm, *, check_domination_n=None, check_component_reduction=True):
    k = len(perm)
    ext = k - 1
    d_ms = tuple(sorted(a - b for a, b in enumerate(perm)))
    s_ms = tuple(sorted(a + b - ext for a, b in enumerate(perm)))

    # Universal sum-of-maxima identity: sum max(|d_i|, |s_i|) = 2 * (k/2)^2 for even k
    if k % 2 == 0:
        got = sum(max(abs(a - b), abs(a + b - ext)) for a, b in enumerate(perm))
        assert got == 2 * (k // 2) ** 2, f"Sum-of-maxima mismatch: {got} != {2 * (k // 2) ** 2}"

    # 1. Full exact-multiplicity CNF must be SAT and reconstruct exact multisets
    data, meta, var_of = build_ee_exact_cnf(d_ms, s_ms, k)
    sol = _solve_and_decode(data, var_of)
    assert sol is not None and len(sol) == k, f"Full EE CNF falsely UNSAT for k={k} perm={perm}"
    assert Counter(a for a, _ in sol) == Counter(range(k))
    assert Counter(b for _, b in sol) == Counter(range(k))
    assert tuple(sorted(a - b for a, b in sol)) == d_ms
    assert tuple(sorted(a + b - ext for a, b in sol)) == s_ms
    if check_domination_n is not None:
        pts = [(2 * a, 2 * b) for a, b in sol]
        assert geom.dominated(check_domination_n, pts), f"Decoded EE solution does not dominate Q_{check_domination_n}"

    # 2. Component reduction must include a valid (A1, B1) whose residual CNF is SAT
    if check_component_reduction:
        red = enumerate_small_component_matchings(d_ms, s_ms, k)
        if not red["d_comp"]:
            return
        assert red["all_ab_pairs"], f"No (A1, B1) pairs for realized perm k={k}"
        any_sat = False
        for A1, B1 in red["all_ab_pairs"]:
            rdata, _, rvar = build_ee_exact_cnf(
                d_ms, s_ms, k, fixed_A=A1, fixed_B=B1, fixed_d=red["d_comp"], fixed_s=red["s_comp"]
            )
            rsol = _solve_and_decode(rdata, rvar)
            if rsol is not None:
                m0 = next(
                    m for m in red["valid_matchings"]
                    if tuple(sorted(a for a, _ in m)) == A1 and tuple(sorted(b for _, b in m)) == B1
                )
                full = sorted(list(m0) + rsol)
                assert len(full) == k
                assert tuple(sorted(a - b for a, b in full)) == d_ms
                assert tuple(sorted(a + b - ext for a, b in full)) == s_ms
                if check_domination_n is not None:
                    assert geom.dominated(check_domination_n, [(2 * a, 2 * b) for a, b in full])
                any_sat = True
                break
        assert any_sat, f"All component-reduced CNFs falsely UNSAT for realized perm k={k}"


def test_q11_reviewer_regression():
    """Positive control: valid 6-queen EE cover of Q_11 (p = [2, 5, 3, 1, 4, 0])."""
    p = [2, 5, 3, 1, 4, 0]
    pts = [(2 * a, 2 * b) for a, b in enumerate(p)]
    assert geom.dominated(11, pts), "Q_11 witness should dominate all 121 squares"
    d_ms = tuple(sorted(a - b for a, b in enumerate(p)))
    s_ms = tuple(sorted(a + b - 5 for a, b in enumerate(p)))
    cands = enumerate_ee_multisets(11)
    assert any(d == d_ms and s == s_ms for _, _, _, d, s in cands), "Q_11 witness missing from enumerate_ee_multisets(11)"
    _check_realized_perm(p, check_domination_n=11, check_component_reduction=True)
    print("PASS: Q_11 reviewer positive control (in enumerate_ee_multisets(11) + full & reduced SAT)")


def test_exhaustive_k4():
    """Exhaustive positive control: ALL 24 permutations at k = 4 (including [2, 1, 0, 3])."""
    for perm in itertools.permutations(range(4)):
        _check_realized_perm(list(perm), check_component_reduction=True)
    print("PASS: Exhaustive k = 4 (all 24 permutations, incl. [2, 1, 0, 3], full & reduced SAT)")


def test_exhaustive_k6():
    """Exhaustive structural check on ALL 720 permutations at k = 6 + SAT on 30 sampled ones."""
    all_perms = list(itertools.permutations(range(6)))
    for perm in all_perms:
        d_ms = tuple(sorted(a - b for a, b in enumerate(perm)))
        s_ms = tuple(sorted(a + b - 5 for a, b in enumerate(perm)))
        # Exact sum-of-maxima identity
        assert sum(max(abs(a - b), abs(a + b - 5)) for a, b in enumerate(perm)) == 18
        # Small-component enumeration must contain the realized (A1, B1)
        red = enumerate_small_component_matchings(d_ms, s_ms, 6)
        if red["d_comp"]:
            parity = 1 if red["component_tag"].startswith("d_odd") else 0
            realized_A1 = tuple(sorted(a for a, b in enumerate(perm) if (a - b) % 2 == parity))
            realized_B1 = tuple(sorted(b for a, b in enumerate(perm) if (a - b) % 2 == parity))
            assert (realized_A1, realized_B1) in red["all_ab_pairs"]

    rng = random.Random(670006)
    for perm in rng.sample(all_perms, 30):
        _check_realized_perm(list(perm), check_component_reduction=True)
    print("PASS: Exhaustive k = 6 (all 720 permutations structurally verified + 30 full & reduced SAT)")


def test_reviewer_k34_swap_and_random():
    """Positive control: reviewer's k = 34 swap (b(4)=6, b(6)=4) + 21 random permutations."""
    p34 = list(range(34))
    p34[4], p34[6] = 6, 4
    _check_realized_perm(p34, check_component_reduction=False)

    rng = random.Random(672026)
    for k in (6, 10, 14, 18, 22, 26, 34):
        for _ in range(3):
            p = list(range(k))
            rng.shuffle(p)
            d_odd = sum((a - b) % 2 for a, b in enumerate(p))
            small = min(d_odd, k - d_odd)
            _check_realized_perm(p, check_component_reduction=(small <= 7))
    print("PASS: Reviewer's k = 34 swap (b(4)=6, b(6)=4) + 21 random permutations all SAT")


def test_q43_neuhaus_eo_positive():
    """Positive control: Neuhaus's Q_43 22-queen 0-1-cover (EO_0) dominates Q_43 and passes moment filter."""
    txt = (ROOT / "data/frame/neuhaus/appendix_01_q43_01cover.txt").read_text()
    pts = [
        (int(m.group(1)), int(m.group(2)))
        for line in txt.splitlines()
        if not line.lstrip().startswith("#")
        for m in [re.fullmatch(r"\s*\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)\s*", line)]
        if m
    ]
    assert len(pts) == 22, f"Expected 22 queens in Q_43 file, got {len(pts)}"
    assert geom.dominated(43, pts), "Neuhaus Q_43 cover should dominate all 1849 squares"
    assert all(x % 2 == 0 and y % 2 == 1 for x, y in pts), "Expected EO (0-1) parity on Q_43"
    res43 = odd_orthodox_moments.check_order(43)
    assert res43["EO_0"]["hits"] > 0 and res43["orthodox_excluded"] is False, (
        "odd_orthodox_moments.check_order(43) should retain EO_0 candidates"
    )
    print(f"PASS: Q_43 Neuhaus 0-1-cover positive control (dominates Q_43, EO_0 hits={res43['EO_0']['hits']})")


def test_q67_reduction_and_lean_multisets():
    """Verify Q_67 finite reduction invariants and exact match with Q67Orthodox.lean."""
    cands = sorted(enumerate_ee_multisets(67), key=lambda x: (x[0], x[1]))
    assert len(cands) == 2
    (dt0, ds0, _, d0, s0), (dt1, ds1, _, d1, s1) = cands
    assert (dt0, ds0) == (1, 3) and (dt1, ds1) == (3, 1)
    assert d1 == s0 and s1 == d0

    # Parse q67D0 and q67S0 directly from lean/QueenDom/Q67Orthodox.lean
    lean_src = (ROOT / "lean/QueenDom/Q67Orthodox.lean").read_text()
    m_d = re.search(r"def q67D0 : List Int :=\s*\[([^\]]+)\]", lean_src)
    m_s = re.search(r"def q67S0 : List Int :=\s*\[([^\]]+)\]", lean_src)
    assert m_d and m_s, "Could not parse q67D0 / q67S0 from lean/QueenDom/Q67Orthodox.lean"
    lean_d0 = tuple(int(x) for x in re.findall(r"-?\d+", m_d.group(1)))
    lean_s0 = tuple(int(x) for x in re.findall(r"-?\d+", m_s.group(1)))
    assert lean_d0 == d0, "q67D0 in Q67Orthodox.lean does not match enumerate_ee_multisets(67)"
    assert lean_s0 == s0, "q67S0 in Q67Orthodox.lean does not match enumerate_ee_multisets(67)"

    data, meta, red = build_q67_ee_residual_cnf()
    assert meta["residual_queens"] == 28
    assert meta["allowed_cells"] == 336
    assert meta["variables"] == 598
    assert meta["clauses"] == 8547
    assert meta["cnf_sha256"] == EXPECTED_Q67_EE_CNF_SHA256
    assert red["comp1_distinct_perms"] == 360
    assert red["comp1_valid_matchings"] == 6
    assert red["comp1_ab_pairs"] == 2
    assert red["canonical_A1"] == [13, 14, 16, 17, 19, 20]
    assert red["canonical_B1"] == [14, 15, 16, 17, 18, 19]
    print(
        f"PASS: Q_67 invariants + Lean 4 multiset match "
        f"({meta['allowed_cells']} cells, {meta['variables']} vars, {meta['clauses']} clauses)"
    )


def test_failed_certificate():
    # A timeout can leave a partial proof. Exercise both exit codes and the
    # checker's verdict text, including when Python strips assert statements.
    checks = TestCase()
    for solver_rc, checker_rc, verdict, error in (
        (0, 0, b"s VERIFIED", "CaDiCaL did not return UNSAT"),
        (20, 1, b"s VERIFIED", "drat-trim failed"),
        (20, 0, b"s NOT VERIFIED", "drat-trim failed"),
    ):
        def run_tool(args, **kwargs):
            if args[0].name == "cadical":
                args[-1].write_bytes(b"partial proof")
                return subprocess.CompletedProcess(args, solver_rc)
            return subprocess.CompletedProcess(args, checker_rc, stdout=verdict)

        with mock.patch("q67_orthodox_exclusion.subprocess.run", side_effect=run_tool):
            with checks.assertRaisesRegex(RuntimeError, error):
                verify_q67_ee_sat_certificate(timeout=1)


def main():
    test_q11_reviewer_regression()
    test_exhaustive_k4()
    test_exhaustive_k6()
    test_reviewer_k34_swap_and_random()
    test_q43_neuhaus_eo_positive()
    test_q67_reduction_and_lean_multisets()
    test_failed_certificate()
    subprocess.run(
        [sys.executable, "-O", "-c",
         "from test_q67_orthodox_exclusion import test_failed_certificate; test_failed_certificate()"],
        cwd=Path(__file__).resolve().parent, check=True,
    )
    print("PASS: incomplete and rejected proofs fail under normal and optimized Python")
    print("ALL Q67 ORTHODOX EXCLUSION POSITIVE & REGRESSION TESTS PASSED!")


if __name__ == "__main__":
    main()
