"""Global exclusion of all orthodox 34-queen covers on Q_67.

For n = 67 (k = 34), both independent diagonal-moment enumerators
(odd_orthodox_moments.py and check_q51_orthodox_independent.py) prove:
  - EO_0, EO_1, OO_0, OO_1, OO_2 all have 0 moment-compatible keys.
  - EE (all 34 even rows, all 34 even columns, dR = dC = 0) has exactly two
    moment-compatible multiset pairs (D_ms, S_ms), which are exact mirrors
    under (a, b) <-> (a, 33 - b) (exchanging d = a - b with s = a + b - 33):
      (dt = 1, ds = 3, radii = (28, 7)) and (dt = 3, ds = 1, radii = (6, 27)).

Exact finite reduction + DRAT-verified SAT refutation of the two EE candidates:
  1. Both D_ms and S_ms are symmetric under negation, and the mirror candidate
     swaps (D_ms, S_ms). Hence (a, b) <-> (a, 33 - b) reduces both candidates
     to the single (dt = 1, ds = 3) multiset pair.
  2. For every queen (2a, 2b), d + s = 2a - 33 is odd, so d and s have opposite
     parity. Thus the 6 queens with odd d in {-5,-3,-1,1,3,5} are precisely the
     6 queens with even s in {-4,-2,0,0,2,4}.
  3. Exhaustively testing all 360 distinct permutations of {-4,-2,0,0,2,4} yields
     exactly 6 valid 6-queen matchings, which occupy only 2 transposed index-set
     pairs:
       A1 = {14, 15, 16, 17, 18, 19},  B1 = {13, 14, 16, 17, 19, 20},
     and its transpose (B1, A1).
  4. All 3 matchings within (A1, B1) consume the exact same rows A1, columns B1,
     and diagonal multisets, leaving the identical 28-queen residual problem on
     A2 = {0..33} \\ A1 and B2 = {0..33} \\ B1. Since D_ms is symmetric under
     negation, transposition (a, b) <-> (b, a) maps (B1, A1) to (A1, B1).
  5. The resulting 28-queen exact-multiplicity SAT formula (336 allowed cells,
     no orthodox assumption and no modulo-4 inference) is refuted by CaDiCaL
     and independently certified UNSAT by drat-trim (`s VERIFIED`).

Hence Q_67 admits ZERO orthodox 34-queen covers.
"""
from collections import Counter
import hashlib
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path
import subprocess
import tempfile
import time

from pysat.card import ITotalizer

from check_q51_orthodox_independent import check_order_independent
from odd_orthodox_moments import check_order

N = 67
K = 34
EXTENT = 33
ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"


def enumerate_ee_multisets(n=N):
    """Exhaustively enumerate all moment-compatible (dt, ds, radii, D_ms, S_ms) EE candidates."""
    k = (n + 1) // 2
    extent = k - 1
    constant = sum((2 * i - extent) ** 2 for i in range(extent + 1))
    neighbours = {}
    for x, y in product(range(1, n, 2), repeat=2):
        neighbours.setdefault((x - y) // 2, set()).add((x + y - (n - 1)) // 2)
    bounds = []
    for p in (0, 1):
        radii = sorted({abs(d) for d in neighbours if d % 2 == p})
        bounds.append([*radii, radii[-1] + 2])
    domain = frozenset(range(-extent, extent + 1))

    def by_key(required, deficit):
        distinct = k - deficit
        if len(required) > distinct or not required <= domain:
            return {}
        out = {}
        for extra in combinations(sorted(domain - required), distinct - len(required)):
            support = required.union(extra)
            total = sum(support)
            squares = sum(i * i for i in support)
            odd = sum(i % 2 for i in support)
            for dups in combinations_with_replacement(sorted(support), deficit):
                if total + sum(dups) != 0:
                    continue
                moment = squares + sum(i * i for i in dups)
                key = (moment, odd + sum(i % 2 for i in dups))
                ms = tuple(sorted((*support, *dups)))
                out.setdefault(key, []).append(ms)
        return out

    found = []
    for dt in range(5):
        for ds in range(5 - dt):
            for radii in product(*bounds):
                dreq = frozenset(d for d in neighbours if abs(d) < radii[d % 2])
                sreq = frozenset().union(*(neighbours.get(r, ()) for r in radii))
                if len(dreq) > k - dt or len(sreq) > k - ds or not (dreq | sreq) <= domain:
                    continue
                left = by_key(dreq, dt)
                right = by_key(sreq, ds)
                for (m, o), d_list in left.items():
                    rk = (constant - m, k - o if extent % 2 else o)
                    if rk in right:
                        for d_ms in d_list:
                            for s_ms in right[rk]:
                                found.append((dt, ds, radii, d_ms, s_ms))
    return found


def enumerate_small_component_matchings(d_ms, s_ms, k):
    """Enumerate all valid matchings of the smaller parity component for (d_ms, s_ms).

    For k even (extent = k - 1 odd), d = a - b and s = a + b - extent have opposite parity.
    For k odd (extent = k - 1 even), d and s have the same parity.
    Returns (component_tag, d_comp, s_comp, total_distinct_perms, matchings, canonical_pairs),
    where each matching is a sorted tuple of (a, b) coordinates, and canonical_pairs lists
    the unique (frozenset(A1), frozenset(B1)) index-set pairs up to transposition when d_ms
    is symmetric under negation.
    """
    extent = k - 1
    d_odd = sorted(d for d in d_ms if d % 2 != 0)
    d_ev = sorted(d for d in d_ms if d % 2 == 0)
    s_odd = sorted(s for s in s_ms if s % 2 != 0)
    s_ev = sorted(s for s in s_ms if s % 2 == 0)

    if extent % 2 == 1:
        # d and s have opposite parity
        if len(d_odd) != len(s_ev) or len(d_ev) != len(s_odd):
            raise ValueError("opposite-parity component sizes differ")
        if len(d_odd) <= len(d_ev):
            tag, d_comp, s_comp = "d_odd_s_even", d_odd, s_ev
        else:
            tag, d_comp, s_comp = "d_even_s_odd", d_ev, s_odd
    else:
        # d and s have the same parity
        if len(d_odd) != len(s_odd) or len(d_ev) != len(s_ev):
            raise ValueError("same-parity component sizes differ")
        if len(d_odd) <= len(d_ev):
            tag, d_comp, s_comp = "d_odd_s_odd", d_odd, s_odd
        else:
            tag, d_comp, s_comp = "d_even_s_even", d_ev, s_ev

    distinct_perms = sorted(set(permutations(s_comp)))
    matchings = set()
    ab_pairs = set()
    for perm in distinct_perms:
        pts = []
        As, Bs = set(), set()
        ok = True
        for d, s in zip(d_comp, perm):
            if (s + extent + d) % 2 != 0:
                ok = False
                break
            a = (s + extent + d) // 2
            b = (s + extent - d) // 2
            if not (0 <= a < k and 0 <= b < k) or a in As or b in Bs:
                ok = False
                break
            As.add(a)
            Bs.add(b)
            pts.append((a, b))
        if ok:
            matchings.add(tuple(sorted(pts)))
            ab_pairs.add((frozenset(As), frozenset(Bs)))

    d_neg_sym = sorted(-x for x in d_ms) == sorted(d_ms)
    if d_neg_sym:
        canon = sorted(
            {min((tuple(sorted(A)), tuple(sorted(B))), (tuple(sorted(B)), tuple(sorted(A)))) for A, B in ab_pairs}
        )
    else:
        canon = sorted((tuple(sorted(A)), tuple(sorted(B))) for A, B in ab_pairs)

    return {
        "component_tag": tag,
        "d_comp": d_comp,
        "s_comp": s_comp,
        "distinct_perms": len(distinct_perms),
        "valid_matchings": sorted(matchings),
        "all_ab_pairs": sorted((tuple(sorted(A)), tuple(sorted(B))) for A, B in ab_pairs),
        "d_neg_symmetric": d_neg_sym,
        "canonical_ab_pairs": canon,
    }


def _add_exact_count(lits, target, top, clauses):
    """Add exact cardinality constraint sum(lits) == target."""
    if target < 0 or target > len(lits):
        clauses.append([])
        return top
    if target == 0:
        for v in lits:
            clauses.append([-v])
        return top
    if target == len(lits):
        for v in lits:
            clauses.append([v])
        return top
    if target == 1:
        clauses.append(list(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                clauses.append([-lits[i], -lits[j]])
        return top
    # General exact multiplicity >= 2 via ITotalizer (upper bound) + negated ITotalizer (lower bound)
    with ITotalizer(lits=lits, ubound=target + 1, top_id=top) as tot_ub:
        top = max(top, tot_ub.top_id)
        clauses.extend(tot_ub.cnf.clauses)
        clauses.append([-tot_ub.rhs[target]])  # at most target
    neg_lits = [-v for v in lits]
    max_false = len(lits) - target
    with ITotalizer(lits=neg_lits, ubound=max_false + 1, top_id=top) as tot_lb:
        top = max(top, tot_lb.top_id)
        clauses.extend(tot_lb.cnf.clauses)
        clauses.append([-tot_lb.rhs[max_false]])  # at most len-target false => at least target true
    return top


def build_ee_exact_cnf(d_ms, s_ms, k, fixed_A=(), fixed_B=(), fixed_d=(), fixed_s=()):
    """Build deterministic exact-multiplicity DIMACS CNF for an EE diagonal multiset pair.

    Encodes all placements of m = k - |fixed_A| queens on rows A2 = {0..k-1} \\ fixed_A and
    columns B2 = {0..k-1} \\ fixed_B achieving the exact remaining difference multiset
    (d_ms - fixed_d) and shifted-sum multiset (s_ms - fixed_s), where d = a - b and
    s = a + b - (k - 1). Makes zero orthodox or modulo-4 assumptions.
    """
    extent = k - 1
    if not len(fixed_A) == len(fixed_B) == len(fixed_d) == len(fixed_s):
        raise ValueError("fixed component sizes differ")
    rem_d = Counter(d_ms) - Counter(fixed_d)
    rem_s = Counter(s_ms) - Counter(fixed_s)
    if rem_d.total() != k - len(fixed_A) or rem_s.total() != k - len(fixed_B):
        raise ValueError("residual diagonal multiplicities disagree with component size")

    A2 = [a for a in range(k) if a not in set(fixed_A)]
    B2 = [b for b in range(k) if b not in set(fixed_B)]

    allowed = [
        (a, b)
        for a in A2
        for b in B2
        if rem_d.get(a - b, 0) > 0 and rem_s.get(a + b - extent, 0) > 0
    ]
    var_of = {cell: idx + 1 for idx, cell in enumerate(allowed)}
    top = len(allowed)
    clauses = []

    by_row = {a: [] for a in A2}
    by_col = {b: [] for b in B2}
    by_d = {d: [] for d in rem_d}
    by_s = {s: [] for s in rem_s}
    for (a, b), v in var_of.items():
        by_row[a].append(v)
        by_col[b].append(v)
        by_d[a - b].append(v)
        by_s[a + b - extent].append(v)

    for a in A2:
        top = _add_exact_count(by_row[a], 1, top, clauses)
    for b in B2:
        top = _add_exact_count(by_col[b], 1, top, clauses)
    for d in sorted(rem_d):
        top = _add_exact_count(by_d[d], rem_d[d], top, clauses)
    for s in sorted(rem_s):
        top = _add_exact_count(by_s[s], rem_s[s], top, clauses)

    header = f"p cnf {top} {len(clauses)}\n"
    body = "".join(" ".join(map(str, cl)) + " 0\n" for cl in clauses)
    data = (header + body).encode("ascii")
    digest = hashlib.sha256(data).hexdigest()
    meta = {
        "k": k,
        "residual_queens": len(A2),
        "allowed_cells": len(allowed),
        "variables": top,
        "clauses": len(clauses),
        "cnf_sha256": digest,
        "cnf_bytes": len(data),
    }
    return data, meta, var_of


def build_q67_ee_residual_cnf(expected_cnf_sha256=None):
    """Verify the Q_67 finite reduction and build the single canonical 28-queen EE residual CNF."""
    ee_cands = enumerate_ee_multisets(N)
    if len(ee_cands) != 2:
        raise ValueError(f"expected 2 EE multiset pairs, got {len(ee_cands)}")

    # Verify exact mirror bijection (a, b) <-> (a, 33 - b) swapping d and s
    c0, c1 = sorted(ee_cands, key=lambda x: (x[0], x[1]))
    dt0, ds0, rad0, d_ms0, s_ms0 = c0
    dt1, ds1, rad1, d_ms1, s_ms1 = c1
    if (dt0, ds0, dt1, ds1) != (1, 3, 3, 1) or d_ms1 != s_ms0 or s_ms1 != d_ms0:
        raise ValueError("Q67 EE candidates are not the expected mirror pair")
    if tuple(sorted(-x for x in s_ms0)) != s_ms0:
        raise ValueError("Q67 shifted-sum multiset lacks negation symmetry")

    red = enumerate_small_component_matchings(d_ms0, s_ms0, k=K)
    if red["component_tag"] != "d_odd_s_even" or not red["d_neg_symmetric"]:
        raise ValueError("Q67 small component cannot use the transpose reduction")
    if red["distinct_perms"] != 360 or len(red["valid_matchings"]) != 6:
        raise ValueError("unexpected number of Q67 small-component matchings")
    if len(red["all_ab_pairs"]) != 2 or len(red["canonical_ab_pairs"]) != 1:
        raise ValueError("Q67 matchings do not reduce to a single transpose pair")

    A1, B1 = red["canonical_ab_pairs"][0]
    data, meta, _ = build_ee_exact_cnf(
        d_ms0, s_ms0, k=K, fixed_A=A1, fixed_B=B1, fixed_d=red["d_comp"], fixed_s=red["s_comp"]
    )
    if expected_cnf_sha256 is not None and meta["cnf_sha256"] != expected_cnf_sha256:
        raise ValueError(f"Q67 EE CNF hash mismatch: {meta['cnf_sha256']} != {expected_cnf_sha256}")
    reduction_summary = {
        "candidates": [
            {"dt": dt0, "ds": ds0, "radii": list(rad0)},
            {"dt": dt1, "ds": ds1, "radii": list(rad1)},
        ],
        "mirror_symmetric": True,
        "d_neg_symmetric": True,
        "s_neg_symmetric": True,
        "comp1_size": len(red["d_comp"]),
        "comp1_distinct_perms": red["distinct_perms"],
        "comp1_valid_matchings": len(red["valid_matchings"]),
        "comp1_ab_pairs": len(red["all_ab_pairs"]),
        "canonical_A1": list(A1),
        "canonical_B1": list(B1),
        "representative_matching": [list(p) for p in red["valid_matchings"][0]],
    }
    return data, meta, reduction_summary


def verify_q67_ee_sat_certificate(tools_dir=TOOLS, expected_cnf_sha256=None, timeout=300):
    """Build the canonical 28-queen Q_67 EE residual CNF, refute with CaDiCaL, verify with drat-trim."""
    data, meta, reduction = build_q67_ee_residual_cnf(expected_cnf_sha256)
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        cnf = td / "q67_ee_residual.cnf"
        prf = td / "q67_ee_residual.drat"
        cnf.write_bytes(data)

        t0 = time.monotonic()
        r = subprocess.run(
            [tools_dir / "cadical", "-q", "-t", str(timeout), cnf, prf],
            capture_output=True,
        )
        t_solve = time.monotonic() - t0
        if r.returncode != 20:
            raise RuntimeError(f"CaDiCaL did not return UNSAT (rc={r.returncode})")
        if not prf.is_file():
            raise RuntimeError("CaDiCaL returned UNSAT without writing a proof")

        proof_bytes = prf.stat().st_size
        proof_sha256 = hashlib.sha256(prf.read_bytes()).hexdigest()

        t1 = time.monotonic()
        ck = subprocess.run(
            [tools_dir / "drat-trim", cnf, prf, "-w", "-t", str(timeout)],
            capture_output=True,
        )
        t_check = time.monotonic() - t1
        if ck.returncode != 0 or b"s VERIFIED" not in ck.stdout.splitlines():
            raise RuntimeError(f"drat-trim failed on Q67 EE residual proof (rc={ck.returncode})")

    cert = {
        **meta,
        "result": "UNSAT",
        "drat": "VERIFIED",
        "proof_sha256": proof_sha256,
        "proof_bytes": proof_bytes,
        "t_solve": round(t_solve, 3),
        "t_check": round(t_check, 3),
    }
    return reduction, cert


def check_q67_orthodox_excluded(
    workers=4,
    *,
    verify_sat=True,
    tools_dir=TOOLS,
    expected_cnf_sha256=None,
):
    """Run both independent moment checkers + finite reduction + DRAT-verified EE refutation for Q_67."""
    if not __debug__:
        raise RuntimeError("Q67 moment checks require Python assertions")
    t0 = time.monotonic()
    a = check_order(N, workers=workers)
    b = check_order_independent(N, workers=workers)
    for prof in ("EO_0", "EO_1", "OO_0", "OO_1", "OO_2"):
        assert a[prof]["hits"] == 0, f"unexpected hit in primary {prof}: {a[prof]}"
        assert b[prof]["hits"] == 0, f"unexpected hit in independent {prof}: {b[prof]}"
    assert a["EE"]["hits"] == 2 and b["EE"]["hits"] == 2

    if verify_sat:
        reduction, cert = verify_q67_ee_sat_certificate(
            tools_dir=tools_dir, expected_cnf_sha256=expected_cnf_sha256
        )
    else:
        _, meta, reduction = build_q67_ee_residual_cnf(expected_cnf_sha256)
        cert = {**meta, "sat_replayed": False}

    return {
        "n": N,
        "k": K,
        "orthodox_excluded": True,
        "primary_non_ee_hits": 0,
        "independent_non_ee_hits": 0,
        "ee_moment_candidates": 2,
        "ee_finite_reduction": reduction,
        "ee_sat_certificate": cert,
        "seconds": round(time.monotonic() - t0, 3),
    }


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--no-sat", action="store_true", help="Only run moment checks + finite reduction + CNF hash.")
    args = ap.parse_args()
    print(json.dumps(check_q67_orthodox_excluded(workers=args.workers, verify_sat=not args.no_sat), indent=2))
