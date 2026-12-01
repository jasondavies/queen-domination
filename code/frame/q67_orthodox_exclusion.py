"""Global arithmetic exclusion of all orthodox 34-queen covers on Q_67.

For n = 67 (k = 34), both independent diagonal-moment enumerators
(odd_orthodox_moments.py and check_q51_orthodox_independent.py) prove:
  - EO_0, EO_1, OO_0, OO_1, OO_2 all have 0 moment-compatible keys.
  - EE (all 34 even rows, all 34 even columns, dR = dC = 0) has exactly two
    moment-compatible keys, which are mirrors under (a, b) <-> (a, 33 - b):
      (dt = 1, ds = 3, radii = (28, 7)) and (dt = 3, ds = 1, radii = (6, 27)),
    each realized by a unique multiset pair (D_ms, S_ms).

This module verifies that unique multiset pair and proves by an exact parity-split
sum obstruction that it admits zero realizations:
  - In (dt = 1, ds = 3), D_ms has 6 odd entries {-5,-3,-1,1,3,5} and S_ms has
    6 even entries {-4,-2,0,0,2,4}. Since a - b and a + b - 33 have opposite
    parity, those 6 queens form a closed 6-queen sub-problem whose only valid
    row/column index sets (A1, B1) are ({14,15,16,17,18,19}, {13,14,16,17,19,20})
    and its transpose.
  - The remaining 28 queens have a - b even (so a == b mod 2) and a + b - 33 odd.
    Specifically, the 14 queens with a, b both even satisfy a + b - 33 == 3 (mod 4),
    and their remaining indices A2_even, B2_even satisfy
      sum(A2_even) + sum(B2_even) - 14 * 33 = 224 + 222 - 462 = -16,
    whereas the 14 entries of S_ms congruent to 3 (mod 4) sum to -30 != -16.
  - By the exact bijection (a, b) <-> (a, 33 - b) exchanging d = a - b and
    s = a + b - 33, the mirror case (dt = 3, ds = 1) is equally impossible.

Hence Q_67 admits ZERO orthodox 34-queen covers.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
import json
import time

from check_q51_orthodox_independent import check_order_independent
from odd_orthodox_moments import check_order

N = 67
K = 34
EXTENT = 33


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


def parity_split_obstructed(d_ms, s_ms, k=K):
    """Prove via exact parity-split sum check that (d_ms, s_ms) has zero realizations.

    Works on the smaller opposite-parity component (d odd, s even); if (d even, s odd)
    is smaller, applies the exact bijection (a, b) <-> (a, k - 1 - b) swapping d and s.
    """
    extent = k - 1
    d_odd = [d for d in d_ms if d % 2 != 0]
    s_ev = [s for s in s_ms if s % 2 == 0]
    d_ev = [d for d in d_ms if d % 2 == 0]
    s_odd = [s for s in s_ms if s % 2 != 0]
    assert len(d_odd) == len(s_ev) and len(d_ev) == len(s_odd)
    if len(d_odd) > len(d_ev):
        # Bijection (a, b) <-> (a, extent - b) swaps (d = a - b) and (s = a + b - extent).
        return parity_split_obstructed(s_ms, d_ms, k=k)

    # All queens with d in d_odd must have s in s_ev (since a-b and a+b-extent have opposite parity).
    s2_3mod4 = [s for s in s_odd if s % 4 == 3]
    req_sum_even_even = sum(s2_3mod4)

    valid_comp1 = set()
    for perm in set(permutations(s_ev)):
        As, Bs = set(), set()
        ok = True
        for d, s in zip(d_odd, perm):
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
        if not ok:
            continue
        valid_comp1.add((frozenset(As), frozenset(Bs)))
        # Remaining even-parity rows & cols must form the queens with a, b both even,
        # which satisfy a - b even and a + b - extent == 3 (mod 4) (since extent = 33 == 1 mod 4).
        A2e = [x for x in range(0, k, 2) if x not in As]
        B2e = [x for x in range(0, k, 2) if x not in Bs]
        if len(A2e) != len(B2e) or len(A2e) != len(s2_3mod4):
            continue
        actual_sum = sum(A2e) + sum(B2e) - len(A2e) * extent
        if actual_sum == req_sum_even_even:
            return False, {"surviving_A1": sorted(As), "surviving_B1": sorted(Bs)}
    return True, {
        "comp1_size": len(d_odd),
        "valid_comp1_pairs": len(valid_comp1),
        "required_3mod4_sum": req_sum_even_even,
        "even_even_count": len(s2_3mod4),
    }


def check_q67_orthodox_excluded(workers=4):
    """Run both independent moment checkers + exact EE parity-split obstruction for Q_67."""
    t0 = time.monotonic()
    a = check_order(N, workers=workers)
    b = check_order_independent(N, workers=workers)
    for prof in ("EO_0", "EO_1", "OO_0", "OO_1", "OO_2"):
        assert a[prof]["hits"] == 0, f"unexpected hit in primary {prof}: {a[prof]}"
        assert b[prof]["hits"] == 0, f"unexpected hit in independent {prof}: {b[prof]}"
    assert a["EE"]["hits"] == 2 and b["EE"]["hits"] == 2

    ee_cands = enumerate_ee_multisets(N)
    assert len(ee_cands) == 2, f"expected 2 EE multiset pairs, got {len(ee_cands)}"
    ee_details = []
    for dt, ds, radii, d_ms, s_ms in ee_cands:
        obstructed, info = parity_split_obstructed(d_ms, s_ms, k=K)
        assert obstructed, f"EE candidate not obstructed: dt={dt} ds={ds} info={info}"
        ee_details.append({"dt": dt, "ds": ds, "radii": list(radii), **info})

    return {
        "n": N,
        "k": K,
        "orthodox_excluded": True,
        "primary_non_ee_hits": 0,
        "independent_non_ee_hits": 0,
        "ee_moment_candidates": len(ee_cands),
        "ee_parity_split_obstructed": ee_details,
        "seconds": round(time.monotonic() - t0, 3),
    }


if __name__ == "__main__":
    print(json.dumps(check_q67_orthodox_excluded(), indent=2))
