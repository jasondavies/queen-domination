"""Canonical 8-tuple case census and tightened margin/corner bounds for even boards n = 2k, k = n/2.

For an even board n = 2k with k = n/2 queens:
  - Theorem F: WF = 4 - 2*(dR + dC + dT + dS)  =>  sum(d) <= 2.
  - Theorem V (w >= h): WV = -dT - dS - 2*dR + [w == h]*(u0 + v0)
  - Theorem H (h >= w): WH = -dT - dS - 2*dC + [w == h]*(u0 + v0)
Hence distinct missing diagonals satisfy D_miss <= min(WF // 2, WV_max, WH_max), and distributing
D_miss across the four corner regions (BL/TR miss S, BR/TL miss T) gives the exact corner-capacity
upper bound M = ml + mr + mb + mt <= k + best_L.
"""
import argparse
from collections import Counter
from itertools import product
import json

from geom import admissible, canonical


def excluded_even(n, case):
    """Sound exterior-queen / corner-capacity bound for even board n = 2k, k = n/2."""
    assert n % 2 == 0
    k = n // 2
    ml, mr, mb, mt, dr, dc, dt, ds = case
    w = n - 1 - ml - mr
    h = n - 1 - mb - mt
    M = ml + mr + mb + mt

    dmiss_max = 2 - (dr + dc + dt + ds)
    if w >= h:
        dmiss_max = min(dmiss_max, -dt - ds - 2 * dr + (2 if w == h else 0))
    if h >= w:
        dmiss_max = min(dmiss_max, -dt - ds - 2 * dc + (2 if w == h else 0))
    if dmiss_max < 0:
        return True
    if M <= k:
        return False

    def corner_cap(a, b, d, rep_budget):
        if a == 0 or b == 0 or d == 0:
            return 0
        d = min(d, a + b - 1)
        max_by_diag = d + min(rep_budget, d * (min(a, b) - 1))
        max_by_lines = min(a + dc, b + dr, a * b)
        return min(max_by_diag, max_by_lines)

    best_L = 0
    for d_bl in range(min(dmiss_max, ml + mb) + 1):
        for d_tr in range(min(dmiss_max - d_bl, mr + mt) + 1):
            for d_br in range(min(dmiss_max - d_bl - d_tr, mr + mb) + 1):
                for d_tl in range(min(dmiss_max - d_bl - d_tr - d_br, ml + mt) + 1):
                    best_s = max(
                        corner_cap(ml, mb, d_bl, r) + corner_cap(mr, mt, d_tr, ds - r)
                        for r in range(ds + 1)
                    )
                    best_t = max(
                        corner_cap(mr, mb, d_br, r) + corner_cap(ml, mt, d_tl, dt - r)
                        for r in range(dt + 1)
                    )
                    if best_s + best_t > best_L:
                        best_L = best_s + best_t
    return M > k + best_L


def all_admissible_even(n):
    """Yield every admissible 8-tuple on canonical frame rectangles for even n = 2k, k = n/2."""
    assert n % 2 == 0
    k = n // 2
    deficits = [d for d in product(range(3), repeat=4) if sum(d) <= 2]
    for ml in range(k + 1):
        for mr in range(ml, k + 1 - ml):
            if n - 1 - ml - mr < 1:
                continue
            for mb in range(k + 1):
                for mt in range(mb, k + 1 - mb):
                    if n - 1 - mb - mt < 1:
                        continue
                    if (ml, mr) > (mb, mt):
                        continue
                    m_tuple = (ml, mr, mb, mt)
                    for d in deficits:
                        case = m_tuple + d
                        if admissible(n, k, case):
                            yield case


def canonical_surviving_even(n):
    """Sorted list of canonical 8-tuple surviving cases for even board n = 2k, k = n/2."""
    out = [c for c in all_admissible_even(n) if not excluded_even(n, c) and c == canonical(c)]
    out.sort()
    return out


def group_label_even(n, case):
    w = n - 1 - case[0] - case[1]
    h = n - 1 - case[2] - case[3]
    gap = abs(w - h)
    dsum = sum(case[4:])
    prefix = "sq" if gap == 0 else ("near1" if gap == 1 else "wide")
    return f"{prefix}_d{dsum}"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("orders", type=int, nargs="+")
    args = ap.parse_args()
    for n in args.orders:
        cs = canonical_surviving_even(n)
        by_grp = Counter(group_label_even(n, c) for c in cs)
        print(json.dumps({
            "n": n,
            "k": n // 2,
            "canonical_surviving": len(cs),
            "by_group": dict(sorted(by_grp.items())),
        }), flush=True)


if __name__ == "__main__":
    main()
