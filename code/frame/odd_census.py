"""Canonical 8-tuple case census and tightened margin/corner bounds for odd boards n = 2k - 1.

Improvements over odd_margin_bounds.py:
  1. Deduplicates the full 8-tuple (ml, mr, mb, mt, dR, dC, dT, dS) under all 8 board symmetries
     upfront (matching geom.all_cases) rather than only canonicalizing the 4 frame margins.
  2. Strengthens Proposition 2.1 by bounding distinct missing diagonals D_miss <= min(W_F//2, W_V, W_H)
     and distributing them across the four corner regions (BL/TR miss S, BR/TL miss T; a corner with
     margin 0 holds 0 queens, and a corner with min(a, b) == 1 cannot host diagonal repeats).
  3. When orthodox covers have been excluded globally (odd_orthodox_moments.py), applies
     forces_equal_colors uniformly to all frames, including the five orthodox-capable frames.
"""
import argparse
from collections import Counter
from itertools import product
import json

from geom import admissible, canonical


ORTHO_AXIS = {(0, 0), (0, 2), (2, 0), (1, 1)}


def excluded_tight(n, case):
    """Necessary exterior-queen bound using distinct missing diagonals and corner capacities."""
    k = (n + 1) // 2
    ml, mr, mb, mt, dr, dc, dt, ds = case
    w = n - 1 - ml - mr
    h = n - 1 - mb - mt
    M = ml + mr + mb + mt

    # Maximum distinct diagonals missing the frame from (F), (V), (H):
    dmiss_max = 4 - dr - dc - dt - ds
    if w >= h:
        dmiss_max = min(dmiss_max, 2 - dt - ds - 2 * dr + (2 if w == h else 0))
    if h >= w:
        dmiss_max = min(dmiss_max, 2 - dt - ds - 2 * dc + (2 if w == h else 0))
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
                    # BL and TR have disjoint sum diagonals; BR and TL have disjoint diff diagonals.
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


def forces_equal_colors_opt(n, case, orthodox_excluded=False):
    """Sufficient conditions for a surviving case on Q_(4m-1) to require m queens of each colour."""
    if n % 4 != 3:
        return False
    left, right, bottom, top, dr, dc, _, _ = case
    w = n - 1 - left - right
    h = n - 1 - bottom - top
    if w != h and max(w, h) % 2:
        return True
    if w == h and w % 2 and dr + dc > 0:
        return True
    if not orthodox_excluded and (left, right) in ORTHO_AXIS and (bottom, top) in ORTHO_AXIS:
        return False
    return dr + dc > 2 or (dr + dc == 2 and dr != dc)


def canonical_surviving_cases(n):
    """Sorted list of canonical 8-tuple admissible cases surviving excluded_tight."""
    k = (n + 1) // 2
    deficits = [d for d in product(range(5), repeat=4) if sum(d) <= 4]
    out = []
    # ml <= mr, mb <= mt, etc. handled cleanly via canonical(case) == case
    # Fast margin bound: M <= k + 4 always
    max_M = k + 4
    for ml in range(k + 1):
        for mr in range(k + 1 - ml):
            if n - 1 - ml - mr < 1:
                continue
            rem_M = max_M - ml - mr
            if rem_M < 0:
                continue
            for mb in range(min(k, rem_M) + 1):
                for mt in range(min(k - mb, rem_M - mb) + 1):
                    if n - 1 - mb - mt < 1:
                        continue
                    # Quick canonical frame pre-check: some image of margins must not be strictly smaller
                    m_tuple = (ml, mr, mb, mt)
                    min_m = min(
                        (ml, mr, mb, mt), (mr, ml, mb, mt), (ml, mr, mt, mb), (mr, ml, mt, mb),
                        (mb, mt, ml, mr), (mt, mb, ml, mr), (mb, mt, mr, ml), (mt, mb, mr, ml),
                    )
                    if m_tuple != min_m:
                        continue
                    for d in deficits:
                        case = m_tuple + d
                        if admissible(n, k, case) and case == canonical(case) and not excluded_tight(n, case):
                            out.append(case)
    out.sort()
    return out


def group_label(n, case):
    w = n - 1 - case[0] - case[1]
    h = n - 1 - case[2] - case[3]
    gap = abs(w - h)
    dsum = sum(case[4:])
    prefix = "sq" if gap == 0 else ("near1" if gap == 1 else "wide")
    return f"{prefix}_0" if dsum == 0 else f"{prefix}_d{dsum}"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("orders", type=int, nargs="+")
    args = ap.parse_args()
    for n in args.orders:
        cs = canonical_surviving_cases(n)
        by_grp = Counter(group_label(n, c) for c in cs)
        print(json.dumps({
            "n": n,
            "k": (n + 1) // 2,
            "canonical_surviving": len(cs),
            "by_group": dict(sorted(by_grp.items())),
        }), flush=True)


if __name__ == "__main__":
    main()
