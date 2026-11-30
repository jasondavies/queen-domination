"""Global arithmetic exclusion (or candidate detection) of all orthodox 2m-queen covers on Q_(4m-1).

An orthodox cover occupies all 2m even lines or all 2m-1 odd lines on each axis.
Up to transposition there are six exhaustive profiles:
  1. EE    : all 2m even rows, all 2m even cols (dR=dC=0)
  2. EO_0  : all 2m even rows, all 2m-1 odd cols (dR=0, dC=1)
  3. EO_1  : all 2m even rows, all 2m-1 odd cols + 1 even col (dR=dC=0)
  4. OO_0  : all 2m-1 odd rows, all 2m-1 odd cols (dR=dC=1)
  5. OO_1  : all 2m-1 odd rows, all 2m-1 odd cols + 1 even col (dR=1, dC=0)
  6. OO_2  : all 2m-1 odd rows + 1 even row, all 2m-1 odd cols + 1 even col (dR=dC=0)

Run: python code/frame/odd_orthodox_moments.py 43 47 51
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
import time


def _pure_diagonal_keys(required, extent, k, deficit, allow_nonzero_sum):
    domain = frozenset(range(-extent, extent + 1))
    distinct = k - deficit
    if len(required) > distinct or not required <= domain:
        return frozenset()
    max_sum = extent if allow_nonzero_sum else 0
    keys = set()
    for extra in combinations(sorted(domain - required), distinct - len(required)):
        support = required.union(extra)
        total = sum(support)
        squares = sum(i * i for i in support)
        odd = sum(i % 2 for i in support)
        for duplicates in combinations_with_replacement(sorted(support), deficit):
            value = total + sum(duplicates)
            if abs(value) > max_sum:
                continue
            moment = squares + sum(i * i for i in duplicates) - value * value
            keys.add((moment, odd + sum(i % 2 for i in duplicates), value))
    return frozenset(keys)


def check_pure(n, parity):
    """Check EE (parity=0, dR=dC=0, dt+ds<=4) or OO_0 (parity=1, dR=dC=1, dt+ds<=2)."""
    k = (n + 1) // 2
    extent = (k - 1) - parity
    max_dsum = 4 if parity == 0 else 2
    constant = sum((2 * i - extent) ** 2 for i in range(extent + 1))
    neighbours = {}
    for x, y in product(range(1 - parity, n, 2), repeat=2):
        neighbours.setdefault((x - y) // 2, set()).add((x + y - (n - 1)) // 2)
    assert all(neighbours[d] == neighbours[-d] for d in neighbours)
    bounds = []
    for p in (0, 1):
        radii = sorted({abs(d) for d in neighbours if d % 2 == p})
        bounds.append([*radii, radii[-1] + 2])
    domain = frozenset(range(-extent, extent + 1))

    def other_sums(val):
        if parity == 0:
            return (0,)
        return range(abs(val) - extent, extent + 1 - abs(val), 2)

    @lru_cache(maxsize=None)
    def dkeys(req, deficit):
        return _pure_diagonal_keys(req, extent, k, deficit, parity == 1)

    hits = []
    for dt in range(max_dsum + 1):
        for ds in range(max_dsum - dt + 1):
            count = 0
            for radii in product(*bounds):
                dreq = frozenset(d for d in neighbours if abs(d) < radii[d % 2])
                sreq = frozenset().union(*(neighbours.get(r, ()) for r in radii))
                if len(dreq) > k - dt or len(sreq) > k - ds or not (dreq | sreq) <= domain:
                    continue
                left = {(m, o, u, v) for m, o, u in dkeys(dreq, dt) for v in other_sums(u)}
                right = {
                    (constant - m, k - o if extent % 2 else o, u, v)
                    for m, o, v in dkeys(sreq, ds)
                    for u in other_sums(v)
                }
                count += len(left & right)
            if count:
                hits.append((dt, ds, count))
    return hits


def check_eo_0(n):
    """Check EO_0: all 2m even rows, all 2m-1 odd cols (dR=0, dC=1, dt+ds<=3)."""
    u = (n - 1) // 2
    k = u + 1
    evens, odds = range(0, n, 2), range(1, n, 2)
    odds_set = set(odds)
    values = tuple(range(2 - n, n - 1, 2))
    neighbours = {v: set() for v in values}
    for x, y in product(evens, odds):
        neighbours[y - x].add(x + y - 2 * u)
    orders = [
        sorted((v for v in values if v % 4 == res), key=lambda v: -len(neighbours[v]))
        for res in (1, 3)
    ]
    for order in orders:
        if any(not neighbours[b] <= neighbours[a] for a, b in zip(order, order[1:])):
            raise ValueError("target neighbourhoods are not nested")
    fixed_squares = sum((i - u) ** 2 for i in range(n))
    domain = frozenset(values)

    @lru_cache(maxsize=None)
    def eo_keys(req, deficit, is_diff):
        distinct = k - deficit
        if len(req) > distinct or not req <= domain:
            return frozenset()
        out = set()
        for extra in combinations(sorted(domain - req), distinct - len(req)):
            sup = req.union(extra)
            tot = sum(sup)
            sq = sum(i * i for i in sup)
            c1 = sum(i % 4 == 1 for i in sup)
            for dups in combinations_with_replacement(sorted(sup), deficit):
                s = tot + sum(dups)
                q = sq + sum(i * i for i in dups)
                r1 = c1 + sum(i % 4 == 1 for i in dups)
                if is_diff:
                    if u - s in odds_set:
                        out.add((-s, 2 * (fixed_squares + s * s) - q, r1))
                else:
                    if u + s in odds_set:
                        out.add((s, q, r1))
        return frozenset(out)

    hits = []
    for dt in range(4):
        for ds in range(4 - dt):
            count = 0
            for lengths in product(*(range(len(o) + 1) for o in orders)):
                diff, sums = set(), set()
                for order, length in zip(orders, lengths):
                    diff.update(order[:length])
                    if length < len(order):
                        sums.update(neighbours[order[length]])
                if len(diff) > k - dt or len(sums) > k - ds:
                    continue
                dk = eo_keys(frozenset(diff), dt, True)
                if not dk:
                    continue
                sk = eo_keys(frozenset(sums), ds, False)
                count += len(dk & sk)
            if count:
                hits.append((dt, ds, count))
    return hits


def check_eo_1(n):
    """Check EO_1: all 2m even rows, all 2m-1 odd cols + 1 even col x0 (dR=dC=0, dt+ds<=4)."""
    u = (n - 1) // 2
    body = n // 2  # 2m - 1
    fixed_squares = sum((i - u) ** 2 for i in range(n))
    values = range(2 - n, n - 1, 2)

    def side_keys(x0, res_d):
        res_s = 4 - res_d
        diffs = {v for v in values if v % 4 == res_d}
        sums = {v for v in values if v % 4 == res_s}
        nbr = {d: set() for d in diffs}
        req_d, req_s = set(), set()
        for col in range(0, n, 2):
            if col == x0:
                continue
            for row in range(1, n, 2):
                d, s = row - col, col + row - 2 * u
                if d % 4 != res_d:
                    continue
                if d not in diffs and s not in sums:
                    return set()
                if d not in diffs:
                    req_s.add(s)
                elif s not in sums:
                    req_d.add(d)
                else:
                    nbr[d].add(s)
        order = sorted(diffs - req_d, key=lambda d: (-len(nbr[d]), d))
        keys = set()

        def extend(dset, forced):
            for dreps in range(5):
                for sreps in range(5 - dreps):
                    extra = body - len(dset) - len(forced) - dreps - sreps
                    if extra < 0:
                        continue
                    for more in combinations(sorted(sums - forced), extra):
                        sset = forced | set(more)
                        sd, ss = sum(dset), sum(sset)
                        sq = sum(v * v for v in dset) + sum(v * v for v in sset)
                        for du in combinations_with_replacement(sorted(dset), dreps):
                            for su in combinations_with_replacement(sorted(sset), sreps):
                                keys.add((
                                    len(dset) + dreps,
                                    sd + sum(du),
                                    ss + sum(su),
                                    sq + sum(i * i for i in du + su),
                                    dreps,
                                    sreps,
                                ))

        def visit(i, dset, forced):
            if len(dset) + len(forced) > body:
                return
            if i == len(order):
                extend(dset, forced)
                return
            d = order[i]
            visit(i + 1, dset | {d}, forced)
            visit(i + 1, dset, forced | nbr[d])

        visit(0, req_d, req_s)
        return keys

    hits = []
    # x0 by left-right symmetry in [0, u] even
    for x0 in range(0, u + 1, 2):
        k1 = side_keys(x0, 1)
        k3 = side_keys(x0, 3)
        if not k1 or not k3:
            continue
        # Group k1 by (n, d, s, q) -> min (dr, sr) or full set
        k1_by_key = {}
        for cnt, d, s, q, dr, sr in k1:
            k1_by_key.setdefault((cnt, d, s, q), []).append((dr, sr))
        for y0 in range(0, n, 2):
            tsum = u - y0
            tsq = 2 * (fixed_squares - (y0 - u) ** 2)
            found = 0
            for cnt, d, s, q, dr, sr in k3:
                match = k1_by_key.get((body - cnt, tsum - d, tsum - s, tsq - q))
                if match and any(dr + dr1 + sr + sr1 <= 4 for dr1, sr1 in match):
                    found += 1
            if found:
                hits.append((x0, y0, found))
    return hits


def check_oo_1(n):
    """Check OO_1: all 2m-1 odd rows, all 2m-1 odd cols + 1 even col x0 (dR=1, dC=0, dt+ds<=3)."""
    u = (n - 1) // 2
    body = n // 2  # 2m - 1
    extent = body - 1  # 2m - 2 (even)
    target_sq = sum((2 * i - extent) ** 2 for i in range(body))

    def side_keys(x0, parity):
        diffs = set(range(-extent + parity, extent + 1, 2))
        sums = set(range(-extent + (1 - parity), extent + 1, 2))
        nbr = {d: set() for d in diffs}
        req_d, req_s = set(), set()
        for col in range(0, n, 2):
            if col == x0:
                continue
            for row in range(0, n, 2):
                d, s = (col - row) // 2, (col + row - 2 * u) // 2
                if d % 2 != parity:
                    continue
                if d not in diffs and s not in sums:
                    return set()
                if d not in diffs:
                    req_s.add(s)
                elif s not in sums:
                    req_d.add(d)
                else:
                    nbr[d].add(s)
        order = sorted(diffs - req_d, key=lambda d: (-len(nbr[d]), d))
        keys = set()

        def extend(dset, forced):
            for dreps in range(4):
                for sreps in range(4 - dreps):
                    extra = body - len(dset) - len(forced) - dreps - sreps
                    if extra < 0:
                        continue
                    for more in combinations(sorted(sums - forced), extra):
                        sset = forced | set(more)
                        sd, ss = sum(dset), sum(sset)
                        sq = sum(v * v for v in dset) + sum(v * v for v in sset)
                        for du in combinations_with_replacement(sorted(dset), dreps):
                            for su in combinations_with_replacement(sorted(sset), sreps):
                                keys.add((
                                    len(dset) + dreps,
                                    sd + sum(du),
                                    ss + sum(su),
                                    sq + sum(i * i for i in du + su),
                                    dreps,
                                    sreps,
                                ))

        def visit(i, dset, forced):
            if len(dset) + len(forced) > body:
                return
            if i == len(order):
                extend(dset, forced)
                return
            d = order[i]
            visit(i + 1, dset | {d}, forced)
            visit(i + 1, dset, forced | nbr[d])

        visit(0, req_d, req_s)
        return keys

    hits = []
    for x0 in range(0, u + 1, 2):
        k0 = side_keys(x0, 0)
        k1 = side_keys(x0, 1)
        k0_by_key = {}
        for cnt, d, s, q, dr, sr in k0:
            k0_by_key.setdefault((cnt, d, s, q), []).append((dr, sr))
        found = 0
        for cnt, d, s, q, dr, sr in k1:
            match = k0_by_key.get((body - cnt, -d, -s, target_sq - q))
            if match and any(dr + dr0 + sr + sr0 <= 3 for dr0, sr0 in match):
                found += 1
        if found:
            hits.append((x0, found))
    return hits


def _oo2_pair(args):
    n, x0, y0 = args
    u = (n - 1) // 2
    body = n // 2
    extent = body - 1
    target_sq = sum((2 * i - extent) ** 2 for i in range(body))
    d0, s0 = (x0 - y0) // 2, (x0 + y0 - 2 * u) // 2

    def side_keys(parity):
        diffs = set(range(-extent + parity, extent + 1, 2))
        sums = set(range(-extent + (1 - parity), extent + 1, 2))
        nbr = {d: set() for d in diffs}
        req_d, req_s = set(), set()
        for col in range(0, n, 2):
            if col == x0:
                continue
            for row in range(0, n, 2):
                if row == y0:
                    continue
                d, s = (col - row) // 2, (col + row - 2 * u) // 2
                if d % 2 != parity or d == d0 or s == s0:
                    continue
                if d not in diffs and s not in sums:
                    return set()
                if d not in diffs:
                    req_s.add(s)
                elif s not in sums:
                    req_d.add(d)
                else:
                    nbr[d].add(s)
        order = sorted(diffs - req_d, key=lambda d: (-len(nbr[d]), d))
        keys = set()

        def extend(dset, forced):
            dcol = int(d0 in dset)
            for dreps in range(5 - dcol):
                for sreps in range(5 - dcol - dreps):
                    extra = body - len(dset) - len(forced) - dreps - sreps
                    if extra < 0:
                        continue
                    for more in combinations(sorted(sums - forced), extra):
                        sset = forced | set(more)
                        dcost = dreps + dcol
                        scost = sreps + int(s0 in sset)
                        if dcost + scost > 4:
                            continue
                        sd, ss = sum(dset), sum(sset)
                        sq = sum(v * v for v in dset) + sum(v * v for v in sset)
                        for du in combinations_with_replacement(sorted(dset), dreps):
                            for su in combinations_with_replacement(sorted(sset), sreps):
                                keys.add((
                                    len(dset) + dreps,
                                    sd + sum(du),
                                    ss + sum(su),
                                    sq + sum(i * i for i in du + su),
                                    dcost,
                                    scost,
                                ))

        def visit(i, dset, forced):
            if len(dset) + len(forced) > body:
                return
            if i == len(order):
                extend(dset, forced)
                return
            d = order[i]
            visit(i + 1, dset | {d}, forced)
            visit(i + 1, dset, forced | nbr[d])

        visit(0, req_d, req_s)
        return keys

    k0 = side_keys(0)
    k1 = side_keys(1)
    k0_by_key = {}
    for cnt, d, s, q, dc, sc in k0:
        k0_by_key.setdefault((cnt, d, s, q), []).append((dc, sc))
    found = 0
    for cnt, d, s, q, dc, sc in k1:
        match = k0_by_key.get((body - cnt, -d, -s, target_sq - q))
        if match and any(dc + dc0 + sc + sc0 <= 4 for dc0, sc0 in match):
            found += 1
    return (x0, y0, found) if found else None


def check_oo_2(n, workers=8):
    """Check OO_2: all 2m-1 odd rows + 1 even row, all 2m-1 odd cols + 1 even col (dR=dC=0, dt+ds<=4)."""
    u = (n - 1) // 2
    # By x->n-1-x, y->n-1-y, and transpose (x,y)->(y,x): 0 <= x0 <= y0 <= u even
    pairs = [(n, x0, y0) for x0 in range(0, u + 1, 2) for y0 in range(x0, u + 1, 2)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(_oo2_pair, pairs))
    return [r for r in results if r is not None]


def check_order(n, workers=8):
    if n < 7 or n % 4 != 3:
        raise ValueError("expected n = 4m - 1 >= 7")
    t0 = time.monotonic()
    out = {"n": n, "k": (n + 1) // 2}
    for name, fn in (
        ("EE", lambda: check_pure(n, 0)),
        ("EO_0", lambda: check_eo_0(n)),
        ("EO_1", lambda: check_eo_1(n)),
        ("OO_0", lambda: check_pure(n, 1)),
        ("OO_1", lambda: check_oo_1(n)),
        ("OO_2", lambda: check_oo_2(n, workers=workers)),
    ):
        ts = time.monotonic()
        hits = fn()
        out[name] = {"hits": len(hits), "sample": hits[:5], "seconds": round(time.monotonic() - ts, 3)}
    out["total_seconds"] = round(time.monotonic() - t0, 3)
    out["orthodox_excluded"] = all(out[k]["hits"] == 0 for k in ("EE", "EO_0", "EO_1", "OO_0", "OO_1", "OO_2"))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("orders", type=int, nargs="+")
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()
    for n in args.orders:
        print(json.dumps(check_order(n, workers=args.workers)), flush=True)


if __name__ == "__main__":
    main()
