"""Independent second arithmetic checker for orthodox 2m-queen exclusion on Q_(4m-1).

Unlike odd_orthodox_moments.py (which branches on omitted difference diagonals and
uses nested-radius prefixes for EE, OO_0, and EO_0), this checker works directly from
the target bipartite graph starting from omitted *sum* diagonals:

For any target bipartite graph (D_avail, S_avail) and any true cover:
  Let F be the union of difference-neighbourhoods of omitted sums (plus differences
  forced by targets whose sum is unavailable). Every element of F is present in the
  cover's difference multiset, and every sum with a neighbour outside F must be present
  in its sum multiset. Enumerating all such unions F and extending both forced sets with
  arbitrary multiset completions therefore covers every valid placement without relying
  on prefix ordering or nesting assumptions.

Run: python code/frame/check_q51_orthodox_independent.py 43 47 51
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement, product
import json
import time


def _bipartite_sum_union_signatures(
    diffs, sums, targets, count, max_dsum, *,
    ed=None, es=None, extra_key=None, sum_bound=None,
):
    """Enumerate all valid multiset signatures via unions of difference-neighbourhoods of omitted sums.

    targets: iterable of (d, s) pairs that must be covered (d in D or s in S).
    Returns set of tuples (n_d, sum_d, sum_s, sum_sq, d_rep, s_rep, extra_val).
    """
    diffs = set(diffs)
    sums = set(sums)
    neighbours = {s: frozenset() for s in sums}
    forced_d = set()
    forced_s = set()
    for d, s in targets:
        if d == ed or s == es:
            continue
        if d not in diffs and s not in sums:
            return set()
        if s not in sums:
            forced_d.add(d)
        elif d not in diffs:
            forced_s.add(s)
        else:
            neighbours[s] = neighbours[s] | {d}

    # Enumerate all closures F = forced_d U (union over omitted sums of neighbours[s])
    unions = {frozenset(forced_d)}
    for s in sorted(sums - forced_s):
        nb = neighbours[s]
        if nb:
            unions |= {f | nb for f in unions}

    allowed_d = sorted(diffs)
    allowed_s = sorted(sums)
    allowed = [(0, v) for v in allowed_d] + [(1, v) for v in allowed_s]

    out = set()
    for ds in unions:
        ss = forced_s | {s for s, ns in neighbours.items() if not ns <= ds}
        rem = count - len(ds) - len(ss)
        if rem < 0:
            continue
        base_d_list = tuple(ds)
        base_s_list = tuple(ss)
        for extra in combinations_with_replacement(allowed, rem):
            dvals = base_d_list + tuple(v for fam, v in extra if fam == 0)
            svals = base_s_list + tuple(v for fam, v in extra if fam == 1)
            cd = len(dvals) - len(set(dvals)) + int(ed in dvals)
            cs = len(svals) - len(set(svals)) + int(es in svals)
            if cd + cs > max_dsum:
                continue
            sd = sum(dvals)
            ssum = sum(svals)
            if sum_bound is not None and (abs(sd) > sum_bound or abs(ssum) > sum_bound):
                continue
            sq = sum(v * v for v in dvals) + sum(v * v for v in svals)
            ex = extra_key(dvals, svals) if extra_key else 0
            out.add((len(dvals), sd, ssum, sq, cd, cs, ex))
    return out


def check_pure_indep(n, parity):
    """Independent sum-union check of EE (parity=0, dt+ds<=4) and OO_0 (parity=1, dt+ds<=2)."""
    k = (n + 1) // 2
    extent = (k - 1) - parity
    max_dsum = 4 if parity == 0 else 2
    base_sq = sum((2 * i - extent) ** 2 for i in range(extent + 1))

    # For EE (parity=0, extent odd): queens have D != S (mod 2), targets have d == s (mod 2).
    # For OO_0 (parity=1, extent even): queens have D == S (mod 2), targets have d == s (mod 2) -> wait:
    # Check target parity!
    # EE: target (2u+1, 2v+1), d=u-v, s=u+v-(k-2) => s-d = 2v-(k-2) EVEN (k even) => d == s (mod 2)!
    #     Queen (2i, 2j), D=i-j, S=i+j-(k-1) => S-D = 2j-(k-1) ODD => D != S (mod 2)!
    #     So each queen contributes 1 entry to Graph(p=0: d,s even) and 1 entry to Graph(p=1: d,s odd)!
    # OO_0: target (2u, 2v), d=u-v, s=u+v-(k-1) => s-d = 2v-(k-1) ODD => d != s (mod 2)!
    #     Queen (2i+1, 2j+1), D=i-j, S=i+j-(k-2) => S-D = 2j-(k-2) EVEN => D == S (mod 2)!
    #     So each queen contributes 1 entry to Graph(p=0: d even, s odd) and 1 entry to Graph(p=1: d odd, s even)!
    domain = range(-extent, extent + 1)
    graphs = []
    for p in (0, 1):
        d_par = p
        s_par = p if parity == 0 else (1 - p)
        diffs = {d for d in domain if d % 2 == d_par}
        sums = {s for s in domain if s % 2 == s_par}
        targets = []
        for x, y in product(range(1 - parity, n, 2), repeat=2):
            d, s = (x - y) // 2, (x + y - (n - 1)) // 2
            if d % 2 == d_par:
                assert s % 2 == s_par
                targets.append((d, s))
        sigs = _bipartite_sum_union_signatures(
            diffs, sums, targets, k, max_dsum,
            sum_bound=0 if parity == 0 else extent,
        )
        graphs.append(sigs)

    g0, g1 = graphs
    g1_by_key = {}
    for nd, sd, ss, sq, cd, cs, _ in g1:
        g1_by_key.setdefault((nd, sd, ss, sq), []).append((cd, cs))

    if parity == 0:
        totals = [(0, 0, base_sq)]
    else:
        totals = [
            (i - j, i + j - extent, base_sq + (i - j) ** 2 + (i + j - extent) ** 2)
            for i, j in product(range(extent + 1), repeat=2)
        ]

    hits = 0
    for nd, sd, ss, sq, cd, cs, _ in g0:
        for td, ts, tq in totals:
            match = g1_by_key.get((k - nd, td - sd, ts - ss, tq - sq))
            if match and any(cd + cd1 + cs + cs1 <= max_dsum for cd1, cs1 in match):
                hits += 1
    return hits


def check_eo_0_indep(n):
    """Independent sum-union check of EO_0 (all 2m even rows, all 2m-1 odd cols, dt+ds<=3)."""
    u = (n - 1) // 2
    k = u + 1
    values = range(2 - n, n - 1, 2)
    fixed_sq = sum((i - u) ** 2 for i in range(n))
    # Queens: D = y-x, S = x+y-2u have D == S (mod 4).
    # Targets (x even, y odd): d != s (mod 4).
    # Graph r in {1, 3}: d == r (mod 4), s == (4-r) (mod 4). Each queen puts 1 entry in each graph!
    graphs = []
    for res_d in (1, 3):
        res_s = 4 - res_d
        diffs = {v for v in values if v % 4 == res_d}
        sums = {v for v in values if v % 4 == res_s}
        targets = []
        for x in range(0, n, 2):
            for y in range(1, n, 2):
                d, s = y - x, x + y - 2 * u
                if d % 4 == res_d:
                    assert s % 4 == res_s
                    targets.append((d, s))
        graphs.append(_bipartite_sum_union_signatures(diffs, sums, targets, k, 3))

    g1, g3 = graphs
    g3_by_key = {}
    for nd, sd, ss, sq, cd, cs, _ in g3:
        g3_by_key.setdefault((nd, sd, ss, sq), []).append((cd, cs))

    hits = 0
    for xstar in range(1, n, 2):
        td = u - xstar
        ts = xstar - u
        tq = 2 * (fixed_sq + (xstar - u) ** 2)
        for nd, sd, ss, sq, cd, cs, _ in g1:
            match = g3_by_key.get((k - nd, td - sd, ts - ss, tq - sq))
            if match and any(cd + cd1 + cs + cs1 <= 3 for cd1, cs1 in match):
                hits += 1
    return hits


def check_eo_1_indep(n):
    """Independent sum-union check of EO_1 (all 2m even rows, 2m-1 odd cols + 1 even col)."""
    u = (n - 1) // 2
    body = n // 2
    values = range(2 - n, n - 1, 2)
    fixed_sq = sum((i - u) ** 2 for i in range(n))
    hits = 0
    for x0 in range(0, u + 1, 2):
        graphs = []
        for res_d in (1, 3):
            res_s = 4 - res_d
            diffs = {v for v in values if v % 4 == res_d}
            sums = {v for v in values if v % 4 == res_s}
            targets = [
                (y - x, x + y - 2 * u)
                for x in range(0, n, 2) if x != x0
                for y in range(1, n, 2)
                if (y - x) % 4 == res_d
            ]
            graphs.append(_bipartite_sum_union_signatures(diffs, sums, targets, body, 4))
        g1, g3 = graphs
        g3_by_key = {}
        for nd, sd, ss, sq, cd, cs, _ in g3:
            g3_by_key.setdefault((nd, sd, ss, sq), []).append((cd, cs))
        for y0 in range(0, n, 2):
            tsum = u - y0
            tq = 2 * (fixed_sq - (y0 - u) ** 2)
            for nd, sd, ss, sq, cd, cs, _ in g1:
                match = g3_by_key.get((body - nd, tsum - sd, tsum - ss, tq - sq))
                if match and any(cd + cd1 + cs + cs1 <= 4 for cd1, cs1 in match):
                    hits += 1
    return hits


def check_oo_1_indep(n):
    """Independent sum-union check of OO_1 (2m-1 odd rows, 2m-1 odd cols + 1 even col)."""
    u = (n - 1) // 2
    body = n // 2
    extent = body - 1
    tq = sum((2 * i - extent) ** 2 for i in range(body))
    domain = range(-extent, extent + 1)
    hits = 0
    for x0 in range(0, u + 1, 2):
        graphs = []
        for p in (0, 1):
            diffs = {d for d in domain if d % 2 == p}
            sums = {s for s in domain if s % 2 == (1 - p)}
            targets = [
                ((x - y) // 2, (x + y - 2 * u) // 2)
                for x in range(0, n, 2) if x != x0
                for y in range(0, n, 2)
                if ((x - y) // 2) % 2 == p
            ]
            graphs.append(_bipartite_sum_union_signatures(diffs, sums, targets, body, 3))
        g0, g1 = graphs
        g1_by_key = {}
        for nd, sd, ss, sq, cd, cs, _ in g1:
            g1_by_key.setdefault((nd, sd, ss, sq), []).append((cd, cs))
        for nd, sd, ss, sq, cd, cs, _ in g0:
            match = g1_by_key.get((body - nd, -sd, -ss, tq - sq))
            if match and any(cd + cd1 + cs + cs1 <= 3 for cd1, cs1 in match):
                hits += 1
    return hits


def _oo2_pair_indep(args):
    n, x0, y0 = args
    u = (n - 1) // 2
    body = n // 2
    extent = body - 1
    tq = sum((2 * i - extent) ** 2 for i in range(body))
    domain = range(-extent, extent + 1)
    ed, es = (x0 - y0) // 2, (x0 + y0 - 2 * u) // 2
    graphs = []
    for p in (0, 1):
        diffs = {d for d in domain if d % 2 == p}
        sums = {s for s in domain if s % 2 == (1 - p)}
        targets = [
            ((x - y) // 2, (x + y - 2 * u) // 2)
            for x in range(0, n, 2) if x != x0
            for y in range(0, n, 2) if y != y0
            if ((x - y) // 2) % 2 == p
        ]
        graphs.append(_bipartite_sum_union_signatures(diffs, sums, targets, body, 4, ed=ed, es=es))
    g0, g1 = graphs
    g1_by_key = {}
    for nd, sd, ss, sq, cd, cs, _ in g1:
        g1_by_key.setdefault((nd, sd, ss, sq), []).append((cd, cs))
    hits = 0
    for nd, sd, ss, sq, cd, cs, _ in g0:
        match = g1_by_key.get((body - nd, -sd, -ss, tq - sq))
        if match and any(cd + cd1 + cs + cs1 <= 4 for cd1, cs1 in match):
            hits += 1
    return hits


def check_oo_2_indep(n, workers=8):
    u = (n - 1) // 2
    pairs = [(n, x0, y0) for x0 in range(0, u + 1, 2) for y0 in range(x0, u + 1, 2)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        return sum(pool.map(_oo2_pair_indep, pairs))


def check_order_independent(n, workers=8):
    if n < 7 or n % 4 != 3:
        raise ValueError("expected n = 4m - 1 >= 7")
    t0 = time.monotonic()
    out = {"n": n, "k": (n + 1) // 2, "method": "independent-sum-unions"}
    for name, fn in (
        ("EE", lambda: check_pure_indep(n, 0)),
        ("EO_0", lambda: check_eo_0_indep(n)),
        ("EO_1", lambda: check_eo_1_indep(n)),
        ("OO_0", lambda: check_pure_indep(n, 1)),
        ("OO_1", lambda: check_oo_1_indep(n)),
        ("OO_2", lambda: check_oo_2_indep(n, workers=workers)),
    ):
        ts = time.monotonic()
        hits = fn()
        out[name] = {"hits": hits, "seconds": round(time.monotonic() - ts, 3)}
    out["total_seconds"] = round(time.monotonic() - t0, 3)
    out["orthodox_excluded"] = all(out[k]["hits"] == 0 for k in ("EE", "EO_0", "EO_1", "OO_0", "OO_1", "OO_2"))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("orders", type=int, nargs="+")
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()
    for n in args.orders:
        print(json.dumps(check_order_independent(n, workers=args.workers)), flush=True)


if __name__ == "__main__":
    main()
