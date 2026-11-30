"""Optimized SAT encoder for odd boards Q_(2k-1) with k queens.

Combines:
  - 2D product AMO in Base (halving CNF size vs pairwise AMO), cached across all 58 deficit vectors
  - Frame inequalities (F), (V), (H) + residual symmetry breaking (SBP) + square profile (when w == h)
  - Generalized colour-specific perimeter waste budgets (ITotalizer-based) for ALL frame shapes
    (square and non-square) and ALL deficit vectors, optionally assuming orthodox covers are excluded.
"""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import math

from pysat.card import ITotalizer

import enc
from hard_test import sbp_clauses
from odd_census import ORTHO_AXIS, forces_equal_colors_opt
from odd_square_profile import square_profile
from q47_batch import queen_count
from run_hard import layer_vars


def _product_amo(qs, new, cls):
    m = len(qs)
    if m <= 1:
        return
    if m <= 4:
        for u in range(m):
            for v in range(u + 1, m):
                cls.append([-qs[u], -qs[v]])
        return
    p = math.isqrt(m)
    if p * p < m:
        p += 1
    r = (m + p - 1) // p
    rv = [new() for _ in range(r)]
    cv = [new() for _ in range(p)]
    for idx, lit in enumerate(qs):
        cls.append([-lit, rv[idx // p]])
        cls.append([-lit, cv[idx % p]])
    for u in range(r):
        for v in range(u + 1, r):
            cls.append([-rv[u], -rv[v]])
    for u in range(p):
        for v in range(u + 1, p):
            cls.append([-cv[u], -cv[v]])


@lru_cache(maxsize=64)
def base_prod_amo(n, k, dv):
    """Build enc.Base-compatible base object with 2D product AMO."""
    dR, dC, dT, dS = dv
    b = object.__new__(enc.Base)
    b.n, b.k, b.dv = n, k, dv
    b.nv = 0
    b.q = [[b.new() for _ in range(n)] for _ in range(n)]
    b.oR = [b.new() for _ in range(n)]
    b.oC = [b.new() for _ in range(n)]
    b.oT = {t: b.new() for t in range(-(n - 1), n)}
    b.oS = {s: b.new() for s in range(0, 2 * n - 1)}
    cls = b.cls = []
    q = b.q
    fam = {("R", y): [q[x][y] for x in range(n)] for y in range(n)}
    fam.update({("C", x): [q[x][y] for y in range(n)] for x in range(n)})
    fam.update({("T", t): [q[x][x + t] for x in range(n) if 0 <= x + t < n] for t in b.oT})
    fam.update({("S", s): [q[x][s - x] for x in range(n) if 0 <= s - x < n] for s in b.oS})
    ov = {
        "R": lambda i: b.oR[i],
        "C": lambda i: b.oC[i],
        "T": lambda i: b.oT[i],
        "S": lambda i: b.oS[i],
    }
    for (kind, i), qs in fam.items():
        o = ov[kind](i)
        for v in qs:
            cls.append([-v, o])
        cls.append([-o] + qs)
    for x in range(n):
        for y in range(n):
            cls.append([b.oR[y], b.oC[x], b.oT[y - x], b.oS[x + y]])
    enc.exactly(b.oR, k - dR, b.new, cls)
    enc.exactly(b.oC, k - dC, b.new, cls)
    enc.exactly(list(b.oT.values()), k - dT, b.new, cls)
    enc.exactly(list(b.oS.values()), k - dS, b.new, cls)
    zero = [kind for kind, dd in zip("RCTS", dv) if dd == 0]
    for (kind, i), qs in fam.items():
        if kind in zero:
            _product_amo(qs, b.new, cls)
    if not zero:
        queen_count([q[x][y] for x in range(n) for y in range(n)], k, b.new, cls)
    b.text = "".join(" ".join(map(str, c)) + " 0\n" for c in cls)
    return b


def allowed_z0(n, case, orthodox_excluded=False):
    k = (n + 1) // 2
    if n % 4 != 3:
        return list(range(k + 1))
    m = k // 2
    if forces_equal_colors_opt(n, case, orthodox_excluded=orthodox_excluded):
        return [m]
    ml, mr, mb, mt = case[:4]
    if orthodox_excluded or not ((ml, mr) in ORTHO_AXIS and (mb, mt) in ORTHO_AXIS):
        return [m - 1, m, m + 1]
    return [0, 1, m - 1, m, m + 1, k - 1, k]


def gen_colour_splits(n, case, bits, orthodox_excluded=False):
    """Yield valid (d0, WF_pair, WV_pair_or_None, WH_pair_or_None) tuples."""
    k = (n + 1) // 2
    ml, mr, mb, mt, dR, dC, dT, dS = case
    a, b, c, d = ml, n - 1 - mr, mb, n - 1 - mt
    w, h = b - a, d - c
    c_cnt = [0, 0]
    for x in (a, b):
        for y in (c, d):
            c_cnt[(x + y) % 2] += 1
    b_cnt = [0, 0]
    if w == h:
        b_cnt[(a + c) % 2] += bits[0]
        b_cnt[(a + d) % 2] += bits[1]

    WF_tot = 8 - 2 * (dR + dC + dT + dS)
    WV_tot = (2 - dT - dS - 2 * dR + (sum(b_cnt) if w == h else 0)) if w >= h else None
    WH_tot = (2 - dT - dS - 2 * dC + (sum(b_cnt) if w == h else 0)) if h >= w else None

    d0_set = set()
    for z0 in allowed_z0(n, case, orthodox_excluded=orthodox_excluded):
        z1 = k - z0
        for dt0 in range(dT + 1):
            t0, t1 = z0 - dt0, z1 - (dT - dt0)
            if t0 < 0 or t1 < 0:
                continue
            for ds0 in range(dS + 1):
                s0, s1 = z0 - ds0, z1 - (dS - ds0)
                if s0 < 0 or s1 < 0:
                    continue
                d0_set.add(t0 + s0)

    seen = set()
    d_tot = 2 * k - dT - dS
    v_tot = 2 * (k - 1 + dR)
    h_tot = 2 * (k - 1 + dC)
    v0_vals = [k - 1 + dR] if w % 2 else list(range(c_cnt[0], v_tot - c_cnt[1] + 1, 2))
    h0_vals = [k - 1 + dC] if h % 2 else list(range(c_cnt[0], h_tot - c_cnt[1] + 1, 2))

    for d0 in sorted(d0_set):
        dp = (d0, d_tot - d0)
        for v0 in v0_vals:
            v1 = v_tot - v0
            if w >= h:
                wv = (dp[0] + b_cnt[0] - v0, dp[1] + b_cnt[1] - v1)
                if min(wv) < 0:
                    continue
                assert sum(wv) == WV_tot
            else:
                wv = None
            for h0 in h0_vals:
                h1 = h_tot - h0
                if h >= w:
                    wh = (dp[0] + b_cnt[0] - h0, dp[1] + b_cnt[1] - h1)
                    if min(wh) < 0:
                        continue
                    assert sum(wh) == WH_tot
                else:
                    wh = None
                wf = (2 * dp[0] - v0 - h0 + c_cnt[0], 2 * dp[1] - v1 - h1 + c_cnt[1])
                if min(wf) < 0:
                    continue
                assert sum(wf) == WF_tot
                key = (d0, wf, wv, wh)
                if key not in seen:
                    seen.add(key)
                    yield key


def gen_colour_clauses(base, case, top, debug, orthodox_excluded=False):
    """Build colour-specific perimeter waste clauses (and diagonal-colour ITotalizers)."""
    n, k = base.n, base.k
    ml, mr, mb, mt, dR, dC, dT, dS = case
    a, b, c, d = ml, n - 1 - mr, mb, n - 1 - mt
    w, h = b - a, d - c
    colours = {
        lit: index % 2 for family in (base.oT, base.oS) for index, lit in family.items()
    }
    clauses = []
    gates = {}

    def new():
        nonlocal top
        top += 1
        return top

    def indicator(condition):
        if len(condition) == 1:
            return condition[0]
        if condition not in gates:
            gate = gates[condition] = new()
            clauses.append([-lit for lit in condition] + [gate])
        return gates[condition]

    def thresholds(literals, limit):
        nonlocal top
        if limit <= 0 or not literals:
            return []
        with ITotalizer(lits=literals, ubound=min(limit, len(literals)), top_id=top) as tot:
            top = max(top, tot.top_id)
            clauses.extend(tot.cnf.clauses)
            return list(tot.rhs)

    WF_tot = 8 - 2 * (dR + dC + dT + dS)
    WV_tot = (2 - dT - dS - 2 * dR + (2 if w == h else 0)) if w >= h else None
    WH_tot = (2 - dT - dS - 2 * dC + (2 if w == h else 0)) if h >= w else None

    bit_choices = list(product(range(2), repeat=2)) if w == h else [(0, 0)]
    all_splits = {
        bits: list(gen_colour_splits(n, case, bits, orthodox_excluded=orthodox_excluded))
        for bits in bit_choices
    }

    # Build colour-split waste totalizers
    waste_groups = {}
    counters = {}
    for name, lim in (("F", WF_tot), ("V", WV_tot), ("H", WH_tot)):
        if lim is None or name not in debug:
            continue
        groups = [[], []]
        for cond in debug[name][0]:
            groups[colours[cond[0]]].append(indicator(cond))
        waste_groups[name] = groups
        counters[name] = [thresholds(g, lim) for g in groups]

    # Build diagonal-colour ITotalizers to link d0/d1 tightly to waste budgets
    ev_diags = [v for t, v in base.oT.items() if t % 2 == 0] + [v for s, v in base.oS.items() if s % 2 == 0]
    od_diags = [v for t, v in base.oT.items() if t % 2 == 1] + [v for s, v in base.oS.items() if s % 2 == 1]
    d_tot = 2 * k - dT - dS
    all_d0 = {s[0] for sp in all_splits.values() for s in sp}
    if all_d0:
        max_d0 = max(all_d0)
        max_d1 = max(d_tot - x for x in all_d0)
        # Always enforce global upper bounds on ev_diags / od_diags via ITotalizer
        # (especially vital on orthodox-capable frames where orthodox_excluded=True!)
        counters["D"] = [thresholds(ev_diags, max_d0 + 1), thresholds(od_diags, max_d1 + 1)]
        if max_d0 < len(counters["D"][0]):
            clauses.append([-counters["D"][0][max_d0]])
        if max_d1 < len(counters["D"][1]):
            clauses.append([-counters["D"][1][max_d1]])
    need_d_per_branch = len(all_d0) > 1

    def enforce_atmost(branch, name, p, limit):
        if limit == 0:
            for lit in waste_groups[name][p]:
                clauses.append([-branch, -lit] if branch else [-lit])
        else:
            rhs = counters[name][p]
            if limit < len(rhs):
                clauses.append([-branch, -rhs[limit]] if branch else [-rhs[limit]])

    diagonals = [base.oT[c - a], base.oS[a + d]] if w == h else []

    for bits in bit_choices:
        splits = all_splits[bits]
        if not splits:
            if diagonals:
                clauses.append([(-lit if bit else lit) for lit, bit in zip(diagonals, bits)])
            else:
                clauses.append([])
            continue
        if not need_d_per_branch:
            splits = sorted({(None, wf, wv, wh) for _, wf, wv, wh in splits})
        if len(splits) == 1 and not diagonals:
            _, wf, wv, wh = splits[0]
            for p in (0, 1):
                enforce_atmost(None, "F", p, wf[p])
                if wv is not None:
                    enforce_atmost(None, "V", p, wv[p])
                if wh is not None:
                    enforce_atmost(None, "H", p, wh[p])
            continue
        branches = []
        for d0, wf, wv, wh in splits:
            br = new()
            branches.append(br)
            for p in (0, 1):
                enforce_atmost(br, "F", p, wf[p])
                if wv is not None:
                    enforce_atmost(br, "V", p, wv[p])
                if wh is not None:
                    enforce_atmost(br, "H", p, wh[p])
                if need_d_per_branch and d0 is not None:
                    lim = d0 if p == 0 else d_tot - d0
                    rhs = counters["D"][p]
                    if lim < len(rhs):
                        clauses.append([-br, -rhs[lim]])
        prefix = [(-lit if bit else lit) for lit, bit in zip(diagonals, bits)]
        clauses.append(prefix + branches)

    return clauses, top


def should_use_colour(n, case):
    """Apply colour budgets whenever shorter-side waste is positive (and total deficit <= 2).

    On square frames this covers dsum <= 2 (sq_0, sq_d1, sq_d2).
    On non-square frames this covers every case with W_short = 2 - 2*d_short - dT - dS > 0
    (e.g. near1_0, wide_0, and (0,1,0,0)/(0,2,0,0)/(0,0,0,1)/(0,1,0,1) with w > h),
    while skipping W_short == 0 cases that already propagate to unit clauses in milliseconds.
    """
    ml, mr, mb, mt, dR, dC, dT, dS = case
    w = n - 1 - ml - mr
    h = n - 1 - mb - mt
    dsum = dR + dC + dT + dS
    if dsum > 2:
        return False
    if w == h:
        return True
    d_short = dR if w > h else dC
    return 2 * d_short + dT + dS <= 1


def build_opt(n, case, cube="", *, orthodox_excluded=False, use_colour="auto"):
    """Build optimized DIMACS bytes for (n, case, cube). Returns (base, dimacs_bytes, sha256)."""
    k = (n + 1) // 2
    case = tuple(case)
    base = base_prod_amo(n, k, case[4:])
    want_colour = should_use_colour(n, case) if use_colour == "auto" else bool(use_colour)
    debug = {} if want_colour else None
    extra, top = enc.case_extra(base, case, debug=debug)

    def new():
        nonlocal top
        top += 1
        return top

    extra.extend(sbp_clauses(base, case, new))
    if sum(case[:2]) == sum(case[2:4]):
        square_profile(base, case, new, extra)
    if want_colour:
        c_cls, top = gen_colour_clauses(base, case, top, debug, orthodox_excluded=orthodox_excluded)
        extra.extend(c_cls)
    elif forces_equal_colors_opt(n, case, orthodox_excluded=orthodox_excluded) and 0 in case[6:]:
        family = base.oT if case[6] == 0 else base.oS
        enc.exactly([v for z, v in family.items() if z % 2 == 0], k // 2, new, extra)

    if cube:
        if len(cube) % 4 or set(cube) - {"0", "1"}:
            raise ValueError("cube must be multiples of 4 bits")
        for start in range(0, len(cube), 4):
            vs = layer_vars(base, case, 1 + start // 4)
            if vs is None:
                raise ValueError("cube extends past frame layers")
            for bit, v in zip(cube[start : start + 4], vs, strict=True):
                extra.append([v if bit == "1" else -v])

    data = enc.dimacs(base, extra, top).encode()
    return base, data, sha256(data).hexdigest()
