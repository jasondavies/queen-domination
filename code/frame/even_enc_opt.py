"""Optimized SAT encoder and arithmetic colour-parity filter for even boards Q_(2k) with k queens.

Combines (without modifying any pinned Q35-Q63 release modules):
  1. 2D product AMO + sound `atmost`-only ITotalizer base counters (from odd_enc_q59.base_atmost_itot).
  2. Exact colour-specific perimeter waste balance for even boards (WF = 4 - 2*sum(d),
     WV = -dT - dS - 2*dR + [w==h]*(u0+v0), WH = -dT - dS - 2*dC + [w==h]*(u0+v0)) with forced
     corner-waste lower bounds on squares (NO orthodox exclusion assumptions).
  3. Arithmetic exclusion `is_even_arith_excluded` when no colour split exists (e.g., on Q_(4m+2)
     every non-square frame with max(w, h) odd forces 2*z0 = k odd, eliminating >58% of survivors).
  4. Colour-split square profile on square frames:
       - w odd:  sum |R_i - C_i| <= min(WF_0 - cor_0, WF_1 - cor_1)
       - w even: 2 * M_p <= WF_p - cor_p  for each colour p in {0, 1}.
  5. Full support for plain and box-diagonal-first cubes via odd_enc_q59.cube_units.
"""
from hashlib import sha256
from itertools import product

from pysat.card import ITotalizer

import enc
from hard_test import sbp_clauses
from odd_enc_q59 import (
    _waste_conds,
    base_atmost_itot,
    corner_waste_min,
    cube_units,
)


def gen_colour_splits_even(n, case, bits):
    """Yield valid (d0, wf, wv_or_None, wh_or_None) tuples for even board n = 2k, k = n/2."""
    assert n % 2 == 0
    k = n // 2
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
    cor = corner_waste_min(a, c, d, bits) if w == h else (0, 0)

    WF_tot = 4 - 2 * (dR + dC + dT + dS)
    WV_tot = (-dT - dS - 2 * dR + (sum(b_cnt) if w == h else 0)) if w >= h else None
    WH_tot = (-dT - dS - 2 * dC + (sum(b_cnt) if w == h else 0)) if h >= w else None
    if WF_tot < 0 or (WV_tot is not None and WV_tot < 0) or (WH_tot is not None and WH_tot < 0):
        return

    d0_set = set()
    for z0 in range(k + 1):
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

    d_tot = 2 * k - dT - dS
    v_tot = 2 * (k + dR)
    h_tot = 2 * (k + dC)
    v0_vals = [k + dR] if w % 2 else list(range(c_cnt[0], v_tot - c_cnt[1] + 1, 2))
    h0_vals = [k + dC] if h % 2 else list(range(c_cnt[0], h_tot - c_cnt[1] + 1, 2))

    seen = set()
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
                if wf[0] < cor[0] or wf[1] < cor[1]:
                    continue
                assert sum(wf) == WF_tot
                key = (d0, wf, wv, wh)
                if key not in seen:
                    seen.add(key)
                    yield key


def filtered_colour_splits_even(n, case):
    ml, mr, mb, mt = case[:4]
    w = n - 1 - ml - mr
    h = n - 1 - mb - mt
    bit_choices = list(product(range(2), repeat=2)) if w == h else [(0, 0)]
    return {bits: list(gen_colour_splits_even(n, case, bits)) for bits in bit_choices}


def is_even_arith_excluded(n, case):
    """True iff even-board colour-perimeter balance has zero feasible splits."""
    return not any(filtered_colour_splits_even(n, case).values())


def should_use_colour_even(n, case):
    """Enable colour budgets + colour-split square profile on all square frames.

    Non-square frames on even boards already have W_short == 0, which propagates directly to
    unit clauses in plain frame-even encoding in fractions of a second.
    """
    ml, mr, mb, mt = case[:4]
    return (n - 1 - ml - mr) == (n - 1 - mb - mt)


def gen_colour_clauses_even(base, case, top, waste_conds):
    """Colour-specific waste budgets + colour-split square profile + grouped d0 branches."""
    n, k = base.n, base.k
    ml, mr, mb, mt, dR, dC, dT, dS = case
    a, b, c, d = ml, n - 1 - mr, mb, n - 1 - mt
    w, h = b - a, d - c
    colours = {lit: idx % 2 for fam in (base.oT, base.oS) for idx, lit in fam.items()}
    clauses = []
    gates = {}

    def new():
        nonlocal top
        top += 1
        return top

    def indicator(cond):
        if len(cond) == 1:
            return cond[0]
        if cond not in gates:
            g = gates[cond] = new()
            clauses.append([-lit for lit in cond] + [g])
        return gates[cond]

    def thresholds(lits, lim):
        nonlocal top
        if lim <= 0 or not lits:
            return []
        with ITotalizer(lits=lits, ubound=min(lim, len(lits)), top_id=top) as tot:
            top = max(top, tot.top_id)
            clauses.extend(tot.cnf.clauses)
            return list(tot.rhs)

    WF_tot = 4 - 2 * (dR + dC + dT + dS)
    WV_tot = (-dT - dS - 2 * dR + (2 if w == h else 0)) if w >= h else None
    WH_tot = (-dT - dS - 2 * dC + (2 if w == h else 0)) if h >= w else None

    bit_choices = list(product(range(2), repeat=2)) if w == h else [(0, 0)]
    all_splits = filtered_colour_splits_even(n, case)
    if not any(all_splits.values()):
        return [[]], top

    waste_groups = {}
    counters = {}
    for name, lim in (("F", WF_tot), ("V", WV_tot), ("H", WH_tot)):
        if lim is None or name not in waste_conds:
            continue
        groups = [[], []]
        for cond in waste_conds[name]:
            groups[colours[cond[0]]].append(indicator(cond))
        waste_groups[name] = groups
        counters[name] = [thresholds(g, lim) for g in groups]

    # Colour-split square profile mismatches (exact same 4-cycle bound on square frames)
    mism_groups = None
    mism_rhs = None
    if w == h:
        def pair_thresh(u, v):
            e, bo = new(), new()
            clauses.extend([
                [-u, e], [-v, e], [u, v, -e],
                [u, -bo], [v, -bo], [-u, -v, bo],
            ])
            return (e, bo)

        def diff(u, v):
            m = new()
            clauses.extend([[-u, v, m], [u, -v, m]])
            return m

        max_m = 2 - (dR + dC + dT + dS)
        if w % 2 == 1:
            ms = []
            for i in range(1, (w + 1) // 2):
                j = w - i
                rs = pair_thresh(base.oR[c + i], base.oR[c + j])
                cs = pair_thresh(base.oC[a + i], base.oC[a + j])
                ms.extend(diff(r, co) for r, co in zip(rs, cs))
            mism_groups = [ms]
            mism_rhs = [thresholds(ms, max_m + 1) if max_m > 0 else []]
        else:
            ms = [[], []]
            for i in range(1, w // 2):
                j = w - i
                rs = pair_thresh(base.oR[c + i], base.oR[c + j])
                cs = pair_thresh(base.oC[a + i], base.oC[a + j])
                ms[(a + c + i) % 2].extend(diff(r, co) for r, co in zip(rs, cs))
            mid = w // 2
            ms[(a + c + mid) % 2].append(diff(base.oR[c + mid], base.oC[a + mid]))
            mism_groups = ms
            mism_rhs = [thresholds(g, max_m + 1) if max_m > 0 else [] for g in ms]

    ev_diags = [v for t, v in base.oT.items() if t % 2 == 0] + [v for s, v in base.oS.items() if s % 2 == 0]
    od_diags = [v for t, v in base.oT.items() if t % 2 == 1] + [v for s, v in base.oS.items() if s % 2 == 1]
    d_tot = 2 * k - dT - dS
    all_d0 = {s[0] for sp in all_splits.values() for s in sp}
    max_d0 = max(all_d0)
    max_d1 = max(d_tot - x for x in all_d0)
    need_d_counter = (max_d0 < d_tot) or (max_d1 < d_tot)
    if need_d_counter:
        counters["D"] = [thresholds(ev_diags, max_d0 + 1), thresholds(od_diags, max_d1 + 1)]
        if max_d0 < len(counters["D"][0]):
            clauses.append([-counters["D"][0][max_d0]])
        if max_d1 < len(counters["D"][1]):
            clauses.append([-counters["D"][1][max_d1]])

    def enforce_list(branch, lits, rhs, limit):
        if limit <= 0:
            for lit in lits:
                clauses.append([-branch, -lit] if branch else [-lit])
        elif limit < len(rhs):
            clauses.append([-branch, -rhs[limit]] if branch else [-rhs[limit]])

    diagonals = [base.oT[c - a], base.oS[a + d]] if w == h else []

    for bits in bit_choices:
        raw_splits = all_splits[bits]
        if not raw_splits:
            if diagonals:
                clauses.append([(-lit if bit else lit) for lit, bit in zip(diagonals, bits)])
            else:
                clauses.append([])
            continue

        grouped = {}
        for d0, wf, wv, wh in raw_splits:
            grouped.setdefault((wf, wv, wh), []).append(d0)
        collapsed = sorted(
            (max(d0s), d_tot - min(d0s), wf, wv, wh)
            for (wf, wv, wh), d0s in grouped.items()
        )
        cor = corner_waste_min(a, c, d, bits) if w == h else (0, 0)

        if len(collapsed) == 1 and not diagonals:
            hi0, hi1, wf, wv, wh = collapsed[0]
            for p in (0, 1):
                enforce_list(None, waste_groups["F"][p], counters["F"][p], wf[p])
                if wv is not None:
                    enforce_list(None, waste_groups["V"][p], counters["V"][p], wv[p])
                if wh is not None:
                    enforce_list(None, waste_groups["H"][p], counters["H"][p], wh[p])
            if need_d_counter:
                if hi0 < max_d0 and hi0 < len(counters["D"][0]):
                    clauses.append([-counters["D"][0][hi0]])
                if hi1 < max_d1 and hi1 < len(counters["D"][1]):
                    clauses.append([-counters["D"][1][hi1]])
            continue

        branches = []
        for hi0, hi1, wf, wv, wh in collapsed:
            br = new()
            branches.append(br)
            for p in (0, 1):
                enforce_list(br, waste_groups["F"][p], counters["F"][p], wf[p])
                if wv is not None:
                    enforce_list(br, waste_groups["V"][p], counters["V"][p], wv[p])
                if wh is not None:
                    enforce_list(br, waste_groups["H"][p], counters["H"][p], wh[p])
            if need_d_counter:
                if hi0 < max_d0 and hi0 < len(counters["D"][0]):
                    clauses.append([-br, -counters["D"][0][hi0]])
                if hi1 < max_d1 and hi1 < len(counters["D"][1]):
                    clauses.append([-br, -counters["D"][1][hi1]])
            if w == h:
                if w % 2 == 1:
                    mlim = min(wf[0] - cor[0], wf[1] - cor[1])
                    enforce_list(br, mism_groups[0], mism_rhs[0], mlim)
                else:
                    for p in (0, 1):
                        mlim = (wf[p] - cor[p]) // 2
                        enforce_list(br, mism_groups[p], mism_rhs[p], mlim)
        prefix = [(-lit if bit else lit) for lit, bit in zip(diagonals, bits)]
        clauses.append(prefix + branches)

    return clauses, top


def build_even_opt(n, case, cube="", *, use_colour="auto"):
    """Build optimized DIMACS bytes for even board Q_(2k) with k = n/2 queens."""
    assert n % 2 == 0
    k = n // 2
    case = tuple(case)
    base = base_atmost_itot(n, k, case[4:])
    want_colour = should_use_colour_even(n, case) if use_colour == "auto" else bool(use_colour)

    if want_colour:
        extra, top = enc.case_extra(base, case, use_F=False, use_V=False, use_H=False)
    else:
        extra, top = enc.case_extra(base, case)

    def new():
        nonlocal top
        top += 1
        return top

    extra.extend(sbp_clauses(base, case, new))
    if want_colour:
        wconds = _waste_conds(base, case)
        c_cls, top = gen_colour_clauses_even(base, case, top, wconds)
        extra.extend(c_cls)

    for lit in cube_units(base, case, cube):
        extra.append([lit])

    data = enc.dimacs(base, extra, top).encode()
    return base, data, sha256(data).hexdigest()
