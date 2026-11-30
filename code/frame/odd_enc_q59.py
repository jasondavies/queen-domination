"""Next-generation SAT encoder for odd boards Q_(2k-1) with k queens (Q59+).

Builds on odd_enc_opt.py without modifying any pinned Q35-Q51 release modules:
  1. Drops redundant lower-bound cardinality counters on (oR, oC, oT, oS), keeping
     sound `atmost(oL, k - dL)` ITotalizers + 2D product AMO (~45% smaller CNFs).
  2. Drops duplicate Sinz total-waste counters (use_F=use_V=use_H=False) whenever
     colour-specific ITotalizer perimeter waste budgets are active.
  3. Strengthens square frames (w == h) with colour-split square profile bounds
     and forced corner-waste lower bounds:
       - cor_p = 2*(1 - u0)*[(a+c) == p] + 2*(1 - v0)*[(a+d) == p]
       - w odd:  sum |R_i - C_i| <= min(WF_0 - cor_0, WF_1 - cor_1)
       - w even: 2 * M_p <= WF_p - cor_p  for each colour p in {0, 1}.
  4. Deduplicates redundant (d0, wf, wv, wh) branches by grouping identical
     (wf, wv, wh) tuples (collapsing even-span square branches by 3x).
  5. Fixes colour-budget selection for dsum >= 3 (all square frames, all
     orthodox-capable frames, and all non-square frames with W_short > 0) and
     exposes arithmetic exclusion `is_colour_arith_excluded` for empty split sets.
  6. Supports both plain layer_vars cubes ("", "0101", ...) and box-diagonal-first
     cubes on square frames ("d00", "d01", "d10", "d11", "d110101", ...).
"""
from functools import lru_cache
from hashlib import sha256
from itertools import product

from pysat.card import ITotalizer

import enc
from hard_test import sbp_clauses
from odd_census import ORTHO_AXIS, forces_equal_colors_opt
from odd_enc_opt import _product_amo, gen_colour_splits
from odd_square_profile import square_profile
from q47_batch import queen_count
from run_hard import layer_vars


def _itot_atmost(lits, bound, top, cls):
    if bound < 0:
        cls.append([])
        return top
    if bound >= len(lits):
        return top
    if bound == 0:
        for lit in lits:
            cls.append([-lit])
        return top
    with ITotalizer(lits=lits, ubound=bound + 1, top_id=top) as tot:
        top = max(top, tot.top_id)
        cls.extend(tot.cnf.clauses)
        cls.append([-tot.rhs[bound]])
    return top


@lru_cache(maxsize=64)
def base_atmost_itot(n, k, dv):
    """Build enc.Base-compatible base with 2D product AMO and ITotalizer atmost(oL, k - dL)."""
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

    for lits, bound in (
        (b.oR, k - dR),
        (b.oC, k - dC),
        (list(b.oT.values()), k - dT),
        (list(b.oS.values()), k - dS),
    ):
        b.nv = _itot_atmost(lits, bound, b.nv, cls)

    zero = [kind for kind, dd in zip("RCTS", dv) if dd == 0]
    for (kind, i), qs in fam.items():
        if kind in zero:
            _product_amo(qs, b.new, cls)
    if not zero:
        queen_count([q[x][y] for x in range(n) for y in range(n)], k, b.new, cls)
    b.text = "".join(" ".join(map(str, c)) + " 0\n" for c in cls)
    return b


def _waste_conds(base, case):
    """Compute exact (F, V, H) waste conjunction tuples without allocating Sinz variables."""
    n = base.n
    ml, mr, mb, mt = case[:4]
    a, b, c, d = ml, n - 1 - mr, mb, n - 1 - mt
    w, h = b - a, d - c
    oR, oC, oT, oS = base.oR, base.oC, base.oT, base.oS
    lines_ = [("T", t) for t in oT] + [("S", s) for s in oS]

    def nonneedy_lit(x, y):
        col_e = x in (a, b)
        row_e = y in (c, d)
        if col_e and row_e:
            return None
        return oR[y] if col_e else oC[x]

    def conds_for(squares, weight_full):
        sqs = set(squares)
        out = []
        for kind, idx in lines_:
            lv = oT[idx] if kind == "T" else oS[idx]
            if kind == "T":
                on = [(x, x + idx) for x in range(a, b + 1) if (x, x + idx) in sqs]
            else:
                on = [(x, idx - x) for x in range(a, b + 1) if (x, idx - x) in sqs]
            if weight_full:
                out.extend([(lv,)] * (2 - len(on)))
            elif not on:
                out.append((lv,))
            for x, y in on:
                nl = nonneedy_lit(x, y)
                if nl is not None:
                    out.append((lv, nl))
        for x, y in squares:
            nl = nonneedy_lit(x, y)
            out.append((oT[y - x], oS[x + y]) + ((-nl,) if nl is not None else ()))
        return out

    out = {}
    bd = [(x, y) for x in range(a, b + 1) for y in range(c, d + 1) if x in (a, b) or y in (c, d)]
    out["F"] = conds_for(bd, True)
    if w >= h:
        vs = [(x, y) for x in (a, b) for y in range(c, d + 1)]
        out["V"] = conds_for(vs, False)
    if h >= w:
        hs = [(x, y) for y in (c, d) for x in range(a, b + 1)]
        out["H"] = conds_for(hs, False)
    return out


def corner_waste_min(a, c, d, bits):
    """Minimum forced corner waste per colour on a square frame given (u0, v0) = bits."""
    cor = [0, 0]
    cor[(a + c) % 2] += 2 * (1 - bits[0])
    cor[(a + d) % 2] += 2 * (1 - bits[1])
    return cor


def filtered_colour_splits(n, case, orthodox_excluded=False):
    """Return {bits: list[(d0, wf, wv, wh)]} after applying square corner-waste lower bounds."""
    ml, mr, mb, mt = case[:4]
    a, b, c, d = ml, n - 1 - mr, mb, n - 1 - mt
    w, h = b - a, d - c
    bit_choices = list(product(range(2), repeat=2)) if w == h else [(0, 0)]
    all_splits = {}
    for bits in bit_choices:
        sp = list(gen_colour_splits(n, case, bits, orthodox_excluded=orthodox_excluded))
        if w == h:
            cor = corner_waste_min(a, c, d, bits)
            sp = [s for s in sp if s[1][0] >= cor[0] and s[1][1] >= cor[1]]
        all_splits[bits] = sp
    return all_splits


def is_colour_arith_excluded(n, case, orthodox_excluded=True):
    """True iff colour-specific perimeter balance has zero feasible splits (no SAT call needed)."""
    all_splits = filtered_colour_splits(n, case, orthodox_excluded=orthodox_excluded)
    return not any(all_splits.values())


def should_use_colour_q59(n, case):
    """Enable colour budgets on all square frames, orthodox-capable frames, and W_short > 0 frames."""
    ml, mr, mb, mt, dR, dC, dT, dS = case
    w = n - 1 - ml - mr
    h = n - 1 - mb - mt
    if w == h:
        return True
    if (ml, mr) in ORTHO_AXIS and (mb, mt) in ORTHO_AXIS:
        return True
    d_short = dR if w > h else dC
    return 2 * d_short + dT + dS <= 1


def gen_colour_clauses_q59(base, case, top, waste_conds, orthodox_excluded=False):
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

    WF_tot = 8 - 2 * (dR + dC + dT + dS)
    WV_tot = (2 - dT - dS - 2 * dR + (2 if w == h else 0)) if w >= h else None
    WH_tot = (2 - dT - dS - 2 * dC + (2 if w == h else 0)) if h >= w else None

    bit_choices = list(product(range(2), repeat=2)) if w == h else [(0, 0)]
    all_splits = filtered_colour_splits(n, case, orthodox_excluded=orthodox_excluded)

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

    # Colour-split square profile mismatches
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

        max_m = 4 - (dR + dC + dT + dS)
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

        # Group by (wf, wv, wh): exact (and 3x fewer branches on even-span squares)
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


def cube_units(base, case, cube):
    """Decode cube string into unit literals.

    Supports:
      - "" : root (no units)
      - 4*L binary digits : L layers of layer_vars(base, case, 1..L)
      - "d" + 2 binary digits + 4*L binary digits (square frames only):
        first 2 bits fix (oT[c-a], oS[a+d]), followed by L layers of layer_vars.
    """
    if not cube:
        return []
    n = base.n
    ml, mr, mb, mt = case[:4]
    a, b, c, d = ml, n - 1 - mr, mb, n - 1 - mt
    units = []
    rest = cube
    if rest.startswith("d"):
        if b - a != d - c:
            raise ValueError(f"box-diagonal cube {cube!r} requires a square frame")
        if len(rest) < 3 or set(rest[1:3]) - {"0", "1"}:
            raise ValueError(f"invalid box-diagonal cube {cube!r}")
        u0, v0 = base.oT[c - a], base.oS[a + d]
        units.append(u0 if rest[1] == "1" else -u0)
        units.append(v0 if rest[2] == "1" else -v0)
        rest = rest[3:]
    if rest:
        if len(rest) % 4 or set(rest) - {"0", "1"}:
            raise ValueError(f"cube tail {rest!r} must be multiples of 4 bits")
        for start in range(0, len(rest), 4):
            vs = layer_vars(base, case, 1 + start // 4)
            if vs is None:
                raise ValueError(f"cube {cube!r} extends past frame layers")
            for bit, v in zip(rest[start : start + 4], vs, strict=True):
                units.append(v if bit == "1" else -v)
    return units


def build_q59(n, case, cube="", *, orthodox_excluded=False, use_colour="auto"):
    """Build Q59-optimized DIMACS bytes for (n, case, cube). Returns (base, dimacs_bytes, sha256)."""
    k = (n + 1) // 2
    case = tuple(case)
    base = base_atmost_itot(n, k, case[4:])
    want_colour = should_use_colour_q59(n, case) if use_colour == "auto" else bool(use_colour)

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
        c_cls, top = gen_colour_clauses_q59(
            base, case, top, wconds, orthodox_excluded=orthodox_excluded
        )
        extra.extend(c_cls)
    else:
        if sum(case[:2]) == sum(case[2:4]):
            square_profile(base, case, new, extra)
        if forces_equal_colors_opt(n, case, orthodox_excluded=orthodox_excluded) and 0 in case[6:]:
            family = base.oT if case[6] == 0 else base.oS
            top = _itot_atmost([v for z, v in family.items() if z % 2 == 0], k // 2, top, extra)
            top = _itot_atmost([v for z, v in family.items() if z % 2 == 1], k // 2, top, extra)

    for lit in cube_units(base, case, cube):
        extra.append([lit])

    data = enc.dimacs(base, extra, top).encode()
    return base, data, sha256(data).hexdigest()
