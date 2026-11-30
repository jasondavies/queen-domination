"""Sound line-repeat cardinality clauses for positive-deficit families (d_L > 0).

For a k-queen cover with deficit d_L = k - |L| > 0 in line family L (rows, columns,
difference diagonals T, or sum diagonals S):
  sum_{line in L: c(line) >= 1} (c(line) - 1) = k - |L| = d_L.
Hence:
  1. Every line carries at most 1 + d_L queens: c(line) <= 1 + d_L.
  2. At most d_L lines carry >= 2 queens: sum_{line} [c(line) >= 2] <= d_L.

These clauses complement odd_enc_q59.build_q59 (which omits AMO on families with d_L > 0)
without altering odd_enc_q59.py or any existing CNF SHA-256 digests.
"""
from hashlib import sha256

from pysat.card import ITotalizer

from odd_enc_q59 import build_q59


def diag_repeat_clauses(base, case, top):
    """Build sound repeat bounds for positive-deficit T and S diagonal families."""
    n = base.n
    _, _, _, _, dR, dC, dT, dS = case
    extra = []
    fams = [
        (dT, {t: [base.q[x][x + t] for x in range(n) if 0 <= x + t < n] for t in base.oT}),
        (dS, {s: [base.q[x][s - x] for x in range(n) if 0 <= s - x < n] for s in base.oS}),
    ]
    for df, fam in fams:
        if df <= 0:
            continue
        reps = []
        for qs in fam.values():
            if len(qs) <= 1:
                continue
            ub = min(df + 2, len(qs))
            with ITotalizer(lits=qs, ubound=ub, top_id=top) as tot:
                top = max(top, tot.top_id)
                extra.extend(tot.cnf.clauses)
                if df + 1 < len(tot.rhs):
                    extra.append([-tot.rhs[df + 1]])  # c(line) <= 1 + df
                if len(tot.rhs) >= 2:
                    reps.append(tot.rhs[1])  # true iff c(line) >= 2
        if reps and df < len(reps):
            with ITotalizer(lits=reps, ubound=df + 1, top_id=top) as tot:
                top = max(top, tot.top_id)
                extra.extend(tot.cnf.clauses)
                extra.append([-tot.rhs[df]])  # at most df lines have >= 2 queens
    return extra, top


def build_q59_diagrep(n, case, cube="", *, orthodox_excluded=False, use_colour=True):
    """Build build_q59 DIMACS extended with diag_repeat_clauses."""
    base, data, _ = build_q59(
        n, case, cube, orthodox_excluded=orthodox_excluded, use_colour=use_colour
    )
    head, body = data.split(b"\n", 1)
    top, ncls = map(int, head.split()[2:])
    extra, new_top = diag_repeat_clauses(base, case, top)
    suffix = "".join(" ".join(map(str, cl)) + " 0\n" for cl in extra).encode()
    out = f"p cnf {new_top} {ncls + len(extra)}\n".encode() + body + suffix
    return base, out, sha256(out).hexdigest()
