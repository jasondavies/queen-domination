"""Exact diagonal-moment exclusion for odd-line monochromatic covers on Q_(2k) (k odd).

Suppose n = 2k with k odd, and D is a k-queen dominating set of Q_n occupying all k
odd rows and all k odd columns: oR = oC = O = {1, 3, ..., n - 1}. Then:

  1. D forms a k x k permutation on O x O, leaving E = {0, 2, ..., n - 2} empty in
     both rows and columns. Its difference and sum diagonal multisets T, S (each of
     size k) satisfy the exact integer moment identities:
       sum(T) = 0,
       sum(S) = 2 * sum(O) = 2 * k^2,
       sum(t^2 : t in T) + sum(s^2 : s in S) = 4 * sum(o^2 : o in O).

  2. Every square (x, y) in E x E must lie on a diagonal in T or S. Since x, y in O
     implies x + y >= 2, S cannot contain 0, so (0, 0) in E x E forces 0 in T.
     For each residue r in {0, 2} mod 4, let A_r = {t in E - E : t = r (mod 4), t not in T}
     and let m_r = min{|t| : t in A_r} (or 2k + 2 - r if A_r is empty; note m_0 >= 4).
     Then:
       - T_req,r = {t in E - E : t = r (mod 4), |t| < m_r} must lie in T (each >= 1),
       - S_req,r = {s in E + E : s = r (mod 4), m_r <= s <= 4k - 4 - m_r} must lie in S
         (each >= 1), because for t* in A_r with |t*| = m_r every such s yields a square
         ((s - t*)/2, (s + t*)/2) in E x E with y - x = t* not in T and x + y = s.

  3. Exact counting gives |T_req| + |S_req| in {2k - 2, 2k - 1}, so the remainder
     multisets T_extra = T \\ T_req and S_extra = S \\ S_req satisfy
       |T_extra| >= 0,  |S_extra| >= 0,  |T_extra| + |S_extra| <= 2,
     with sum(T_extra) = 0 (since T_req is symmetric about 0) and exact targets for
     sum(S_extra) and sum(T_extra^2) + sum(S_extra^2).

For n = 66 (k = 33), exhaustive exact-integer enumeration over all (m_0, m_2) finds
zero moment-compatible multisets (for any diagonal deficits dT, dS). Hence no 33-queen
cover of Q_66 can occupy all 33 odd rows and all 33 odd columns, justifying the single
66-literal clause forbidding (oR = oC = O) on frame (0, 1, 0, 1).
"""
from hashlib import sha256
from math import isqrt

from even_enc_opt import build_even_opt


def _extra_sums(count, total, squares, allowed):
    """All sorted tuples of `count` elements from `allowed` with exact sum & sum-of-squares."""
    if count == 0:
        if total == 0 and squares == 0:
            yield ()
        return
    if count == 1:
        if total in allowed and total * total == squares:
            yield (total,)
        return
    if count == 2:
        disc = 2 * squares - total * total
        if disc < 0:
            return
        root = isqrt(disc)
        if root * root != disc or (total - root) % 2 != 0:
            return
        lo = (total - root) // 2
        hi = total - lo
        if lo in allowed and hi in allowed:
            yield (lo, hi)
        return
    raise ValueError(f"unexpected remainder count {count}")


def odd_line_moment_keys(n):
    """Return all moment-compatible (m0, m2, dT, dS, T_extra, S_extra) keys for Q_n (n=4m+2)."""
    if n < 2 or n % 4 != 2:
        raise ValueError(f"expected n = 2 mod 4, got {n}")
    k = n // 2
    O = list(range(1, n, 2))
    S1_tot = 2 * sum(O)
    R2_tot = 4 * sum(o * o for o in O)
    all_T = set(range(-(n - 2), n - 1, 2))
    all_S = set(range(2, 2 * n - 1, 2))

    keys = []
    # 2k - 2 == 0 (mod 4) since k is odd; m0 = 2k + 2 represents A_0 = empty,
    # m2 = 2k represents A_2 = empty.
    for m0 in range(4, 2 * k + 3, 4):
        T_req_0 = [t for t in all_T if t % 4 == 0 and abs(t) < m0]
        S_req_0 = [s for s in all_S if s % 4 == 0 and m0 <= s <= 4 * k - 4 - m0]
        for m2 in range(2, 2 * k + 1, 4):
            T_req_2 = [t for t in all_T if t % 4 == 2 and abs(t) < m2]
            S_req_2 = [s for s in all_S if s % 4 == 2 and m2 <= s <= 4 * k - 4 - m2]
            T_req = T_req_0 + T_req_2
            S_req = S_req_0 + S_req_2
            if len(T_req) > k or len(S_req) > k:
                continue
            rem_T = k - len(T_req)
            rem_S = k - len(S_req)
            assert rem_T + rem_S <= 2, f"unexpected remainder {rem_T}+{rem_S} for n={n}, m=({m0},{m2})"
            need_S1 = S1_tot - sum(S_req)
            need_2 = R2_tot - sum(t * t for t in T_req) - sum(s * s for s in S_req)

            if rem_T == 0:
                t_cands = [()]
            elif rem_T == 1:
                t_cands = [(0,)]
            else:
                t_cands = [(-t, t) for t in range(0, n - 1, 2)]

            for te in t_cands:
                rem_s2 = need_2 - sum(t * t for t in te)
                if rem_s2 < 0:
                    continue
                for se in _extra_sums(rem_S, need_S1, rem_s2, all_S):
                    dT = k - len(set(T_req) | set(te))
                    dS = k - len(set(S_req) | set(se))
                    keys.append((m0, m2, dT, dS, te, se))
    return keys


def verify_odd_line_excluded(n):
    """Assert that Q_n (n = 4m + 2) has zero odd-line monochromatic k-queen moment keys."""
    keys = odd_line_moment_keys(n)
    if keys:
        raise AssertionError(f"Q{n} has {len(keys)} odd-line moment keys: {keys[:3]}")
    return True


def build_even_no_odd_perm(n, case, cube="", *, use_colour="auto"):
    """Build build_even_opt DIMACS extended with the single clause forbidding oR = oC = odd.

    Sound whenever verify_odd_line_excluded(n) holds (checked before adding the clause).
    """
    verify_odd_line_excluded(n)
    base, data, _ = build_even_opt(n, case, cube, use_colour=use_colour)
    head, body = data.split(b"\n", 1)
    top, ncls = map(int, head.split()[2:])
    forbid = [-base.oR[i] for i in range(1, n, 2)] + [-base.oC[i] for i in range(1, n, 2)]
    clause_bytes = (" ".join(map(str, forbid)) + " 0\n").encode()
    out = f"p cnf {top} {ncls + 1}\n".encode() + body + clause_bytes
    return base, out, sha256(out).hexdigest()


if __name__ == "__main__":
    import sys
    ns = [int(a) for a in sys.argv[1:]] or [6, 10, 14, 18, 22, 26, 30, 42, 46, 66]
    for n in ns:
        ks = odd_line_moment_keys(n)
        print(f"Q{n:2d} (k={n//2:2d}): {len(ks)} odd-line moment keys" + (f" -> {ks[:3]}" if ks else ""))
