"""Exact diagonal-moment exclusion for odd-line monochromatic covers on any even board Q_(2k).

Generalises even_monochromatic_moments.py (pinned for Q_66, n = 4m + 2) to all even
boards n = 2k >= 4 (both k odd and k even, covering Q_68, Q_70, etc.) without
modifying any pinned Q_35-Q_66 files.

For any k-queen dominating set D of Q_(2k) occupying all k odd rows and all k odd
columns (oR = oC = O = {1, 3, ..., 2k - 1}):
  1. D forms a k x k permutation on O x O, leaving E = {0, 2, ..., 2k - 2} empty.
     Its difference and sum diagonal multisets T, S (each of size k) satisfy:
       sum(T) = 0,
       sum(S) = 2 * sum(O) = 2 * k^2,
       sum(t^2 : t in T) + sum(s^2 : s in S) = 4 * sum(o^2 : o in O).
  2. Since S_all = {2, 4, ..., 4k - 2} omits 0, the corner (0, 0) in E x E forces
     0 in T. For each residue r in {0, 2} mod 4, let A_r be the missing difference
     diagonals in E - E congruent to r (mod 4) and m_r = min{|t| : t in A_r} (or
     max_r + 4 if A_r is empty; m_0 >= 4). Then every t in E - E with t = r (mod 4)
     and |t| < m_r must lie in T, and every s in E + E with s = r (mod 4) and
     m_r <= s <= 4k - 4 - m_r must lie in S.
  3. Exact counting gives |T_req| + |S_req| in {2k - 2, 2k - 1}, so the remainders
     T_extra = T \\ T_req and S_extra = S \\ S_req satisfy |T_extra| + |S_extra| <= 2
     with sum(T_extra) = 0 and exact targets for sum(S_extra) and second moments.

For both Q_68 (k = 34) and Q_70 (k = 35), exhaustive exact-integer enumeration finds
zero moment-compatible multisets (for any diagonal deficits dT, dS), justifying the
single 2k-literal clause forbidding oR = oC = O on frame (0, 1, 0, 1).
"""
from hashlib import sha256
from math import isqrt

from even_enc_opt import build_even_opt


def _extra_sums(count, total, squares, allowed):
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


def odd_line_moment_keys_even(n):
    """Return all moment-compatible (m0, m2, dT, dS, T_extra, S_extra) keys for Q_n (n even >= 4)."""
    if n < 4 or n % 2 != 0:
        raise ValueError(f"expected even n >= 4, got {n}")
    k = n // 2
    O = list(range(1, n, 2))
    S1_tot = 2 * sum(O)
    R2_tot = 4 * sum(o * o for o in O)
    all_T = set(range(-(n - 2), n - 1, 2))
    all_S = set(range(2, 2 * n - 1, 2))

    max_r0 = (n - 2) if (n - 2) % 4 == 0 else (n - 4)
    max_r2 = (n - 2) if (n - 2) % 4 == 2 else (n - 4)
    keys = []
    for m0 in range(4, max_r0 + 5, 4):
        T_req_0 = [t for t in all_T if t % 4 == 0 and abs(t) < m0]
        S_req_0 = [s for s in all_S if s % 4 == 0 and m0 <= s <= 4 * k - 4 - m0]
        for m2 in range(2, max_r2 + 5, 4):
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


def verify_odd_line_excluded_even(n):
    """Assert Q_n (even n >= 4) has zero odd-line monochromatic k-queen moment keys."""
    keys = odd_line_moment_keys_even(n)
    if keys:
        raise AssertionError(f"Q{n} has {len(keys)} odd-line moment keys: {keys[:3]}")
    return True


def verify_odd_line_excluded_bruteforce(n):
    """Independent naive brute-force verification (no _extra_sums) for even Q_n."""
    assert n >= 4 and n % 2 == 0
    k = n // 2
    O = list(range(1, n, 2))
    target_S1 = 2 * sum(O)
    target_2 = 4 * sum(o * o for o in O)
    all_T = list(range(-(n - 2), n - 1, 2))
    all_S = list(range(2, 2 * n - 1, 2))
    max_r0 = (n - 2) if (n - 2) % 4 == 0 else (n - 4)
    max_r2 = (n - 2) if (n - 2) % 4 == 2 else (n - 4)
    for m0 in range(4, max_r0 + 5, 4):
        for m2 in range(2, max_r2 + 5, 4):
            T_req = [t for t in all_T if (t % 4 == 0 and abs(t) < m0) or (t % 4 == 2 and abs(t) < m2)]
            S_req = [s for s in all_S if (s % 4 == 0 and m0 <= s <= 2 * n - 4 - m0) or (s % 4 == 2 and m2 <= s <= 2 * n - 4 - m2)]
            rT, rS = k - len(T_req), k - len(S_req)
            if rT < 0 or rS < 0:
                continue
            assert rT + rS <= 2
            t_opts = [()] if rT == 0 else ([(0,)] if rT == 1 else [(-t, t) for t in range(0, n - 1, 2)])
            if rS == 0:
                s_opts = [()]
            elif rS == 1:
                s_opts = [(s,) for s in all_S]
            else:
                s_opts = [(s1, s2) for i, s1 in enumerate(all_S) for s2 in all_S[i:]]
            base_S1 = sum(S_req)
            base_2 = sum(t * t for t in T_req) + sum(s * s for s in S_req)
            for te in t_opts:
                t2 = sum(t * t for t in te)
                for se in s_opts:
                    if base_S1 + sum(se) == target_S1 and base_2 + t2 + sum(s * s for s in se) == target_2:
                        raise AssertionError(f"Q{n} moment hit: m=({m0},{m2}) te={te} se={se}")
    return True


def build_even_no_odd_perm_any(n, case, cube="", *, use_colour="auto"):
    """Build build_even_opt DIMACS extended with the single clause forbidding oR = oC = odd."""
    verify_odd_line_excluded_even(n)
    base, data, _ = build_even_opt(n, case, cube, use_colour=use_colour)
    head, body = data.split(b"\n", 1)
    top, ncls = map(int, head.split()[2:])
    forbid = [-base.oR[i] for i in range(1, n, 2)] + [-base.oC[i] for i in range(1, n, 2)]
    clause_bytes = (" ".join(map(str, forbid)) + " 0\n").encode()
    out = f"p cnf {top} {ncls + 1}\n".encode() + body + clause_bytes
    return base, out, sha256(out).hexdigest()


if __name__ == "__main__":
    import sys
    ns = [int(a) for a in sys.argv[1:]] or [4, 6, 8, 10, 12, 14, 16, 30, 66, 68, 70]
    for n in ns:
        ks = odd_line_moment_keys_even(n)
        print(f"Q{n:2d} (k={n//2:2d}): {len(ks)} odd-line moment keys" + (f" -> {ks[:2]}" if ks else ""))
