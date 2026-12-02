"""Check the finite part of the monochromatic half-size classification.

Weakley, doi:10.37236/10617, Proposition 13 and Theorems 17-18, gives the
permutation and diagonal profiles below. For 4 | n he settles the question.
Kong, arXiv:2609.01513v2, Theorem 2.3, excludes orthodox half-size covers
above 400000. Every monochromatic half-size cover is orthodox by Prop. 13.

For each intervening arithmetic candidate, weigh its required lines using
Kong's Lemma 5.1 / Appendix A. A regular queen uses two short or two long
diagonals, as its odd coordinates give opposite sum/difference residues mod 4.
The two exceptional sum occurrences get their own per-queen lower bounds.
For n=870 an explicit integer dual covers all four line families directly.

Uses Python's standard library. Run without -O to enable the assertions.
"""

from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

from check_q238_witness import WITNESS, check_board


TARGET = 1_000_000
# Knot abscissae in thousandths of the common coordinate scale.
ROW = (tuple(range(0, 1001, 25)), (
    500000, 500000, 489602, 479203, 458405, 437608, 406411, 375215, 333620,
    292025, 240031, 188037, 157078, 128899, 103500, 80880, 61041, 43981,
    29702, 18202, 9482, 3541, 381, 0, 2400, 7579, 15538, 26277, 39796,
    56094, 75173, 103277, 131382, 149087, 179285, 212263, 248020, 286558,
    327875, 371972, 418849,
))
SHORT = ((*range(0, 401, 25), 424), (
    0, 0, 5200, 10399, 20798, 31197, 46795, 62393, 83191, 103988, 129985,
    155982, 187179, 218375, 254771, 291167, 332762, 372693,
))
LONG = ((*range(0, 1576, 25), 1578), (
    781301, 781301, 778521, 775742, 770182, 764622, 756283, 747943, 736824,
    725704, 711805, 697906, 681227, 664548, 645089, 625630, 603391, 581152,
    556133, 531115, 503316, 475518, 444939, 414361, 381003, 347645, 311507,
    275369, 250918, 231666, 212414, 198362, 184310, 175457, 166604, 162951,
    159298, 170797, 182297, 191017, 199737, 205678, 211618, 214778, 217939,
    218319, 218700, 216300, 213901, 208722, 203543, 195584, 187625, 176886,
    166147, 152628, 139109, 122811, 106512, 87434, 68355, 46497, 24639, 0, 0,
))


def interpolate(curve, argument, denominator, *, rounded):
    """Evaluate the curve at argument/denominator in thousandths."""
    knots, values = curve
    assert 0 <= argument <= knots[-1] * denominator
    i = min(bisect_right(knots, argument // denominator) - 1, len(knots) - 2)
    offset = argument - knots[i] * denominator
    rise = offset * (values[i + 1] - values[i])
    run = (knots[i + 1] - knots[i]) * denominator
    return values[i] + (-(-rise // run) if rounded else Fraction(rise, run))


def check_pointwise_weights():
    """Check all vertices of the piecewise affine inequality x >= y >= 0."""
    for diagonal in (SHORT, LONG):
        lines = [(a, b, u) for a, b, curve in (
            (1, 0, ROW), (0, 1, ROW), (1, -1, diagonal), (1, 1, diagonal)
        ) for u in curve[0]]
        for (a, b, u), (c, d, v) in combinations(lines, 2):
            det = a*d - b*c
            if det == 0:
                continue
            x, y = (u*d-b*v) * det, (a*v-u*c) * det
            den = det*det
            if 0 <= y <= x <= 1000*den and x+y <= diagonal[0][-1]*den:
                cost = sum(interpolate(curve, arg, den, rounded=False)
                           for curve, arg in ((ROW, x), (ROW, y),
                                              (diagonal, x-y), (diagonal, x+y)))
                assert cost >= TARGET


def candidates():
    for k in range(3, 200001, 2):
        total = k * (k*k + 2) // 3
        # 1 <= total - (k-1)*e^2 <= k^2, with both e and d odd.
        lo = isqrt((total - k*k - 1) // (k-1)) + 1
        hi = isqrt((total - 1) // (k-1))
        for e in range(lo | 1, hi+1, 2):
            d2 = total - (k-1)*e*e
            d = isqrt(d2)
            if d % 2 and d*d == d2:
                yield k, e, d


def diagonal_groups(k, e, d):
    """Each entry gives required differences, required sums and one excess sum."""
    groups = []
    for radius in (k-e, k+e):
        # Weakley's s_i = radius, and d_(2-i) = radius+2.
        diffs = range(2-radius, radius+2, 4)
        sums = range(4-radius, radius, 4)
        extra, = (s for s in (k-d, k+d) if s % 4 == radius % 4)
        assert len(diffs) == len(sums)+1
        groups.append((diffs, sums, extra))
    assert sum(len(diffs) for diffs, _, _ in groups) == k
    return groups


def weight_margin(k, groups, center):
    """Negative means total available weight falls short of required weight."""
    coords = range(2-k, k+1, 2)
    scale = max(abs(x-center) for x in (coords[0], coords[-1]))
    for (diffs, sums, _), curve in zip(groups, (SHORT, LONG)):
        radius = max([abs(t) for t in diffs] + [abs(s-2*center) for s in sums])
        scale = max(scale, -(-radius * 1000 // curve[0][-1]))

    def weight(curve, index):
        return interpolate(curve, abs(index)*1000, scale, rounded=True)

    available = 2 * sum(weight(ROW, x-center) for x in coords)
    required = (k-2)*TARGET
    for (diffs, sums, extra), curve in zip(groups, (SHORT, LONG)):
        available += sum(weight(curve, t) for t in diffs)
        available += sum(weight(curve, s-2*center) for s in sums)
        # Count each exceptional queen's two orthogonals and its difference.
        costs = []
        for t in diffs:
            x, y = (extra-t)//2, (extra+t)//2
            if x in coords and y in coords:
                costs.append(weight(ROW, x-center) + weight(ROW, y-center)
                             + weight(curve, t))
        if not costs:
            return -1
        required += min(costs)
    return available - required


def check_870_dual(k, groups):
    # One slot per occurrence, even if an excess sum duplicates a required sum.
    path = Path(__file__).resolve().parents[2] / 'data/frame/q870_monochromatic_line_weights.txt'
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line and not line.startswith('#')]
    coords = range(2-k, k+1, 2)
    diffs = sorted(t for ts, _, _ in groups for t in ts)
    sums = [(s, False) for _, required, _ in groups for s in required]
    sums.extend((extra, True) for _, _, extra in groups)
    sums.sort()
    labels = (coords, coords, diffs, sums)
    assert len(rows) == k and all(len(row) == 4 for row in rows)
    assert all(len(set(axis)) == k for axis in labels)
    wx, wy, wt, ws = (dict(zip(axis, col)) for axis, col in zip(labels, zip(*rows)))
    for t in diffs:
        for s, exceptional in sums:
            x, y = (s-t)//2, (s+t)//2
            if x in wx and y in wy:
                assert wx[x] + wy[y] + wt[t] + ws[s, exceptional] >= 0
    # Every slot must be used once. Summing over a placement is contradictory.
    total = sum(map(sum, rows))
    assert total == -22547


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to check all proof assertions')
    check_pointwise_weights()
    profiles = list(candidates())
    assert len(profiles) == 57
    survivors = []
    for k, e, d in profiles:
        groups = diagonal_groups(k, e, d)
        if 2*k == 870:
            check_870_dual(k, groups)
            continue
        # Translating both coordinates by one sharpens the estimate for Q726.
        center = 1 if 2*k == 726 else 0
        if weight_margin(k, groups, center) >= 0:
            survivors.append(2*k)
    assert survivors == [6, 10, 18, 30, 38, 130, 238]
    # At 38 the only arithmetic candidate has d=e, hence is independent
    # (Weakley, discussion following Prop. 19); Prop. 19 excludes that case.
    # Weakley supplies the other known small orders and handles 4 | n.
    queens = [tuple(q) for q in json.loads(WITNESS.read_text())['set_col_row']]
    check_board(238, queens, 119)
    assert len({(x+y) % 2 for x, y in queens}) == 1
    print('57 arithmetic profiles. Line-weight survivors:', *survivors)
    print('Complete even monochromatic half-size list: 2 4 6 10 12 18 30 130 238.')


if __name__ == '__main__':
    main()
