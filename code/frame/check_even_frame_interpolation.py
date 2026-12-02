"""Cross-check the restrictions in paper/even-frame-interpolation.md."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json
import lzma
from math import comb, prod
from pathlib import Path
from random import Random

from geom import dominated, lines, sym_maps


ODD_TWO = {(0, 2, 0, 0), (2, 0, 0, 0), (0, 0, 1, 1)}
EVEN_TWO = {(1, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)}
ODD_ONE = {(1, 0, 0, 0), (0, 1, 0, 0)}


def excluded(k, deficits):
    if k % 2:
        return deficits in ODD_TWO or deficits in ODD_ONE
    return deficits in EVEN_TWO


def functional(xs, ys, differences, sums):
    """Direct rational bivariate divided difference, without coefficient extraction."""
    xden = {x: prod(x-z for z in xs if x != z) for x in xs}
    yden = {y: prod(y-z for z in ys if y != z) for y in ys}
    return sum(Fraction(prod(y-x-t for t in differences) * prod(y+x-s for s in sums),
                        xden[x] * yden[y]) for x in xs for y in ys)


def check_second_moment(k, rng):
    # Directly interpolate on the full board, allowing arbitrary repeated labels.
    axis = range(1-2*k, 2*k, 2)
    placements = [rng.choices(axis, k=k) for _ in range(2)]
    us, vs = placements
    a, b = sum(us), sum(vs)
    c, d = sum(u*u for u in us), sum(v*v for v in vs)
    denominator = {z: prod(z-i for i in axis if z != i) for z in axis}
    lx = {z: Fraction(prod(z-u for u in us), denominator[z]) for z in axis}
    ly = {z: Fraction(prod(z-v for v in vs), denominator[z]) for z in axis}
    actual = sum(lx[x] * ly[y] * prod((y-v)**2-(x-u)**2 for u, v in zip(us, vs))
                 for x in axis if lx[x] for y in axis if ly[y])
    r = (k-1)//2
    expected = Fraction((-1)**r * comb(2*r, r), k+1)
    assert actual == expected * (k*(c-d) + (4*k+3)*(b*b-a*a))


def check_algebra():
    rng = Random(238)
    for k in range(2, 18):
        if k % 2:
            check_second_moment(k, rng)
        for dc, dt in ((1, 0), (0, 1)):
            for _ in range(4):
                xs, ys, ts, ss = [rng.sample(range(-3*k, 4*k), size)
                                  for size in (k+dc, k, k-dt, k)]
                if dc and k % 2:
                    i = (k+1)//2
                    expected = sum(xs) - Fraction(k+1, 2*k)*(sum(ss)-sum(ts))
                    factor = (-1)**i * comb(k, i)
                elif dc:
                    i = k//2
                    expected = sum(ys) - Fraction(sum(ss)+sum(ts), 2)
                    factor = (-1)**i * comb(k, i)
                elif k % 2:
                    i = (k-1)//2
                    expected = sum(xs)+sum(ys)-sum(ss)
                    factor = (-1)**i * comb(k-1, i)
                else:
                    i = k//2
                    expected = sum(xs)-sum(ys) + Fraction(k, k-1)*sum(ts)
                    factor = (-1)**i * comb(k-1, i)
                assert functional(xs, ys, ts, ss) == expected * factor
        for dr, dc, dt, ds in ODD_TWO | EVEN_TWO:
            if max(dr, dc, dt, ds) >= k:
                continue
            xs, ys, ts, ss = [rng.sample(range(-3*k, 4*k), size)
                              for size in (k+dc, k+dr, k-dt, k-ds)]
            value = functional(xs, ys, ts, ss)
            assert bool(value) == excluded(k, (dr, dc, dt, ds))


def check_column_graph(xs, ys, ts, ss, k):
    deltas = {abs(a-b) for a, b in combinations(ys, 2)}
    labels = {}
    for x, other in combinations(sorted(xs), 2):
        if other-x in deltas:
            continue
        assert len(ys) == len(ts) == len(ss) == k
        if k % 2:
            assert (other-x) % 4 == 2
        for v in (x, other):
            labels[v] = ({('+', y-v) for y in ys if y-v in ts}
                         | {('-', y+v) for y in ys if y+v in ss})
            assert len(labels[v]) == k
        assert labels[x].isdisjoint(labels[other])
    by_label = defaultdict(list)
    for x, label in labels.items():
        by_label[frozenset(label)].append(x)
    for label, columns in by_label.items():
        assert len(columns) <= (1 if k % 2 else 2)
        if len(columns) == 2:
            left, right = sorted(columns)
            assert {right+t for sign, t in label if sign == '+'} == {
                s-left for sign, s in label if sign == '-'}


def check_placement(n, placement):
    k = n//2
    assert len(placement) == k and dominated(n, placement)
    rows, cols, ts, ss = lines(placement)
    xs, ys = set(range(n))-cols, set(range(n))-rows
    deficits = tuple(k-len(axis) for axis in (rows, cols, ts, ss))
    assert not excluded(k, deficits)
    a = sum(x for x, _ in placement)
    b = sum(y for _, y in placement)
    h = k*(2*k-1)
    if deficits == (0, 1, 0, 0):
        assert k % 2 == 0 and 2*b == h
    if deficits == (0, 0, 1, 0):
        if k % 2:
            assert a+b == h
        else:
            duplicates = {t for t, count in Counter(y-x for x, y in placement).items()
                          if count > 1}
            assert a == b and duplicates == {0}
    check_column_graph(xs, ys, ts, ss, k)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('orders', nargs='*', type=int, help='even orders to census')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks')
    check_algebra()
    root = Path(__file__).resolve().parents[2] / 'data/frame/validation'
    count = 0
    for n in (4, 6, 10, 12, 18, 30):
        with lzma.open(root / f'v_{n}_{n//2}.jsonl.xz', 'rt') as f:
            for line in f:
                record = json.loads(line)
                if record.get('result') == 'SAT':
                    for transform in sym_maps(n):
                        check_placement(n, [transform(x, y) for x, y in record['model']])
                        count += 1
    print(f'Divided differences verified; {count} transformed archived placements verified.')
    if args.orders:
        from even_census import canonical_surviving_even
        for n in args.orders:
            if n < 4 or n % 2:
                parser.error('order must be even and at least 4')
            cases = canonical_surviving_even(n)
            dropped = sum(excluded(n//2, case[4:]) for case in cases)
            extra = 0
            if n//2 % 2:
                for case in cases:
                    w, h = n-1-sum(case[:2]), n-1-sum(case[2:4])
                    if w != h and max(w, h) % 4 != 2 and not excluded(n//2, case[4:]):
                        extra += 1
            print(f'Q{n}: {dropped} coefficient exclusions and {extra} additional '
                  f'span exclusions out of {len(cases)} canonical roots.')


if __name__ == '__main__':
    main()
