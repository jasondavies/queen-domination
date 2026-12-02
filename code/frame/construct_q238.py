"""Reconstruct ordinary and independent Q238 covers by matching half-turn pairs.

The specified line sets and fixed queens are constructive choices. Once they
are fixed, the remaining positive absolute labels form an exact-cover problem.
Every emitted solution is checked on the original board.
"""

import argparse
from collections import Counter, defaultdict
from functools import reduce
import json
from math import gcd

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

from check_even_monochromatic_orders import diagonal_groups
from geom import dominated, lines


def problem(independent):
    if independent:
        # Map to the board by (x,y) -> (119+2x,119+2y), then add (0,0).
        coords = range(-59, 60)
        odd = set(range(-91, 92, 2))
        even = set(range(-24, 25, 2))
        differences = odd | (even - {0}) | {-100, 38, 62}
        sums = odd | even | {-92, 92}
        fixed = [(-56,-19), (-37,25), (-31,-6), (-19,19), (0,-25),
                 (19,6), (31,44), (37,0), (56,-44)]
    else:
        # Map to the board by (x,y) -> (118+x,118+y).
        coords = range(-117, 120, 2)
        groups = diagonal_groups(119, 69, 1)
        differences = [t for ts, _, _ in groups for t in ts]
        sums = [s for _, ss, extra in groups for s in (*ss, extra)]
        fixed = [(59,59), (119,-35), (-11,119), (-59,95), (-71,35), (11,-95),
                 (71,-59), (-63,51), (-57,-51), (57,-57), (63,57)]

    residual = [Counter(axis) for axis in (coords, coords, differences, sums)]
    for x, y in fixed:
        for axis, label in zip(residual, (x, y, y-x, x+y)):
            axis[label] -= 1
    for axis in residual:
        assert axis[0] == 0
        assert all(axis[v] == axis[-v] and axis[v] in (0, 1) for v in axis)
    return fixed, [set(axis.elements()) for axis in residual]


def shifted_costs(axes, pairs, independent):
    """Derive small weighted equalities from |x|+|y| = max(|y-x|, |x+y|)."""
    columns, rows, differences, sums = axes
    shifts = [(0,0), (-1,1), (1,1), (0,2), (2,0), (-2,0), (3,0), (0,3),
              (2,2), (-2,2)] if not independent else [(0,0), (-1,-1), (-1,1),
                                                       (1,1), (0,1), (1,0)]
    modulus = 2 if independent else 4
    for h, g in shifts:
        target = -sum(abs(x-h) for x in columns) - sum(abs(y-g) for y in rows)
        medians = {}
        for r in sorted({t % modulus for t in differences}):
            residues = r if independent else (r+2) % 4
            ts = [abs(t-g+h) for t in differences if t % modulus == r]
            ss = [abs(s-g-h) for s in sums if s % modulus == residues]
            assert len(ts) == len(ss)
            values = sorted(ts+ss)
            medians[r] = values[len(ts)]
            target += sum(values[len(ts):])
        assert target >= 0
        if target > (100 if independent else 40):
            continue
        weights = []
        for x, y in pairs:
            cost = 0
            for t, s in ((y-x, x+y), (x-y, -x-y)):
                u, v = abs(t-g+h), abs(s-g-h)
                m = medians[t % modulus]
                cost += m + max(0, u-m) + max(0, v-m) - max(u, v)
            weights.append(cost)
        yield weights, target


def construct(independent):
    fixed, axes = problem(independent)
    xs, ys, ts, ss = axes
    pairs = [(x, y) for x in sorted(xs) if x > 0 for ab in sorted(v for v in ys if v > 0)
             for y in (ab, -ab) if y-x in ts and x+y in ss]
    cuts = list(shifted_costs(axes, pairs, independent))
    keep = [i for i in range(len(pairs)) if all(ws[i] <= target for ws, target in cuts)]
    pool = IDPool(start_from=len(keep)+1)
    clauses = []
    by_line = defaultdict(list)
    for variable, i in enumerate(keep, 1):
        x, y = pairs[i]
        for j, v in enumerate((x, y, y-x, x+y)):
            by_line[j, abs(v)].append(variable)
    for j, axis in enumerate(axes):
        for v in sorted(s for s in axis if s > 0):
            clauses.extend(CardEnc.equals(by_line[j, v], 1, vpool=pool, encoding=EncType.seqcounter))
    for weights, target in cuts:
        unit = reduce(gcd, (weights[i] for i in keep), target) or 1
        occurrences = [variable for variable, i in enumerate(keep, 1)
                       for _ in range(weights[i]//unit)]
        clauses.extend(CardEnc.equals(occurrences, target//unit, vpool=pool,
                                      encoding=EncType.seqcounter))
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        if not solver.solve():
            raise RuntimeError('Fixed construction has no completion')
        for literal in solver.get_model():
            if 1 <= literal <= len(keep):
                x, y = pairs[keep[literal-1]]
                fixed.extend([(x, y), (-x, -y)])
    if independent:
        queens = [(0, 0)] + [(119+2*x, 119+2*y) for x, y in fixed]
        assert len(queens) == 120 and all(len(axis) == 120 for axis in lines(queens))
    else:
        queens = [(118+x, 118+y) for x, y in fixed]
        assert len(queens) == 119
    assert dominated(238, queens)
    return sorted(queens)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent', action='store_true')
    print(json.dumps(construct(parser.parse_args().independent)))
