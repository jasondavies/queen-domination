"""Enumerate and optionally certify the concentric (15,18) cases at Q130.

Run with the repository venv.  Certification also uses the two binaries
installed by scripts/get_tools.sh.  See paper/q130-concentric.md.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[2] / 'tools'


def label_sets(a):
    """List possible seven positive diagonal magnitudes, in units of four."""
    for sides in combinations(range(1, (a + 1) // 2), 7):
        # The positive interior coordinates are 2(a-2i).  The corner and
        # each such coordinate force either i or a-i into the label set.
        choices = [(i, a - i) for i in sides]
        possible = set(sides) | {a - i for i in sides}
        requirements = [{j - i, a - i - j} for i, j in combinations(sides, 2)]
        if any(possible.isdisjoint(pair) for pair in requirements):
            continue
        for selected in product(*choices):
            labels = set(selected)
            if all(not labels.isdisjoint(pair) for pair in requirements):
                yield tuple(sorted(labels))


def concentric_shapes():
    radii = defaultdict(list)
    for a in range(15, 33):
        for labels in label_sets(a):
            radii[labels].append(a)
    for labels, options in sorted(radii.items()):
        for b, a in combinations(options, 2):
            if (a - b) % 2:
                yield a, b, labels


def matching(edges):
    neighbors = defaultdict(list)
    for left, right in sorted(edges):
        neighbors[left].append(right)
    mate = {}

    def augment(left, seen):
        for right in neighbors[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in mate or augment(mate[right], seen):
                mate[right] = left
                return True
        return False

    return sum(augment(left, set()) for left in neighbors)


def coordinates(a, labels):
    return sorted({sign * (2 * a - 4 * j) for j in (0, *labels)
                   for sign in (-1, 1)})


def remaining(shapes):
    for a, b, labels in shapes:
        outer = coordinates(a, labels)
        inner = coordinates(b, labels)
        low = set(outer + inner)
        core = {sign * 4 * j for j in (0, *labels) for sign in (-1, 1)}
        intersections = {((s - d) // 2, (s + d) // 2) for d in core for s in core}
        if matching({(x, y) for x, y in intersections if x not in low and y not in low}) < 7:
            continue
        edges = {(y - x, y + x) for xs, ys in ((outer, inner), (inner, outer))
                 for x in xs for y in ys}
        if matching(edges) <= 36:
            yield a, b, labels


def formula(shape):
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool

    a, b, labels = shape
    low = set(coordinates(a, labels) + coordinates(b, labels))
    core = {sign * 4 * j for j in (0, *labels) for sign in (-1, 1)}
    bound = 129 - 2 * a
    high = range(-bound, bound + 1, 2)
    values = [u for u in range(-bound, bound + 1) if u not in low]
    pool, cnf = IDPool(), CNF()

    def at_most(literals, k):
        if len(literals) > k:
            encoding = EncType.ladder if k == 1 else EncType.totalizer
            cnf.extend(CardEnc.atmost(literals, k, vpool=pool, encoding=encoding).clauses)

    def at_least(literals, k):
        cnf.extend(CardEnc.atleast(literals, k, vpool=pool, encoding=EncType.totalizer).clauses)

    def equals_or(out, inputs):
        cnf.append([-out, *inputs])
        cnf.extend([out, -v] for v in inputs)

    def line(family, index):
        return pool.id((family, index))

    def empty(axis, index):
        return pool.id(('empty', axis, index))

    def coverage(x, y, conditions):
        d, s = y - x, y + x
        if d in core or s in core:
            return
        available = [line(f, v) for f, v in (('D', d), ('S', s)) if v % 4]
        cnf.append([-v for v in conditions] + available)

    # Cover all empty-column/empty-row intersections. The low sets are
    # fixed. The high sets are subsets of the odd coordinates.
    for axis in ('x', 'y'):
        indicators = [empty(axis, v) for v in high]
        at_least(indicators, 33)
        at_most(indicators, 33)
        for r in (1, 3):
            at_least([empty(axis, v) for v in high if v % 4 == r], 16)
    for x in high:
        for y in high:
            coverage(x, y, [empty('x', x), empty('y', y)])
    for x in sorted(low):
        for y in sorted(low):
            coverage(x, y, [])
        for h in high:
            coverage(x, h, [empty('y', h)])
            coverage(h, x, [empty('x', h)])

    # Each occupied label has a queen. Core and minority occurrences
    # are distinct. Other majority labels may repeat.
    incident = defaultdict(list)
    for x in values:
        for y in values:
            d, s = y - x, y + x
            if any(v % 4 == 0 and v not in core for v in (d, s)):
                continue
            q = pool.id(('queen', x, y))
            for family, v in (('D', d), ('S', s), ('x', x), ('y', y)):
                incident[family, v].append(q)
    diag_range = range(-2 * bound, 2 * bound + 1)
    for family in ('D', 'S'):
        for r, maximum in ((1, 16), (2, 18), (3, 16)):
            at_most([line(family, v) for v in diag_range if v % 4 == r], maximum)
        for v in diag_range:
            if v % 4 == 0 and v not in core:
                continue
            occupied = line(family, v)
            queens = incident[family, v]
            equals_or(occupied, queens)
            if v in core:
                cnf.append([occupied])
            if v % 4 != 2:
                at_most(queens, 1)

    # Each axis has its own translation. Reflecting about the common
    # centre interchanges/negates diagonal families and preserves the core.
    for axis in ('x', 'y'):
        starts = range(-64, -2 * a + 1)
        offsets = {s: pool.id(('start', axis, s)) for s in starts}
        cnf.append(list(offsets.values()))
        at_most(list(offsets.values()), 1)
        for v in values:
            occupants = incident[axis, v].copy()
            if v % 2:
                occupants.append(empty(axis, v))
            on_board = pool.id(('on_board', axis, v))
            equals_or(on_board, [o for s, o in offsets.items() if s <= v < s + 130])
            equals_or(on_board, occupants)
            at_most(occupants, 1)
    return cnf


def certify(shape):
    a, b, labels = shape
    with TemporaryDirectory() as temporary:
        cnf = Path(temporary) / 'shape.cnf'
        proof = Path(temporary) / 'shape.drat'
        formula(shape).to_file(str(cnf))
        solved = subprocess.run([TOOLS / 'cadical', '-q', cnf, proof], capture_output=True)
        if solved.returncode != 20:
            raise RuntimeError(f'Expected UNSAT at {shape}, solver status {solved.returncode}')
        checked = subprocess.run([TOOLS / 'drat-trim', cnf, proof, '-w'], capture_output=True)
        if checked.returncode not in (0, 1) or b's VERIFIED' not in checked.stdout.splitlines():
            raise RuntimeError(f'Failed DRAT verification at {shape}')
    print(f'DRAT verified  a={a} b={b} K={labels}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certify', action='store_true')
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--radii', type=int, nargs=2, metavar=('A', 'B'),
                        help='restrict proof replay to these two half-radii')
    args = parser.parse_args()
    shapes = list(concentric_shapes())
    cases = list(remaining(shapes))
    print(f'{len(shapes)} concentric shapes, {len(cases)} after matching', flush=True)
    if (len(shapes), len(cases)) != (117, 39):
        raise RuntimeError('Unexpected geometric census')
    if args.radii:
        cases = [c for c in cases if c[:2] == tuple(args.radii)]
        if not cases:
            raise RuntimeError('No such pair of half-radii in the surviving cases')
    if args.certify:
        with ProcessPoolExecutor(max_workers=args.workers) as executor:
            list(executor.map(certify, cases))
        print(f'{len(cases)} formulas DRAT verified.')


if __name__ == '__main__':
    main()
