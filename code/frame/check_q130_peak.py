"""Replay the peak-square DRAT proofs at Q130 or another order of 2 modulo 32.

See paper/q130-peak.md for the necessary conditions encoded here.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool

TOOLS = Path(__file__).resolve().parents[2] / 'tools'


def formula(a, order=130, symmetry=None):
    """The largest residue class has h+1 coordinates and half-span 2a."""
    if order < 34 or order % 32 != 2 or symmetry not in (None, 'identical', 'shifted'):
        raise ValueError('expected an order of 2 modulo 32 and a valid axis symmetry')
    h = (order - 2) // 8
    if not h <= a <= 2 * h:
        raise ValueError('half-radius outside the possible board span')
    w = 2 * a
    bound = order - 1 - w
    coords = range(-bound, bound + 1)
    diagonals = range(-2 * bound, 2 * bound + 1)
    heavy = w % 4
    pool, cnf = IDPool(), CNF()

    def at_most(lits, k):
        if len(lits) > k:
            encoding = EncType.ladder if k == 1 else EncType.totalizer
            cnf.extend(CardEnc.atmost(lits, k, vpool=pool, encoding=encoding).clauses)

    def at_least(lits, k):
        cnf.extend(CardEnc.atleast(lits, k, vpool=pool, encoding=EncType.totalizer).clauses)

    def equivalent_or(flag, lits):
        cnf.append([-flag, *lits])
        cnf.extend([flag, -lit] for lit in lits)

    def empty(axis, i):
        return pool.id(('empty', axis, i))

    def on_board(axis, i):
        return pool.id(('board', axis, i))

    def line(family, i):
        return pool.id((family, i))

    starts_by_axis = {}
    for axis in ('x', 'y'):
        # Simultaneous reflection in both axes normalizes the column start.
        starts = range(1 - order // 2 if axis == 'x' else w - order + 1, 1 - w)
        offsets = {s: pool.id(('start', axis, s)) for s in starts}
        starts_by_axis[axis] = offsets
        cnf.append(list(offsets.values()))
        at_most(list(offsets.values()), 1)
        for v in coords:
            equivalent_or(on_board(axis, v), [o for s, o in offsets.items() if s <= v < s + order])
            cnf.append([-empty(axis, v), on_board(axis, v)])
            if v % 4 == heavy and abs(v) > w:
                cnf.append([-empty(axis, v)])
        for v in (-w, w):
            cnf.append([empty(axis, v)])
        for r in range(4):
            members = [v for v in coords if v % 4 == r and (r != heavy or abs(v) <= w)]
            lits = [empty(axis, v) for v in members]
            needed = h + 1 if r == heavy else h
            at_least(lits, needed)
            at_most(lits, needed)
            if r % 2:
                for i, u in enumerate(members):
                    for v in members[i + 1:]:
                        if v - u > 2 * w:
                            cnf.append([-empty(axis, u), -empty(axis, v)])

    if symmetry:
        sign = 1 if symmetry == 'identical' else -1
        for v in coords:
            col, row = empty('x', v), empty('y', sign * v)
            cnf.extend([[-col, row], [col, -row]])
        for start, flag in starts_by_axis['x'].items():
            # Reflection of both axes changes the shifted convention by two.
            allowed = (start,) if sign == 1 else (2 - order - start, -order - start)
            cnf.append([-flag, *[starts_by_axis['y'][v] for v in allowed if v in starts_by_axis['y']]])
        family = 'D' if sign == 1 else 'S'
        unpaired = []
        for v in range(1, 2 * bound + 1):
            u1, u2 = line(family, v), line(family, -v)
            exc = []
            if sign == -1 and v % 2 == 0:
                flag = pool.id(('unpaired', v))
                unpaired.append(flag)
                exc.append(flag)
            cnf.extend([[-u1, u2, *exc], [u1, -u2, *exc]])
        at_most(unpaired, 2)
    for r in range(heavy, w, 4):
        xs = [empty('x', v) for v in sorted({-r, r})]
        ys = [empty('y', v) for v in sorted({-r, r})]
        for left, right in ((xs, ys), (ys, xs)):
            for lit in left:
                cnf.append([-lit, *right])
            if len(left) == 2:
                for lit in right:
                    cnf.append([-left[0], -left[1], lit])
    cnf.append([line('D', 0)])

    incident = defaultdict(list)
    column_groups = defaultdict(list)
    for x in coords:
        for y in coords:
            d, s = y - x, y + x
            cnf.append([-empty('x', x), -empty('y', y), line('D', d), line('S', s)])
            queen = pool.id(('queen', x, y))
            for family, index in (('x', x), ('y', y), ('D', d), ('S', s)):
                incident[family, index].append(queen)
            column_groups[x, y % 4].append(queen)

    for axis in ('x', 'y'):
        for v in coords:
            occupants = [*incident[axis, v], empty(axis, v)]
            equivalent_or(on_board(axis, v), occupants)
            at_most(occupants, 1)

    for family in ('D', 'S'):
        for r in range(4):
            lits = [line(family, i) for i in diagonals if i % 4 == r]
            maximum = h + 1 if (family, r) in (('D', 0), ('S', 2)) else h
            at_most(lits, maximum)
            if r % 2 or (family, r) == ('D', 0):
                at_least(lits, maximum)
            if (family, r) == ('S', 0):
                at_least(lits, h - 1)
        for v in diagonals:
            queens = incident[family, v]
            equivalent_or(line(family, v), queens)
            if v % 2 or (family == 'D' and (v % 4 == 0 or symmetry == 'shifted')):
                at_most(queens, 1)

    # Count occurrences, including repeated majority lines. A column holds
    # at most one queen, so one flag per column and row residue suffices.
    groups = defaultdict(list)
    for (x, j), queens in column_groups.items():
        flag = pool.id(('row_residue', x, j))
        equivalent_or(flag, queens)
        groups['D', (j - x) % 4].append(flag)
        groups['S', (j + x) % 4].append(flag)
        groups['parities', (x % 2, j % 2)].append(flag)
    for key, flags in groups.items():
        if key[0] in ('D', 'S') and key[1] % 2:
            continue
        count = h + 1 if key in (('D', 0), ('S', 2), ('parities', (1, 1))) else h
        at_most(flags, count)
        at_least(flags, count)

    # Each of the four (h+1)-by-h grids has exactly 2h available lines.
    for axis, other in (('x', 'y'), ('y', 'x')):
        for r in (1, 3):
            pairs = []
            for v in coords:
                if v % 4 != r or v + 2 * w not in coords:
                    continue
                both = pool.id(('endpoints', other, v))
                left, right = empty(other, v), empty(other, v + 2 * w)
                cnf.extend([[-both, left], [-both, right], [both, -left, -right]])
                pairs.append((both, v))
            equal_span = pool.id(('equal_span', other, r))
            equivalent_or(equal_span, [flag for flag, v in pairs])
            missing = []
            for family in ('D', 'S'):
                residue = (r + heavy) % 4
                if family == 'D':
                    residue = ((r - heavy) if axis == 'x' else (heavy - r)) % 4
                for z in diagonals:
                    if z % 4 != residue:
                        continue
                    sign = -1 if family == 'D' and axis == 'y' else 1
                    ends = [sign * z - w, sign * z + w]
                    miss = pool.id(('miss', axis, family, z))
                    cnf.append([-line(family, z), miss, *[empty(other, u) for u in ends if u in coords]])
                    cnf.append([-miss, equal_span])
                    missing.append(miss)
                    for flag, v in pairs:
                        # This diagonal must hit an extreme line of the
                        # shorter-cardinality axis if its span equals 2w.
                        if family == 'S':
                            points = [z - v, z - v - 2 * w]
                        elif axis == 'x':
                            points = [v - z, v + 2 * w - z]
                        else:
                            points = [v + z, v + 2 * w + z]
                        targets = [empty(axis, u) for u in points if abs(u) <= w and u % 4 == heavy]
                        cnf.append([-line(family, z), -flag, *targets])
            at_most(missing, 2)
            for v in coords:
                if v % 4 != r:
                    continue
                for h in (-w, w):
                    x, y = (h, v) if axis == 'x' else (v, h)
                    cnf.append([equal_span, -empty(other, v), -line('D', y - x), -line('S', y + x)])
    if order == 130 and a in (30, 31):
        from q130_peak_cyclic import cyclic_masks, exclude_terminal

        records, masks = cyclic_masks(a)
        selectors = []
        for mask in masks:
            chosen = pool.id()
            selectors.append(chosen)
            for axis in ('x', 'y'):
                for v in range(-w, w + 1, 4):
                    if not (mask >> (((v + w) // 4) % a)) & 1:
                        cnf.append([-chosen, -empty(axis, v)])
            # Every strict low axis has a shift set containing the same
            # 16 heavy displacements. Its intersection with mask has size >=16.
            low_masks = set()
            for normalized, shifts in records:
                if (shifts & mask).bit_count() >= 16:
                    for offset in range(a):
                        low_masks.add(((normalized << offset) | (normalized >> (a - offset))) % (1 << a))
            for axis in ('x', 'y'):
                for r in (1, 3):
                    choices = []
                    for low_mask in sorted(low_masks):
                        flag = pool.id()
                        choices.append(flag)
                        for v in coords:
                            if v % 4 == r and not (low_mask >> (((v - r) // 4) % a)) & 1:
                                cnf.append([-flag, -empty(axis, v)])
                    cnf.append([-chosen, pool.id(('equal_span', axis, r)), *choices])
        equal = [pool.id(('equal_span', axis, r)) for axis in ('x', 'y') for r in (1, 3)]
        for flag in equal:
            cnf.append([flag, *selectors])
        for missing in (32 - w, w - 32):
            terminal = exclude_terminal(a, missing, records)
            cnf.append([*equal, *[-empty(axis, v) for axis in ('x', 'y') for v in sorted(terminal)]])
    return cnf


def certify(a, order=130, symmetry=None):
    with TemporaryDirectory() as temporary:
        cnf = Path(temporary) / 'peak.cnf'
        proof = Path(temporary) / 'peak.drat'
        formula(a, order, symmetry).to_file(str(cnf))
        solved = subprocess.run([TOOLS / 'cadical', '-q', cnf, proof], capture_output=True)
        if solved.returncode != 20:
            raise RuntimeError(f'Expected UNSAT at a={a}, solver status {solved.returncode}')
        checked = subprocess.run([TOOLS / 'drat-trim', cnf, proof, '-w'], capture_output=True)
        if checked.returncode not in (0, 1) or b's VERIFIED' not in checked.stdout.splitlines():
            raise RuntimeError(f'Failed DRAT verification at a={a}')
    print(f'DRAT verified  n={order} a={a} axes={symmetry}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order', type=int, default=130)
    parser.add_argument('--axes', choices=('identical', 'shifted'),
                        help='impose the indicated empty-axis relation')
    parser.add_argument('--radii', type=int, nargs='+', help='select half-radii a')
    parser.add_argument('--workers', type=int, default=2)
    args = parser.parse_args()
    if args.order < 34 or args.order % 32 != 2:
        parser.error('order must be at least 34 and 2 modulo 32')
    h = (args.order - 2) // 8
    radii = args.radii or range(h, 2 * h + 1)
    if not all(h <= a <= 2 * h for a in radii):
        parser.error(f'expected half-radii between {h} and {2*h}')
    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        list(executor.map(partial(certify, order=args.order, symmetry=args.axes), radii))
    print(f'{len(radii)} formulas DRAT verified.')


if __name__ == '__main__':
    main()
