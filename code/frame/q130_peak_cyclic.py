"""Finite cyclic restrictions for the two widest nontrivial Q130 peak cases."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def cyclic_masks(a):
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'cyclic'
        source = Path(__file__).with_suffix('.cpp')
        subprocess.run(['c++', '-std=c++17', '-O3', source, '-o', exe], check=True)
        output = subprocess.check_output([exe, str(a)], text=True)
    records = [tuple(map(int, line.split())) for line in output.splitlines()]
    masks = sorted({t for low, t in records})
    if (len(records), len(masks)) != {30: (352, 16), 31: (240, 15)}[a]:
        raise RuntimeError('Unexpected cyclic census')
    return records, masks


def low_axes(a, r, records, displacements):
    """Lift all 16-residue masks compatible with the heavy displacements."""
    w = 2 * a
    bound = 129 - w
    masks = set()
    for normalized, shifts in records:
        if displacements & ~shifts:
            continue
        for offset in range(a):
            masks.add(((normalized << offset) | (normalized >> (a - offset))) % (1 << a))
    sets = set()
    for mask in masks:
        indices = [j for j in range(a) if mask >> j & 1]
        lifts = [[v for v in range(-bound, bound + 1) if (v - r) % (4 * a) == 4 * j]
                 for j in indices]
        for selection in product(*lifts):
            lo, hi = min(selection), max(selection)
            if hi - lo < 2 * w and max(w, hi) - min(-w, lo) < 130:
                sets.add(tuple(sorted(selection)))
    return sorted(sets)


def strict_labels(heavy, low):
    """Enumerate the 16 differences and 16 sums covering a strict grid."""
    w = max(heavy)
    ends = [(x, y) for x in (-w, w) for y in low]
    diff = {y - x: i for i, (x, y) in enumerate(ends)}
    sums = {y + x: i for i, (x, y) in enumerate(ends)}
    assert len(diff) == len(sums) == 32
    # Bit i chooses the difference at endpoint target i. A target whose
    # possible labels have endpoint indices i,j gives z_j => z_i.
    reach = [1 << i for i in range(32)]
    required = forbidden = 0
    for x, y in product(heavy, low):
        i, j = diff.get(y - x), sums.get(y + x)
        if i is None and j is None:
            return
        if i is None:
            forbidden |= 1 << j
        elif j is None:
            required |= 1 << i
        else:
            reach[j] |= 1 << i
    for k in range(32):
        for i in range(32):
            if reach[i] >> k & 1:
                reach[i] |= reach[k]
    pred = [sum(1 << j for j in range(32) if reach[j] >> i & 1) for i in range(32)]
    for i in range(32):
        if required >> i & 1:
            required |= reach[i]
        if forbidden >> i & 1:
            forbidden |= pred[i]

    def branch(yes, no):
        if yes & no or yes.bit_count() > 16 or no.bit_count() > 16:
            return
        available = ((1 << 32) - 1) & ~(yes | no)
        if available:
            i = (available & -available).bit_length() - 1
            yield from branch(yes | reach[i], no)
            yield from branch(yes, no | pred[i])
        else:
            yield (frozenset(d for d, i in diff.items() if yes >> i & 1),
                   frozenset(s for s, i in sums.items() if no >> i & 1))

    yield from branch(required, forbidden)


def peak_covers(heavy):
    """Branch on a difference or all its neighboring sums, allowing extra labels."""
    neighbors = defaultdict(set)
    for x, y in product(heavy, repeat=2):
        neighbors[y - x].add(y + x)
    order = sorted(neighbors, key=lambda d: (-len(neighbors[d]), d))

    def branch(i, ds, ss):
        if len(ds) > 17 or len(ss) > 16:
            return
        while i < len(order) and neighbors[order[i]] <= ss:
            i += 1
        if i == len(order):
            yield ds, ss
        else:
            d = order[i]
            yield from branch(i + 1, ds | {d}, ss)
            yield from branch(i + 1, ds, ss | neighbors[d])

    return list(branch(0, set(), set()))


def terminal_possible(a, heavy, cx, cy, dm, sm, d0, s0):
    """Necessary coordinate and label capacities with the peak and low axes fixed."""
    w = 2 * a
    bound = 129 - w
    for low in (cx, cy):
        if max(w, max(low)) - min(-w, min(low)) >= 130:
            return False
    if len(d0) != 17 or len(s0) != 16:
        return True
    light = [v for v in range(-bound, bound + 1) if v % 4 == (w + 2) % 4]
    xs = {x for x in light if all(y - x in dm or y + x in sm for y in cy)}
    ys = {y for y in light if all(y - x in dm or y + x in sm for x in cx)}
    if min(len(xs), len(ys)) < 16:
        return False
    d2, s2 = set(), set()
    for x, y in product(cx, cy):
        d, s = y - x, y + x
        if d in d0 or s in s0:
            continue
        if d % 4 == 2:
            d2.add(d)
        else:
            s2.add(s)
    if len(d2) > 16 or len(s2) > 17:
        return False
    if len(d2) != 16 or len(xs) != 16 or len(ys) != 16:
        return True
    for left, right in ((heavy, ys), (xs, heavy)):
        s2.update(y + x for x in left for y in right if y - x not in d2)
    if len(s2) > 17:
        return False
    # The full D multiset is known. Each of the known distinct sum
    # labels uses one queen. Every other sum occurrence may be large.
    central = set(range(-32, 33))
    large_d = len((dm | d0 | d2) - central)
    large_s = 65 - len((sm | s0 | s2) & central)
    required = 65 - large_d - large_s
    return len(central - (heavy | ys | cy)) >= required


def exclude_terminal(a, missing, records):
    """Check the all-strict case when both axes omit the same innermost point."""
    w = 2 * a
    heavy = {sgn * (w - 4 * i) for sgn in (-1, 1) for i in range(9)} - {missing}
    disp = sum(1 << j for j in {((x + w) // 4) % a for x in heavy})
    options = {}
    for r in (1, 3):
        options[r] = [(set(low), ds, ss) for low in low_axes(a, r, records, disp)
                      for ds, ss in strict_labels(heavy, low)]
    cores = peak_covers(heavy)
    for row1, row3, col1, col3 in product(options[1], options[3], options[1], options[3]):
        if row1[2] != col1[2] or row3[2] != col3[2]:
            continue
        if row1[1] != {-d for d in col3[1]} or row3[1] != {-d for d in col1[1]}:
            continue
        cx, cy = col1[0] | col3[0], row1[0] | row3[0]
        dm, sm = row1[1] | row3[1], row1[2] | row3[2]
        if any(terminal_possible(a, heavy, cx, cy, dm, sm, d0, s0) for d0, s0 in cores):
            raise RuntimeError(f'Unresolved terminal profile at a={a}, omission {missing}')
    return heavy
