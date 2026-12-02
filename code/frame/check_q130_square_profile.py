"""Exclude the (34,31) empty-line profile for a bichromatic half cover at Q130.

The same necessary tests apply to the corresponding profile at n = 2 (mod 16),
n >= 82. See paper/q130-square-profile.md for the reduction.
"""

import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations


def radius_pairs(radii, labels, minimum):
    """Enumerate bounding pairs of radius masks for all covered Cartesian grids."""
    full_mask = (1 << len(radii)) - 1
    neighbors = []
    for x in radii:
        allowed = 0
        for index, y in enumerate(radii):
            if abs(x - y) in labels or x + y in labels:
                allowed |= 1 << index
        neighbors.append(allowed)

    intersections = {full_mask}
    for row in neighbors:
        extensions = {row & mask for mask in intersections}
        intersections.update(mask for mask in extensions if mask.bit_count() >= minimum)

    for rows in sorted(intersections):
        columns = 0
        for index, neighborhood in enumerate(neighbors):
            if neighborhood & rows == rows:
                columns |= 1 << index
        if columns.bit_count() >= minimum:
            yield columns, rows


def too_many_diagonals(grids, budget):
    """Find budget+1 targets sharing neither a sum nor a difference diagonal."""
    neighbors = defaultdict(set)
    for columns, rows in grids:
        for x in columns:
            for y in rows:
                neighbors[y - x].add(y + x)

    owner = {}

    def augment(difference, seen):
        for diagonal_sum in neighbors[difference]:
            if diagonal_sum in seen:
                continue
            seen.add(diagonal_sum)
            if diagonal_sum not in owner or augment(owner[diagonal_sum], seen):
                owner[diagonal_sum] = difference
                return True
        return False

    for difference in sorted(neighbors, key=lambda label: len(neighbors[label])):
        if augment(difference, set()) and len(owner) > budget:
            if (len(set(owner.values())) != len(owner) or
                    any(s not in neighbors[d] for s, d in owner.items())):
                raise RuntimeError('Invalid matching witness')
            return True
    return False


def signed_axes(radii, mask, m, high):
    """Choose the m-1 signed empty indices and recover the board translation."""
    k = 2*m + 1
    n = 2*k
    signed = tuple(value for i, radius in enumerate(radii) if mask & (1 << i)
                   for value in (-radius, radius))
    for holes in combinations(signed, len(signed) - (m - 1)):
        total = -sum(holes)
        if total <= 0 or total % (2*k) != k:
            continue
        start = (total // k - (n - 1)) // 2
        if high[0] < start or high[-1] >= start + n:
            continue
        axis = tuple(sorted(set(signed).difference(holes)))
        if axis[0] < start or axis[-1] >= start + n:
            continue
        if axis[-1] - axis[0] >= high[-1] - high[0]:
            continue
        yield axis


def check_labels(m, offset, outer):
    k = 2*m + 1
    n = 2*k
    high = tuple(x for x in range(-offset - m, offset + m + 1, 2)
                 if abs(x) >= offset)
    labels = set(range(0, m, 2)) | {outer}
    radii = range(1, n - (offset + m), 2)
    axis_pairs = 0
    survivors = 0

    @cache
    def feasible_axes(mask):
        return [axis for axis in signed_axes(radii, mask, m, high)
                if not too_many_diagonals([(high, axis)], 2*m)]

    for xmask, ymask in radius_pairs(radii, labels, m // 2):
        # Transposition preserves the constraints. Test the smaller mask first.
        if (xmask.bit_count(), xmask) > (ymask.bit_count(), ymask):
            continue
        for xs in feasible_axes(xmask):
            for ys in feasible_axes(ymask):
                axis_pairs += 1
                if not too_many_diagonals([(xs, high), (high, ys)], 2*m):
                    survivors += 1
    return axis_pairs, survivors


def check_order(n):
    if n < 82 or n % 16 != 2:
        raise ValueError('The square-profile reduction requires n >= 82 and n = 2 mod 16')
    m = (n - 2) // 4
    print(f'Q{n}: empty-axis sizes ({m + 2},{m - 1})')
    print('offset  central pairs  outer pairs  surviving pairs')
    surviving_total = 0
    for offset in range(2, m + 1, 2):
        central_pairs, central_survivors = check_labels(m, offset, m)
        outer_pairs, outer_survivors = check_labels(m, offset, m + 2*offset)
        surviving = central_survivors + outer_survivors
        surviving_total += surviving
        print(f'{offset:6}  {central_pairs:13}  {outer_pairs:11}  {surviving:15}')
    print(f'{surviving_total} matching-compatible pairs')
    return surviving_total


def quarter_signatures():
    """Enumerate residue counts modulo four in the remaining Q130 profile."""
    from check_neuhaus_mod6_gaps import covers_grid

    # Ordered by residues 0,1,2,3. Reflections place both high parities at zero.
    axes = [(a, b, 33-a, 32-b) for a in range(15, 19) for b in range(15, 18)]

    def label_counts(cols, rows, parity, g):
        targets = [(i, j) for i in range(4) for j in range(4) if (i+j) % 2 == parity]
        for d in range(g+1):
            for s in range(g+1):
                if all(covers_grid(d if (j-i) % 4 == parity else g-d,
                                   s if (j+i) % 4 == parity else g-s, cols[i], rows[j])
                       for i, j in targets):
                    yield d, s

    def block(total, same, col_first, row_first):
        # Top-left entry follows from both margins and the sum on the main diagonal.
        twice = col_first + row_first + same - total
        if twice % 2:
            return False
        corner = twice // 2
        return (corner >= 0 and same >= corner
                and col_first >= corner and row_first >= corner)

    def realizes_queens(cols, rows, d, s):
        # Even/even has 16 queens and odd/odd has 17. The two mixed blocks
        # have 16 each, with eight on their main diagonal in the 2-by-2 table.
        if (d+s-17) % 2:
            return False
        same_even = (d+s-17) // 2
        same_odd = d - same_even
        col0, col1 = 33-cols[0], 33-cols[1]
        row0, row1 = 33-rows[0], 33-rows[1]
        for xx in range(17):
            for yy in range(17):
                if not block(16, same_even, xx, yy):
                    continue
                x01, y10 = col0-xx, row0-yy
                for x10 in range(17):
                    if not block(16, 8, x10, y10):
                        continue
                    if (2*(16-x01) + x10 + 3*(16-x10)) % 4:
                        continue
                    for y01 in range(17):
                        if not block(16, 8, x01, y01):
                            continue
                        if (2*(16-y10) + y01 + 3*(16-y01)) % 4:
                            continue
                        if block(17, same_odd, col1-x10, row1-y01):
                            return True
        return False

    signatures = []
    for cols in axes:
        for rows in axes:
            for dm, sm in label_counts(cols, rows, 1, 32):
                # The 16+16 minority splits derived from the grid tests are
                # needed in realizes_queens. Fail if other cases reach it.
                if (dm, sm) != (16, 16) or cols[1] != 16 or rows[1] != 16:
                    raise RuntimeError('Unexpected minority signature')
                for d, s in label_counts(cols, rows, 0, 33):
                    if realizes_queens(cols, rows, d, s):
                        signatures.append((cols, rows, d, s))
    return signatures


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order', type=int, default=130)
    parser.add_argument('--quarter-counts', action='store_true',
                        help='also enumerate the modulo-four counts for the remaining Q130 profile')
    args = parser.parse_args()
    if args.quarter_counts and args.order != 130:
        parser.error('--quarter-counts is specific to order 130')
    if check_order(args.order):
        raise SystemExit('The matching tests leave candidates at this order.')
    if args.quarter_counts:
        signatures = quarter_signatures()
        for cols, rows, diff0, sum0 in signatures:
            print(f'empty columns {cols}, rows {rows}, majority D0={diff0}, S0={sum0}')
        if len(signatures) != 4:
            raise SystemExit('Unexpected Q130 signature count')
