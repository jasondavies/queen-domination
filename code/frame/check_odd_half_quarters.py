"""Check the four residue-count patterns for Q_(16l+2), l >= 2.

All axis and label arguments to grid_possible are offsets from h=2l.
Only the parity of l remains in the queen-margin tests.
"""
from itertools import product


def grid_possible(c, r, d, s):
    perimeter = c + r - 2
    if d + s != perimeter:
        return d + s > perimeter
    gap = abs(c - r)
    if gap == 0:
        return d % 2 == 1
    if gap == 2:
        return d == s and d % 2 == 0
    if gap in (1, 3):
        return False
    raise ValueError('Axis imbalance exceeds the proved range')


def labels(cols, rows, parity):
    extra = int(parity == 0)  # The two majority counts total 2h+1.
    for d, s in product(range(-5, 7), repeat=2):
        if all(grid_possible(cols[i], rows[j],
                             d if (j-i) % 4 == parity else extra-d,
                             s if (j+i) % 4 == parity else extra-s)
               for i, j in product(range(4), repeat=2) if (i+j) % 2 == parity):
            yield d, s


def margin_parities(cols, rows, d, s, l):
    h = 2*l
    if (h + d + s - 1) % 2:
        return False
    same_even = (h + d + s - 1) // 2
    same_odd = h + d - same_even
    for x00, y00, x10, y01 in product(range(2), repeat=4):
        x01 = h + 1 - cols[0] - x00
        y10 = h + 1 - rows[0] - y00
        x11 = h + 1 - cols[1] - x10
        y11 = h + 1 - rows[1] - y01
        if any((x+y+same-total) % 2 for x, y, same, total in (
                (x00, y00, same_even, h), (x01, y01, l, h),
                (x10, y10, l, h), (x11, y11, same_odd, h+1))):
            continue
        if (2*(h-x01) + 3*h - 2*x10) % 4 == (2*(h-y10) + 3*h - 2*y01) % 4 == 0:
            return True
    return False


def signatures(l):
    axes = [(a, b, 1-a, -b) for a in range(-1, 3) for b in range(-1, 2)]
    result = []
    for cols, rows in product(axes, repeat=2):
        for dm, sm in labels(cols, rows, 1):
            if (dm, sm, cols[1], rows[1]) != (0, 0, 0, 0):
                raise RuntimeError('Unexpected minority counts')
            result.extend((cols[0], rows[0], d, s) for d, s in labels(cols, rows, 0)
                          if margin_parities(cols, rows, d, s, l))
    return sorted(result)


if __name__ == '__main__':
    for l in (2, 3):
        output = signatures(l)
        print(f'l {"odd" if l % 2 else "even"}: {output}')
        axis_pairs = ((0, 1), (1, 0)) if l % 2 else ((0, 0), (1, 1))
        label_pairs = ((0, 1), (2, -1)) if l % 2 else ((-1, 2), (1, 0))
        if output != sorted(x+y for x, y in product(axis_pairs, label_pairs)):
            raise SystemExit('Unexpected signatures')
