"""Classify modulo-four signatures of equal parity grids on Q_(8h)."""

from fractions import Fraction
from itertools import product
from math import comb


OFFSETS = range(-2, 3)


def cell_allowed(parity, x, y, d, s):
    """Side sizes h+x,h+y and label budgets h+d,h+s for a residue cell."""
    margin = d + s - (x + y - 2)
    if margin:
        return margin > 0
    # At equality the coefficient of z^(h+x-1) in
    # (1-z)^(h+d)(1+z)^(h+s) must vanish.
    gap = abs(d - s)
    if gap == 0:
        return (parity + x) % 2 == 0
    if gap == 1:
        return False
    assert gap == 2
    return x == y and (parity + x) % 2 == 1


def colour_choices(parity, columns, rows, colour):
    options = []
    for d, s in product(OFFSETS, repeat=2):
        if max(abs(d+s), abs(d-s)) > 2 or (d+s-parity) % 2:
            continue
        if all(cell_allowed(parity, x, y,
                            d if (j-i) % 4 < 2 else -d,
                            s if (j+i) % 4 < 2 else -s)
               for i, x in enumerate(columns) for j, y in enumerate(rows)
               if (i+j) % 2 == colour):
            options.append((d, s))
    return options


def classify(parity):
    signatures = []
    for a, b, c, e in product(OFFSETS, repeat=4):
        sides = (a, b, c, e)
        if parity and len({v % 2 for v in sides}) > 1:
            continue
        columns, rows = (a, b, -a, -b), (c, e, -c, -e)
        even = colour_choices(parity, columns, rows, 0)
        odd = colour_choices(parity, columns, rows, 1)
        for (d0, s0), (d1, s1) in product(even, odd):
            if (d0+s1-sum(sides)) % 2 == 0:
                signatures.append((sides, (d0, s0), (d1, s1)))
    return signatures


def coefficient(d, s, index):
    return sum((-1)**i * comb(d, i) * comb(s, index-i)
               for i in range(max(0, index-s), min(index, d)+1))


def check_square_coefficients():
    for g in range(2, 34, 2):
        for r in range(2, g+1):
            indices = range(g-r, g)
            v = [coefficient(g-1, g, j+r) - coefficient(g-1, g, j)
                 for j in indices]
            assert any(v)
            if r % 2 == 0:
                continue
            f = [coefficient(g-1-r, g, j) for j in indices]
            assert any(v0*f1 != v1*f0 for v0, f0 in zip(v, f)
                       for v1, f1 in zip(v, f))
    print('Exact even-square coefficient ranks checked through side 32')


def check_division_coefficients():
    for h in range(3, 36, 2):
        for r in range(2, h+1):
            odds = [j for j in range(h+2-r, h+1) if j % 2]
            assert any(coefficient(h-r, h, j) for j in odds)
    print('Mixed-grid polynomial division coefficients checked through h = 35')


def check_odd_square_coefficients():
    for h in range(3, 36, 2):
        l = (h-1)//2
        j = h-1
        scale = (-1)**l * comb(2*l, l)
        def change(d, s, r):
            return coefficient(d, s, j+r) - coefficient(d, s, j)
        actual = (change(h, h-1, 3), coefficient(h-3, h-1, j),
                  change(h, h-1, 4), change(h, h-2, 3), coefficient(h-3, h-2, j))
        expected = (Fraction(-1, l+1), Fraction(-1, 2*(2*l-1)),
                    Fraction(-2*(2*l+1), (l+1)*(l+2)),
                    Fraction(l-1, l+1), Fraction(l-1, 2*(2*l-1)))
        assert tuple(Fraction(a, scale) for a in actual) == expected
        for r in range(5, h+1, 2):
            cols = [(coefficient(h, h-1, i+r)-coefficient(h, h-1, i),
                     coefficient(h-r, h-1, i)) for i in range(h-r, h)]
            assert any(a*d != b*c for a, b in cols for c, d in cols)
    print('Odd-square cubic and quartic coefficients and reflection ranks checked through h = 35')


def main():
    check_square_coefficients()
    check_division_coefficients()
    check_odd_square_coefficients()
    for parity in (0, 1):
        signatures = classify(parity)
        shapes = {tuple(sorted(map(abs, sides))) for sides, _, _ in signatures}
        if parity:
            assert shapes == {(0, 0, 0, 0), (1, 1, 1, 1)}
            for _, (d0, s0), (d1, s1) in signatures:
                assert abs(d0) + abs(s0) == abs(d1) + abs(s1) == 1
                assert abs(d0) == abs(s1)
        else:
            assert shapes == {(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2),
                              (0, 0, 1, 1), (0, 0, 2, 2)}
            for (a, b, c, e), even, odd in signatures:
                assert (a, b) == (0, 0) or (c, e) == (0, 0)
                if 2 in map(abs, (a, b, c, e)):
                    assert even == odd == (0, 0)
        print(f'h = {parity} mod 2: {len(signatures)} labelled signatures; '
              f'{len(shapes)} unsigned shapes')


if __name__ == '__main__':
    main()
