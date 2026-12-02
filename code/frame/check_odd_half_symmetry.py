"""Check the symbolic coefficients and board bounds in the odd-half symmetry proof."""
from math import comb

import sympy as sp


def even_coefficient_ratio(g, r, j):
    """Coefficient of (1-z)^(g-r)(1+z)^g divided by that of (1-z^2)^g at even j."""
    t = j / 2
    return sp.factor(sum(
        (-1)**i * comb(r, 2*i) * sp.ff(t, i) * sp.ff(g-t, r-i) / sp.ff(g, r)
        for i in range(r//2 + 1)
    ))


def main():
    g, m, z = sp.symbols('g m z', positive=True, integer=True)
    for offset in (0, 2):
        assert sp.factor(even_coefficient_ratio(g, 3, g-offset)+(g+2)/(4*(g-1))) == 0
    quartic_gap = even_coefficient_ratio(g, 4, g) - even_coefficient_ratio(g, 4, g-2)
    assert sp.factor(quartic_gap-(g+1)/((g-3)*(g-1))) == 0

    # Eliminate both even-label square sums from the two saturated squares.
    k = 2*m+1
    H, L, B, P, Q = sp.symbols('H L B P Q')
    labels = sp.solve([
        Q+L - 4*(H+L)/(k+1) - k*(P+L)/(k-2),
        Q - 4*H/(m+2) - (m+1)*P/(m-1),
    ], (P, Q))
    U = (4*(B-H-L) - P - Q - 2*L).subs(labels)
    assert sp.factor(U-4*B+6*(3*m+2)*H/((m+1)*(m+2))+6*(2*m+1)*L/(m+1)) == 0
    low_bound = 2*sp.summation((2*z+1)**2+(2*m-2*z-1)**2, (z, 0, m/4-1))
    high_bound = 2*sp.summation((2*m-2*z)**2, (z, 0, m/2-1))
    margin = U.subs({H: high_bound, L: low_bound, B: k*(2*k**2+1)/3}) - 4*k**2
    assert sp.factor(margin-m*(14*m**4-57*m**3-22*m**2+12*m+8)/(6*(m+1)*(m+2))) == 0

    # The enlarged high hull with unit spacing instead gives a packing contradiction.
    q = sp.symbols('q', real=True)
    N = 2*m+1-q
    lower = N*(N**2-1)/6
    upper = m*(m+1)*(2*m+1)/3 + 16*(m-1) - q*m**2/2
    F = 4*m**3 + (6-9*q)*m**2 + (6*(q-1)**2-100)*m + (1-q)**3 - (1-q) + 96
    assert sp.expand(6*(lower-upper)-F) == 0

    # On m >= 16 and 0 <= q <= 8, both offsets are nonnegative.
    t, u = sp.symbols('t u', nonnegative=True)
    derivative = sp.diff(F, q).subs({m: 16+t, q: 8-u}).expand()
    assert derivative == -9*t**2-12*t*u-204*t-3*u**2-150*u-1106
    assert F.subs({m: 16+t, q: 8}).expand() == 4*t**3+126*t**2+1154*t+2352
    print('Coefficient ratios, square sums, and both margins verified; '
          'the unit-spacing bound holds for m >= 16 (minimum margin 2352/6).')


if __name__ == '__main__':
    main()
