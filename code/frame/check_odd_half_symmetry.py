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
    N = 2*m-7
    interval_margin = N*(N**2-1)/6 - m*(m+1)*(2*m+1)/3 - 4*(m**2-(m-2)**2)
    assert sp.expand(interval_margin.subs(m, z+24)) == (2*z**3+99*z**2+1393*z+3936)/3
    print('Cubic and quartic coefficient ratios, both square sums, and both margins verified.')


if __name__ == '__main__':
    main()
