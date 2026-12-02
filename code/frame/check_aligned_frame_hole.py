"""Verify the cubic identity for the last aligned frame over Q(h,A,j)."""

from functools import cache

import sympy as sp

from check_wide_block_moments import coefficient, m as h, progression


radius, hole = sp.symbols('A j')


def cubic(sign):
    # In units of the displacement, the two unpaired coordinates are A and q.
    q = sign * (2*hole-radius)
    extra = radius+q

    def power(family, degree):
        if family == 'axis':
            hull = 0 if degree % 2 else 2*progression(degree, radius, -2, h+1)
            return hull-(-radius)**degree-(-q)**degree
        paired = 0 if degree % 2 else 2*(
            progression(degree, 2, 2, hole-1)
            + progression(degree, 2*(radius-hole-1), -2, h-hole)
        )
        return paired + (extra**degree if family == 'sum' else 0)

    @cache
    def series(family, degree):
        if degree == 0:
            return 1
        direction = 1 if family == 'axis' else -1
        return sp.factor(direction*sum(power(family, k)*series(family, degree-k)
                                       for k in range(1, degree+1))/degree)

    result = 0
    for i in range(4):
        for j in range(4-i):
            for d in range(4-i-j):
                s = 3-i-j-d
                result += (series('axis', i)*series('axis', j)
                           *series('difference', d)*series('sum', s)
                           *coefficient(1+d, s, -1+i))
    return sp.factor(result)


if __name__ == '__main__':
    for sign in (1, -1):
        factor = -hole if sign == 1 else hole-radius
        expected = (4*factor*(hole-h)*(2*h+1-2*radius)*(h+hole-radius)/(2*h-1))
        assert sp.factor(cubic(sign)-expected) == 0
    print('Both signs of the exceptional-coordinate cubic verified over Q(h,A,j).')
