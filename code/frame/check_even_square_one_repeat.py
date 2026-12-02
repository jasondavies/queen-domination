"""Check the fifth- and sixth-weight identities for one repeated central diagonal."""

from functools import cache
from math import comb

import sympy as sp

from check_wide_block_moments import coefficient, m as q


g = 2*q
axis = [1, 0, *sp.symbols('H2:7')]
diff = [1, 0, sp.Symbol('D2'), 0, sp.Symbol('D4'), 0, sp.Symbol('D6')]
sums = [1, 0, sp.Symbol('S2'), 0, sp.Symbol('S4'), 0, sp.Symbol('S6')]
# Translation to an axis of mean one sends each sum label s to s-2.
translated_sums = [sum(sp.ff(g-i, r-i) * 2**(r-i) * sums[i] / sp.factorial(r-i)
                       for i in range(r+1)) for r in range(7)]


@cache
def equation(weight, a):
    terms = []
    for i in range(weight+1):
        for j in range(weight-i+1):
            for d in range(weight-i-j+1):
                s = weight-i-j-d
                if axis[i] == 0 or axis[j] == 0 or diff[d] == 0:
                    continue
                terms.append(axis[i] * axis[j] * diff[d] * translated_sums[s]
                             * coefficient(1+d, s, -1-a+i))
    return sum(terms)


def check():
    substitutions = []

    def reduced(expression):
        return sp.factor(expression.subs(substitutions))

    def eliminate(weight, a, variable, expected_pivot):
        expr = reduced(equation(weight, a))
        pivot = sp.factor(expr.diff(variable))
        assert sp.factor(pivot - expected_pivot) == 0
        substitutions.append((variable, sp.factor(-expr.subs(variable, 0) / pivot)))

    eliminate(2, 0, diff[2], -q / (2*(2*q-1)))
    eliminate(3, 0, axis[3], -q / (q+1))
    obstruction = 3*sums[2] + 16*q**3 - 4*q
    assert reduced(axis[3] + 2*(q+1)*obstruction / (3*(2*q-1))) == 0
    eliminate(4, 1, axis[4], -q / (q+1))
    eliminate(4, 0, diff[4], q / ((2*q-3)*(2*q-1)))
    eliminate(5, 0, axis[5], -3*q / ((q+1)*(q+2)))
    eliminate(5, 1, sums[4], -10*q*(2*q+1) / (3*(2*q-3)*(2*q-1)))

    last = ((q-1)*(2*q-1)*(equation(6, 0)-equation(6, 1))
            + 2*(2*q**2-5*q-6)*equation(6, 2))
    assert reduced(last + 16*q*obstruction**2/(2*q-1)**2) == 0
    print('Cubic, six pivots and sixth-weight square verified over Q(q).')


def check_small_degree():
    # For g=6 the degree-five difference polynomial has no D6 coefficient.
    # Check every incidence coefficient that can actually occur directly at q=3.
    size = 6
    for weight in range(2, 7):
        for a in range(weight):
            for i in range(weight+1):
                for d in range(min(weight-i, size-1)+1):
                    for s in range(weight-i-d+1):
                        j = size-1-a+i
                        direct = sum((-1)**k * comb(size-1-d, k) * comb(size-s, j-k)
                                     for k in range(max(0, j-size+s), min(j, size-1-d)+1))
                        normal = (-1)**(size//2)*comb(size, size//2)
                        assert coefficient(1+d, s, -1-a+i).subs(q, 3)*normal == direct
    print('Degree-six boundary case checked with ordinary binomial coefficients.')


if __name__ == '__main__':
    check_small_degree()
    check()
